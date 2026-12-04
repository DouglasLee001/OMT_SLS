#!/usr/bin/env python3
"""Independently check a guarded polynomial lower-bound identity.

This module uses neither a solver nor the producer's arithmetic implementation.
The external SMT input binds the complete assertions, objective and direction.
JSON polynomial fields are diagnostic claims: each basis is reconstructed from
its descriptor and the source before the final Fraction identity is checked.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import gcd
from pathlib import Path
import re
import sys


SCHEMA = "omt-polynomial-bound-certificate-v1"
SCHEMA_V2 = "omt-polynomial-bound-certificate-v2"
COVER_SCHEMA = "omt-polynomial-bound-cover-v2"
MAX_BYTES = 16 * 1024 * 1024
MAX_TERMS = 4096
MAX_DEGREE = 3
MAX_BITS = 8192
MAX_DEPTH = 1024
INTEGER = re.compile(r"[+-]?[0-9]+\Z")
RATIONAL = re.compile(r"[+-]?[0-9]+(?:/[0-9]+)?\Z")
RESERVED = {"true", "false", "and", "or", "not", "let", "!", "=>", "ite", "=", "distinct",
            "+", "-", "*", "/", "^", "<=", "<", ">=", ">", "div", "mod", "abs", "to_int", "to_real"}
# Z3's shared-expression printer introduces several hundred nested lets even
# for shallow source formulas. Parsing remains explicitly capped above; allow
# the corresponding bounded expansion frames without truncating real inputs.
if sys.getrecursionlimit() < 8192:
    sys.setrecursionlimit(8192)


class InvalidCertificate(ValueError):
    pass


class Unsupported(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidCertificate(message)


def exact(value):
    require(isinstance(value, (str, int)) and not isinstance(value, bool),
            "exact numbers must be decimal integer or rational strings")
    text = str(value)
    require(len(text) <= 10000 and RATIONAL.fullmatch(text), "invalid exact rational")
    try:
        number = Fraction(text)
    except (ValueError, ZeroDivisionError) as error:
        raise InvalidCertificate("invalid exact rational") from error
    require(number.numerator.bit_length() <= MAX_BITS and number.denominator.bit_length() <= MAX_BITS,
            "exact number exceeds checker capacity")
    return number


def integer(value):
    answer = exact(value)
    require(answer.denominator == 1, "expected integer")
    return answer.numerator


def variable_name(token):
    require(isinstance(token, str) and bool(token), "invalid symbol")
    return token[1:-1] if token.startswith("|") and token.endswith("|") else token


def tokens(text):
    require(isinstance(text, str) and len(text.encode()) <= MAX_BYTES, "SMT input exceeds checker capacity")
    require("\x00" not in text, "invalid NUL in SMT source")
    output, at = [], 0
    while at < len(text):
        c = text[at]
        if c.isspace():
            at += 1
        elif c == ";":
            end = text.find("\n", at)
            at = len(text) if end < 0 else end + 1
        elif c in "()":
            output.append(c); at += 1
        elif c in ('"', '|'):
            begin, quote = at, c
            at += 1
            while at < len(text):
                if text[at] == quote:
                    if quote == '"' and at + 1 < len(text) and text[at + 1] == '"':
                        at += 2; continue
                    at += 1; break
                at += 1
            else:
                raise InvalidCertificate("unterminated SMT quoted token")
            output.append(text[begin:at])
        else:
            begin = at
            while at < len(text) and not text[at].isspace() and text[at] not in "();":
                at += 1
            require(at > begin, "invalid SMT token")
            output.append(text[begin:at])
        require(len(output) <= 1000000, "SMT token capacity reached")
    return output


def parse_many(text):
    values, stack = [], []
    for token in tokens(text):
        if token == "(":
            require(len(stack) < MAX_DEPTH, "SMT nesting capacity reached")
            stack.append([])
        elif token == ")":
            require(bool(stack), "unbalanced SMT parentheses")
            item = stack.pop()
            if stack:
                stack[-1].append(item)
            else:
                values.append(item)
        elif stack:
            stack[-1].append(token)
        else:
            values.append(token)
    require(not stack, "unbalanced SMT parentheses")
    return values


def parse_one(text):
    result = parse_many(text)
    require(len(result) == 1, "expected one SMT expression")
    return result[0]


def poly_guard(value):
    require(len(value) <= MAX_TERMS, "polynomial term capacity reached")
    for monomial, coefficient in value.items():
        require(len(monomial) <= MAX_DEGREE, "polynomial degree capacity reached")
        require(coefficient.numerator.bit_length() <= MAX_BITS and coefficient.denominator.bit_length() <= MAX_BITS,
                "polynomial coefficient capacity reached")
    return value


def clean(value):
    return poly_guard({m: Fraction(c) for m, c in value.items() if c})


def add(a, b, scale=Fraction(1)):
    result = dict(a)
    for monomial, coefficient in b.items():
        result[monomial] = result.get(monomial, Fraction(0)) + scale * coefficient
    return clean(result)


def times(a, b):
    result = {}
    require(len(a) * len(b) <= MAX_TERMS * 32, "polynomial product capacity reached")
    for am, ac in a.items():
        for bm, bc in b.items():
            monomial = tuple(sorted(am + bm))
            result[monomial] = result.get(monomial, Fraction(0)) + ac * bc
    return clean(result)


def constant(value):
    value = Fraction(value)
    return {(): value} if value else {}


def degree(value):
    return max(map(len, value), default=0)


def poly_key(value):
    return tuple(sorted((m, str(c)) for m, c in value.items()))


def is_integer_poly(value):
    return all(c.denominator == 1 for c in value.values())


def reported_poly(value, variables):
    require(isinstance(value, list) and len(value) <= MAX_TERMS, "invalid polynomial representation")
    result = {}
    for entry in value:
        require(isinstance(entry, dict) and set(entry) == {"monomial", "coefficient"}, "invalid polynomial term")
        monomial = entry["monomial"]
        require(isinstance(monomial, list) and all(isinstance(x, str) and x in variables for x in monomial),
                "polynomial contains undeclared/noninteger variable")
        require(len(monomial) <= MAX_DEGREE, "polynomial degree capacity reached")
        coefficient = Fraction(integer(entry["coefficient"]))
        require(coefficient != 0 and monomial == sorted(monomial), "noncanonical polynomial representation")
        key = tuple(sorted(monomial))
        require(key not in result, "duplicate polynomial monomial")
        result[key] = coefficient
    return clean(result)


def checked_source_degree_limit(value):
    require(type(value) is int and value in (2, 3),
            "source_degree_limit must be an integer 2 or 3")
    return value


def certificate_source_degree_limit(certificate):
    # The old producer deliberately omitted cubic source premises. Rebuilding
    # an absent field as degree three would change its premise inventory.
    return checked_source_degree_limit(certificate.get("source_degree_limit", 2))


class Source:
    def __init__(self, text):
        self.text = text
        self.declarations = {}
        self.definitions = {}
        self.parameter_serial = 0
        self.assertions = []
        self.objective = None
        self.direction = None
        for command in parse_many(text):
            require(isinstance(command, list) and command and isinstance(command[0], str), "invalid SMT command")
            name = command[0]
            if name == "declare-const":
                require(len(command) == 3 and isinstance(command[1], str), "invalid constant declaration")
                self.declare(command[1], [], command[2])
            elif name == "declare-fun":
                require(len(command) == 4 and isinstance(command[2], list), "invalid function declaration")
                self.declare(command[1], command[2], command[3])
            elif name == "define-fun":
                require(len(command) == 5 and isinstance(command[2], list), "invalid function definition")
                symbol = variable_name(command[1])
                require(symbol not in self.declarations and symbol not in self.definitions, "duplicate source declaration")
                params = command[2]
                require(all(isinstance(p, list) and len(p) == 2 for p in params), "invalid definition parameters")
                require(symbol not in RESERVED and not INTEGER.fullmatch(symbol), "reserved/numeral definition outside checker fragment")
                names = [variable_name(p[0]) for p in params]
                require(len(set(names)) == len(names), "duplicate definition parameter")
                # Private markers prevent free variables from a previously
                # defined function being captured by a caller's let/parameter.
                markers = []
                for _ in params:
                    markers.append("\x00parameter" + str(self.parameter_serial))
                    self.parameter_serial += 1
                body = self.expand(command[4], dict(zip(names, markers)))
                self.definitions[symbol] = (markers, command[3], body)
            elif name == "assert":
                require(len(command) == 2, "invalid source assertion")
                self.assertions.append(self.expand(command[1]))
            elif name in ("minimize", "maximize"):
                require(len(command) == 2 and self.objective is None, "exactly one scalar objective is required")
                self.objective = self.expand(command[1])
                self.direction = "min" if name == "minimize" else "max"
            elif name in ("set-logic", "set-option", "set-info", "check-sat", "get-model", "get-objectives",
                          "get-value", "get-info", "get-option", "exit", "echo"):
                continue
            else:
                raise InvalidCertificate("unsupported source command: " + name)
        require(self.objective is not None, "source must contain one minimize/maximize objective")
        self.variables = {name for name, (args, sort) in self.declarations.items() if not args and sort == "Int"}

    def declare(self, token, args, sort):
        symbol = variable_name(token)
        require(symbol not in self.declarations and symbol not in self.definitions, "duplicate source declaration")
        require(symbol not in RESERVED and not INTEGER.fullmatch(symbol), "reserved/numeral source symbol outside checker fragment")
        self.declarations[symbol] = (args, sort)

    def expand(self, expression, env=None, depth=0):
        require(depth <= MAX_DEPTH, "SMT expansion capacity reached")
        env = {} if env is None else env
        if isinstance(expression, str):
            name = variable_name(expression)
            if name in env:
                return env[name]
            if name in self.definitions and not self.definitions[name][0]:
                return self.definitions[name][2]
            return expression
        require(isinstance(expression, list) and expression, "invalid SMT expression")
        op = expression[0]
        require(isinstance(op, str), "indexed operators unsupported by independent checker")
        if op == "!":
            require(len(expression) >= 2, "invalid annotated expression")
            return self.expand(expression[1], env, depth + 1)
        if op == "let":
            require(len(expression) == 3 and isinstance(expression[1], list), "invalid let expression")
            bindings = {}
            for binding in expression[1]:
                require(isinstance(binding, list) and len(binding) == 2, "invalid let binding")
                name = variable_name(binding[0])
                require(name not in bindings, "duplicate let binding")
                bindings[name] = self.expand(binding[1], env, depth + 1)
            return self.expand(expression[2], dict(env, **bindings), depth + 1)
        name = variable_name(op)
        if name in self.definitions:
            params, _, body = self.definitions[name]
            require(len(expression) == len(params) + 1, "definition arity mismatch")
            values = [self.expand(a, env, depth + 1) for a in expression[1:]]
            replacements = dict(zip(params, values))
            def substitute(node):
                if isinstance(node, str):
                    return replacements.get(node, node)
                return [substitute(child) for child in node]
            return substitute(body)
        return [op] + [self.expand(a, env, depth + 1) for a in expression[1:]]

    def expression(self, text):
        require(isinstance(text, str), "SMT expression must be text")
        return self.expand(parse_one(text))

    def polynomial(self, expression, depth=0):
        if depth > MAX_DEPTH:
            raise Unsupported("polynomial nesting capacity reached")
        if isinstance(expression, str):
            if INTEGER.fullmatch(expression):
                return constant(integer(expression))
            name = variable_name(expression)
            if name in self.variables:
                return {(name,): Fraction(1)}
            raise Unsupported("noninteger/undeclared polynomial symbol")
        if not isinstance(expression, list) or not expression:
            raise Unsupported("invalid arithmetic expression")
        op, args = expression[0], expression[1:]
        if op in ("+", "-") and args:
            values = [self.polynomial(a, depth + 1) for a in args]
            if op == "+":
                result = {}
                for value in values:
                    result = add(result, value)
                return result
            if len(values) == 1:
                return add({}, values[0], -1)
            result = values[0]
            for value in values[1:]:
                result = add(result, value, -1)
            return result
        if op == "*" and args:
            result = constant(1)
            for arg in args:
                result = times(result, self.polynomial(arg, depth + 1))
            return result
        if op == "^" and len(args) == 2:
            if not isinstance(args[1], str) or not INTEGER.fullmatch(args[1]):
                raise Unsupported("nonliteral polynomial exponent")
            exponent = integer(args[1])
            if not 0 <= exponent <= MAX_DEGREE:
                raise Unsupported("polynomial exponent capacity reached")
            value, result = self.polynomial(args[0], depth + 1), constant(1)
            for _ in range(exponent):
                result = times(result, value)
            return result
        raise Unsupported("unsupported arithmetic operator")

    def comparison(self, expression, source_degree_limit=2):
        checked_source_degree_limit(source_degree_limit)
        polarity, expression0 = True, expression
        while isinstance(expression, list) and len(expression) == 2 and expression[0] == "not":
            polarity = not polarity
            expression = expression[1]
        if not isinstance(expression, list) or len(expression) != 3 or expression[0] not in ("=", "<=", "<", ">=", ">"):
            raise Unsupported("not a supported integer comparison")
        op, left, right = expression
        try:
            value = add(self.polynomial(left), self.polynomial(right), -1)
        except InvalidCertificate as error:
            raise Unsupported("arithmetic premise exceeds checker capacity") from error
        if degree(value) > source_degree_limit or not is_integer_poly(value):
            raise Unsupported("source premise outside declared degree-" + str(source_degree_limit) + " integer fragment")
        if op == "=":
            if not polarity:
                raise Unsupported("negative equality supplies no polynomial premise")
            return "eq", value, expression0
        if op in ("<=", "<"):
            value = add({}, value, -1)
        if op in ("<", ">"):
            value = add(value, constant(-1))
        if not polarity:
            value = add(add({}, value, -1), constant(-1))
        return "ge", value, expression0

    def canonical(self, expression, source_degree_limit=2):
        try:
            relation, value, _ = self.comparison(expression, source_degree_limit)
            if relation == "eq" and value:
                first = sorted(value)[0]
                if value[first] < 0:
                    value = add({}, value, -1)
            return (relation, poly_key(value))
        except Unsupported:
            pass
        if isinstance(expression, str):
            return ("symbol", variable_name(expression))
        require(isinstance(expression, list) and expression, "invalid Boolean source expression")
        op, args = expression[0], expression[1:]
        if op in ("and", "or"):
            values = []
            for arg in args:
                value = self.canonical(arg, source_degree_limit)
                if value[0] == op:
                    values.extend(value[1])
                else:
                    values.append(value)
            # Reassociation and permutation of conjunction/disjunction preserve
            # the complete Boolean source, unlike collecting arithmetic atoms.
            return (op, tuple(sorted(values, key=repr)))
        if op in ("+", "*") and args:
            # Higher-degree source atoms remain part of the complete Boolean
            # identity even when they cannot enter the certificate premise
            # fragment. Z3's printer may flatten their arithmetic grouping.
            # Normalize only associativity/commutativity here: retain every
            # operand (including repeated factors and numeric coefficients).
            values = []
            def visit_arithmetic(value):
                if isinstance(value, list) and value and value[0] == op:
                    for child in value[1:]:
                        visit_arithmetic(child)
                else:
                    values.append(self.canonical(value, source_degree_limit))
            for arg in args:
                visit_arithmetic(arg)
            return ("arithmetic_ac", op, tuple(sorted(values, key=repr)))
        if op == "not" and len(args) == 1:
            value = self.canonical(args[0], source_degree_limit)
            if value[0] == "not":
                return value[1]
            return ("not", value)
        return ("expression", op, tuple(self.canonical(arg, source_degree_limit) for arg in args))

    def conjunction_key(self, expressions, source_degree_limit=2):
        output = []
        def visit(expression):
            if isinstance(expression, list) and expression and expression[0] == "and":
                for child in expression[1:]:
                    visit(child)
            else:
                output.append(self.canonical(expression, source_degree_limit))
        for expression in expressions:
            visit(expression)
        return tuple(sorted(output, key=repr))

    def premises(self, expressions, source_degree_limit=2):
        checked_source_degree_limit(source_degree_limit)
        result = []
        def visit(expression):
            if isinstance(expression, list) and expression and expression[0] == "and":
                for child in expression[1:]:
                    visit(child)
                return
            try:
                relation, polynomial, original = self.comparison(expression, source_degree_limit)
            except Unsupported:
                return
            result.append((relation, polynomial, original))
        for expression in expressions:
            visit(expression)
        return result

    def fact_key(self, expression, source_degree_limit=2):
        """Preserve Boolean child order for identifying actual split nodes."""
        if isinstance(expression, list) and expression and expression[0] in ("and", "or"):
            return (expression[0], tuple(self.fact_key(child, source_degree_limit) for child in expression[1:]))
        return self.canonical(expression, source_degree_limit)

    def common_facts(self, expression, depth=0, source_degree_limit=2):
        """Facts guaranteed by one formula, without selecting an OR branch.

        The formula itself is always a fact. AND adds the union of its child
        facts; OR adds only facts present in every child. Other connectives are
        opaque. In particular NOT/implication never expose arithmetic children.
        """
        require(depth <= MAX_DEPTH, "common-fact inference nesting capacity reached")
        result = {self.fact_key(expression, source_degree_limit): expression}
        if not isinstance(expression, list) or not expression:
            return result
        op, children = expression[0], expression[1:]
        if op == "and":
            for child in children:
                for key, value in self.common_facts(child, depth + 1, source_degree_limit).items():
                    result.setdefault(key, value)
        elif op == "or" and children:
            shared = self.common_facts(children[0], depth + 1, source_degree_limit)
            for child in children[1:]:
                available = self.common_facts(child, depth + 1, source_degree_limit)
                shared = {key: value for key, value in shared.items() if key in available}
            for key, value in shared.items():
                result.setdefault(key, value)
        require(len(result) <= 100000, "common-fact inference capacity reached")
        return result

    def positive_or_leaves(self, expression):
        """Ordered leaves under OR associativity only; other nodes stay whole."""
        pending, leaves = [expression], []
        while pending:
            node = pending.pop()
            if isinstance(node, list) and node and node[0] == "or":
                require(len(node) > 1, "empty OR is not an alternative group")
                pending.extend(reversed(node[1:]))
            else:
                leaves.append(node)
            require(len(pending) + len(leaves) <= 100000, "OR coverage leaf capacity reached")
        return leaves


def lcm(a, b):
    return a // gcd(a, b) * b


def psd_plane(quadratic, point, variables):
    require(bool(quadratic) and all(len(m) == 2 for m in quadratic), "PSD basis must contain only homogeneous quadratic terms")
    divisor = 0
    for coefficient in quadratic.values():
        divisor = gcd(divisor, coefficient.numerator)
    require(divisor == 1, "PSD quadratic must be primitive")
    names = sorted({v for m in quadratic for v in m})
    require(isinstance(point, dict) and all(name in variables for name in point), "invalid PSD support point")
    coordinates = {name: exact(point.get(name, "0")) for name in names}
    size = len(names)
    require(size <= 64, "PSD matrix capacity reached")
    require(all(name in point for name in names), "missing PSD support coordinate")
    index = {name: at for at, name in enumerate(names)}
    matrix = [[Fraction(0) for _ in names] for _ in names]
    for monomial, coefficient in quadratic.items():
        i, j = (index[v] for v in monomial)
        if i == j:
            matrix[i][i] += 2 * coefficient
        else:
            matrix[i][j] += coefficient; matrix[j][i] += coefficient
    # Exact symmetric elimination. A PSD matrix with zero diagonal has zero
    # corresponding row, so a nonzero residual row is a definitive rejection.
    residual = [list(row) for row in matrix]
    for pivot in range(size):
        diagonal = residual[pivot][pivot]
        require(diagonal >= 0, "claimed quadratic is not PSD")
        if diagonal == 0:
            require(all(residual[pivot][j] == 0 for j in range(pivot + 1, size)), "claimed quadratic is not PSD")
            continue
        for i in range(pivot + 1, size):
            for j in range(i, size):
                residual[i][j] -= residual[i][pivot] * residual[pivot][j] / diagonal
                residual[j][i] = residual[i][j]
    answer = dict(quadratic)
    value = Fraction(0)
    for i, name in enumerate(names):
        gradient = sum((matrix[i][j] * coordinates[other] for j, other in enumerate(names)), Fraction(0))
        answer = add(answer, {(name,): gradient}, -1)
        value += gradient * coordinates[name] / 2
    answer = add(answer, constant(value))
    denominator = 1
    for coefficient in answer.values():
        denominator = lcm(denominator, coefficient.denominator)
    return add({}, answer, denominator)


def product_atom_key(polynomial):
    # Same normalized integer polynomial key as the private C++ poly_key.
    text = ""
    for monomial, coefficient in sorted(polynomial.items()):
        require(coefficient.denominator == 1, "product atom polynomial must be integral")
        text += str(coefficient.numerator) + ":"
        text += "".join(str(len(name.encode("utf-8"))) + ":" + name for name in monomial) + ";"
    return text


def basis(term, premises, source, allow_product=True):
    require(isinstance(term, dict) and isinstance(term.get("kind"), str), "invalid certificate basis")
    kind = term["kind"]
    require("factor_terms" not in term or kind == "product", "factor_terms requires product kind")
    require("combination" not in term or kind == "affine_combination", "combination requires an affine basis")
    if not allow_product:
        fields = {"constant": set(), "inequality": {"premise"}, "square": {"form"},
                  "affine_combination": {"combination"},
                  "integer_adjacent": {"form", "k"}, "psd": {"quadratic", "point"}}
        require(kind in fields, "recursive product or free equality factor forbidden")
        require(set(term) <= {"kind", "polynomial", "coefficient"} | fields[kind],
                "unsupported field in atomic product factor")
        if "coefficient" in term:
            coefficient = term["coefficient"]
            require(type(coefficient) in (str, int) and str(coefficient) == "1",
                    "product factor coefficient must be canonical unit1")
    def premise(key, relation):
        at = term.get(key)
        require(isinstance(at, int) and not isinstance(at, bool) and 0 <= at < len(premises), "invalid premise index")
        actual, polynomial, _ = premises[at]
        require(actual == relation, "basis references wrong premise relation")
        return polynomial
    if kind == "inequality":
        answer = premise("premise", "ge")
    elif kind == "affine_combination":
        entries = term.get("combination")
        require(isinstance(entries, list) and 0 < len(entries) <= len(premises), "invalid affine combination size")
        answer = {}
        previous = -1
        for entry in entries:
            require(isinstance(entry, dict) and set(entry) == {"premise", "weight"}, "invalid affine combination entry")
            index, weight = entry["premise"], entry["weight"]
            require(type(index) is int and previous < index < len(premises), "invalid or repeated affine premise")
            require(isinstance(weight, str) and len(weight) <= 2500 and re.fullmatch(r"-?[0-9]+", weight),
                    "affine combination requires a decimal integer weight")
            coefficient = integer(weight)
            relation, polynomial, _ = premises[index]
            require(coefficient and (coefficient > 0 or relation == "eq"), "invalid affine premise coefficient")
            require(degree(polynomial) <= 1, "affine combination requires affine premises")
            answer = add(answer, polynomial, coefficient)
            previous = index
    elif kind == "equality_multiple":
        multiplier = term.get("multiplier")
        require(isinstance(multiplier, list) and all(isinstance(v, str) and v in source.variables for v in multiplier),
                "invalid equality multiplier")
        require(len(multiplier) <= 2 and multiplier == sorted(multiplier), "invalid equality multiplier")
        answer = times(premise("premise", "eq"), {tuple(sorted(multiplier)): Fraction(1)})
    elif kind == "product":
        if "factor_terms" in term:
            require(not ({"factors", "left", "right"} & set(term)), "ambiguous product factor encodings")
            atoms = term["factor_terms"]
            require(isinstance(atoms, list) and len(atoms) in (2, 3),
                    "factor_terms requires two or three atomic factors")
            expanded = [basis(atom, premises, source, allow_product=False) for atom in atoms]
            require(all(not free for _, free in expanded), "free equality product factor forbidden")
            polynomials = [polynomial for polynomial, _ in expanded]
            keys = [product_atom_key(polynomial) for polynomial in polynomials]
            require(keys == sorted(keys), "factor_terms must be in nondecreasing polynomial-key order")
            require(sum(degree(polynomial) for polynomial in polynomials) <= MAX_DEGREE,
                    "product factor degree sum exceeds three")
            answer = polynomials[0]
            for polynomial in polynomials[1:]:
                answer = times(answer, polynomial)
        elif "factors" in term:
            require("left" not in term and "right" not in term,
                    "product cannot mix factors with legacy left/right")
            factors = term["factors"]
            require(isinstance(factors, list) and len(factors) in (2, 3)
                    and all(type(at) is int for at in factors),
                    "product factors must be a list of two or three integer premise indices")
            require(factors == sorted(factors)
                    and all(0 <= at < len(premises) for at in factors),
                    "product factor indices must be in range and nondecreasing")
            polynomials = []
            for at in factors:
                relation, polynomial, _ = premises[at]
                require(relation == "ge", "product factor is not a nonnegative premise")
                polynomials.append(polynomial)
            require(sum(degree(polynomial) for polynomial in polynomials) <= MAX_DEGREE,
                    "product factors exceed total polynomial degree capacity")
            answer = constant(1)
            for polynomial in polynomials:
                answer = times(answer, polynomial)
        else:
            # Old products may reference source indices in either order.
            answer = times(premise("left", "ge"), premise("right", "ge"))
    elif kind in ("square", "integer_adjacent"):
        form = reported_poly(term.get("form"), source.variables)
        require(degree(form) <= 1, "square/adjacent template must be integer affine")
        if kind == "square":
            answer = times(form, form)
        else:
            k = integer(term.get("k"))
            answer = times(add(form, constant(-k)), add(form, constant(-k - 1)))
    elif kind == "psd":
        quadratic = reported_poly(term.get("quadratic"), source.variables)
        answer = psd_plane(quadratic, term.get("point"), source.variables)
    elif kind == "constant":
        answer = constant(1)
    else:
        raise InvalidCertificate("unsupported certificate basis: " + kind)
    require(reported_poly(term.get("polynomial"), source.variables) == answer,
            "reported basis polynomial differs from its independent reconstruction")
    return answer, kind == "equality_multiple"


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def load_json(text):
    require(len(text.encode()) <= MAX_BYTES, "certificate exceeds checker capacity")
    return json.loads(text, object_pairs_hook=no_duplicate_keys,
                      parse_constant=lambda _: (_ for _ in ()).throw(InvalidCertificate("nonfinite JSON number")))


def bind_source(source, certificate, expected_guard=None, source_degree_limit=2):
    checked_source_degree_limit(source_degree_limit)
    require(isinstance(certificate, dict), "invalid certificate object")
    require(certificate.get("direction") == source.direction, "certificate direction differs from source")
    assertions = certificate.get("source_assertions")
    guard_text = certificate.get("guard")
    require(isinstance(assertions, list) and all(isinstance(x, str) for x in assertions), "missing complete source assertions")
    require(isinstance(guard_text, list) and all(isinstance(x, str) for x in guard_text), "invalid certificate guard")
    bound_assertions = [source.expression(text) for text in assertions]
    guard = [source.expression(text) for text in guard_text]
    require(source.conjunction_key(bound_assertions, source_degree_limit) == source.conjunction_key(source.assertions, source_degree_limit),
            "certificate complete Boolean source differs from external SMT assertions")
    if expected_guard is not None:
        require(isinstance(expected_guard, list) and all(isinstance(x, str) for x in expected_guard), "expected guard must be a JSON list of SMT expressions")
        expected = [source.expression(text) for text in expected_guard]
        require(source.conjunction_key(guard, source_degree_limit) == source.conjunction_key(expected, source_degree_limit), "certificate guard differs from expected region")
    claimed_expression = source.expression(certificate.get("objective"))
    try:
        objective = source.polynomial(source.objective)
        claimed_objective = source.polynomial(claimed_expression)
    except (Unsupported, InvalidCertificate):
        require(source.canonical(source.objective, source_degree_limit) == source.canonical(claimed_expression, source_degree_limit),
                "certificate objective differs from source")
        objective = None
    else:
        require(objective == claimed_objective and is_integer_poly(objective), "certificate objective differs from source")
        if source.direction == "max":
            objective = add({}, objective, -1)
    return bound_assertions, guard, objective


def v1_premises(source, certificate, bound_assertions, guard, source_degree_limit=2):
    available = source.premises(bound_assertions + guard, source_degree_limit)
    reported = certificate.get("premises")
    require(isinstance(reported, list) and len(reported) <= len(available) and len(reported) <= 1024,
            "premise inventory differs from complete source/guard")
    # The producer intentionally accepts a smaller arithmetic fragment than
    # this independent parser. Its reported inventory can skip valid AND
    # conjuncts (e.g. a power or an intermediate cubic that later cancels).
    # Match a provenance-checked subsequence; term indices refer only to that
    # reported inventory, never to arbitrary expressions supplied in JSON.
    premises, next_available = [], 0
    for item in reported:
        require(isinstance(item, dict) and item.get("relation") in ("eq", "ge"), "premise relation mismatch")
        claimed_expression = source.canonical(source.expression(item.get("expression")), source_degree_limit)
        claimed_polynomial = reported_poly(item.get("polynomial"), source.variables)
        for at in range(next_available, len(available)):
            relation, polynomial, expression = available[at]
            if (item["relation"] == relation and claimed_polynomial == polynomial
                    and claimed_expression == source.canonical(expression, source_degree_limit)):
                premises.append(available[at]); next_available = at + 1
                break
        else:
            raise InvalidCertificate("premise has no matching unconditional source/guard conjunct")
    return premises


def v2_premises(source, certificate, bound_assertions, guard, source_degree_limit=2):
    reported = certificate.get("premises")
    require(isinstance(reported, list) and len(reported) <= 1024, "invalid compositional premise inventory")
    collections = {"source_common": bound_assertions, "guard_common": guard}
    facts = {}
    result = []
    for item in reported:
        require(isinstance(item, dict) and item.get("relation") in ("eq", "ge"), "premise relation mismatch")
        provenance = item.get("provenance")
        require(isinstance(provenance, dict) and set(provenance) == {"kind", "index"}, "missing/invalid premise provenance")
        kind, index = provenance["kind"], provenance["index"]
        require(kind in collections and isinstance(index, int) and not isinstance(index, bool)
                and 0 <= index < len(collections[kind]), "premise provenance index is outside its source/guard")
        key = (kind, index)
        if key not in facts:
            facts[key] = source.common_facts(collections[kind][index], source_degree_limit=source_degree_limit)
        expression = source.expression(item.get("expression"))
        fact = facts[key].get(source.fact_key(expression, source_degree_limit))
        require(fact is not None, "premise is not guaranteed by the indexed source/guard formula")
        if expression == "false" and fact == "false":
            # An explicit false common fact is exactly an impossible premise.
            # Encode it as -1 >= 0, without interpreting opaque Boolean terms.
            relation, polynomial, original = "ge", constant(-1), expression
            actual_relation, actual_polynomial = relation, polynomial
        else:
            try:
                relation, polynomial, original = source.comparison(expression, source_degree_limit)
                actual_relation, actual_polynomial, _ = source.comparison(fact, source_degree_limit)
            except Unsupported as error:
                raise InvalidCertificate("common fact is not a supported arithmetic premise") from error
        require(relation == actual_relation == item["relation"] and polynomial == actual_polynomial,
                "premise comparison normalization mismatch")
        require(reported_poly(item.get("polynomial"), source.variables) == polynomial, "premise polynomial mismatch")
        result.append((relation, polynomial, original))
    return result


def verify_primitive(source, certificate, expected_guard=None):
    schema = certificate.get("schema")
    require(schema in (SCHEMA, SCHEMA_V2), "unsupported primitive certificate schema")
    source_degree_limit = certificate_source_degree_limit(certificate)
    bound_assertions, guard, objective = bind_source(source, certificate, expected_guard, source_degree_limit)
    rule = certificate.get("rule") if schema == SCHEMA_V2 else "polynomial_bound"
    require(rule in ("polynomial_bound", "conflict_leaf"), "unsupported primitive certificate rule")
    conflict = rule == "conflict_leaf"
    if conflict:
        require(certificate.get("target") == "-1", "conflict target must be exactly -1")
        require(certificate.get("normalized_lower_bound") == "" and certificate.get("integer_lower_bound") == "",
                "conflict cannot contain a numeric objective lower-bound claim")
        lower, ceiling = None, None
        target = constant(-1)
    else:
        require(objective is not None and degree(objective) <= source_degree_limit,
                "bound objective outside declared source-degree integer fragment")
        lower = exact(certificate.get("normalized_lower_bound"))
        ceiling = -((-lower.numerator) // lower.denominator)
        require(integer(certificate.get("integer_lower_bound")) == ceiling, "incorrect integer lower-bound ceiling")
        target = add(objective, constant(-lower))
    premises = (v1_premises(source, certificate, bound_assertions, guard, source_degree_limit) if schema == SCHEMA
                else v2_premises(source, certificate, bound_assertions, guard, source_degree_limit))
    terms = certificate.get("terms")
    require(isinstance(terms, list) and len(terms) <= 256, "invalid certificate term collection")
    result = {}
    used = Counter()
    for term in terms:
        reconstructed, free = basis(term, premises, source)
        coefficient = exact(term.get("coefficient"))
        require(coefficient != 0 and (free or coefficient > 0), "invalid coefficient on a certificate basis")
        result = add(result, reconstructed, coefficient)
        if coefficient:
            used[term["kind"]] += 1
    require(result == target, "conflict polynomial identity does not hold" if conflict
            else "objective lower-bound polynomial identity does not hold")
    return {
        "schema": "omt-polynomial-bound-verification-v1" if schema == SCHEMA else "omt-polynomial-bound-verification-v2",
        "valid": True, "certificate_schema": schema, "rule": rule, "source_degree_limit": source_degree_limit,
        "source_sha256": hashlib.sha256(source.text.encode()).hexdigest(),
        "direction": source.direction, "normalized_lower_bound": "" if conflict else str(lower),
        "integer_lower_bound": "" if conflict else str(ceiling), "guard": certificate["guard"],
        "conditional": bool(certificate["guard"]), "premises": len(premises),
        "nonzero_terms": sum(used.values()), "basis_counts": dict(used),
        "claim": "F and guard is infeasible" if conflict else "F and guard implies normalized_integer_objective >= integer_lower_bound",
        "solver_calls": 0, "infeasible_region": conflict,
    }


def verify_cover(source, certificate, expected_guard=None):
    require(certificate.get("schema") == COVER_SCHEMA and certificate.get("rule") == "or_cover", "unsupported cover schema/rule")
    source_degree_limit = certificate_source_degree_limit(certificate)
    assertions, guards, objective = bind_source(source, certificate, expected_guard, source_degree_limit)
    split = source.expression(certificate.get("split"))
    require(isinstance(split, list) and split and split[0] == "or" and len(split) > 1,
            "cover split must be a supported nonempty source OR")
    split_keys = [source.fact_key(leaf, source_degree_limit) for leaf in source.positive_or_leaves(split)]
    actual_split = None
    for expression in assertions + guards:
        for candidate in source.common_facts(expression, source_degree_limit=source_degree_limit).values():
            if (isinstance(candidate, list) and candidate and candidate[0] == "or"
                    and [source.fact_key(leaf, source_degree_limit) for leaf in source.positive_or_leaves(candidate)] == split_keys):
                actual_split = candidate
                break
        if actual_split is not None:
            break
    require(actual_split is not None, "cover OR is not guaranteed by complete parent source/guard")
    children = certificate.get("children")
    require(isinstance(children, list) and 1 <= len(children) <= 64, "cover must contain a bounded complete list of OR alternative groups")
    reports, lowers = [], []
    parent_guard = certificate["guard"]
    child_leaf_keys = []
    for child in children:
        require(isinstance(child, dict) and child.get("schema") == SCHEMA_V2, "cover children must be primitive v2 proofs; nested covers are unsupported")
        require(all(child.get(key) == certificate.get(key) for key in ("source_assertions", "objective", "direction")),
                "cover child source/objective/direction differs from its parent")
        child_guard = child.get("guard")
        require(isinstance(child_guard, list) and len(child_guard) == len(parent_guard) + 1
                and child_guard[:-1] == parent_guard and isinstance(child_guard[-1], str),
                "cover child must append one complete alternative to the exact parent guard")
        # Native pretty-printing may flatten OR(A, OR(B,C)) into OR(A,B,C)
        # while retaining two primitive children for A and OR(B,C). Recover
        # each complete group from its guard, then require exact ordered leaf
        # coverage. AND/NOT/other formulas are opaque leaves; no distribution,
        # omission, permutation, set deduplication or arbitrary Boolean rewrite
        # is permitted here.
        alternative = source.expression(child_guard[-1])
        child_leaf_keys.extend(source.fact_key(leaf, source_degree_limit) for leaf in source.positive_or_leaves(alternative))
    require(child_leaf_keys == split_keys,
            "cover child guards do not preserve every ordered OR alternative including duplicates")
    for child in children:
        report = verify_primitive(source, child)
        reports.append(report)
        if not report["infeasible_region"]:
            lowers.append(exact(report["normalized_lower_bound"]))
    conflict = not lowers
    if conflict:
        require(certificate.get("normalized_lower_bound") == "" and certificate.get("integer_lower_bound") == "",
                "all-conflict cover cannot contain a numeric lower-bound claim")
        lower, ceiling = None, None
    else:
        # A conflict has the constant target -1 and does not use the objective.
        # Preserve that legacy Python acceptance domain, including an opaque
        # objective, while checking a numerical cover's own fragment limit.
        require(objective is not None and degree(objective) <= source_degree_limit,
                "cover bound objective outside declared source-degree integer fragment")
        lower = min(lowers)
        ceiling = -((-lower.numerator) // lower.denominator)
        require(exact(certificate.get("normalized_lower_bound")) == lower,
                "cover lower bound must be the minimum non-conflict child bound")
        require(integer(certificate.get("integer_lower_bound")) == ceiling, "incorrect cover integer lower-bound ceiling")
    return {"schema": "omt-polynomial-bound-verification-v2", "valid": True, "certificate_schema": COVER_SCHEMA,
            "rule": "or_cover", "source_degree_limit": source_degree_limit,
            "source_sha256": hashlib.sha256(source.text.encode()).hexdigest(),
            "direction": source.direction, "guard": parent_guard, "conditional": bool(parent_guard),
            "normalized_lower_bound": "" if conflict else str(lower), "integer_lower_bound": "" if conflict else str(ceiling),
            "infeasible_region": conflict, "children": reports, "children_checked": len(reports),
            "conflict_children": sum(report["infeasible_region"] for report in reports),
            "claim": "F and guard is infeasible" if conflict else "F and guard implies normalized_integer_objective >= integer_lower_bound",
            "solver_calls": 0}


def verify_certificate(source_text, certificate, expected_guard=None):
    require(isinstance(certificate, dict), "invalid certificate object")
    source = Source(source_text)
    if certificate.get("schema") in (SCHEMA, SCHEMA_V2):
        return verify_primitive(source, certificate, expected_guard)
    if certificate.get("schema") == COVER_SCHEMA:
        return verify_cover(source, certificate, expected_guard)
    raise InvalidCertificate("unsupported certificate schema")


def verify(source_path, certificate_path, expected_guard=None):
    source_path, certificate_path = Path(source_path), Path(certificate_path)
    require(source_path.stat().st_size <= MAX_BYTES and certificate_path.stat().st_size <= MAX_BYTES, "input exceeds checker capacity")
    source_text = source_path.read_text()
    certificate_text = certificate_path.read_text()
    answer = verify_certificate(source_text, load_json(certificate_text), expected_guard)
    answer.update(source=str(source_path.resolve()), certificate=str(certificate_path.resolve()),
                  certificate_sha256=hashlib.sha256(certificate_text.encode()).hexdigest())
    return answer


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True, help="external original SMT-LIB with one objective")
    parser.add_argument("--certificate", type=Path, required=True)
    parser.add_argument("--guard-json", type=Path, help="optional exact expected region as a JSON list of SMT expressions")
    parser.add_argument("--output", type=Path, help="optional verification JSON; source/certificate input aliases are rejected")
    args = parser.parse_args(argv)
    output_safe = True
    try:
        if args.output:
            for input_path in (args.source, args.certificate, args.guard_json):
                if input_path is None:
                    continue
                if args.output.resolve() == input_path.resolve() or (args.output.exists() and input_path.exists() and args.output.samefile(input_path)):
                    output_safe = False
            require(output_safe, "output aliases an input")
        guard = load_json(args.guard_json.read_text()) if args.guard_json else None
        result = verify(args.source, args.certificate, guard)
        status = 0
    except (InvalidCertificate, Unsupported, ValueError, TypeError, KeyError, OSError, OverflowError, RecursionError) as error:
        result, status = {"schema": "omt-polynomial-bound-verification-v1", "valid": False, "error": str(error), "solver_calls": 0}, 1
    text = json.dumps(result, ensure_ascii=False, sort_keys=True) + "\n"
    if args.output and output_safe:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    sys.stdout.write(text)
    return status


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Independently check a complete Int/Bool source witness with exact point evaluation.

No Z3 import or polynomial-cone reasoning is used here. Source parsing and
hygienic let/define-fun expansion reuse the certificate checker's syntax layer.
Unsupported semantics or resource limits are rejected rather than guessed.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys

import verify_bound_certificate as syntax

MAX_VALUE_BITS = 65536
MAX_DECIMAL_DIGITS = 20000
MAX_NODES = 1000000
DECIMAL = re.compile(r"-?[0-9]+\Z")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


class UnsupportedSource(ValueError):
    pass


class RejectedWitness(ValueError):
    pass


def require(condition, message, exception=RejectedWitness):
    if not condition:
        raise exception(message)


def exact_integer(text):
    require(isinstance(text, str) and len(text) <= MAX_DECIMAL_DIGITS
            and DECIMAL.fullmatch(text), "expected an exact decimal integer")
    result = int(text)
    require(result.bit_length() <= MAX_VALUE_BITS, "witness integer bit capacity reached", UnsupportedSource)
    return result


def scalar_declarations(source):
    result = {}
    for name, (arguments, sort) in source.declarations.items():
        require(not arguments and sort in ("Int", "Bool"),
                "only scalar original Int/Bool declarations are supported", UnsupportedSource)
        result[name] = sort
    return result


def builtin_sort(op, args, types):
    """Sort rules for the explicit point-evaluator fragment (no implicit casts)."""
    if op in ("+", "-", "*"):
        require(args and all(t == "Int" for t in types), "invalid integer arithmetic arity/sort", UnsupportedSource)
        return "Int"
    if op == "^":
        # Z3/SMT-LIB power has Real result even for an Int base/exponent.
        # Multiplication supports arbitrary polynomial degree in this checker;
        # do not silently treat a Real power expression as an Int signature.
        raise UnsupportedSource("SMT-LIB power has Real result outside the Int/Bool source fragment")
    if op == "abs":
        require(types == ["Int"], "invalid abs sort/arity", UnsupportedSource)
        return "Int"
    if op in ("and", "or"):
        require(all(t == "Bool" for t in types), "invalid Boolean connective sort", UnsupportedSource)
        return "Bool"
    if op == "not":
        require(types == ["Bool"], "invalid not sort/arity", UnsupportedSource)
        return "Bool"
    if op in ("=>", "xor"):
        require(len(args) >= 2 and all(t == "Bool" for t in types), "invalid Boolean connective arity/sort", UnsupportedSource)
        return "Bool"
    if op == "ite":
        require(len(args) == 3 and types[0] == "Bool" and types[1] == types[2], "invalid ite arity/sort", UnsupportedSource)
        return types[1]
    if op in ("=", "distinct"):
        require(len(args) >= 2 and len(set(types)) == 1, "invalid equality/distinct arity/sort", UnsupportedSource)
        return "Bool"
    if op in ("<", "<=", ">", ">="):
        require(len(args) >= 2 and all(t == "Int" for t in types), "invalid comparison arity/sort", UnsupportedSource)
        return "Bool"
    raise UnsupportedSource("unsupported original source operator: " + op)


def check_original_types(source_text, check=lambda: None):
    """Check original signatures/bodies/calls before macro expansion loses sorts."""
    signatures, nodes, objectives, checks = {}, 0, 0, 0
    def name(token):
        require(isinstance(token,str), "source symbol must be atomic", UnsupportedSource)
        result=syntax.variable_name(token)
        require(result not in syntax.RESERVED and result not in ("xor",)
                and not syntax.INTEGER.fullmatch(result), "reserved/numeral source symbol", UnsupportedSource)
        return result
    def sort(value):
        require(value in ("Int","Bool"), "unsupported original source sort", UnsupportedSource)
        return value
    def infer(expression, local, depth=0):
        nonlocal nodes
        check(); nodes+=1
        require(depth<=syntax.MAX_DEPTH and nodes<=MAX_NODES, "original typechecking capacity reached", UnsupportedSource)
        if isinstance(expression,str):
            if expression in ("true","false"): return "Bool"
            if DECIMAL.fullmatch(expression): exact_integer(expression); return "Int"
            symbol=syntax.variable_name(expression)
            if symbol in local: return local[symbol]
            require(symbol in signatures and not signatures[symbol][0], "undeclared/unapplied source symbol: "+symbol, UnsupportedSource)
            return signatures[symbol][1]
        require(isinstance(expression,list) and expression and isinstance(expression[0],str), "invalid source term", UnsupportedSource)
        op,args=expression[0],expression[1:]
        if op=='let':
            require(len(args)==2 and isinstance(args[0],list), "invalid let arity", UnsupportedSource)
            bindings={}
            for binding in args[0]:
                require(isinstance(binding,list) and len(binding)==2, "invalid let binding", UnsupportedSource)
                symbol=name(binding[0]);require(symbol not in bindings, "duplicate let binder", UnsupportedSource)
                bindings[symbol]=infer(binding[1],local,depth+1)
            return infer(args[1],dict(local,**bindings),depth+1)
        symbol=syntax.variable_name(op)
        require(symbol not in local, "local scalar variable cannot be applied as a function", UnsupportedSource)
        types=[infer(argument,local,depth+1) for argument in args]
        if symbol in signatures:
            arguments,result=signatures[symbol]
            require(bool(arguments) and list(arguments)==types, "original function call arity/sort mismatch: "+symbol, UnsupportedSource)
            return result
        return builtin_sort(op,args,types)
    for command in syntax.parse_many(source_text):
        check()
        require(isinstance(command,list) and command and isinstance(command[0],str), "invalid original SMT command", UnsupportedSource)
        op=command[0]
        if op=='exit': break
        if checks:
            require(op.startswith('get-') or op in ('echo','set-info'), "state-changing command after check-sat", UnsupportedSource)
        if op in ('declare-const','declare-fun'):
            require(len(command)==(3 if op=='declare-const' else 4), "invalid declaration arity", UnsupportedSource)
            symbol=name(command[1]);require(symbol not in signatures, "duplicate original declaration", UnsupportedSource)
            if op=='declare-fun': require(command[2]==[], "uninterpreted functions are unsupported", UnsupportedSource)
            signatures[symbol]=((),sort(command[-1]))
        elif op=='define-fun':
            require(len(command)==5 and isinstance(command[2],list), "invalid define-fun", UnsupportedSource)
            symbol=name(command[1]);require(symbol not in signatures, "duplicate original definition", UnsupportedSource)
            local={};arguments=[]
            for parameter in command[2]:
                require(isinstance(parameter,list) and len(parameter)==2, "invalid function formal", UnsupportedSource)
                formal=name(parameter[0]);require(formal not in local, "duplicate function formal", UnsupportedSource)
                local[formal]=sort(parameter[1]);arguments.append(local[formal])
            expected=sort(command[3])
            require(infer(command[4],local)==expected, "original function body has wrong declared result sort: "+symbol, UnsupportedSource)
            signatures[symbol]=(tuple(arguments),expected)
        elif op=='assert':
            require(len(command)==2 and infer(command[1],{})=='Bool', "original assertion is not Boolean", UnsupportedSource)
        elif op in ('minimize','maximize'):
            objectives+=1
            require(len(command)==2 and objectives==1 and infer(command[1],{})=='Int', "expected one integer original objective", UnsupportedSource)
        elif op=='check-sat':
            checks+=1;require(len(command)==1 and checks==1, "multiple/invalid check-sat commands", UnsupportedSource)
        elif op in ('set-logic','set-option','set-info','echo') or op.startswith('get-'):
            continue
        else:
            raise UnsupportedSource('unsupported original SMT command: '+op)
    require(objectives==1, "expected exactly one original objective", UnsupportedSource)


def decode_assignment(source, assignment):
    declarations = scalar_declarations(source)
    require(isinstance(assignment, dict) and set(assignment) == set(declarations),
            "witness must materialize every original declaration exactly once")
    values = {}
    for name, sort in declarations.items():
        entry = assignment[name]
        require(isinstance(entry, dict) and set(entry) == {"sort", "value"}
                and entry["sort"] == sort, "source witness sort mismatch: " + name)
        if sort == "Int":
            values[name] = exact_integer(entry["value"])
        else:
            require(type(entry["value"]) is bool, "Boolean witness value must be a JSON Boolean: " + name)
            values[name] = entry["value"]
    return declarations, values


def expression_order(expressions, check):
    pending = [(expression, False) for expression in expressions]
    result, seen = [], set()
    while pending:
        check()
        expression, ready = pending.pop()
        key = id(expression)
        if ready:
            result.append(expression)
            continue
        if key in seen:
            continue
        seen.add(key)
        require(len(seen) <= MAX_NODES, "point evaluator node capacity reached", UnsupportedSource)
        require(isinstance(expression, str) or (isinstance(expression, list) and expression),
                "malformed source expression", UnsupportedSource)
        pending.append((expression, True))
        if isinstance(expression, list):
            require(isinstance(expression[0], str), "invalid source operator", UnsupportedSource)
            for argument in reversed(expression[1:]):
                pending.append((argument, False))
    return result


def check_fragment(source, check=lambda: None):
    """Typecheck the whole supported source fragment before asking any solver."""
    declarations = scalar_declarations(source)
    order = expression_order(source.assertions + [source.objective], check)
    sorts = {}
    for expression in order:
        check()
        if isinstance(expression, str):
            if expression in ("true", "false"):
                sort = "Bool"
            elif DECIMAL.fullmatch(expression):
                exact_integer(expression)
                sort = "Int"
            else:
                name = syntax.variable_name(expression)
                require(name in declarations, "undeclared/non-scalar source symbol: " + name, UnsupportedSource)
                sort = declarations[name]
        else:
            op, args = expression[0], expression[1:]
            types = [sorts[id(argument)] for argument in args]
            if op in ("+", "-", "*"):
                require(args and all(t == "Int" for t in types), "invalid integer arithmetic arity/sort", UnsupportedSource)
                sort = "Int"
            elif op == "^":
                require(len(args) == 2 and types == ["Int", "Int"] and isinstance(args[1], str)
                        and DECIMAL.fullmatch(args[1]) and exact_integer(args[1]) >= 0,
                        "only literal nonnegative integer powers are supported", UnsupportedSource)
                sort = "Int"
            elif op == "abs":
                require(types == ["Int"], "invalid abs sort/arity", UnsupportedSource)
                sort = "Int"
            elif op in ("and", "or"):
                require(all(t == "Bool" for t in types), "invalid Boolean connective sort", UnsupportedSource)
                sort = "Bool"
            elif op == "not":
                require(types == ["Bool"], "invalid not sort/arity", UnsupportedSource)
                sort = "Bool"
            elif op in ("=>", "xor"):
                require(len(args) >= 2 and all(t == "Bool" for t in types), "invalid Boolean connective arity/sort", UnsupportedSource)
                sort = "Bool"
            elif op == "ite":
                require(len(args) == 3 and types[0] == "Bool" and types[1] == types[2], "invalid ite arity/sort", UnsupportedSource)
                sort = types[1]
            elif op in ("=", "distinct"):
                require(len(args) >= 2 and len(set(types)) == 1, "invalid equality/distinct arity/sort", UnsupportedSource)
                sort = "Bool"
            elif op in ("<", "<=", ">", ">="):
                require(len(args) >= 2 and all(t == "Int" for t in types), "invalid comparison arity/sort", UnsupportedSource)
                sort = "Bool"
            else:
                raise UnsupportedSource("unsupported original source operator: " + op)
        sorts[id(expression)] = sort
    require(all(sorts[id(assertion)] == "Bool" for assertion in source.assertions), "non-Boolean original assertion", UnsupportedSource)
    require(sorts[id(source.objective)] == "Int", "original objective is not integer", UnsupportedSource)
    return order, sorts


def evaluate_source(source, values, check=lambda: None):
    order, sorts = check_fragment(source, check)
    evaluated = {}
    for expression in order:
        check()
        if isinstance(expression, str):
            if expression in ("true", "false"):
                value = expression == "true"
            elif DECIMAL.fullmatch(expression):
                value = exact_integer(expression)
            else:
                value = values[syntax.variable_name(expression)]
        else:
            op, expressions = expression[0], expression[1:]
            args = [evaluated[id(argument)] for argument in expressions]
            if op == "+": value = sum(args)
            elif op == "-": value = -args[0] if len(args) == 1 else args[0]-sum(args[1:])
            elif op == "*":
                value = 1
                for argument in args:
                    check()
                    value *= argument
                    require(value.bit_length() <= MAX_VALUE_BITS, "integer product capacity reached", UnsupportedSource)
            elif op == "^":
                base, exponent = args
                require(base in (-1, 0, 1) or exponent <= MAX_VALUE_BITS // max(1, abs(base).bit_length()),
                        "integer power capacity reached", UnsupportedSource)
                value = pow(base, exponent)
            elif op == "abs": value = abs(args[0])
            elif op == "and": value = all(args)
            elif op == "or": value = any(args)
            elif op == "not": value = not args[0]
            elif op == "=>": value = any(not argument for argument in args[:-1]) or args[-1]
            elif op == "xor": value = sum(args) % 2 == 1
            elif op == "ite": value = args[1] if args[0] else args[2]
            elif op == "=": value = all(a == b for a, b in zip(args, args[1:]))
            elif op == "distinct": value = len(set(args)) == len(args)
            elif op == "<": value = all(a < b for a, b in zip(args, args[1:]))
            elif op == "<=": value = all(a <= b for a, b in zip(args, args[1:]))
            elif op == ">": value = all(a > b for a, b in zip(args, args[1:]))
            elif op == ">=": value = all(a >= b for a, b in zip(args, args[1:]))
            else: raise UnsupportedSource("unsupported original source operator: " + op)
        require((type(value) is bool) if sorts[id(expression)] == "Bool" else type(value) is int,
                "source evaluation produced a wrong sort")
        if type(value) is int:
            require(value.bit_length() <= MAX_VALUE_BITS, "integer value capacity reached", UnsupportedSource)
        evaluated[id(expression)] = value
    return [evaluated[id(assertion)] for assertion in source.assertions], evaluated[id(source.objective)]


def verify_source_model(source_text, assignment, expected_objective, check=lambda: None):
    check_original_types(source_text,check)
    source = syntax.Source(source_text)
    declarations, values = decode_assignment(source, assignment)
    truth, objective = evaluate_source(source, values, check)
    require(all(truth), "complete original hard formula is false at the witness")
    require(objective == exact_integer(expected_objective), "original objective differs from the recorded epoch U")
    return {"schema": "omt-source-witness-verification-v1", "valid": True,
            "source_sha256": hashlib.sha256(source_text.encode()).hexdigest(),
            "direction": source.direction, "original_objective_value": str(objective),
            "assertions_checked": len(truth), "source_declarations": len(declarations),
            "solver_calls": 0, "method": "independent exact Int/Bool point evaluation"}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--witness", type=Path, required=True)
    parser.add_argument("--expected-objective", required=True, help="external original-direction epoch U")
    args = parser.parse_args(argv)
    try:
        witness = syntax.load_json(args.witness.read_text())
        source_text=args.source.read_bytes().decode()
        result = verify_source_model(source_text, witness["assignment"], args.expected_objective)
        if 'schema' in witness:
            require(witness['schema']=='omt-complete-source-witness-v1', 'unsupported source witness artifact schema')
        if 'source_sha256' in witness:
            require(witness['source_sha256']==result['source_sha256'], 'source witness artifact hash differs from external source')
        if 'original_direction' in witness:
            require(witness['original_direction']==result['direction'], 'source witness artifact direction differs from external source')
        if 'recorded_original_U' in witness:
            require(exact_integer(witness['recorded_original_U'])==exact_integer(args.expected_objective), 'source witness artifact U differs from external epoch U')
        result["witness_sha256"] = hashlib.sha256(args.witness.read_bytes()).hexdigest()
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 0
    except (ValueError, KeyError, OSError) as error:
        print(json.dumps({"valid": False, "reason": str(error), "solver_calls": 0}, ensure_ascii=False))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

"""Experiment-only command translation; this is not the embedded solver."""
import math
import re


def validated_solver_options(options=()):
    """Allow only the explicitly supported search exchange experiment controls."""
    if not isinstance(options, (list, tuple)):
        raise ValueError('solver options must be a list')
    seen = set()
    timing = {'--objective-slice-budget', '--optimality-proof-budget'}
    for option in options:
        if not isinstance(option, str):
            raise ValueError('solver option must be a string')
        name, separator, value = option.partition('=')
        if name in seen:
            raise ValueError(f'duplicate solver option: {name}')
        seen.add(name)
        if name in ('--plain-z3-proof', '--objective-slice', '--independent-optimize', '--seed-optimize-bound',
                    '--isolate-exchange-context', '--slack-repair', '--optimality-tail',
                    '--guarded-product', '--trajectory-ray', '--smt-improvement', '--strict-bound-sls',
                    '--no-objective-sls',
                    '--polynomial-trajectory-ray', '--mixed-trajectory-ray', '--trajectory-only-ray',
                    '--projected-trajectory-ray', '--restore-trajectory-ray', '--projected-trajectory-only',
                    '--mask-trajectory-ray', '--step-domain-ray', '--stalled-axis-ray',
                    '--affine-face-search', '--residue-bound-proof', '--conditional-objective-bound',
                    '--source-projection-proof', '--integer-budget-proof', '--quadratic-ellipsoid',
                    '--symbolic-cover-proof', '--product-threshold-proof', '--product-threshold-witness',
                    '--adaptive-goal-score', '--goal-escape-memory', '--step-domain-search',
                    '--polynomial-arc-search', '--goal-initialization',
                    '--repair-goal-seed',
                    '--objective-frontier', '--certified-gap-proof', '--coordinate-core', '--sls-guided-slice',
                    '--guarded-step-jumps', '--axis-projection',
                    '--objective-neighborhood-repair', '--direct-coordinate-repair') and not separator:
            continue
        if name == '--seed' and separator:
            if not re.fullmatch(r'(?:0|[1-9][0-9]{0,9})', value) or int(value) > 2**32 - 1:
                raise ValueError('--seed requires an unsigned 32-bit integer')
            continue
        if name == '--smt-exchange' and separator and value == 'backend':
            continue
        if name == '--operator-schedule' and separator and value in ('round-robin', 'ucb'):
            continue
        if name == '--incumbent-search' and separator and value in ('direct', 'affine', 'sparse'):
            continue
        if name == '--objective-activity' and separator and value in ('initial', 'all'):
            continue
        if name == '--optimality-bv-seconds' and separator:
            if not re.fullmatch(r'[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?', value):
                raise ValueError('BV seconds require 0 (OFF) or finite seconds in [0.001,1200]')
            seconds = float(value)
            # A nonzero mantissa may underflow to signed floating-point zero.
            # Only a textual zero is OFF; match the native CLI's range guard.
            nonzero_mantissa = any(digit in '123456789' for digit in re.split('[eE]', value, maxsplit=1)[0])
            if (not math.isfinite(seconds) or seconds < 0 or seconds > 1200 or 0 < seconds < .001
                    or seconds == 0 and nonzero_mantissa):
                raise ValueError('BV seconds require 0 (OFF) or finite seconds in [0.001,1200]')
            continue
        if name == '--advisory-share' and separator:
            if not re.fullmatch(r'[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?', value):
                raise ValueError('advisory share requires a finite fraction strictly between 0 and 1')
            share = float(value)
            if not math.isfinite(share) or not 0 < share < 1:
                raise ValueError('advisory share requires a finite fraction strictly between 0 and 1')
            continue
        if name not in timing or not separator or value.strip() != value:
            raise ValueError(f'unsupported solver option: {option}')
        if name == '--optimality-proof-budget' and not re.fullmatch(
                r'[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?', value):
            raise ValueError(f'solver option requires finite positive seconds: {option}')
        try:
            seconds = float(value)
        except ValueError:
            raise ValueError(f'solver option requires finite positive seconds: {option}') from None
        if not math.isfinite(seconds) or seconds <= 0:
            raise ValueError(f'solver option requires finite positive seconds: {option}')
    if '--plain-z3-proof' in seen:
        auxiliary = seen.intersection({
            '--objective-slice', '--objective-slice-budget',
            '--isolate-exchange-context', '--guarded-product', '--smt-exchange',
            '--optimality-bv-seconds', '--advisory-share', '--residue-bound-proof',
            '--source-projection-proof', '--integer-budget-proof', '--quadratic-ellipsoid',
            '--symbolic-cover-proof', '--product-threshold-proof', '--objective-activity'})
        if auxiliary:
            raise ValueError('--plain-z3-proof is incompatible with proof auxiliaries: '
                             + ', '.join(sorted(auxiliary)))
    if '--objective-slice-budget' in seen and '--objective-slice' not in seen:
        raise ValueError('--objective-slice-budget requires --objective-slice')
    if '--sls-guided-slice' in seen and '--objective-slice' not in seen:
        raise ValueError('--sls-guided-slice requires --objective-slice')
    if '--product-threshold-witness' in seen and '--product-threshold-proof' not in seen:
        raise ValueError('--product-threshold-witness requires --product-threshold-proof')
    if {'--objective-activity','--independent-optimize'} <= seen:
        raise ValueError('--objective-activity is incompatible with independent Optimize')
    if '--guarded-step-jumps' in seen and '--step-domain-search' not in seen:
        raise ValueError('--guarded-step-jumps requires --step-domain-search')
    if '--goal-escape-memory' in seen and '--adaptive-goal-score' not in seen:
        raise ValueError('--goal-escape-memory requires --adaptive-goal-score')
    if '--repair-goal-seed' in seen and '--goal-initialization' not in seen:
        raise ValueError('--repair-goal-seed requires --goal-initialization')
    if '--direct-coordinate-repair' in seen and '--coordinate-core' not in seen:
        raise ValueError('--direct-coordinate-repair requires --coordinate-core')
    if '--isolate-exchange-context' in seen and not seen.intersection({'--smt-exchange', '--objective-slice'}):
        raise ValueError('--isolate-exchange-context requires an exchange backend')
    for flag in ('--polynomial-trajectory-ray', '--mixed-trajectory-ray',
                 '--projected-trajectory-ray', '--restore-trajectory-ray'):
        if flag in seen and '--trajectory-ray' not in seen:
            raise ValueError(f'{flag} requires --trajectory-ray')
    if '--mask-trajectory-ray' in seen and ('--trajectory-ray' not in seen or seen.intersection({
            '--projected-trajectory-ray', '--restore-trajectory-ray', '--polynomial-trajectory-ray',
            '--mixed-trajectory-ray'})):
        raise ValueError('--mask-trajectory-ray requires --trajectory-ray and excludes other trajectory methods')
    if '--projected-trajectory-only' in seen and (
            not seen.intersection({'--projected-trajectory-ray', '--restore-trajectory-ray'})
            or seen.intersection({'--polynomial-trajectory-ray', '--mixed-trajectory-ray'})):
        raise ValueError('--projected-trajectory-only requires projection and excludes mixed and polynomial modes')
    if '--trajectory-only-ray' in seen and ('--trajectory-ray' not in seen or '--axis-projection' in seen):
        raise ValueError('--trajectory-only-ray requires --trajectory-ray and excludes --axis-projection')
    if '--smt-improvement' in seen and seen.intersection({'--affine-face-search', '--step-domain-search', '--polynomial-arc-search',
                                                         '--adaptive-goal-score', '--operator-schedule',
                                                         '--objective-neighborhood-repair'}):
        raise ValueError('--smt-improvement conflicts with local objective move and scoring options')
    if '--no-objective-sls' in seen and seen.intersection({'--smt-improvement', '--strict-bound-sls'}):
        raise ValueError('--no-objective-sls conflicts with --smt-improvement and --strict-bound-sls')
    if '--strict-bound-sls' in seen and seen.intersection({
            '--smt-improvement', '--incumbent-search', '--coordinate-core', '--affine-face-search',
            '--step-domain-search', '--polynomial-arc-search', '--slack-repair',
            '--objective-neighborhood-repair', '--adaptive-goal-score', '--operator-schedule'}):
        raise ValueError('--strict-bound-sls conflicts with other objective search options')
    if '--independent-optimize' in seen and seen.intersection(
            {'--plain-z3-proof', '--objective-frontier', '--certified-gap-proof', '--smt-improvement',
             '--quadratic-ellipsoid', '--symbolic-cover-proof', '--product-threshold-proof'}):
        raise ValueError('--independent-optimize selects its own proof backend')
    if '--seed-optimize-bound' in seen and '--independent-optimize' not in seen:
        raise ValueError('--seed-optimize-bound requires --independent-optimize')
    if '--conditional-objective-bound' in seen and seen.intersection(
            {'--plain-z3-proof', '--independent-optimize', '--smt-improvement'}):
        raise ValueError('--conditional-objective-bound is incompatible with search or proof backend replacements')
    return tuple(options)


def translate_command(command, variant, executable, converter, solver_options=()):
    command = list(map(str, command))
    options = validated_solver_options(solver_options)
    if variant == 'baseline':
        return command
    if variant != 'embedded':
        raise ValueError('unknown experiment variant')
    if len(command) >= 5 and command[1] == str(converter):
        if command[3] != '-o' or any(x != '--keep-definitions' for x in command[5:]):
            raise ValueError('unsupported reference converter command')
        return [str(executable), '--nia-ls', command[2], '--import-only',
                '--export-native=' + command[4], *command[5:]]
    if len(command) >= 3 and command[2] == '--optimize':
        if '--prove-unbounded' not in command:
            options = tuple(option for option in options
                            if option not in ('--trajectory-ray', '--polynomial-trajectory-ray', '--mixed-trajectory-ray',
                                              '--projected-trajectory-ray', '--restore-trajectory-ray',
                                              '--mask-trajectory-ray', '--projected-trajectory-only',
                                              '--trajectory-only-ray', '--step-domain-ray',
                                              '--stalled-axis-ray', '--axis-projection'))
        if '--prove-optimal' not in command:
            options = tuple(option for option in options if option.partition('=')[0] not in
                            ('--conditional-objective-bound', '--source-projection-proof', '--integer-budget-proof',
                             '--quadratic-ellipsoid', '--symbolic-cover-proof', '--product-threshold-proof',
                             '--product-threshold-witness',
                             '--optimality-proof-budget', '--incumbent-search', '--stalled-axis-ray',
                             '--no-objective-sls', '--objective-activity'))
        return [str(executable), '--nia-ls', '--native-input', command[1], *command[2:], *options]
    raise ValueError('unexpected reference runner command')


def install(runner, variant, executable, converter, solver_options=()):
    options = validated_solver_options(solver_options)
    original = runner._stage

    def stage(command, *args, **kwargs):
        return original(translate_command(command, variant, executable, converter, options), *args, **kwargs)

    runner._stage = stage

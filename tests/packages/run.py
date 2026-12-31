"""U28: offline acceptance over installed tarballs, plus K's isolated invocation of the packer."""

import argparse
import csv
import os
from pathlib import Path
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.packages import archive, docs, engines, packing  # noqa: E402 — siblings from this checkout under -I
from tests.packages.harness import HERE, Lab  # noqa: E402 — same
from tests.packages.standin import faults, make  # noqa: E402 — same
from tests.wasm.fixtures import ROOT, Skip, same  # noqa: E402 — same

CASES = ('A.node.oldest', 'A.node.oldest-flag', 'A.node.current', 'A.node.current-flag',
         'A3.paths', 'A4.load', 'A4.retry', 'A4.none', 'A4.realms', 'A5.trap', 'A6.nodenext', 'A6.bundler',
         'B1.files', 'B1.hooks', 'B2.whole', 'B3.bytes', 'B3.record', 'B4.exports', 'B5.licences',
         'K1.pack', 'K1.write', 'K2.umask', *('K3.' + fault for fault in packing.K_FAULTS),
         'D.words', 'D.files', 'D.examples', 'D.measurements', 'T2.bundle', 'T2.chrome', 'T2.firefox', 'T4.versions')


def roster() -> dict[str, str]:
    with (HERE / 'MANIFEST.tsv').open() as f:
        manifest = list(csv.DictReader(f, delimiter='\t'))
    same([r['id'] for r in manifest], list(CASES), 'manifest vs case order')
    assert all(r['unit'] == 'U28' and r['status'] in ('merged', 'unmerged') for r in manifest), 'unit or status'
    with (HERE / 'COVERAGE.tsv').open() as f:
        coverage = list(csv.DictReader(f, delimiter='\t'))
    assert len({r['clause'] for r in coverage}) == len(coverage) == 23, 'missing or duplicate coverage row'
    same({x for r in coverage for x in r['case_ids'].split()}, set(CASES), 'coverage vs cases')
    assert all(r['case_ids'] and (r['status'] == 'case' or r['status'].startswith(('partial: ', 'unreachable: ')))
               for r in coverage), 'empty or unclassified coverage row'
    same(set(faults.FAULT), {c for c in CASES if not c.startswith('K')}, 'controls vs cases')
    return {r['id']: r['status'] for r in manifest}


def run(lab: Lab, case: str) -> str:
    try:
        if case.startswith('B'):
            archive.tarball(lab, case)
        elif case.startswith('K'):
            packing.packer(lab, case)
        elif case.startswith('D'):
            docs.docs(lab, case)
        elif case.startswith('A6.'):
            engines.types(lab, case.split('.')[-1])
        elif case in ('T2.chrome', 'T2.firefox'):
            engines.page(lab, case.split('.')[-1])
        else:
            engines.node(lab, case)
    except Skip:
        raise
    except Exception as exc:
        cause = f'missing file or field: {exc}' if isinstance(exc, KeyError) else (str(exc) or type(exc).__name__)
        text = cause.replace(str(lab.root.parent), '<tmp>').replace(str(ROOT), '<tree>')
        return ' '.join(text.split())[:480]
    return ''


def verdict(lab: Lab, case: str, controls: list | None) -> str:
    try:
        message = run(lab, case)
        if message:
            return f'FAIL {case}: {message}'
        if controls is not None:
            with tempfile.TemporaryDirectory(dir=lab.root.parent, prefix='fault.') as tmp:
                mutant = faults.planted(lab, case, Path(tmp) / 'copy')
                red = run(mutant, case)
                if not red:
                    return f'FAIL {case}: missed control {mutant.fault}'
                if faults.expected(case) not in red:
                    return f'FAIL {case}: {mutant.fault} failed for an unrelated reason: {red}'
                controls.append((case, mutant.fault, f'FAIL {case}: {red}'))
        return 'PASS ' + case
    except Skip as why:
        return f'SKIP {case}: {why}'
    except Exception as exc:
        return f'FAIL {case}: control setup: {exc}'


def program(name: str) -> Path:
    return Path(shutil.which(name) or name).absolute()


def main(controls: list | None = None) -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--tarballs', type=Path)
    cli.add_argument('--packer', type=Path)
    cli.add_argument('--node', type=program, default=str(ROOT / '.tools/node/bin/node'))
    cli.add_argument('--oldest', type=program, default=str(ROOT / '.tools/node-oldest/bin/node'))
    cli.add_argument('--tsc', type=program, default=str(ROOT / '.tools/typescript/lib/tsc'))
    cli.add_argument('--esbuild', type=program, default='esbuild')
    cli.add_argument('--list', action='store_true')
    cli.add_argument('--self', action='store_true', help='run the controls too: an installed stand-in, then a fault per case')
    cli.add_argument('--merged', action='store_true')
    cli.add_argument('--case', choices=CASES)
    args = cli.parse_args()
    status = roster()
    chosen = [case for case in CASES if (not args.case or case == args.case) and
              (not args.merged or status[case] == 'merged')]
    if args.list:
        for case in chosen:
            print(case)
        return 0
    if not chosen:
        cli.error('no selected cases')
    if not args.self and not (args.tarballs and args.packer):
        cli.error('provide --tarballs and --packer, or --self')
    seed = int(os.getenv('FVDEP_TEST_SEED', '0x21F00D'), 0)
    print(f'FVDEP_TEST_SEED={seed}', file=sys.stderr)
    with tempfile.TemporaryDirectory(prefix='packages.') as scratch:
        root = Path(scratch)
        if args.self:
            lab = Lab(args, root / 'clean', root / 'packed', root / 'source/packages/pack.py', seed)
            make.make(lab)
            if controls is None:
                controls = []
        else:
            lab = Lab(args, root / 'clean', args.tarballs.resolve(), args.packer.resolve(), seed)
        failed = False
        for case in chosen:
            line = verdict(lab, case, controls)
            print(line, flush=True)
            failed |= line.startswith('FAIL ')
        return int(failed)


if __name__ == '__main__':
    sys.exit(main())

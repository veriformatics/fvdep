"""By hand only. Record the absent and metadata-only runs, then each planted negative from the green controls."""

import csv
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.packages import run  # noqa: E402 — siblings under -I
from tests.packages.archive import archive  # noqa: E402 — same
from tests.packages.harness import HERE, OPS, SCOPE  # noqa: E402 — same
from tests.wasm.fixtures import same  # noqa: E402 — same


def red() -> None:
    result = []
    with tempfile.TemporaryDirectory(prefix='packages-red.') as tmp:
        for fixture in ('empty', 'metadata'):
            root = Path(tmp) / fixture
            balls, packages = root / 'archives', root / 'packages'
            balls.mkdir(parents=True)
            if fixture == 'metadata':
                for pkg in OPS:
                    meta = json.dumps(dict(name=SCOPE + pkg, version='1.0.0')).encode()
                    archive(balls / f'veriformatics-{pkg}-1.0.0.tgz', {'package.json': meta})
                    (packages / pkg).mkdir(parents=True)
                    (packages / pkg / 'package.json').write_bytes(meta)
                (packages / 'pack.py').write_text('raise SystemExit(2)\n')
            cmd = [sys.executable, '-I', HERE / 'run.py', '--tarballs', balls, '--packer', packages / 'pack.py', *sys.argv[1:]]
            proc = subprocess.run(cmd, text=True, capture_output=True, timeout=1800)
            same(proc.returncode, 1, f'{fixture}: suite exit {proc.stderr[:300]}')
            lines = proc.stdout.splitlines()
            same(len(lines), len(run.CASES), fixture + ' red lines')
            for case, line in zip(run.CASES, lines, strict=True):
                assert line.startswith('FAIL ' + case + ': '), f'{fixture}: {line}'
                result.append(json.dumps(dict(case=case, line=line.replace(tmp, '<fixture>')), separators=(',', ':')))
            print(f'{fixture}: {len(lines)} red')
    (HERE / 'RED.jsonl').write_text('\n'.join(result) + '\n')


def controls() -> None:
    rows = []
    sys.argv.append('--self')
    rc = run.main(rows)
    same(rc, 0, 'control suite exit')
    same([r[0] for r in rows], list(run.CASES), 'paired red controls (a skip earns no credit)')
    with (HERE / 'CONTROLS.tsv').open('w') as stream:
        writer = csv.writer(stream, delimiter='\t', lineterminator='\n', quoting=csv.QUOTE_NONE, quotechar=None)
        writer.writerow(['case', 'fault', 'red_line'])
        writer.writerows(rows)


if __name__ == '__main__':
    {'red': red, 'controls': controls}[sys.argv.pop(1)]()

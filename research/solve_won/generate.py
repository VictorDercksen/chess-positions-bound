"""Restrict the lowlean graph to one strategy box. Run from the repository root."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SOURCE = Path("research/lowlean")
OUT = Path("ChessSolve/Won")
# Chess.Box codes, in the order used by cert3.cpp
CODES = [2, 3, 4, 5, 1, 8, 9, 10, 11, 7]


def bits(*codes):
    return sum(1 << c for c in codes)


def masks():
    m = [bits(0, *CODES)] * 64
    m[7], m[56] = bits(6), bits(12)
    for s in [5, 13]:
        m[s] = bits(0, 4)
    for s in [8, 16]:
        m[s] = bits(0, 10)
    for s in [57, 48, 49]:
        m[s] = bits(8, 9, 10, 11)
    for s in [50, 41]:
        m[s] &= ~bits(2)
    m[6], m[14], m[15] = bits(2, 3, 4, 5), bits(2, 3), bits(2, 4)
    # ...Nh5-g3 mate. g3 may be empty or occupied by White.
    m[39], m[22] = bits(8), bits(0, 1, 2, 3, 4, 5)
    for s in [12, 28, 37]:
        m[s] &= ~bits(2)
    for s in [23, 21, 20, 19, 18, 17, 16, 30, 38, 46, 54, 62]:
        m[s] &= ~bits(4, 5)
    for s in [4, 31, 29]:
        m[s] &= ~bits(3, 5)
    m[29] &= ~bits(0)  # f4 blocks the diagonal to d6
    return m


def restrict(m):
    """Reuse cert3's path search and integer DP. Count just Black to move."""
    src = (SOURCE / 'cert3.cpp').read_text()
    table = ','.join(map(str, m))
    codes = ','.join(map(str, CODES))
    src = f'const int allowed[] = {{{table}}}, codes[] = {{{codes}}};\n' + src
    for old, new in [
        ('if(!bp){nd.e', 'if(!bp && (allowed[t]&1)){nd.e'),
        ('int g=a*5+k;', 'int g=a*5+k;if(!(allowed[t]>>codes[g]&1))continue;'),
        ('n.v=8;n.dv=8;', 'n.v=4;n.dv=4;'),
        ('Nat := 8 <<< 32', 'Nat := 4 <<< 32'),
    ]:
        assert src.count(old) == 1, old
        src = src.replace(old, new)
    return src


def main(cap):
    m = masks()
    box = sum(mask << (16 * s) for s, mask in enumerate(m))
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / 'graph.cpp').write_text(restrict(m))
        subprocess.run(['g++', '-std=c++17', '-O3', '-I', SOURCE, d / 'graph.cpp',
                        '-o', d / 'graph'], check=True)
        result = subprocess.check_output([d / 'graph', SOURCE / 'config.txt', '1e-12',
                                          d, '6', str(cap)], text=True)
        print(result, flush=True)
        n = int(re.search(r'value \S+ = (\d+)', result)[1])
        assert n and (d / 'LowData.lean').read_bytes() == Path('ChessBound/LowData.lean').read_bytes()
        emit(d, m, box, n)


def emit(d, m, box, n):
    order = [int(x) for x in re.findall(r'def l\d+ : List Sq := (\d+) ::',
                                        (d / 'LowData.lean').read_text())][::-1]
    files = sorted(d.glob('LowG*.lean'), key=lambda p: int(p.stem[4:]))
    for j, path in enumerate(files):
        text = path.read_text().replace('ChessBound.LowG', 'ChessSolve.Won.LowG')
        text = text.replace('import ChessBound.LowData', 'import ChessSolve.Won.Graph')
        text = text.replace('Chess.Low', 'Chess.Low.Won').replace('Right ', 'Right mask ')
        text = text.replace('def V58', f'def mask : Nat := {box}\n\ndef V58')
        text = text.replace('right_end T_ok', 'right_end (by decide +kernel)')
        for i, sq in enumerate(order):
            if i >= 6:
                text = text.replace(f'(gs := g{i})', f'(st := {str(bool(m[sq]&1)).lower()}) (gs := g{i})')
        text = re.sub(r'\) (r\d+)', r') (by decide +kernel) \1', text)
        (OUT / path.name).write_text(text)
    print(f'last = {files[-1].stem}, N = {n}')


if __name__ == '__main__':
    main(int(sys.argv[1]))

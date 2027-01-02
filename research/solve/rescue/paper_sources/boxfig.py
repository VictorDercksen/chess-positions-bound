"""Prints the TikZ body of the box figure from entry 37 of ChessSolve/Library/Part0.lean (0-based)."""
import re, os
R = os.environ.get('CPB', '/home/claude/chess-positions-bound')
def counts():
    s = open(f'{R}/ChessSolve/Library/Part0.lean').read()
    k, c, t, h, q = re.findall(r'\n  \.(win|lost) \.(\w+) (.*?)\n    0x([0-9a-f]+) (\d+)', s, re.S)[37]
    n = int(h, 16)
    return k, c, t, int(q), [n >> (16 * i) & 0xffff for i in range(64)]
if __name__ == '__main__':
    k, c, t, q, m = counts(); print('%', k, c, t, q)
    for i, x in enumerate(m):
        z = bin(x).count('1')
        print(r'\boxsq{%d}{%d}{%d}{%d}' % (i % 8, i // 8, z, round((12 - z) * 5)))

"""Generate the integer certificates checked by RegTab.

Adapted from low2 gentab.py and gencount.py. Only include factors reached
by the restricted choices, and check each group in a separate theorem.
"""
from math import comb
from count import kinds, occupied, placements, states, terms, value


def pack(table):
    assert all(0 <= x < 2**128 for x in table.values())
    return sum(x << (128 * i) for i, x in table.items())


def check(name, table, size, func, group):
    assert max(table) < size
    lines = [f'def t{name} : Nat := 0x{pack(table):x}', '']
    proof = '(fun _ h => by omega)'
    for i, offset in enumerate(range(0, size, group)):
        label = f'part{name}{i}'
        length = min(group, size-offset)
        lines.append(f'theorem {label} : tbOK ({func}) t{name} {size} {offset} {length} = true := '
                     'by decide +kernel')
        proof = f'(tb_part {proof} {label})'
    lines.append(f'theorem h{name} : ∀ k, tb t{name} {size} k ≤ {func} k :=\n'
                 f'  tb_le fun k h => {proof} k (by omega)\n')
    return lines


def factors(items):
    occ, zed, colours, white, black = {}, {}, {}, {}, {}
    for s in states(items):
        for (n, dw, db, lw, lb), (total, x), w, b in terms(s):
            zed[dw + 4*db + 16*lw + 64*lb + 256*n] = placements(n, dw, db, lw, lb)
            colours[total*32+x] = comb(total, x)
            for table, args in [(white, w), (black, b)]:
                o, t, q, r, k = args
                assert o < 8 and t < 16
                table[o + 8*t + 128*r + 512*k] = kinds(*args)
    for n in {k // 256 for k in zed}:
        for i in range(n+1):
            occ[i+32*(n-i)] = occupied(i, n-i)
    size = max(zed) + 1
    lines = ['import ChessBound.RegTab', '',
             '/-! Factors for the restricted region. Each entry uses 128 bits. -/', '',
             'set_option Elab.async false', 'set_option maxRecDepth 8000', '',
             'namespace Chess.Reg.Factors', '']
    lines += check('O', occ, 1024, 'Of 13', 100)
    lines += check('Z', zed, size, 'Zf (tb tO 1024)', 500)
    lines += check('C', colours, 1024, 'cf', 1024)
    lines += check('W', white, 2048, 'ff 3', 2048)
    lines += check('B', black, 2048, 'ff 2', 2048)
    lines += [f'abbrev tables : Tbs := ⟨tZ, {size}, tW, tB, tC⟩', '', 'end Chess.Reg.Factors']
    return '\n'.join(lines)


def totals(items, n):
    # Split after the first two groups. Different paths reaching one state
    # use the same suffix count. The initial sum still counts every path.
    prefixes, suffixes = states(items[:2]), states(items[2:])
    rows = []
    for s in sorted(prefixes):
        key = sum(x << (7*k) for k, x in enumerate(s))
        v = sum(m * value(tuple(a+b for a, b in zip(s, t))) for t, m in suffixes.items())
        if v:
            rows.append((key, v))
    lines = ['''import ChessSolve.Won.Region.Family
import ChessSolve.Won.Region.Factors

/-! Lower bounds on the continuation counts after the two corner choices. -/

set_option Elab.async false
set_option maxRecDepth 8000

namespace Chess.Reg.OA
open Factors

def first := (its.take 2).map (·.2)
def restItems := (its.drop 2).map (·.2)

theorem suffix_le : ∀ s, Vs (Ht pm tables) restItems s ≤ Vs (Hh pm) restItems s :=
  Vs_mono (Ht_le (p := pm) (t := tables) (O := tb tO 1024) hO hZ hW hB hC) _
''']
    chunks = []
    proof = ''
    for i, start in enumerate(range(0, len(rows), 5)):
        chunk = rows[start:start+5]
        lines.append(f'def rows{i} : List (Nat × Nat) := {chunk}')
        lines.append(f'theorem valid{i} : tabOK (Vs (Ht pm tables) restItems) rows{i} = true := '
                     'by decide +kernel\n')
        chunks.append(f'rows{i}')
        proof = f'(tabOK_append {proof} valid{i})' if i else 'valid0'
    lines += ['def entries := ' + ' ++ '.join(chunks), '',
              'theorem valid : tabOK (Vs (Hh pm) restItems) entries = true :=',
              f'  tabOK_mono suffix_le {proof}', '',
              '/-- Sum the disjoint choices, using only checked lower bounds. -/',
              f'theorem value : {n} ≤ Vs (Hh pm) (its.map (·.2)) 0 :=',
              '  ble_le _ _ (value_of (i1 := first) (i2 := restItems)',
              '    (by rw [first, restItems, ← List.map_append, List.take_append_drop])',
              '    valid (by decide +kernel))', '', 'end Chess.Reg.OA']
    return '\n'.join(lines)

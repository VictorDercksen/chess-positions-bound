import Lean

/-!
# Long numerals

`b64% "..."` is the numeral with these digits in base 64, most significant first. It is only a
faster way to write a numeral: the result is an ordinary literal of type `Nat`.
-/

namespace Chess.Low

open Lean Elab Term

/-- Digits: `0-9`, `A-Z`, `a-z`, `+`, `-`. -/
def digit64 (b : UInt8) : Nat :=
  let n := b.toNat
  if n = 43 then 62 else if n = 45 then 63
  else if n < 58 then n - 48 else if n < 91 then n - 55 else n - 61

partial def value64 (a : ByteArray) (i j : Nat) : Nat :=
  if j - i ≤ 8 then (List.range (j - i)).foldl (fun x k => x * 64 + digit64 (a.get! (i + k))) 0
  else
    let m := (i + j) / 2
    (value64 a i m) <<< (6 * (j - m)) + value64 a m j

elab "b64% " s:str : term => do
  let a := s.getString.toUTF8
  return mkRawNatLit (value64 a 0 a.size)

end Chess.Low

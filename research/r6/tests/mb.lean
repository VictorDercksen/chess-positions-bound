import ChessBound.R7Gen
set_option maxRecDepth 100000
set_option Elab.async false
open Lean Elab Command Chess.R5.Gen Chess.R7.Gen
run_cmd do
  for K in [1, 2, 4, 8, 16, 32, 46] do
    let n := 200 * 288 * K
    let x := (List.range (3*K+8)).foldl (fun a i => (a * a + i + 12345678901234567) % 2 ^ n) (3 ^ (n / 2))
    let ops := fun {α : Type} (o : Ops α) (v : α) (mk : α) => Id.run do
      let mut a := v
      for i in List.range 400 do
        a := o.ad (o.sr (o.ml (o.ld a mk) (o.num (300 + i))) (o.num 1600)) (o.ld (o.sr a (o.num 200)) mk)
      return a
    let mk := (List.range K).foldl (fun a j => a + (2 ^ (200 * 224) - 1) <<< (200 * 288 * j)) 0
    let val := ops opsN x mk
    let nmx := `mbx ++ Name.mkSimple s!"{K}"
    addE nmx natT (lit x); addE (nmx ++ `m) natT (lit mk)
    let e := ops (opsE opsC) (c0 nmx) (c0 (nmx ++ `m))
    let t0 ← IO.monoMsNow
    let t1 ← IO.monoNanosNow
    addT (nmx ++ `t) (isTrue (mkApp2 (c0 ``Nat.beq) e (lit val))) rflB
    let t2 ← IO.monoNanosNow
    let v2 := ops opsN x mk
    let t3 ← IO.monoNanosNow
    logT s!"K {K}: kernel {(t2 - t1) / 2400} ns per op, numbers {(t3 - t2) / 2400} ns {v2 % 7}" t0

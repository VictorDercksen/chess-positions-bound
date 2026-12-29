import ChessBound.R9PawC
import ChessBound.R9Fam
/-!
# Factors of the pawn run (stage C): data of the table side, `r7data/stagec/hB_E.txt`, `hB_I.txt`

`TableP`: the statement for the pawn run. `D`'s king is attacked by a pawn and by no officer; `l` are all officers, `n` their number. The constants are those of the
table for at most one checker. Only the factor for all shapes is used (it differs from the factor for good shapes from 19 officers on).
-/

namespace Chess.R7.W
open Count R5 R6

/-- Factors, times `2 ^ 20`: group of the type of `M`'s king, type of `D`'s king, number of officers. -/
def hBX : List (List (List Nat)) := [
  [[524290, 838863, 871546, 884468, 887611, 870878, 847420, 849450, 865968, 882313, 894957, 903066, 907174, 908039, 908477, 908602, 904134, 898016, 891009, 991385, 969875, 952583, 941013, 929808, 911851, 893280, 874865],
   [524290, 838863, 871546, 884468, 887611, 870878, 855998, 902666, 948300, 997089, 1042019, 1080048, 1111697, 1137845, 1161988, 1180555, 1168097, 1118948, 1058542, 1131840, 1074997, 1031450, 996619, 964853, 931026, 899081, 874865],
   [524290, 838863, 871546, 884468, 887611, 870878, 855998, 902666, 948300, 997089, 1042019, 1084484, 1123754, 1157202, 1188370, 1212316, 1196830, 1135640, 1064896, 1139178, 1081751, 1035816, 999092, 967038, 931738, 899081, 874865],
   [524290, 838863, 838863, 844139, 847693, 831740, 804239, 788974, 783458, 832759, 892452, 959462, 1016959, 1067846, 1106217, 1132023, 1113553, 1049195, 967444, 1070108, 1005915, 952857, 908332, 863763, 824048, 794021, 773635],
   [524290, 838863, 838863, 844139, 847693, 831740, 804239, 788974, 783458, 832759, 892452, 959462, 1016959, 1069938, 1117664, 1152143, 1128420, 1052820, 970155, 1074435, 1011377, 956750, 911411, 864350, 824048, 794021, 773635],
   [524290, 838863, 838863, 844139, 847693, 831740, 804239, 788974, 783458, 832759, 892452, 959462, 1016959, 1069938, 1117664, 1152143, 1128420, 1052820, 970155, 1074435, 1011377, 956750, 911411, 864350, 824048, 794021, 773635]],
  [[524290, 838863, 871546, 884468, 891179, 896995, 899539, 887704, 865968, 882313, 894957, 903066, 907174, 908039, 908477, 908602, 904134, 898016, 891009, 991385, 969875, 952583, 941013, 929808, 917302, 903052, 890242],
   [524290, 838863, 871546, 884468, 891179, 896995, 899539, 902666, 948300, 997089, 1042019, 1080048, 1111697, 1137845, 1161988, 1180555, 1168097, 1118948, 1058542, 1131840, 1074997, 1031450, 999016, 970447, 941756, 915177, 895582],
   [524290, 838863, 871546, 884468, 891179, 896995, 899539, 902666, 948300, 997089, 1042019, 1084484, 1123754, 1157202, 1188370, 1212316, 1196830, 1135640, 1064896, 1139178, 1081751, 1035816, 1003316, 973999, 943856, 916735, 895582],
   [524290, 838863, 838863, 844139, 851100, 856684, 859116, 847812, 821353, 832759, 892452, 959462, 1016959, 1067846, 1106217, 1132023, 1113553, 1049195, 967444, 1070108, 1010071, 960145, 919291, 878665, 841729, 813380, 791954],
   [524290, 838863, 838863, 844139, 851100, 856684, 859116, 847812, 821353, 832759, 892452, 959462, 1016959, 1069938, 1117664, 1152143, 1128420, 1052820, 970155, 1074435, 1015667, 965971, 924933, 883724, 843451, 813380, 791954],
   [524290, 838863, 838863, 844139, 851100, 856684, 859116, 847812, 821353, 832759, 892452, 959462, 1016959, 1069938, 1117664, 1152143, 1128420, 1052820, 970155, 1074435, 1015667, 965971, 924933, 883724, 843451, 813380, 791954]],
  [[524290, 838863, 871546, 884468, 891179, 896995, 907589, 910947, 922322, 923293, 930263, 918147, 913671, 908039, 908477, 908602, 904134, 898016, 891009, 1006442, 982970, 962612, 949146, 936756, 924090, 907951, 896500],
   [524290, 838863, 871546, 884468, 891179, 896995, 907589, 910947, 948300, 997089, 1042019, 1080048, 1111697, 1137845, 1161988, 1180555, 1168097, 1118948, 1058542, 1131840, 1074997, 1031450, 999016, 970447, 945634, 923341, 905093],
   [524290, 838863, 871546, 884468, 891179, 896995, 907589, 910947, 948300, 997089, 1042019, 1084484, 1123754, 1157202, 1188370, 1212316, 1196830, 1135640, 1064896, 1139178, 1081751, 1035816, 1003316, 974053, 949212, 926235, 907066],
   [524290, 838863, 838863, 844139, 851100, 856684, 866804, 870011, 880875, 883423, 892862, 959462, 1016959, 1067846, 1106217, 1132023, 1113553, 1049195, 967444, 1070108, 1010071, 960145, 922554, 884376, 849684, 823886, 805037],
   [524290, 838863, 838863, 844139, 851100, 856684, 866804, 870011, 880875, 883423, 892862, 959462, 1016959, 1069938, 1117664, 1152143, 1128420, 1052820, 970155, 1074435, 1015667, 966660, 929821, 892313, 855351, 825967, 805268],
   [524290, 838863, 838863, 844139, 851100, 856684, 866804, 870011, 880875, 883423, 892862, 959462, 1016959, 1069938, 1117664, 1152143, 1128420, 1052820, 970155, 1074435, 1015667, 966660, 929821, 892313, 855351, 825967, 805268]]]

def hBN (tm td n : Nat) : Nat := ((hBX.getD (grp6 tm) []).getD td []).getD n 0

/-- TABLE SIDE, pawn run, for the types `lo ≤ td < hi` of `D`'s king. -/
def TableP (lo hi : Nat) : Prop := ∀ tm < 6, ∀ td < hi, lo ≤ td → ∀ (l : List Of) (c : Bool) (a b f : Nat),
  Few6 tm td l → Col6E c l → l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN2 a b f l [] * 16 * 2 ^ 20 * 512 ^ l.length ≤ hBN tm td l.length * c6N td l.length a b f * wt62 l * (16 + 3 * bad6 l)

def Tab1P (lo hi : Nat) (L : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → TabP tm td (facL L (grp6 tm) td) c

theorem Tab1P.at {lo hi : Nat} {L : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (h : Tab1P lo hi L c) {tm td : Nat}
    (hs : (Nat.blt tm 6 && Nat.ble lo td && Nat.blt td hi) = true) : TabP tm td (facL L (grp6 tm) td) c := by
  simp only [Bool.and_eq_true] at hs
  exact h tm (Nat.le_of_ble_eq_true hs.1.1) td (Nat.le_of_ble_eq_true hs.1.2) (Nat.le_of_ble_eq_true hs.2)

theorem tabPE (h : TableP 0 3) : Tab1P 0 3 hBX c7E := fun tm htm td _ htd l cc a b f h1 h2 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd (Nat.zero_le _) l cc a b f h1 h2 h3 h4 h5 h6 h7
  rw [c6N_E htd] at this; exact this
theorem tabPI (h : TableP 3 6) : Tab1P 3 6 hBX c7I := fun tm htm td h0 htd l cc a b f h1 h2 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd h0 l cc a b f h1 h2 h3 h4 h5 h6 h7
  rw [c6N_I h0] at this; exact this

/-! ## Files and machine of the pawn run -/

/-- The marks of `M`'s king that are kept stand next to this file, as the pawn on file `q`. -/
def xQ (F R q : Nat) : Nat := if fM F R (q + 2) then q + 1 else if (Nat.ble 2 q && fM F R (q - 2)) = true then q - 1 else q + 1

/-- Files of the pawn run, exact classes at `D`'s king. -/
def fileP (val : Of → Nat) (E : Nat → Nat → Nat) (K DK q F R df dr : Nat) : Nat → Fr := trF q (dr - 1) (xQ F R q) (fileG val E K DK F R df dr)
/-- One state. -/
def fileP1 (val : Of → Nat) (e K DK q F R df dr : Nat) : Nat → Fr := trF q (dr - 1) (xQ F R q) (fileG1 val e K DK F R df dr)

def eqZB {n n' : Nat} (r : P BR n) (r' : P BR n') : Bool :=
  Nat.beq n n' && (List.range (2 ^ n)).all fun t => (List.range 10).all fun τ =>
    decide ((r'.get t).2.getD τ [] = if 3 ≤ τ ∧ τ < 7 then [] else (r.get t).2.getD τ [])

theorem eqZB_ok {n n' : Nat} {r : P BR n} {r' : P BR n'} (h : eqZB r r' = true) (t τ : Nat) (hτ : τ < 10) :
    (r'.get t).2.getD τ [] = if 3 ≤ τ ∧ τ < 7 then [] else (r.get t).2.getD τ [] := by
  unfold eqZB at h
  rw [Bool.and_eq_true] at h
  have hn := Nat.eq_of_beq_eq_true h.1
  subst hn
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h.2 (t % 2 ^ n) (List.mem_range.2 (Nat.mod_lt _ (Nat.two_pow_pos n)))) τ (List.mem_range.2 hτ)
  rw [get_mod, get_mod] at h1
  exact of_decide_eq_true h1

theorem EqZ.of {n0 n1 n2 n3 n4 n5 n6 n7 m0 m1 m2 m3 m4 m5 m6 m7 : Nat} {r0 : P BR n0} {r1 : P BR n1} {r2 : P BR n2} {r3 : P BR n3} {r4 : P BR n4}
    {r5 : P BR n5} {r6 : P BR n6} {r7 : P BR n7} {q0 : P BR m0} {q1 : P BR m1} {q2 : P BR m2} {q3 : P BR m3} {q4 : P BR m4} {q5 : P BR m5} {q6 : P BR m6} {q7 : P BR m7}
    (h0 : eqZB r0 q0 = true) (h1 : eqZB r1 q1 = true) (h2 : eqZB r2 q2 = true) (h3 : eqZB r3 q3 = true) (h4 : eqZB r4 q4 = true)
    (h5 : eqZB r5 q5 = true) (h6 : eqZB r6 q6 = true) (h7 : eqZB r7 q7 = true) :
    EqZ (mkB r0 r1 r2 r3 r4 r5 r6 r7) (mkB q0 q1 q2 q3 q4 q5 q6 q7) := by
  intro d t τ hτ
  unfold mkB
  split
  · exact eqZB_ok h0 t τ hτ
  · exact eqZB_ok h1 t τ hτ
  · exact eqZB_ok h2 t τ hτ
  · exact eqZB_ok h3 t τ hτ
  · exact eqZB_ok h4 t τ hτ
  · exact eqZB_ok h5 t τ hτ
  · exact eqZB_ok h6 t τ hτ
  · exact eqZB_ok h7 t τ hτ

/-- The statement of a pawn run. -/
def RunQ (q : Nat) (fl : Nat → Fr) (H : PS → Nat → Nat) (X : Nat) : Prop := S (List.range 8) (fun s => VFP q H fl 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X

/-- Factor of a cell: then almost all weights are whole numbers. -/
def cellP (DK df dr f r : Nat) : Nat := match clP DK df dr f r with | .n => 1 | .h => 8 | _ => 32

theorem RunQ.rba {q DK F R df dr : Nat} {val : Of → Nat} {E : Nat → Nat → Nat} {K : Nat} {H : PS → Nat → Nat} {X : Nat}
    (h : RunQ q (fileP val E K DK q F R df dr) H X) (hv : ValOK val)
    (hs : (Nat.ble 1 K && Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 DK && Nat.blt (dr - 1) 8) = true) :
    RBA (AP q (dr - 1)) DK F R df dr val K (R5.PP (eK7 E F R df dr)) H X := RBA.mkP hv hs h
theorem RunQ.rba1 {q DK F R df dr : Nat} {val : Of → Nat} {e : Nat} {K : Nat} {H : PS → Nat → Nat} {X : Nat}
    (h : RunQ q (fileP1 val e K DK q F R df dr) H X) (hv : ValOK val) (hs : (Nat.ble 1 K && Nat.blt dr 8 && Nat.blt (dr - 1) 8) = true) :
    RBA (AP q (dr - 1)) DK F R df dr val K (EwB F R df dr e) H X := RBA.mkP1 hv hs h

end Chess.R7.W

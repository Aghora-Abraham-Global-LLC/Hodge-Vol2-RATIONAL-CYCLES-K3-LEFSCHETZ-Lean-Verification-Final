import HodgeVol2.VirasoroCy3
namespace HodgeVol2.VirasoroCy3Ext
def hodgeDiamond (h11 h21 : Int) (p q : Nat) : Int := match p, q with
  | 0,0 => 1 | 3,3 => 1 | 3,0 => 1 | 0,3 => 1
  | 1,1 => h11 | 2,2 => h11 | 2,1 => h21 | 1,2 => h21 | _,_ => 0
def bettiFromDiamond (h11 h21 : Int) (k : Nat) : Int := match k with
  | 0 => hodgeDiamond h11 h21 0 0
  | 1 => hodgeDiamond h11 h21 1 0 + hodgeDiamond h11 h21 0 1
  | 2 => hodgeDiamond h11 h21 2 0 + hodgeDiamond h11 h21 1 1 + hodgeDiamond h11 h21 0 2
  | 3 => hodgeDiamond h11 h21 3 0 + hodgeDiamond h11 h21 2 1 + hodgeDiamond h11 h21 1 2 + hodgeDiamond h11 h21 0 3
  | 4 => hodgeDiamond h11 h21 3 1 + hodgeDiamond h11 h21 2 2 + hodgeDiamond h11 h21 1 3
  | 5 => hodgeDiamond h11 h21 3 2 + hodgeDiamond h11 h21 2 3
  | 6 => hodgeDiamond h11 h21 3 3 | _ => 0
theorem cy3_full_4x4_hodge_serre_poincare_mirror (h11 h21 : Int) :
    (∀ p q : Nat, p ≤ 3 → q ≤ 3 → hodgeDiamond h11 h21 p q = hodgeDiamond h11 h21 q p) ∧
    (∀ p q : Nat, p ≤ 3 → q ≤ 3 → hodgeDiamond h11 h21 p q = hodgeDiamond h11 h21 (3 - p) (3 - q)) ∧
    (∀ k : Nat, k ≤ 6 → bettiFromDiamond h11 h21 k = bettiFromDiamond h11 h21 (6 - k)) ∧
    (bettiFromDiamond h11 h21 0 - bettiFromDiamond h11 h21 1 + bettiFromDiamond h11 h21 2 -
     bettiFromDiamond h11 h21 3 + bettiFromDiamond h11 h21 4 - bettiFromDiamond h11 h21 5 +
     bettiFromDiamond h11 h21 6 = 2 * (h11 - h21)) ∧
    (2 * (h21 - h11) = -(2 * (h11 - h21))) ∧ (Int.natAbs (2 * (h11 - h21)) = 2 * Int.natAbs (h11 - h21)) := by
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega⟩
  · intro p q hp hq; match p, q with
    | 0,0|0,1|0,2|0,3|1,0|1,1|1,2|1,3|2,0|2,1|2,2|2,3|3,0|3,1|3,2|3,3 => rfl
    | _+4,_ => omega | _,_+4 => omega
  · intro p q hp hq; match p, q with
    | 0,0|0,1|0,2|0,3|1,0|1,1|1,2|1,3|2,0|2,1|2,2|2,3|3,0|3,1|3,2|3,3 => rfl
    | _+4,_ => omega | _,_+4 => omega
  · intro k hk; match k with | 0|1|2|3|4|5|6 => rfl | _+7 => omega
  · have b0 : bettiFromDiamond h11 h21 0 = 1 := rfl; have b1 : bettiFromDiamond h11 h21 1 = 0 := rfl
    have b2 : bettiFromDiamond h11 h21 2 = h11 := by change 0 + h11 + 0 = h11; omega
    have b3 : bettiFromDiamond h11 h21 3 = 2 + 2 * h21 := by change 1 + h21 + h21 + 1 = 2 + 2 * h21; omega
    have b4 : bettiFromDiamond h11 h21 4 = h11 := by change 0 + h11 + 0 = h11; omega
    have b5 : bettiFromDiamond h11 h21 5 = 0 := rfl; have b6 : bettiFromDiamond h11 h21 6 = 1 := rfl
    rw [b0, b1, b2, b3, b4, b5, b6]; omega
end HodgeVol2.VirasoroCy3Ext

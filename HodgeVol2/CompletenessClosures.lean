import HodgeVol2.AlgHelpers
import HodgeVol2.HemiIcosahedron
import HodgeVol2.K3Lattice
import HodgeVol2.K3LatticeExt
import HodgeVol2.AbelianSurface
import HodgeVol2.DyadicSiegelD106
import HodgeVol2.HodgeRiemann
import HodgeVol2.T4CubicalRanks
namespace HodgeVol2.CompletenessClosures
open HodgeVol2.AlgHelpers
open HodgeVol2.HemiIcosahedron (u1RP2 v1RP2 u2RP2 v2RP2 matVec matMul idMat transposeMat dotList)
open HodgeVol2.K3LatticeExt (qMatEq qMulMat pURat qK3_22 e8SumSq8 k3_22_universal_3_19_inertia)
open HodgeVol2.AbelianSurface (Form4 zeroForm4 omegaKahler wedge4 d0T4 d1T4 d2T4 d3T4)
open HodgeVol2.DyadicSiegelD106 (d106Pow lambdaMinLo106)
open HodgeVol2.HodgeRiemann (q2Pair reTwoZero imTwoZero)
open HodgeVol2.T4CubicalRanks (spGet rows0 cols0 rows1 cols1 rows2 cols2 rows3 cols3)
theorem rp2_bareiss_det_all_four_unimodular :
    Int.natAbs (K3Lattice.bareissDet u1RP2) = 1 ∧ Int.natAbs (K3Lattice.bareissDet v1RP2) = 1 ∧
    Int.natAbs (K3Lattice.bareissDet u2RP2) = 1 ∧ Int.natAbs (K3Lattice.bareissDet v2RP2) = 1 := by decide
theorem t2_universal_h1_z2_and_h2_z (x0 x1 c : Int) :
    matVec [[0, 0]] [x0, x1] = [0] ∧ matVec [[0], [0]] [c] = [0, 0] := by
  refine ⟨by simp [matVec, dotList], by simp [matVec, dotList]⟩
private theorem e8SumSq8_nonneg (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : 0 <= e8SumSq8 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold e8SumSq8
  have s0 := sq_nonneg (2*x0 + (-1)*x1); have s1 := sq_nonneg (3*x1 + (-2)*x2)
  have s2 := sq_nonneg (4*x2 + (-3)*x3 + (-3)*x7); have s3 := sq_nonneg (5*x3 + (-4)*x4 + (-3)*x7)
  have s4 := sq_nonneg (6*x4 + (-5)*x5 + (-3)*x7); have s5 := sq_nonneg (7*x5 + (-6)*x6 + (-3)*x7)
  have s6 := sq_nonneg (8*x6 + (-3)*x7); have s7 := sq_nonneg x7; omega
private theorem e8_sum_sq_eq_zero {x0 x1 x2 x3 x4 x5 x6 x7 : Int} (h : e8SumSq8 x0 x1 x2 x3 x4 x5 x6 x7 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by
  unfold e8SumSq8 at h
  have s0 := sq_nonneg (2*x0 + (-1)*x1); have s1 := sq_nonneg (3*x1 + (-2)*x2)
  have s2 := sq_nonneg (4*x2 + (-3)*x3 + (-3)*x7); have s3 := sq_nonneg (5*x3 + (-4)*x4 + (-3)*x7)
  have s4 := sq_nonneg (6*x4 + (-5)*x5 + (-3)*x7); have s5 := sq_nonneg (7*x5 + (-6)*x6 + (-3)*x7)
  have s6 := sq_nonneg (8*x6 + (-3)*x7); have s7 := sq_nonneg x7
  have h7 : x7 = 0 := pos_mul_sq_eq_zero (c := 105) (by decide) (by omega); subst h7
  have h6 : x6 = 0 := by have t := pos_mul_sq_eq_zero (c := 15) (a := 8*x6 + (-3)*0) (by decide) (by omega); omega
  subst h6; have h5 : x5 = 0 := by have t := pos_mul_sq_eq_zero (c := 20) (a := 7*x5 + (-6)*0 + (-3)*0) (by decide) (by omega); omega
  subst h5; have h4 : x4 = 0 := by have t := pos_mul_sq_eq_zero (c := 28) (a := 6*x4 + (-5)*0 + (-3)*0) (by decide) (by omega); omega
  subst h4; have h3 : x3 = 0 := by have t := pos_mul_sq_eq_zero (c := 42) (a := 5*x3 + (-4)*0 + (-3)*0) (by decide) (by omega); omega
  subst h3; have h2 : x2 = 0 := by have t := pos_mul_sq_eq_zero (c := 70) (a := 4*x2 + (-3)*0 + (-3)*0) (by decide) (by omega); omega
  subst h2; have h1 : x1 = 0 := by have t := pos_mul_sq_eq_zero (c := 140) (a := 3*x1 + (-2)*0) (by decide) (by omega); omega
  subst h1; have h0 : x0 = 0 := by have t := pos_mul_sq_eq_zero (c := 420) (a := 2*x0 + (-1)*0) (by decide) (by omega); omega
  exact ⟨h0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem k3_u_shear_and_19d_strict_neg_def
    (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 w1 w2 w3 : Int) :
    qMatEq (qMulMat [[⟨1,1⟩,⟨0,1⟩],[⟨-1,2⟩,⟨1,1⟩]] [[⟨1,1⟩,⟨1,1⟩],[⟨0,1⟩,⟨1,1⟩]]) pURat = true ∧
    (qK3_22 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 w1 (-w1) w2 (-w2) w3 (-w3) <= 0 ∧
     (qK3_22 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 w1 (-w1) w2 (-w2) w3 (-w3) = 0 ↔
       x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 ∧ x5=0 ∧ x6=0 ∧ x7=0 ∧
       y0=0 ∧ y1=0 ∧ y2=0 ∧ y3=0 ∧ y4=0 ∧ y5=0 ∧ y6=0 ∧ y7=0 ∧ w1=0 ∧ w2=0 ∧ w3=0)) := by
  refine ⟨by decide, ?_⟩
  have h := k3_22_universal_3_19_inertia x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 w1 (-w1) w2 (-w2) w3 (-w3)
  have hw1 : (w1 + -w1) * (w1 + -w1) = 0 := by rw [show w1 + -w1 = 0 from by omega]; rfl
  have hw2 : (w2 + -w2) * (w2 + -w2) = 0 := by rw [show w2 + -w2 = 0 from by omega]; rfl
  have hw3 : (w3 + -w3) * (w3 + -w3) = 0 := by rw [show w3 + -w3 = 0 from by omega]; rfl
  have hm1 : (w1 + (-1)*(-w1))*(w1 + (-1)*(-w1)) = 4*(w1*w1) := by rw [show w1 + (-1)*(-w1) = 2*w1 from by omega, mul4 2 w1 2 w1, show (2 : Int) * 2 = 4 from rfl]
  have hm2 : (w2 + (-1)*(-w2))*(w2 + (-1)*(-w2)) = 4*(w2*w2) := by rw [show w2 + (-1)*(-w2) = 2*w2 from by omega, mul4 2 w2 2 w2, show (2 : Int) * 2 = 4 from rfl]
  have hm3 : (w3 + (-1)*(-w3))*(w3 + (-1)*(-w3)) = 4*(w3*w3) := by rw [show w3 + (-1)*(-w3) = 2*w3 from by omega, mul4 2 w3 2 w3, show (2 : Int) * 2 = 4 from rfl]
  rw [hw1, hw2, hw3, hm1, hm2, hm3] at h
  have hx := e8SumSq8_nonneg x0 x1 x2 x3 x4 x5 x6 x7; have hy := e8SumSq8_nonneg y0 y1 y2 y3 y4 y5 y6 y7
  have s1 := sq_nonneg w1; have s2 := sq_nonneg w2; have s3 := sq_nonneg w3
  refine ⟨by omega, ⟨?_, ?_⟩⟩
  · intro h0
    have hx0 : e8SumSq8 x0 x1 x2 x3 x4 x5 x6 x7 = 0 := by omega
    have hy0 : e8SumSq8 y0 y1 y2 y3 y4 y5 y6 y7 = 0 := by omega
    have kw1 := pos_mul_sq_eq_zero (c := 1680) (a := w1) (by decide) (by omega)
    have kw2 := pos_mul_sq_eq_zero (c := 1680) (a := w2) (by decide) (by omega)
    have kw3 := pos_mul_sq_eq_zero (c := 1680) (a := w3) (by decide) (by omega)
    rcases e8_sum_sq_eq_zero hx0 with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩; rcases e8_sum_sq_eq_zero hy0 with ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩
    exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,b0,b1,b2,b3,b4,b5,b6,b7,kw1,kw2,kw3⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩; decide
def pure1Form (x1 x2 x3 x4 : Int) : Form4 := { zeroForm4 with v1 := x1, v2 := x2, v3 := x3, v4 := x4 }
theorem form4_1form_sq_zero_and_L1 (x1 x2 x3 x4 : Int) :
    wedge4 (pure1Form x1 x2 x3 x4) (pure1Form x1 x2 x3 x4) = zeroForm4 ∧
    wedge4 omegaKahler (pure1Form x1 x2 x3 x4) = { zeroForm4 with t123 := x3, t124 := x4, t134 := x1, t234 := x2 } := by
  refine ⟨?_, ?_⟩
  · dsimp [wedge4, pure1Form, zeroForm4]
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.sub_zero]
    rw [Int.mul_comm x2 x1, Int.mul_comm x3 x1, Int.mul_comm x4 x1, Int.mul_comm x3 x2, Int.mul_comm x4 x2, Int.mul_comm x4 x3]
    simp only [Int.sub_self]
  · dsimp [wedge4, omegaKahler, pure1Form, zeroForm4]
    simp only [Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add, Int.sub_zero]
theorem riemann_bilinear_all_symmetric (b11 b12 b22 : Int) :
    matMul (idMat 2) (transposeMat [[b11, b12], [b12, b22]]) = matMul [[b11, b12], [b12, b22]] (transposeMat (idMat 2)) := by
  have hid : idMat 2 = [[1, 0], [0, 1]] := by decide
  rw [hid]
  change [[1*b11 + (0*b12 + 0), 1*b12 + (0*b22 + 0)], [0*b11 + (1*b12 + 0), 0*b12 + (1*b22 + 0)]] =
         [[b11*1 + (b12*0 + 0), b11*0 + (b12*1 + 0)], [b12*1 + (b22*0 + 0), b12*0 + (b22*1 + 0)]]
  simp only [Int.zero_mul, Int.one_mul, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add]
theorem lambda_min_106bit_charpoly_lt_1e31 :
    Int.natAbs (400 * lambdaMinLo106 * lambdaMinLo106 - 960 * lambdaMinLo106 * d106Pow + 511 * d106Pow * d106Pow) * (10 ^ 31) <
      400 * (d106Pow * d106Pow) := by decide
theorem dekker_twosum_exact (a b r : Int) :
    let s := a + b + r; let v := s - a; (a - (s - v)) + (b - v) = -r := by dsimp only; omega
def toForm4B2 (a b c d e f : Int) : Form4 :=
  { zeroForm4 with b12 := a, b13 := b, b14 := c, b23 := d, b24 := e, b34 := f }
theorem wedge4_b2_eq_q2Pair_all (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : Int) :
    (wedge4 (toForm4B2 a1 b1 c1 d1 e1 f1) (toForm4B2 a2 b2 c2 d2 e2 f2)).w1234 =
      q2Pair [a1, b1, c1, d1, e1, f1] [a2, b2, c2, d2, e2, f2] := by
  have hm : HodgeRiemann.q2Mat =
      [[0,0,0,0,0,1],[0,0,0,0,-1,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,-1,0,0,0,0],[1,0,0,0,0,0]] := by decide
  dsimp [wedge4, toForm4B2, zeroForm4, q2Pair]
  rw [hm]; simp [AbelianSurface.dotList]
  rw [Int.mul_neg b1 e2, Int.mul_neg e1 b2]; omega
def dz1Re : Form4 := { zeroForm4 with v1 := 20, v2 := 40, v4 := 20 }
def dz1Im : Form4 := { zeroForm4 with v2 := 28, v4 := 7 }
def dz2Re : Form4 := { zeroForm4 with v2 := 20, v3 := 20, v4 := 60 }
def dz2Im : Form4 := { zeroForm4 with v2 := 7, v4 := 20 }
def dz12Re400 : Form4 :=
  let a := wedge4 dz1Re dz2Re; let b := wedge4 dz1Im dz2Im
  { zeroForm4 with b12 := a.b12 - b.b12, b13 := a.b13 - b.b13, b14 := a.b14 - b.b14,
                   b23 := a.b23 - b.b23, b24 := a.b24 - b.b24, b34 := a.b34 - b.b34 }
def dz12Im400 : Form4 :=
  let a := wedge4 dz1Re dz2Im; let b := wedge4 dz1Im dz2Re
  { zeroForm4 with b12 := a.b12 + b.b12, b13 := a.b13 + b.b13, b14 := a.b14 + b.b14,
                   b23 := a.b23 + b.b23, b24 := a.b24 + b.b24, b34 := a.b34 + b.b34 }
theorem dz1_wedge_dz2_derives_reTwoZero_imTwoZero (a b c d e f : Int) :
    (wedge4 (toForm4B2 a b c d e f) dz12Re400).w1234 = reTwoZero [a, b, c, d, e, f] ∧
    (wedge4 (toForm4B2 a b c d e f) dz12Im400).w1234 = 20 * imTwoZero [a, b, c, d, e, f] := by
  have hr : reTwoZero [a, b, c, d, e, f] = -400 * a + 400 * f - 1489 * b - 400 * e + 800 * c + 1200 * d := rfl
  have hi : imTwoZero [a, b, c, d, e, f] = -7 * a + 7 * f - 110 * b + 28 * c + 20 * d := rfl
  rw [hr, hi]; dsimp [wedge4, toForm4B2, zeroForm4, dz12Re400, dz12Im400, dz1Re, dz1Im, dz2Re, dz2Im]
  refine ⟨by omega, by omega⟩
def extractSub (D : List (List (Nat × Int))) (rows cols : List Nat) : List (List Int) :=
  let dArr := D.toArray; rows.map (fun r => let row := dArr.getD r []; cols.map (fun c => spGet row c))
def allZeroPrefix : Nat -> List Int -> Prop
  | 0, _ => True | k + 1, x :: xs => x = 0 ∧ allZeroPrefix k xs | _ + 1, [] => True
private def intEq0B : Int -> Bool
  | Int.ofNat 0 => true
  | _ => false

private theorem intEq0B_eq {a : Int} (h : intEq0B a = true) : a = 0 := by
  cases a with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

private def isUnitIntB : Int -> Bool
  | Int.ofNat 1 => true
  | Int.negSucc 0 => true
  | _ => false

private theorem isUnitIntB_cases {d : Int} (h : isUnitIntB d = true) : d = 1 ∨ d = -1 := by
  cases d with
  | ofNat n => cases n with
    | zero => cases h
    | succ m => cases m with | zero => exact Or.inl rfl | succ _ => cases h
  | negSucc n => cases n with | zero => exact Or.inr rfl | succ _ => cases h

def allZeroTailB : List Int -> Bool
  | [] => true
  | x :: xs => intEq0B x && allZeroTailB xs

def checkTriRow : Nat -> List Int -> Bool
  | 0, d :: tail => isUnitIntB d && allZeroTailB tail
  | 0, [] => false
  | k + 1, _ :: tail => checkTriRow k tail
  | _ + 1, [] => false

def isUnitLowerTriRec : Nat -> List (List Int) -> Bool
  | _, [] => true
  | k, row :: rest => checkTriRow k row && isUnitLowerTriRec (k + 1) rest

private theorem allZeroTailB_dot (tail ys : List Int) (h : allZeroTailB tail = true) :
    dotList tail ys = 0 := by
  induction tail generalizing ys with
  | nil => cases ys <;> rfl
  | cons t ts ih => cases ys with
    | nil => rfl
    | cons y ys' =>
      dsimp [allZeroTailB] at h
      cases h0 : intEq0B t with
      | false => rw [h0] at h; cases h
      | true =>
        rw [h0] at h
        rw [dotList, intEq0B_eq h0, Int.zero_mul, Int.zero_add, ih ys' h]

private theorem checkTriRow_dot (k : Nat) (row c : List Int)
    (hpref : allZeroPrefix k c) (hrow : checkTriRow k row = true)
    (hdot : dotList row c = 0) : allZeroPrefix (k + 1) c := by
  induction k generalizing row c with
  | zero =>
    cases row with
    | nil => cases hrow
    | cons d tail =>
      dsimp [checkTriRow] at hrow
      cases hd : isUnitIntB d with
      | false => rw [hd] at hrow; cases hrow
      | true =>
        rw [hd] at hrow
        cases c with
        | nil => exact True.intro
        | cons c0 cs =>
          rw [dotList, allZeroTailB_dot tail cs hrow, Int.add_zero] at hdot
          rcases isUnitIntB_cases hd with rfl | rfl
          · rw [Int.one_mul] at hdot; exact ⟨hdot, True.intro⟩
          · have hc0 : c0 = 0 := by omega
            exact ⟨hc0, True.intro⟩
  | succ k ih =>
    cases row with
    | nil => cases hrow
    | cons _ rs =>
      cases c with
      | nil => exact True.intro
      | cons c0 cs =>
        rcases hpref with ⟨rfl, hcs⟩
        rw [dotList, Int.mul_zero, Int.zero_add] at hdot
        exact ⟨rfl, ih rs cs hcs hrow hdot⟩

theorem unitLowerTri_indep (k : Nat) (M : List (List Int)) (c : List Int)
    (hpref : allZeroPrefix k c) (htri : isUnitLowerTriRec k M = true)
    (hmv : matVec M c = List.replicate M.length 0) : allZeroPrefix (k + M.length) c := by
  induction M generalizing k with
  | nil => exact hpref
  | cons row rest ih =>
    dsimp [isUnitLowerTriRec] at htri
    cases hr : checkTriRow k row with
    | false => rw [hr] at htri; cases htri
    | true =>
      rw [hr] at htri
      simp only [matVec, List.map_cons, List.length_cons, List.replicate_succ] at hmv
      injection hmv with hhead htail
      have hrec := ih (k + 1) (checkTriRow_dot k row c hpref hr hhead) htri htail
      rw [List.length_cons]
      rw [Nat.add_assoc k 1 rest.length, Nat.add_comm 1 rest.length] at hrec
      exact hrec

theorem t4_256cell_unit_lower_tri_indep :
    isUnitLowerTriRec 0 (extractSub d0T4 rows0 cols0) = true ∧ isUnitLowerTriRec 0 (extractSub d1T4 rows1 cols1) = true ∧
    isUnitLowerTriRec 0 (extractSub d2T4 rows2 cols2) = true ∧ isUnitLowerTriRec 0 (extractSub d3T4 rows3 cols3) = true := by decide
end HodgeVol2.CompletenessClosures

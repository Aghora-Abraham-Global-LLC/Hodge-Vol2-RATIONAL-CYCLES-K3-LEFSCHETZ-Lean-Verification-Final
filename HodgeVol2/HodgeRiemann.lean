import HodgeVol2.AlgHelpers
import HodgeVol2.AbelianSurface

namespace HodgeVol2
open HodgeVol2.AlgHelpers (intEqB)
namespace HodgeRiemann

open AbelianSurface (Form4 zeroForm4 wedge4 dotList transposeMat matMul idMat)

/-- Appendix B Blueprint: Kähler/primitive quadratic splitting and 12775 = 25*511 Gram minor. -/
theorem siegel_det_and_primitive_quadratic
    (u w : Int) :
    And ((u + w) * (u - w) + (u + w) * (u - w) =
           2 * (u * u) - 2 * (w * w))
        (And ((140 : Int) * 100 - 35 * 35 = 25 * 511)
             ((200 : Int) * 70 - 35 * 35 = 25 * 511)) := by
  refine And.intro ?_ (by decide)
  simp only [Int.add_mul, Int.mul_sub]
  rw [Int.mul_comm w u]
  omega

def b2List : List Form4 :=
  [ { zeroForm4 with b12 := 1 }, { zeroForm4 with b13 := 1 },
    { zeroForm4 with b14 := 1 }, { zeroForm4 with b23 := 1 },
    { zeroForm4 with b24 := 1 }, { zeroForm4 with b34 := 1 } ]

def q2Mat : List (List Int) :=
  b2List.map (fun x => b2List.map (fun y => (wedge4 x y).w1234))

def u3Mat : List (List Int) :=
  [ [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0] ]

def pU3Cong : List (List Int) :=
  [ [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0],
    [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0] ]

private def findPivot : List (List Int) -> Nat -> Option Nat
  | [], _ => none
  | (x :: _) :: rs, idx => if !intEqB x 0 then some idx else findPivot rs (idx + 1)
  | [] :: rs, idx => findPivot rs (idx + 1)

private def swapHead (M : List (List Int)) (idx : Nat) : List (List Int) :=
  match M with
  | [] => []
  | r0 :: rs =>
    let rec go : Nat -> List (List Int) -> (List Int × List (List Int))
      | _, [] => (r0, [])
      | 0, r :: rest => (r, r0 :: rest)
      | k + 1, r :: rest => let (f, rest') := go k rest; (f, r :: rest')
    let (t, rs') := go (idx - 1) rs
    t :: rs'

private def bareissAux : Nat -> List (List Int) -> Int -> Int -> Int
  | 0, _, _, _ => 0
  | _, [], _, s => s
  | _, [[x]], _, s => s * x
  | fuel + 1, M, prev, s =>
    match M with
    | [] => s
    | [[x]] => s * x
    | (p0 :: _) :: _ =>
      let (M', s') :=
        if !intEqB p0 0 then (M, s)
        else match findPivot M 0 with
          | some idx => (swapHead M idx, -s)
          | none => ([], 0)
      if intEqB s' 0 then 0
      else match M' with
        | (piv :: r0tail) :: rs =>
          let nextM := rs.map (fun r =>
            match r with
            | rk :: rtail => List.zipWith (fun aij a0j => (aij * piv - rk * a0j) / prev) rtail r0tail
            | [] => [])
          bareissAux fuel nextM piv s'
        | _ => 0
    | _ => 0

def bareissDet (M : List (List Int)) : Int :=
  bareissAux M.length M 1 1

def q2Pair (u v : List Int) : Int :=
  dotList u ((q2Mat.map (fun r => dotList r v)))

def omegaKVec : List Int := [1, 0, 0, 0, 0, 1]
def vDiagVec : List Int := [1, 0, 0, 0, 0, -1]
def v1Vec : List Int := [10, 0, 0, 7, 1, -10]
def v2Vec : List Int := [0, 0, 5, -7, -11, 0]
def v3Vec : List Int := [0, 400, 0, 2200, 5111, 0]
def wSatVec : List Int := [2, 0, 1, 0, -2, -2]

/-- Wedge-derived Q2 matches U^3 with Bareiss det = -1, signature (3,3), and det(P_U3) = +1. -/
theorem q2_wedge_derived_and_u3_congruence :
    And (transposeMat q2Mat = q2Mat)
        (And (bareissDet q2Mat = -1)
             (And (matMul (matMul pU3Cong q2Mat) (transposeMat pU3Cong) = u3Mat)
                  (bareissDet pU3Cong = 1 /\ bareissDet u3Mat = -1))) := by
  decide

/-- Kahler norm Q2(Omega_K)=+2, split primitivity, and H_HR(v_diag)=+2 > 0. -/
theorem kahler_primitivity_and_split_diag_hr :
    And (q2Pair omegaKVec omegaKVec = 2)
        (And (q2Pair omegaKVec vDiagVec = 0)
             (And (q2Pair vDiagVec vDiagVec = -2) (-q2Pair vDiagVec vDiagVec = 2))) := by
  decide

def reTwoZero (v : List Int) : Int :=
  let a := v.getD 0 0; let b := v.getD 1 0; let c := v.getD 2 0;
  let d := v.getD 3 0; let e := v.getD 4 0; let f := v.getD 5 0;
  -400 * a + 400 * f - 1489 * b - 400 * e + 800 * c + 1200 * d

def imTwoZero (v : List Int) : Int :=
  let a := v.getD 0 0; let b := v.getD 1 0; let c := v.getD 2 0;
  let d := v.getD 3 0; let _e := v.getD 4 0; let f := v.getD 5 0;
  -7 * a + 7 * f - 110 * b + 28 * c + 20 * d

/-- Off-diagonal Omega_0 (2,0)-annihilation, rank-2 minor -44000 (rho=4), and index-5 relation v1 = 5w - v2. -/
theorem omega0_two_zero_annihilation_and_picard_rank4 :
    let minor13_24 : Int := (-1489) * 0 - (-400) * (-110)
    And (reTwoZero omegaKVec = 0 /\ imTwoZero omegaKVec = 0)
        (And ([v1Vec, v2Vec, v3Vec, wSatVec].all (fun v =>
                intEqB (reTwoZero v) 0 && intEqB (imTwoZero v) 0 && intEqB (q2Pair omegaKVec v) 0) = true)
             (And (minor13_24 = -44000 /\ intEqB minor13_24 0 = false)
                  (v1Vec = List.zipWith (· - ·) (wSatVec.map (5 * ·)) v2Vec))) := by
  decide

private theorem bezout_400 (b k : Int) (h : -1489 * b = 400 * k) :
    b = 400 * (-209 * k - 778 * b) := by
  have hid : (1489 * 209 - 778 * 400) * b = b := by omega
  have hsub : -209 * (-1489 * b) = -209 * (400 * k) := congrArg (-209 * ·) h
  omega

private theorem bezout_2 (a k : Int) (h : 7 * a = 2 * k) :
    a = 2 * (k - 3 * a) := by
  omega

private theorem bezout_5 (u v : Int) (h : 7 * u + 5 * v = 0) :
    u = 5 * (3 * u + 2 * v) := by
  omega

private theorem ediv_mul (p d q : Int) (hd : d ≠ 0) (h : p = d * q) : p / d = q := by
  rw [h, Int.mul_ediv_cancel_left q hd]

private theorem sat_solve_core (a b c d e f z x y : Int)
    (hf : a + f = 0)
    (hre : -400 * a + 400 * f - 1489 * b - 400 * e + 800 * c + 1200 * d = 0)
    (him : -7 * a + 7 * f - 110 * b + 28 * c + 20 * d = 0)
    (hb : b = 400 * z) (ha : a = 2 * x) (hc : c - x = 5 * y) :
    c = x + 5 * y /\ d = -7 * y + 2200 * z /\ e = -2 * x - 11 * y + 5111 * z /\ f = -2 * x := by
  have hf' : f = -2 * x := by clear hre him hb hc; omega
  have hc' : c = x + 5 * y := by clear hf hre him hb ha; omega
  have hd : d = -7 * y + 2200 * z := by
    rw [hf', ha, hb, hc'] at him
    clear hre hf ha hb hc
    have h110 : 110 * (400 * z) = 44000 * z := by rw [<- Int.mul_assoc, show (110 : Int) * 400 = 44000 from by decide]
    rw [h110] at him
    have h20 : 20 * (d + 7 * y - 2200 * z) = 0 := by omega
    rcases Int.mul_eq_zero.mp h20 with h0 | h0
    · contradiction
    · clear him h20; omega
  have he : e = -2 * x - 11 * y + 5111 * z := by
    rw [hf', ha, hb, hc', hd] at hre
    clear him hf ha hb hc
    have h1489 : 1489 * (400 * z) = 400 * (1489 * z) := by rw [Int.mul_left_comm]
    rw [h1489] at hre
    have h400 : 400 * (e + 2 * x + 11 * y - 5111 * z) = 0 := by omega
    rcases Int.mul_eq_zero.mp h400 with h0 | h0
    · contradiction
    · clear hre h400; omega
  exact ⟨hc', hd, he, hf'⟩

/-- Universal constructive Z-basis bijection for the saturated primitive lattice P^{1,1}(X)_Z. -/
theorem omega0_p11_saturated_z_basis_iff_all_vec
    (a b c d e f : Int) :
    (a + f = 0 /\
     -400 * a + 400 * f - 1489 * b - 400 * e + 800 * c + 1200 * d = 0 /\
     -7 * a + 7 * f - 110 * b + 28 * c + 20 * d = 0) <->
    (let x := a / 2
     let z := b / 400
     let y := (c - x) / 5
     a = 2 * x /\ b = 400 * z /\ c = x + 5 * y /\
     d = -7 * y + 2200 * z /\ e = -2 * x - 11 * y + 5111 * z /\ f = -2 * x) := by
  dsimp only
  constructor
  · rintro ⟨hf, hre, him⟩
    have h400 : -1489 * b = 400 * (2 * a + e - 2 * c - 3 * d) := by
      have hf' : f = -a := by clear hre him; omega
      rw [hf'] at hre; clear hf him; omega
    have hb_eq := bezout_400 b _ h400
    have hb_div := ediv_mul b 400 _ (by decide) hb_eq
    have hb' : b = 400 * (b / 400) := by rw [hb_div]; exact hb_eq
    have h2 : 7 * a = 2 * (-11000 * (b / 400) + 7 * c + 5 * d) := by
      have hf' : f = -a := by clear hre him hb_eq hb_div hb'; omega
      rw [hf', hb'] at him; clear hf hre hb_eq hb_div hb'
      have h110 : 110 * (400 * (b / 400)) = 44000 * (b / 400) := by rw [<- Int.mul_assoc, show (110 : Int) * 400 = 44000 from by decide]
      rw [h110] at him; omega
    have ha_eq := bezout_2 a _ h2
    have ha_div := ediv_mul a 2 _ (by decide) ha_eq
    have ha' : a = 2 * (a / 2) := by rw [ha_div]; exact ha_eq
    have h5 : 7 * (c - a / 2) + 5 * (d - 2200 * (b / 400)) = 0 := by
      have hf' : f = -a := by clear hre him hb_eq hb_div hb' ha_eq ha_div ha'; omega
      rw [hf', hb', ha'] at him; clear hf hre hb_eq hb_div hb' ha_eq ha_div ha'
      have h110 : 110 * (400 * (b / 400)) = 44000 * (b / 400) := by rw [<- Int.mul_assoc, show (110 : Int) * 400 = 44000 from by decide]
      rw [h110] at him; omega
    have hc_eq := bezout_5 _ _ h5
    have hc_div := ediv_mul (c - a / 2) 5 _ (by decide) hc_eq
    have hc' : c - a / 2 = 5 * ((c - a / 2) / 5) := by rw [hc_div]; exact hc_eq
    have core := sat_solve_core a b c d e f (b / 400) (a / 2) ((c - a / 2) / 5) hf hre him hb' ha' hc'
    exact ⟨ha', hb', core.1, core.2.1, core.2.2.1, core.2.2.2⟩
  · rintro ⟨ha, hb, hc, hd, he, hf⟩
    rw [ha, hb, hc, hd, he, hf]
    clear ha hb hc hd he hf
    refine And.intro (by omega) (And.intro ?_ ?_)
    · have h1 : 1489 * (400 * (b / 400)) = 595600 * (b / 400) := by rw [<- Int.mul_assoc, show (1489 : Int) * 400 = 595600 from by decide]
      rw [h1]; omega
    · have h2 : 110 * (400 * (b / 400)) = 44000 * (b / 400) := by rw [<- Int.mul_assoc, show (110 : Int) * 400 = 44000 from by decide]
      rw [h2]; omega

def gramBasis (vs : List (List Int)) : List (List Int) :=
  vs.map (fun u => vs.map (fun v => -q2Pair u v))

def gHR : List (List Int) := gramBasis [v1Vec, v2Vec, v3Vec]
def gSat : List (List Int) := gramBasis [wSatVec, v2Vec, v3Vec]

/-- Gram matrix G_HR minors [200, 12775, 5222420000], G_sat minors [8, 511, 208896800], and LDL^T pivots. -/
theorem omega0_gram_hr_minors_and_ldlt_pivots :
    let m1 (G : List (List Int)) := (G.getD 0 []).getD 0 0
    let m2 (G : List (List Int)) :=
      (G.getD 0 []).getD 0 0 * (G.getD 1 []).getD 1 0 -
      (G.getD 0 []).getD 1 0 * (G.getD 1 []).getD 0 0
    let lT : List (List Int) := [[40, -7, 80], [0, 1, -240], [0, 0, 1]]
    let dScaled : List (List Int) := [[1, 0, 0], [0, 511, 0], [0, 0, 3270400]]
    And (gHR = [[200, -35, 400], [-35, 70, -15400], [400, -15400, 4088800]])
        (And (m1 gHR = 200 /\ m2 gHR = 12775 /\ bareissDet gHR = 5222420000 /\
              m2 gHR = 25 * 511 /\ 12775 * 8 = 200 * 511 /\ 5222420000 = 12775 * 408800)
             (And (gSat = [[8, 7, -3000], [7, 70, -15400], [-3000, -15400, 4088800]] /\
                   m1 gSat = 8 /\ m2 gSat = 511 /\ bareissDet gSat = 208896800)
                  (matMul (transposeMat lT) (matMul dScaled lT) = gHR.map (List.map (8 * ·))))) := by
  decide

private theorem sq_nonneg (t : Int) : 0 <= t * t := by
  rcases Int.le_total 0 t with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 <= -t := Int.neg_nonneg_of_nonpos h
    have heq : t * t = (-t) * (-t) := by rw [Int.neg_mul_neg]
    rw [heq]; exact Int.mul_nonneg hn hn

private theorem sq_eq_zero (t : Int) (h : t * t = 0) : t = 0 := by
  rcases Int.mul_eq_zero.mp h with ht | ht <;> exact ht

private theorem prod4 (p u q v : Int) : (p * u) * (q * v) = (p * q) * (u * v) := by
  rw [Int.mul_assoc p u (q * v), Int.mul_left_comm u q v, <- Int.mul_assoc p q (u * v)]

private theorem sq3_plus (a b c x y z : Int) :
    (a * x + b * y + c * z) * (a * x + b * y + c * z) =
    (a * a) * (x * x) + (b * b) * (y * y) + (c * c) * (z * z) +
    2 * (a * b) * (x * y) + 2 * (a * c) * (x * z) + 2 * (b * c) * (y * z) := by
  simp only [Int.add_mul, Int.mul_add]
  rw [prod4 a x a x, prod4 b y b y, prod4 c z c z,
      prod4 a x b y, prod4 b y a x, prod4 a x c z, prod4 c z a x,
      prod4 b y c z, prod4 c z b y,
      Int.mul_comm y x, Int.mul_comm z x, Int.mul_comm z y,
      Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b,
      Int.mul_assoc 2 (a * b) (x * y), Int.mul_assoc 2 (a * c) (x * z), Int.mul_assoc 2 (b * c) (y * z)]
  omega

private theorem sq2_sub (a b x y : Int) :
    (a * x - b * y) * (a * x - b * y) =
    (a * a) * (x * x) - 2 * (a * b) * (x * y) + (b * b) * (y * y) := by
  simp only [Int.sub_mul, Int.mul_sub]
  rw [prod4 a x a x, prod4 a x b y, prod4 b y a x, prod4 b y b y,
      Int.mul_comm y x, Int.mul_comm b a, Int.mul_assoc 2 (a * b) (x * y)]
  omega

/-- Universal 3-variable positive definiteness of Hodge-Riemann form H_HR on P^{1,1}(X)_Q. -/
theorem omega0_p11_hr_positive_definite_all_vec
    (c1 c2 c3 : Int) :
    let qHR := 200 * (c1 * c1) - 70 * (c1 * c2) + 800 * (c1 * c3) +
               70 * (c2 * c2) - 30800 * (c2 * c3) + 4088800 * (c3 * c3)
    let L1 := 40 * c1 + (-7) * c2 + 80 * c3
    let L2 := 1 * c2 - 240 * c3
    And (8 * qHR = L1 * L1 + 511 * (L2 * L2) + 3270400 * (c3 * c3))
        (And (0 <= qHR) (qHR = 0 <-> c1 = 0 /\ c2 = 0 /\ c3 = 0)) := by
  dsimp only
  have hid : 8 * (200 * (c1 * c1) - 70 * (c1 * c2) + 800 * (c1 * c3) +
               70 * (c2 * c2) - 30800 * (c2 * c3) + 4088800 * (c3 * c3)) =
      (40 * c1 + (-7) * c2 + 80 * c3) * (40 * c1 + (-7) * c2 + 80 * c3) +
      511 * ((1 * c2 - 240 * c3) * (1 * c2 - 240 * c3)) + 3270400 * (c3 * c3) := by
    rw [sq3_plus 40 (-7) 80 c1 c2 c3, sq2_sub 1 240 c2 c3]
    simp only [Int.mul_add, Int.mul_sub]
    have h40_7 : (2 : Int) * (40 * (-7)) = -560 := by decide
    have h40_80 : (2 : Int) * (40 * 80) = 6400 := by decide
    have h7_80 : (2 : Int) * ((-7) * 80) = -1120 := by decide
    have hm1 : (511 : Int) * (2 * (1 * 240)) = 245280 := by decide
    have hm2 : (511 : Int) * (240 * 240) = 29433600 := by decide
    have h77 : (-7 : Int) * (-7) = 49 := by decide
    rw [<- Int.mul_assoc 511 (2 * (1 * 240)) (c2 * c3), hm1,
        <- Int.mul_assoc 511 (240 * 240) (c3 * c3), hm2,
        h40_7, h40_80, h7_80, h77]
    omega
  have t1 : 0 <= (40 * c1 + (-7) * c2 + 80 * c3) * (40 * c1 + (-7) * c2 + 80 * c3) := sq_nonneg _
  have t2 : 0 <= 511 * ((1 * c2 - 240 * c3) * (1 * c2 - 240 * c3)) :=
    Int.mul_nonneg (by decide) (sq_nonneg _)
  have t3 : 0 <= 3270400 * (c3 * c3) := Int.mul_nonneg (by decide) (sq_nonneg _)
  have hle : 0 <= 200 * (c1 * c1) - 70 * (c1 * c2) + 800 * (c1 * c3) +
      70 * (c2 * c2) - 30800 * (c2 * c3) + 4088800 * (c3 * c3) := by omega
  refine And.intro hid (And.intro hle ?_)
  constructor
  · intro hq
    have z3 : c3 = 0 := sq_eq_zero c3 (by omega)
    have z2 : c2 = 0 := by have := sq_eq_zero (1 * c2 - 240 * c3) (by omega); omega
    have z1 : c1 = 0 := by have := sq_eq_zero (40 * c1 + (-7) * c2 + 80 * c3) (by omega); omega
    exact ⟨z1, z2, z3⟩
  · rintro ⟨rfl, rfl, rfl⟩; decide

end HodgeRiemann
end HodgeVol2

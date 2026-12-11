import HodgeVol2.AlgHelpers
namespace HodgeVol2
open HodgeVol2.AlgHelpers (intEqB)
namespace K3Lattice

def dotList : List Int -> List Int -> Int
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

def transposeMat : List (List Int) -> List (List Int)
  | [] => []
  | [r] => r.map (fun x => [x])
  | r :: rs => List.zipWith List.cons r (transposeMat rs)

def matMul (A B : List (List Int)) : List (List Int) :=
  let Bt := transposeMat B
  A.map (fun row => Bt.map (dotList row))

def findPivotRow : List (List Int) -> Nat -> Option Nat
  | [], _ => none
  | (x :: _) :: rs, idx => if !intEqB x 0 then some idx else findPivotRow rs (idx + 1)
  | [] :: rs, idx => findPivotRow rs (idx + 1)

def swapHead (M : List (List Int)) (idx : Nat) : List (List Int) :=
  match M with
  | [] => []
  | r0 :: rs =>
    let rec go : Nat -> List (List Int) -> (List Int × List (List Int))
      | _, [] => (r0, [])
      | 0, r :: rest => (r, r0 :: rest)
      | k + 1, r :: rest => let (found, rest') := go k rest; (found, r :: rest')
    let (target, rs') := go (idx - 1) rs
    target :: rs'

def bareissAux : Nat -> List (List Int) -> Int -> Int -> Int
  | 0, _, _, _ => 0
  | _, [], _, sign => sign
  | _, [[x]], _, sign => sign * x
  | fuel + 1, M, prev, sign =>
    match M with
    | [] => sign
    | [[x]] => sign * x
    | (p0 :: _) :: _ =>
      let (M', sgn') :=
        if !intEqB p0 0 then (M, sign)
        else match findPivotRow M 0 with
          | some idx => (swapHead M idx, -sign)
          | none => ([], 0)
      if intEqB sgn' 0 then 0
      else match M' with
        | (piv :: r0tail) :: rs =>
          let nextM := rs.map (fun r =>
            match r with
            | rk :: rtail => List.zipWith (fun aij a0j => (aij * piv - rk * a0j) / prev) rtail r0tail
            | [] => [])
          bareissAux fuel nextM piv sgn'
        | _ => 0
    | _ => 0

def bareissDet (M : List (List Int)) : Int :=
  bareissAux M.length M 1 1

def leadingSub (M : List (List Int)) (k : Nat) : List (List Int) :=
  (M.take k).map (List.take k)

def diagList : List (List Int) -> Nat -> List Int
  | [], _ => []
  | r :: rs, i => (r.getD i 0) :: diagList rs (i + 1)

def e8Mat : List (List Int) := [
    [-2, 1, 0, 0, 0, 0, 0, 0],
    [1, -2, 1, 0, 0, 0, 0, 0],
    [0, 1, -2, 1, 0, 0, 0, 1],
    [0, 0, 1, -2, 1, 0, 0, 0],
    [0, 0, 0, 1, -2, 1, 0, 0],
    [0, 0, 0, 0, 1, -2, 1, 0],
    [0, 0, 0, 0, 0, 1, -2, 0],
    [0, 0, 1, 0, 0, 0, 0, -2]
  ]
def k3Mat : List (List Int) := [
    [-2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, -2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  ]
def pIntK3 : List (List Int) := [
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 3, 4, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [5, 10, 15, 12, 9, 6, 3, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 15, 12, 9, 6, 3, 8, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1]
  ]
def dIntK3 : List (List Int) := [
    [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -42, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -56, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]
  ]

/-- Appendix B Blueprint: Hyperbolic 2x2 congruence identity, signature -16, Rokhlin & Todd index. -/
theorem hyperbolic_congruence_and_rokhlin_index
    (u v : Int) :
    And (4 * (2 * u * u + 2 * u * v) =
           2 * ((2 * u + v) * (2 * u + v)) - 2 * (v * v))
        (And ((3 : Int) - 19 = -16)
             (And ((-16 : Int) % 16 = 0) ((24 : Int) / 12 = 2))) := by
  refine And.intro ?_ (by decide)
  simp only [Int.mul_add, Int.add_mul]
  rw [Int.mul_assoc 2 u (2 * u), Int.mul_left_comm u 2 u,
      Int.mul_comm v (2 * u), Int.mul_assoc 2 u v,
      Int.mul_assoc 2 u u]
  omega

/-- E8(-1) Cartan lattice is symmetric, even (diag = -2), and unimodular with Bareiss det = +1. -/
theorem e8_symmetric_even_and_det_one :
    And (transposeMat e8Mat = e8Mat)
        (And (diagList e8Mat 0 = List.replicate 8 (-2))
             (bareissDet e8Mat = 1)) := by
  decide

/-- All leading principal minors M_k of E8(-1) equal (-1)^k*(k+1) for k=1..7 and M_8 = +1. -/
theorem e8_leading_principal_minors_exact :
    [1, 2, 3, 4, 5, 6, 7, 8].map (fun k => bareissDet (leadingSub e8Mat k)) =
      [-2, 3, -4, 5, -6, 7, -8, 1] := by
  decide

def qE8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Int :=
  -2 * (x0 * x0) - 2 * (x1 * x1) - 2 * (x2 * x2) - 2 * (x3 * x3) -
  2 * (x4 * x4) - 2 * (x5 * x5) - 2 * (x6 * x6) - 2 * (x7 * x7) +
  2 * (x0 * x1) + 2 * (x1 * x2) + 2 * (x2 * x3) + 2 * (x3 * x4) +
  2 * (x4 * x5) + 2 * (x5 * x6) + 2 * (x2 * x7)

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

private theorem c_sq2 (k a b x y ka2 k2ab kb2 : Int)
    (h1 : k * (a * a) = ka2) (h2 : k * (2 * (a * b)) = k2ab) (h3 : k * (b * b) = kb2) :
    k * ((a * x - b * y) * (a * x - b * y)) =
    ka2 * (x * x) - k2ab * (x * y) + kb2 * (y * y) := by
  have hsq : (a * x - b * y) * (a * x - b * y) =
      (a * a) * (x * x) - 2 * (a * b) * (x * y) + (b * b) * (y * y) := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [prod4 a x a x, prod4 a x b y, prod4 b y a x, prod4 b y b y,
        Int.mul_comm y x, Int.mul_comm b a, Int.mul_assoc 2 (a * b) (x * y)]
    omega
  rw [hsq]
  simp only [Int.mul_add, Int.mul_sub]
  rw [<- Int.mul_assoc k (a * a) (x * x), h1,
      <- Int.mul_assoc k (2 * (a * b)) (x * y), h2,
      <- Int.mul_assoc k (b * b) (y * y), h3]

private theorem c_sq3 (k a b c x y z ka2 kb2 kc2 k2ab k2ac k2bc : Int)
    (h1 : k * (a * a) = ka2) (h2 : k * (b * b) = kb2) (h3 : k * (c * c) = kc2)
    (h4 : k * (2 * (a * b)) = k2ab) (h5 : k * (2 * (a * c)) = k2ac) (h6 : k * (2 * (b * c)) = k2bc) :
    k * ((a * x - b * y - c * z) * (a * x - b * y - c * z)) =
    ka2 * (x * x) + kb2 * (y * y) + kc2 * (z * z) -
    k2ab * (x * y) - k2ac * (x * z) + k2bc * (y * z) := by
  have hsq : (a * x - b * y - c * z) * (a * x - b * y - c * z) =
      (a * a) * (x * x) + (b * b) * (y * y) + (c * c) * (z * z) -
      2 * (a * b) * (x * y) - 2 * (a * c) * (x * z) + 2 * (b * c) * (y * z) := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [prod4 a x a x, prod4 b y b y, prod4 c z c z,
        prod4 a x b y, prod4 b y a x, prod4 a x c z, prod4 c z a x,
        prod4 b y c z, prod4 c z b y,
        Int.mul_comm y x, Int.mul_comm z x, Int.mul_comm z y,
        Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b,
        Int.mul_assoc 2 (a * b) (x * y), Int.mul_assoc 2 (a * c) (x * z), Int.mul_assoc 2 (b * c) (y * z)]
    omega
  rw [hsq]
  simp only [Int.mul_add, Int.mul_sub]
  rw [<- Int.mul_assoc k (a * a) (x * x), h1,
      <- Int.mul_assoc k (b * b) (y * y), h2,
      <- Int.mul_assoc k (c * c) (z * z), h3,
      <- Int.mul_assoc k (2 * (a * b)) (x * y), h4,
      <- Int.mul_assoc k (2 * (a * c)) (x * z), h5,
      <- Int.mul_assoc k (2 * (b * c)) (y * z), h6]

/-- Universal 840-scaled sum-of-squares identity proving E8(-1) is strictly negative definite over Z^8. -/
theorem e8_negative_definite_all_vec
    (x0 x1 x2 x3 x4 x5 x6 x7 : Int) :
    let l0 := 2 * x0 - 1 * x1
    let l1 := 3 * x1 - 2 * x2
    let l2 := 4 * x2 - 3 * x3 - 3 * x7
    let l3 := 5 * x3 - 4 * x4 - 3 * x7
    let l4 := 6 * x4 - 5 * x5 - 3 * x7
    let l5 := 7 * x5 - 6 * x6 - 3 * x7
    let l6 := 8 * x6 - 3 * x7
    And (840 * (-qE8 x0 x1 x2 x3 x4 x5 x6 x7) =
         420 * (l0 * l0) + 140 * (l1 * l1) + 70 * (l2 * l2) + 42 * (l3 * l3) +
         28 * (l4 * l4) + 20 * (l5 * l5) + 15 * (l6 * l6) + 105 * (x7 * x7))
        (And (qE8 x0 x1 x2 x3 x4 x5 x6 x7 <= 0)
             (qE8 x0 x1 x2 x3 x4 x5 x6 x7 = 0 <->
              x0 = 0 /\ x1 = 0 /\ x2 = 0 /\ x3 = 0 /\ x4 = 0 /\ x5 = 0 /\ x6 = 0 /\ x7 = 0)) := by
  dsimp only
  have e0 := c_sq2 420 2 1 x0 x1 1680 1680 420 (by decide) (by decide) (by decide)
  have e1 := c_sq2 140 3 2 x1 x2 1260 1680 560 (by decide) (by decide) (by decide)
  have e2 := c_sq3 70 4 3 3 x2 x3 x7 1120 630 630 1680 1680 1260 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 := c_sq3 42 5 4 3 x3 x4 x7 1050 672 378 1680 1260 1008 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e4 := c_sq3 28 6 5 3 x4 x5 x7 1008 700 252 1680 1008 840 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e5 := c_sq3 20 7 6 3 x5 x6 x7 980 720 180 1680 840 720 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e6 := c_sq2 15 8 3 x6 x7 960 720 135 (by decide) (by decide) (by decide)
  have hid : 840 * (-qE8 x0 x1 x2 x3 x4 x5 x6 x7) =
      420 * ((2 * x0 - 1 * x1) * (2 * x0 - 1 * x1)) +
      140 * ((3 * x1 - 2 * x2) * (3 * x1 - 2 * x2)) +
      70 * ((4 * x2 - 3 * x3 - 3 * x7) * (4 * x2 - 3 * x3 - 3 * x7)) +
      42 * ((5 * x3 - 4 * x4 - 3 * x7) * (5 * x3 - 4 * x4 - 3 * x7)) +
      28 * ((6 * x4 - 5 * x5 - 3 * x7) * (6 * x4 - 5 * x5 - 3 * x7)) +
      20 * ((7 * x5 - 6 * x6 - 3 * x7) * (7 * x5 - 6 * x6 - 3 * x7)) +
      15 * ((8 * x6 - 3 * x7) * (8 * x6 - 3 * x7)) + 105 * (x7 * x7) := by
    rw [e0, e1, e2, e3, e4, e5, e6]
    dsimp [qE8]
    omega
  have t0 : 0 <= 420 * ((2 * x0 - 1 * x1) * (2 * x0 - 1 * x1)) := Int.mul_nonneg (by decide) (sq_nonneg _)
  have t1 : 0 <= 140 * ((3 * x1 - 2 * x2) * (3 * x1 - 2 * x2)) := Int.mul_nonneg (by decide) (sq_nonneg _)
  have t2 : 0 <= 70 * ((4 * x2 - 3 * x3 - 3 * x7) * (4 * x2 - 3 * x3 - 3 * x7)) := Int.mul_nonneg (by decide) (sq_nonneg _)
  have t3 : 0 <= 42 * ((5 * x3 - 4 * x4 - 3 * x7) * (5 * x3 - 4 * x4 - 3 * x7)) := Int.mul_nonneg (by decide) (sq_nonneg _)
  have t4 : 0 <= 28 * ((6 * x4 - 5 * x5 - 3 * x7) * (6 * x4 - 5 * x5 - 3 * x7)) := Int.mul_nonneg (by decide) (sq_nonneg _)
  have t5 : 0 <= 20 * ((7 * x5 - 6 * x6 - 3 * x7) * (7 * x5 - 6 * x6 - 3 * x7)) := Int.mul_nonneg (by decide) (sq_nonneg _)
  have t6 : 0 <= 15 * ((8 * x6 - 3 * x7) * (8 * x6 - 3 * x7)) := Int.mul_nonneg (by decide) (sq_nonneg _)
  have t7 : 0 <= 105 * (x7 * x7) := Int.mul_nonneg (by decide) (sq_nonneg _)
  have hle : qE8 x0 x1 x2 x3 x4 x5 x6 x7 <= 0 := by omega
  refine And.intro hid (And.intro hle ?_)
  constructor
  · intro hq
    have z7 : x7 = 0 := sq_eq_zero x7 (by omega)
    have z6 : x6 = 0 := by have := sq_eq_zero (8 * x6 - 3 * x7) (by omega); omega
    have z5 : x5 = 0 := by have := sq_eq_zero (7 * x5 - 6 * x6 - 3 * x7) (by omega); omega
    have z4 : x4 = 0 := by have := sq_eq_zero (6 * x4 - 5 * x5 - 3 * x7) (by omega); omega
    have z3 : x3 = 0 := by have := sq_eq_zero (5 * x3 - 4 * x4 - 3 * x7) (by omega); omega
    have z2 : x2 = 0 := by have := sq_eq_zero (4 * x2 - 3 * x3 - 3 * x7) (by omega); omega
    have z1 : x1 = 0 := by have := sq_eq_zero (3 * x1 - 2 * x2) (by omega); omega
    have z0 : x0 = 0 := by have := sq_eq_zero (2 * x0 - 1 * x1) (by omega); omega
    exact ⟨z0, z1, z2, z3, z4, z5, z6, z7⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide

/-- Full rank-22 K3 lattice L_K3 = E8(-1)^2 + U^3 is symmetric, even, and unimodular (det = -1). -/
theorem k3_lattice_symmetric_even_and_unimodular :
    And (transposeMat k3Mat = k3Mat)
        (And ((diagList k3Mat 0).all (fun d => intEqB (d % 2) 0) = true)
             (bareissDet k3Mat = -1)) := by
  decide

/-- Cleared-denominator 22x22 congruence P_int * L_K3 * P_int^T = D_int and det(P_int) = 13005619200 != 0. -/
theorem k3_cleared_congruence_and_det_p :
    And (matMul (matMul pIntK3 k3Mat) (transposeMat pIntK3) = dIntK3)
        (And (bareissDet pIntK3 = 13005619200)
             (bareissDet dIntK3 = -169146130775408640000)) := by
  decide

/-- Sylvester signature (b+=3, b-=19), Hirzebruch sigma=-16, Rokhlin mod-16, and Todd index 2. -/
theorem k3_signature_rokhlin_noether_parity :
    let d := diagList dIntK3 0
    let bPlus := d.foldl (fun acc x => if x > 0 then acc + 1 else acc) (0 : Int)
    let bMinus := d.foldl (fun acc x => if x < 0 then acc + 1 else acc) (0 : Int)
    And (bPlus = 3 /\ bMinus = 19 /\ bPlus - bMinus = -16)
        (And ((-16 : Int) % 16 = 0) ((24 : Int) / 12 = 2)) := by
  decide

/-- Universal definite subspace forms on K3: 16D negative E8(-1)^2, 3D positive U^3+, 3D negative U^3-. -/
theorem k3_universal_definite_subspaces_inertia
    (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 u1 u2 u3 w1 w2 w3 : Int) :
    let qPos := 2 * (u1 * u1) + 2 * (u2 * u2) + 2 * (u3 * u3)
    let qNegU := -(2 * (w1 * w1) + 2 * (w2 * w2) + 2 * (w3 * w3))
    And (qE8 x0 x1 x2 x3 x4 x5 x6 x7 + qE8 y0 y1 y2 y3 y4 y5 y6 y7 <= 0)
        (And (0 <= qPos /\ (qPos = 0 <-> u1 = 0 /\ u2 = 0 /\ u3 = 0))
             (qNegU <= 0 /\ (qNegU = 0 <-> w1 = 0 /\ w2 = 0 /\ w3 = 0))) := by
  dsimp only
  have hx := (e8_negative_definite_all_vec x0 x1 x2 x3 x4 x5 x6 x7).2.1
  have hy := (e8_negative_definite_all_vec y0 y1 y2 y3 y4 y5 y6 y7).2.1
  have su1 := sq_nonneg u1; have su2 := sq_nonneg u2; have su3 := sq_nonneg u3
  have sw1 := sq_nonneg w1; have sw2 := sq_nonneg w2; have sw3 := sq_nonneg w3
  refine And.intro (by omega) (And.intro (And.intro (by omega) ?_) (And.intro (by omega) ?_))
  · constructor
    · intro h
      have zu1 : u1 = 0 := sq_eq_zero _ (by omega)
      have zu2 : u2 = 0 := sq_eq_zero _ (by omega)
      have zu3 : u3 = 0 := sq_eq_zero _ (by omega)
      exact ⟨zu1, zu2, zu3⟩
    · rintro ⟨rfl, rfl, rfl⟩; decide
  · constructor
    · intro h
      have zw1 : w1 = 0 := sq_eq_zero _ (by omega)
      have zw2 : w2 = 0 := sq_eq_zero _ (by omega)
      have zw3 : w3 = 0 := sq_eq_zero _ (by omega)
      exact ⟨zw1, zw2, zw3⟩
    · rintro ⟨rfl, rfl, rfl⟩; decide

end K3Lattice
end HodgeVol2

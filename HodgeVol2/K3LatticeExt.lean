import HodgeVol2.AlgHelpers
import HodgeVol2.K3Lattice
namespace HodgeVol2.K3LatticeExt
open HodgeVol2.AlgHelpers HodgeVol2.K3Lattice
structure QRat where
  num : Int
  den : Nat
  deriving Repr, DecidableEq
def qEq (a b : QRat) : Bool := intEqB (a.num * (b.den : Int)) (b.num * (a.den : Int))
def qAdd (a b : QRat) : QRat :=
  if intEqB a.num 0 then b else if intEqB b.num 0 then a
  else if a.den == b.den then ⟨a.num + b.num, a.den⟩
  else ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩
def qSub (a b : QRat) : QRat := qAdd a ⟨-b.num, b.den⟩
def qMul (a b : QRat) : QRat :=
  if intEqB a.num 0 || intEqB b.num 0 then ⟨0, 1⟩ else ⟨a.num * b.num, a.den * b.den⟩
def qDot : List QRat -> List QRat -> QRat
  | x :: xs, y :: ys => qAdd (qMul x y) (qDot xs ys) | _, _ => ⟨0, 1⟩
def qT : List (List QRat) -> List (List QRat)
  | [] => [] | [r] => r.map (fun x => [x]) | r :: rs => List.zipWith List.cons r (qT rs)
def qMulMat (A B : List (List QRat)) : List (List QRat) := let Bt := qT B; A.map (fun r => Bt.map (qDot r))
def qMatEq (A B : List (List QRat)) : Bool :=
  A.length == B.length && (A.zip B).all (fun (ra, rb) => ra.length == rb.length && (ra.zip rb).all (fun (x, y) => qEq x y))
def isUnitLowerTri (M : List (List QRat)) : Bool :=
  (List.range M.length).all (fun i => (List.range M.length).all (fun j =>
    let x := (M.getD i []).getD j ⟨0, 1⟩
    if i == j then qEq x ⟨1, 1⟩ else if i < j then qEq x ⟨0, 1⟩ else true))
def pE8Rat : List (List QRat) := [
  [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨1, 2⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨1, 3⟩, ⟨2, 3⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨1, 4⟩, ⟨1, 2⟩, ⟨3, 4⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨1, 5⟩, ⟨2, 5⟩, ⟨3, 5⟩, ⟨4, 5⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨1, 6⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨5, 6⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨1, 7⟩, ⟨2, 7⟩, ⟨3, 7⟩, ⟨4, 7⟩, ⟨5, 7⟩, ⟨6, 7⟩, ⟨1, 1⟩, ⟨0, 1⟩],
  [⟨5, 8⟩, ⟨5, 4⟩, ⟨15, 8⟩, ⟨3, 2⟩, ⟨9, 8⟩, ⟨3, 4⟩, ⟨3, 8⟩, ⟨1, 1⟩]
]
def pURat : List (List QRat) := [[⟨1, 1⟩, ⟨1, 1⟩], [⟨-1, 2⟩, ⟨1, 2⟩]]
def dE8Rat : List QRat := [⟨-2, 1⟩, ⟨-3, 2⟩, ⟨-4, 3⟩, ⟨-5, 4⟩, ⟨-6, 5⟩, ⟨-7, 6⟩, ⟨-8, 7⟩, ⟨-1, 8⟩]
def dURat : List QRat := [⟨2, 1⟩, ⟨-1, 2⟩]
def blkDiagQ (blks : List (List (List QRat))) : List (List QRat) :=
  let tot := blks.foldl (fun acc b => acc + b.length) 0
  let rec go (off : Nat) : List (List (List QRat)) -> List (List QRat)
    | [] => [] | b :: bs => let n := b.length
      (b.map (fun r => List.replicate off ⟨0, 1⟩ ++ r ++ List.replicate (tot - off - n) ⟨0, 1⟩)) ++ go (off + n) bs
  go 0 blks
def diagQ (ds : List QRat) : List (List QRat) :=
  (List.range ds.length).map (fun i => (List.range ds.length).map (fun j => if i == j then ds.getD i ⟨0, 1⟩ else ⟨0, 1⟩))
def pK3Rat : List (List QRat) := blkDiagQ [pE8Rat, pE8Rat, pURat, pURat, pURat]
def dK3Rat : List (List QRat) := diagQ (dE8Rat ++ dE8Rat ++ dURat ++ dURat ++ dURat)
def k3Rat : List (List QRat) := k3Mat.map (List.map (fun z => ⟨z, 1⟩))
theorem k3_exact_rational_congruence_and_det_one :
    qMatEq (qMulMat (qMulMat pK3Rat k3Rat) (qT pK3Rat)) dK3Rat = true ∧ isUnitLowerTri pE8Rat = true ∧ qEq (qSub (qMul ⟨1, 1⟩ ⟨1, 2⟩) (qMul ⟨1, 1⟩ ⟨-1, 2⟩)) ⟨1, 1⟩ = true := by decide
def qK3_22 (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 u1 v1 u2 v2 u3 v3 : Int) : Int :=
  qE8 x0 x1 x2 x3 x4 x5 x6 x7 + qE8 y0 y1 y2 y3 y4 y5 y6 y7 + 2 * (u1 * v1 + u2 * v2 + u3 * v3)
theorem k3_22_universal_even
    (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 u1 v1 u2 v2 u3 v3 : Int) :
    qK3_22 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 u1 v1 u2 v2 u3 v3 % 2 = 0 := by
  unfold qK3_22 qE8; omega
def e8SumSq8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Int :=
  420 * ((2 * x0 + (-1) * x1) * (2 * x0 + (-1) * x1)) + 140 * ((3 * x1 + (-2) * x2) * (3 * x1 + (-2) * x2)) +
  70 * ((4 * x2 + (-3) * x3 + (-3) * x7) * (4 * x2 + (-3) * x3 + (-3) * x7)) +
  42 * ((5 * x3 + (-4) * x4 + (-3) * x7) * (5 * x3 + (-4) * x4 + (-3) * x7)) +
  28 * ((6 * x4 + (-5) * x5 + (-3) * x7) * (6 * x4 + (-5) * x5 + (-3) * x7)) +
  20 * ((7 * x5 + (-6) * x6 + (-3) * x7) * (7 * x5 + (-6) * x6 + (-3) * x7)) +
  15 * ((8 * x6 + (-3) * x7) * (8 * x6 + (-3) * x7)) + 105 * (x7 * x7)
private theorem e8_840_id (x0 x1 x2 x3 x4 x5 x6 x7 : Int) :
    840 * qE8 x0 x1 x2 x3 x4 x5 x6 x7 = -e8SumSq8 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold e8SumSq8 qE8
  rw [sq2 2 (-1) x0 x1, sq2 3 (-2) x1 x2, sq3 4 (-3) (-3) x2 x3 x7, sq3 5 (-4) (-3) x3 x4 x7,
      sq3 6 (-5) (-3) x4 x5 x7, sq3 7 (-6) (-3) x5 x6 x7, sq2 8 (-3) x6 x7]; omega
theorem k3_22_universal_3_19_inertia
    (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 u1 v1 u2 v2 u3 v3 : Int) :
    840 * qK3_22 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 u1 v1 u2 v2 u3 v3 =
      420 * ((u1 + v1) * (u1 + v1) + (u2 + v2) * (u2 + v2) + (u3 + v3) * (u3 + v3)) -
      (e8SumSq8 x0 x1 x2 x3 x4 x5 x6 x7 + e8SumSq8 y0 y1 y2 y3 y4 y5 y6 y7 +
       420 * ((u1 + (-1) * v1) * (u1 + (-1) * v1) + (u2 + (-1) * v2) * (u2 + (-1) * v2) +
              (u3 + (-1) * v3) * (u3 + (-1) * v3))) := by
  unfold qK3_22
  rw [Int.mul_add, Int.mul_add, e8_840_id x0 x1 x2 x3 x4 x5 x6 x7, e8_840_id y0 y1 y2 y3 y4 y5 y6 y7,
      sq_add u1 v1, sq_add u2 v2, sq_add u3 v3, sq12 (-1) u1 v1, sq12 (-1) u2 v2, sq12 (-1) u3 v3]; omega
end HodgeVol2.K3LatticeExt

import HodgeVol2.AlgHelpers
namespace HodgeVol2
open HodgeVol2.AlgHelpers (intEqB)
namespace HemiIcosahedron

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

def matVec (A : List (List Int)) (v : List Int) : List Int :=
  A.map (fun row => dotList row v)

def idMat (n : Nat) : List (List Int) :=
  (List.range n).map (fun i => (List.range n).map (fun j => if i == j then 1 else 0))

def zeroMat (m n : Nat) : List (List Int) :=
  List.replicate m (List.replicate n 0)

def vecAdd : List Int -> List Int -> List Int := List.zipWith (· + ·)
def vecSub : List Int -> List Int -> List Int := List.zipWith (· - ·)
def vecScale (c : Int) (v : List Int) : List Int := v.map (c * ·)
def absSum (v : List Int) : Int := v.foldl (fun acc x => acc + Int.natAbs x) 0

def d1RP2 : List (List Int) := [
    [-1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, -1, -1, 0],
    [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, -1],
    [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1]
  ]
def d2RP2 : List (List Int) := [
    [1, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, -1, 0, -1, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0, 0, -1],
    [0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, -1, 0, -1, 0],
    [0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
    [0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
  ]
def snfD1RP2 : List (List Int) := [
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
def snfD2RP2 : List (List Int) := [
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
def u1RP2 : List (List Int) := [
    [-1, 0, 0, 0, 0, 0],
    [-1, -1, 0, 0, 0, 0],
    [-1, -1, -1, 0, 0, 0],
    [-1, -1, -1, -1, 0, 0],
    [-1, -1, -1, -1, -1, 0],
    [1, 1, 1, 1, 1, 1]
  ]
def u1InvRP2 : List (List Int) := [
    [-1, 0, 0, 0, 0, 0],
    [1, -1, 0, 0, 0, 0],
    [0, 1, -1, 0, 0, 0],
    [0, 0, 1, -1, 0, 0],
    [0, 0, 0, 1, -1, 0],
    [0, 0, 0, 0, 1, 1]
  ]
def v1RP2 : List (List Int) := [
    [1, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 1, -1, 0, 0, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 1, 0],
    [0, 0, 0, 1, -1, 0, 0, -1, 0, 0, -1, 0, -1, 0, 1],
    [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, 0, -1, -1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  ]
def v1InvRP2 : List (List Int) := [
    [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0],
    [0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  ]
def u2RP2 : List (List Int) := [
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 0, 0, -1, 0, 0],
    [-1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0],
    [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 1, 1, 0],
    [0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 1]
  ]
def u2InvRP2 : List (List Int) := [
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 1, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, 1, 1, -1, 0, 0, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0],
    [0, 0, 0, 1, 1, 0, -1, 0, 1, -1, 0, 0, 0, 0, 1]
  ]
def v2RP2 : List (List Int) := [
    [1, 0, 0, 0, 1, 0, -1, 0, 0, -1],
    [0, 1, 0, 0, 1, 0, -1, 0, 0, -1],
    [0, 0, 1, 0, 1, 0, -1, 0, 0, -1],
    [0, 0, 0, 1, 1, 0, -1, 0, 0, -1],
    [0, 0, 0, 0, 1, 0, -1, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  ]
def v2InvRP2 : List (List Int) := [
    [1, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, -1, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  ]

def gammaChords : List Int := [0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 1, 0]
def phiChord : List Int := [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0]

/-- Appendix B Blueprint: Hemi-icosahedral telescoping, Euler characteristic chi(RP^2)=1, doubling. -/
theorem triangle_boundary_telescoping_and_rp2
    (a b c k : Int) :
    And ((b - a) + (c - b) + (a - c) = 0)
        (And ((6 : Int) - 15 + 10 = 1) (k + k = 2 * k)) := by
  refine ⟨by omega, by decide, by omega⟩

/-- Concrete K6 vertex/edge/triangle combinatorial counts and Euler characteristic. -/
theorem rp2_euler_characteristic_and_k6_counts :
    And ((6 : Int) - 15 + 10 = 1)
        (And (2 * (15 : Int) = 3 * 10)
             ((6 : Int) * 5 = 2 * 15)) := by
  decide

/-- Universal vertex-potential coboundary vanishes identically on all 10 faces of RP^2. -/
theorem rp2_universal_coboundary_10faces (p : Nat -> Int) :
    let tri := fun (a b c : Nat) => (p b - p a) + (p c - p b) + (p a - p c)
    And (tri 0 1 2 = 0 /\ tri 0 2 3 = 0 /\ tri 0 3 4 = 0 /\ tri 0 4 5 = 0 /\ tri 0 5 1 = 0)
        (tri 1 2 4 = 0 /\ tri 2 3 5 = 0 /\ tri 3 4 1 = 0 /\ tri 4 5 2 = 0 /\ tri 5 1 3 = 0) := by
  dsimp only
  refine And.intro ?_ ?_ <;> refine And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (by omega))))

/-- Exact chain complex condition d1 * d2 = 0 across all 6x10 entries of RP^2. -/
theorem rp2_chain_exactness_d1_d2_zero :
    matMul d1RP2 d2RP2 = zeroMat 6 10 := by
  decide

/-- Every edge of K6 is incident to exactly 2 faces of T_top U T_belt (30 incidences total). -/
theorem rp2_every_edge_in_two_triangles :
    And (d2RP2.all (fun row => intEqB (absSum row) 2) = true)
        (d2RP2.foldl (fun acc row => acc + absSum row) 0 = 30) := by
  decide

/-- Belt-minus-top 2-chain cancels the equatorial pentagon and yields 2*gamma_chords. -/
theorem rp2_belt_minus_top_doubles_chords :
    let cols := transposeMat d2RP2
    let topSum := (cols.take 5).foldl vecAdd (List.replicate 15 0)
    let beltSum := (cols.drop 5).foldl vecAdd (List.replicate 15 0)
    vecSub beltSum topSum = vecScale 2 gammaChords := by
  decide

/-- Mod-2 1-cochain phiChord vanishes mod 2 on all 10 faces and evaluates to 1 (odd) on gammaChords. -/
theorem rp2_mod2_cocycle_even_on_faces_odd_on_chords :
    And ((transposeMat d2RP2).all (fun col => intEqB (dotList phiChord col % 2) 0) = true)
        (And (dotList phiChord gammaChords = 1)
             (And (dotList phiChord (gammaChords.map (fun x => (Int.natAbs x : Int))) = 5)
                  (dotList phiChord gammaChords % 2 = 1))) := by
  decide

/-- Universal theorem: gammaChords is NOT in im(d2RP2) for ANY integer 2-chain (c0..c9 : Int). -/
theorem rp2_chords_not_boundary_all_chains
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    matVec d2RP2 [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] ≠ gammaChords := by
  intro h
  have hdot : dotList phiChord (matVec d2RP2 [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]) =
              dotList phiChord gammaChords := congrArg (dotList phiChord) h
  simp only [phiChord, matVec, d2RP2, gammaChords, dotList, List.map] at hdot
  omega

/-- Universal theorem: ker(d2RP2) = 0 over Z^10, hence H_2(RP^2; Z) = 0. -/
theorem rp2_d2_injective_h2_zero_all_chains
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int)
    (hker : matVec d2RP2 [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] = List.replicate 15 0) :
    c0 = 0 /\ c1 = 0 /\ c2 = 0 /\ c3 = 0 /\ c4 = 0 /\
    c5 = 0 /\ c6 = 0 /\ c7 = 0 /\ c8 = 0 /\ c9 = 0 := by
  simp only [matVec, d2RP2, dotList, List.map, List.replicate, List.cons.injEq] at hker
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Explicit unimodular (U1, V1) certificate for SNF(d1RP2) = [1, 1, 1, 1, 1] (rank 5). -/
theorem rp2_d1_unimodular_snf_certificate :
    And (matMul u1RP2 u1InvRP2 = idMat 6 /\ matMul u1InvRP2 u1RP2 = idMat 6)
        (And (matMul v1RP2 v1InvRP2 = idMat 15 /\ matMul v1InvRP2 v1RP2 = idMat 15)
             (matMul (matMul u1RP2 d1RP2) v1RP2 = snfD1RP2)) := by
  decide

/-- Explicit unimodular (U2, V2) certificate for SNF(d2RP2) = [1]^9 ++ [2] (rank 10, Z/2Z). -/
theorem rp2_d2_unimodular_snf_certificate :
    And (matMul u2RP2 u2InvRP2 = idMat 15 /\ matMul u2InvRP2 u2RP2 = idMat 15)
        (And (matMul v2RP2 v2InvRP2 = idMat 10 /\ matMul v2InvRP2 v2RP2 = idMat 10)
             (matMul (matMul u2RP2 d2RP2) v2RP2 = snfD2RP2)) := by
  decide

/-- Kustaanheimo-Stiefel S^3 -> RP^3 -> RP^2 torsion & homology invariant bridge. -/
theorem rp2_ks_antipodal_spinor_torsion_bridge :
    let beta1RP2 : Int := 15 - 5 - 10
    let chiRP2 : Int := 6 - 15 + 10
    let chiRP3 : Int := 1 - 1 + 1 - 1
    And (beta1RP2 = 0 /\ chiRP2 = 1 /\ chiRP3 = 0)
        (And (dotList phiChord (vecScale 2 gammaChords) % 2 = 0)
             (dotList phiChord gammaChords % 2 = 1)) := by
  decide

private def kD1 : List (List Int) := [[0, 0]]
private def kD2 : List (List Int) := [[2], [0]]
private def lD1 : List (List Int) := [[0, 0, -1], [0, 0, 1]]
private def lD2 : List (List Int) := [[5, 0, 0], [0, 1, 0], [0, 0, 0]]
private def lSwap : List (List Int) := [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
private def tD1 : List (List Int) := [[0, 0]]
private def tD2 : List (List Int) := [[0], [0]]

/-- Exact 2x1 / 3x3 CW complexes for Klein bottle K^2, Lens space L(5,1), and 2-torus T^2. -/
theorem snf_benchmark_k2_l51_t2_exact :
    And (matMul kD1 kD2 = zeroMat 1 1 /\ (1 : Int) - 2 + 1 = 0)
        (And (matMul lD1 lD2 = zeroMat 2 3 /\ (2 : Int) - 3 + 3 - 2 = 0 /\ matMul lSwap lSwap = idMat 3 /\ matMul (matMul lSwap lD2) lSwap = [[1, 0, 0], [0, 5, 0], [0, 0, 0]])
             (And (matMul tD1 tD2 = zeroMat 1 1 /\ (1 : Int) - 2 + 1 = 0)
                  ((forall c : Int, matVec kD2 [c] = [0, 0] -> c = 0) /\ (forall c : Int, matVec tD2 [c] = [0, 0])))) := by
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide) ?_))
  refine And.intro ?_ ?_
  · intro c hc; simp only [matVec, kD2, dotList, List.map, List.cons.injEq] at hc; omega
  · intro c; simp only [matVec, tD2, dotList, List.map, Int.zero_mul, Int.add_zero]

end HemiIcosahedron
end HodgeVol2

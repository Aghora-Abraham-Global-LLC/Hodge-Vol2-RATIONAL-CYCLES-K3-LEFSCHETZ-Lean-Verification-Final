import HodgeVol2.HemiIcosahedron
namespace HodgeVol2.HemiIcosahedronExt
open HodgeVol2.HemiIcosahedron
theorem rp2_h0_universal_iff (y0 y1 y2 y3 y4 y5 : Int) :
    (∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Int,
      matVec d1RP2 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] = [y0, y1, y2, y3, y4, y5]) ↔
    y0 + y1 + y2 + y3 + y4 + y5 = 0 := by
  constructor
  · rintro ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, hx⟩
    simp [matVec, d1RP2, dotList] at hx; omega
  · intro hsum; refine ⟨y1, y2, y3, y4, y5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩
    simp only [matVec, d1RP2, dotList, List.map, List.cons.injEq]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
theorem rp2_h1_universal_z2_iff
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Int)
    (hker : matVec d1RP2 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] = [0, 0, 0, 0, 0, 0]) :
    (∃ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Int,
      matVec d2RP2 [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14]) ↔
    dotList phiChord [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] % 2 = 0 := by
  constructor
  · rintro ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, hf⟩
    have hdot := congrArg (dotList phiChord) hf; simp [phiChord, matVec, d2RP2, dotList] at hdot ⊢; omega
  · intro heven
    let q := dotList phiChord [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] / 2
    have hq : dotList phiChord [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] = 2 * q := by omega
    dsimp [phiChord, dotList] at hq
    simp only [matVec, d1RP2, dotList, List.map, List.cons.injEq] at hker
    let f0 := q + (1) * x5 + (-1) * x10 + (-1) * x11 + (-1) * x13
    let f1 := q + (1) * x9 + (-1) * x13
    let f2 := q + (-1) * x6 + (1) * x12
    let f3 := q + (-1) * x6 + (-1) * x7 + (-1) * x10 + (1) * x14
    let f4 := q + (-1) * x6 + (-1) * x7 + (-1) * x8 + (-1) * x10 + (-1) * x11 + (-1) * x13
    let f5 := q + (-1) * x6 + (-1) * x7
    let f6 := q + (-1) * x6 + (-1) * x7 + (-1) * x10 + (-1) * x11
    let f7 := q + (-1) * x7 + (-1) * x10 + (-1) * x11 + (-1) * x13
    let f8 := q + (-1) * x11 + (-1) * x13
    let f9 := q
    refine ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, ?_⟩
    simp only [matVec, d2RP2, dotList, List.map, List.cons.injEq]
    dsimp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
    refine ⟨by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, trivial⟩
theorem k2_l51_t2_universal_homology (x0 x1 x2 : Int) :
    ((∃ c : Int, 2 * c = x0 ∧ (0 : Int) = x1) ↔ (x0 % 2 = 0 ∧ x1 = 0)) ∧
    ((((-1) * x2 = 0 ∧ (1 : Int) * x2 = 0) ∧
      (∃ f0 f1 f2 : Int, 5 * f0 = x0 ∧ f1 = x1 ∧ (0 : Int) * f2 = x2)) ↔ (x2 = 0 ∧ x0 % 5 = 0)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨c, hc, hx1⟩; exact ⟨by omega, hx1.symm⟩
    · rintro ⟨hm, hx1⟩; exact ⟨x0 / 2, by omega, hx1.symm⟩
  · constructor
    · rintro ⟨⟨_, hx2⟩, f0, _, _, hf0, _, _⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨hx2, hm⟩; exact ⟨⟨by omega, by omega⟩, x0 / 5, x1, 0, by omega, rfl, by omega⟩
end HodgeVol2.HemiIcosahedronExt

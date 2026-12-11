import HodgeVol2.AlgHelpers
import HodgeVol2.HodgeRiemann

namespace HodgeVol2.HodgeRiemannExt

open HodgeVol2.AlgHelpers
open HodgeVol2.HodgeRiemann

def q2Form (a b c d e f : Int) : Int :=
  2 * (a * f - b * e + c * d)

def gSatForm (x y z : Int) : Int :=
  8 * (x * x) + 70 * (y * y) + 4088800 * (z * z) +
  14 * (x * y) - 6000 * (x * z) - 30800 * (y * z)

theorem q2_signature_3_3_all (a b c d e f : Int) :
    2 * q2Form a b c d e f =
      (a + f) * (a + f) - (a + (-1) * f) * (a + (-1) * f) +
      (c + d) * (c + d) - (c + (-1) * d) * (c + (-1) * d) +
      (b + (-1) * e) * (b + (-1) * e) - (b + e) * (b + e) := by
  rw [sq_add a f, sq12 (-1) a f, sq_add c d, sq12 (-1) c d, sq12 (-1) b e, sq_add b e]
  unfold q2Form
  omega

theorem primitive_p2_signature_2_3_all (a b c d e f : Int) (hprim : a + f = 0) :
    2 * q2Form a b c d e f =
      (c + d) * (c + d) + (b + (-1) * e) * (b + (-1) * e) -
      (4 * (a * a) + (c + (-1) * d) * (c + (-1) * d) + (b + e) * (b + e)) := by
  have h := q2_signature_3_3_all a b c d e f
  have hf : f = -a := by omega
  subst hf
  have h1 : (a + -a) * (a + -a) = 0 := by rw [show a + -a = 0 from by omega]; decide
  have h2 : (a + (-1) * -a) * (a + (-1) * -a) = 4 * (a * a) := by
    rw [show a + (-1) * -a = 2 * a from by omega, mul4 2 a 2 a]; omega
  rw [h1, h2] at h
  omega

theorem lefschetz_orthogonal_split_all (a _b _c _d _e f : Int) :
    let k := a + f
    2 * a - k = -(2 * f - k) := by
  dsimp only; omega

private theorem lin1_mul_lin3 (k a b c x y z : Int) :
    (k * z) * (a * x + b * y + c * z) =
      (k * a) * (x * z) + (k * b) * (y * z) + (k * c) * (z * z) := by
  simp only [Int.mul_add]
  rw [mul4_comm k z a x, mul4_comm k z b y, mul4 k z c z]

private theorem lin2_mul_lin2 (a b c d x y z : Int) :
    (a * x + b * y) * (c * y + d * z) =
      (a * c) * (x * y) + (a * d) * (x * z) + (b * c) * (y * y) + (b * d) * (y * z) := by
  simp only [Int.add_mul, Int.mul_add]
  rw [mul4 a x c y, mul4 a x d z, mul4 b y c y, mul4 b y d z]
  omega

private theorem q2_split_kahler_sat (q x y z : Int) :
    q2Form (q + 2 * x) (400 * z) (x + 5 * y) (-7 * y + 2200 * z)
           (-2 * x - 11 * y + 5111 * z) (q - 2 * x) =
      2 * (q * q) - gSatForm x y z := by
  unfold q2Form gSatForm
  have h1 : (q + 2 * x) * (q - 2 * x) = q * q - 4 * (x * x) := by
    simp only [Int.add_mul, Int.mul_sub]
    rw [Int.mul_left_comm q 2 x, Int.mul_assoc 2 x q, Int.mul_comm x q,
        ← Int.mul_assoc 2 q x, mul4 2 x 2 x]
    omega
  have h2 : (400 * z) * (-2 * x - 11 * y + 5111 * z) =
      -800 * (x * z) - 4400 * (y * z) + 2044400 * (z * z) := by
    rw [show -2 * x - 11 * y + 5111 * z = (-2) * x + (-11) * y + 5111 * z from by omega,
        lin1_mul_lin3 400 (-2) (-11) 5111 x y z]
    omega
  have h3 : (x + 5 * y) * (-7 * y + 2200 * z) =
      -7 * (x * y) + 2200 * (x * z) - 35 * (y * y) + 11000 * (y * z) := by
    rw [show x + 5 * y = 1 * x + 5 * y from by omega,
        show -7 * y + 2200 * z = (-7) * y + 2200 * z from by omega,
        lin2_mul_lin2 1 5 (-7) 2200 x y z]
    omega
  rw [h1, h2, h3]
  omega

theorem gSat_pos_def_all (x y z : Int) :
    8 * gSatForm x y z =
      (8 * x + 7 * y + (-3000) * z) * (8 * x + 7 * y + (-3000) * z) +
      511 * ((y + (-200) * z) * (y + (-200) * z)) +
      3270400 * (z * z) ∧
    0 <= gSatForm x y z ∧
    (gSatForm x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0) := by
  have hid : 8 * gSatForm x y z =
      (8 * x + 7 * y + (-3000) * z) * (8 * x + 7 * y + (-3000) * z) +
      511 * ((y + (-200) * z) * (y + (-200) * z)) +
      3270400 * (z * z) := by
    rw [sq3 8 7 (-3000) x y z, sq12 (-200) y z]
    unfold gSatForm
    omega
  refine ⟨hid, ?_, ?_⟩
  · have h1 := sq_nonneg (8 * x + 7 * y + (-3000) * z)
    have h2 := sq_nonneg (y + (-200) * z)
    have h3 := sq_nonneg z
    omega
  · constructor
    · intro h0
      have h1 := sq_nonneg (8 * x + 7 * y + (-3000) * z)
      have h2 := sq_nonneg (y + (-200) * z)
      have h3 := sq_nonneg z
      have hz : z = 0 := pos_mul_sq_eq_zero (c := 3270400) (by decide) (by omega)
      subst hz
      have hy0 : y + (-200) * 0 = 0 := pos_mul_sq_eq_zero (c := 511) (by decide) (by omega)
      have hy : y = 0 := by omega
      subst hy
      have hx2 : 64 * (x * x) = 0 := by
        have hsq0 : (8 * x + 7 * 0 + (-3000) * 0) * (8 * x + 7 * 0 + (-3000) * 0) = 0 := by omega
        rw [show 8 * x + 7 * 0 + (-3000) * 0 = 8 * x from by omega, mul4 8 x 8 x] at hsq0
        exact hsq0
      exact ⟨pos_mul_sq_eq_zero (c := 64) (by decide) hx2, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; decide

private theorem omega0_h11_core (a b c d e f q : Int)
    (haf2 : a + f = 2 * q)
    (hre : -400 * a + 400 * f - 1489 * b - 400 * e + 800 * c + 1200 * d = 0)
    (him : -7 * a + 7 * f - 110 * b + 28 * c + 20 * d = 0) :
    let x := (a - q) / 2
    let z := b / 400
    let y := (c - x) / 5
    a = q + 2 * x ∧ b = 400 * z ∧ c = x + 5 * y ∧
    d = -7 * y + 2200 * z ∧ e = -2 * x - 11 * y + 5111 * z ∧ f = q - 2 * x ∧
    q2Form a b c d e f = 2 * (q * q) - gSatForm x y z := by
  dsimp only
  have h1 : (a - q) + (f - q) = 0 := by clear hre him; omega
  have h2 : -400 * (a - q) + 400 * (f - q) - 1489 * b - 400 * e + 800 * c + 1200 * d = 0 := by
    clear him haf2; omega
  have h3 : -7 * (a - q) + 7 * (f - q) - 110 * b + 28 * c + 20 * d = 0 := by
    clear hre haf2; omega
  have hsat := (omega0_p11_saturated_z_basis_iff_all_vec
    (a - q) b c d e (f - q)).mp ⟨h1, h2, h3⟩
  rcases hsat with ⟨ha', hb', hc', hd', he', hf'⟩
  have ha_eq : a = q + 2 * ((a - q) / 2) := by clear hre him h2 h3 hb' hc' hd' he' hf'; omega
  have hf_eq : f = q - 2 * ((a - q) / 2) := by clear hre him h2 h3 ha' hb' hc' hd' he'; omega
  refine ⟨ha_eq, hb', hc', hd', he', hf_eq, ?_⟩
  conv => lhs; rw [ha_eq, hb', hc', hd', he', hf_eq]
  exact q2_split_kahler_sat q ((a - q) / 2) ((c - (a - q) / 2) / 5) (b / 400)

theorem omega0_h11_4d_lorentz_hodge_index_all (a b c d e f : Int)
    (hre : -400 * a + 400 * f - 1489 * b - 400 * e + 800 * c + 1200 * d = 0)
    (him : -7 * a + 7 * f - 110 * b + 28 * c + 20 * d = 0) :
    let q := (a + f) / 2
    let x := (a - q) / 2
    let z := b / 400
    let y := (c - x) / 5
    a + f = 2 * q ∧
    a = q + 2 * x ∧ b = 400 * z ∧ c = x + 5 * y ∧
    d = -7 * y + 2200 * z ∧ e = -2 * x - 11 * y + 5111 * z ∧ f = q - 2 * x ∧
    q2Form a b c d e f = 2 * (q * q) - gSatForm x y z := by
  dsimp only
  have haf : a + f = 2 * (a + (55 * b - 14 * c - 10 * d - 3 * (f - a))) := by clear hre; omega
  have hq : (a + f) / 2 = a + (55 * b - 14 * c - 10 * d - 3 * (f - a)) := by
    rw [haf, Int.mul_ediv_cancel_left _ (by decide)]
  have haf2 : a + f = 2 * ((a + f) / 2) := by clear hre him; omega
  exact ⟨haf2, omega0_h11_core a b c d e f ((a + f) / 2) haf2 hre him⟩

theorem omega0_v123_index5_sublattice_iff (x y z : Int) :
    (∃ c1 c2 c3 : Int, 5 * c1 = x ∧ c2 - c1 = y ∧ c3 = z) ↔ x % 5 = 0 := by
  constructor
  · rintro ⟨c1, _, _, hc1, _, _⟩; omega
  · intro hx; exact ⟨x / 5, y + x / 5, z, by omega, by omega, rfl⟩

private theorem split_diag_form (p q r : Int) :
    -q2Form p (5 * q) (5 * r) (-7 * r) (7 * q) (-p) =
      2 * (p * p) + 70 * (q * q) + 70 * (r * r) := by
  unfold q2Form
  rw [Int.mul_neg, mul4 5 q 7 q, mul4 5 r (-7) r]
  omega

theorem split_diag_p11_orthogonal_basis_all (a b c d e f : Int)
    (hprim : a + f = 0) (hre : 7 * b - 5 * e = 0) (him : 7 * c + 5 * d = 0) :
    let p := a
    let q := 3 * b - 2 * e
    let r := 3 * c + 2 * d
    a = p ∧ f = -p ∧ b = 5 * q ∧ e = 7 * q ∧ c = 5 * r ∧ d = -7 * r ∧
    -q2Form a b c d e f = 2 * (p * p) + 70 * (q * q) + 70 * (r * r) := by
  dsimp only
  have hb : b = 5 * (3 * b - 2 * e) := by omega
  have he : e = 7 * (3 * b - 2 * e) := by omega
  have hc : c = 5 * (3 * c + 2 * d) := by omega
  have hd : d = -7 * (3 * c + 2 * d) := by omega
  have hf : f = -a := by omega
  refine ⟨rfl, hf, hb, he, hc, hd, ?_⟩
  have hcongr : -q2Form a b c d e f = -q2Form a (5 * (3 * b - 2 * e)) (5 * (3 * c + 2 * d)) (-7 * (3 * c + 2 * d)) (7 * (3 * b - 2 * e)) (-a) := by
    conv => rhs; rw [← hf, ← hb, ← he, ← hc, ← hd]
  rw [hcongr]
  exact split_diag_form a (3 * b - 2 * e) (3 * c + 2 * d)

end HodgeVol2.HodgeRiemannExt

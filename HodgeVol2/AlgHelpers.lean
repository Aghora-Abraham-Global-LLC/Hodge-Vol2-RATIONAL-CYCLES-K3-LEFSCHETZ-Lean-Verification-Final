namespace HodgeVol2.AlgHelpers

theorem mul4 (p q r s : Int) : (p * q) * (r * s) = (p * r) * (q * s) := by
  rw [Int.mul_assoc, Int.mul_left_comm q r s, ← Int.mul_assoc]
theorem mul4_comm (p q r s : Int) : (p * q) * (r * s) = (p * r) * (s * q) := by
  rw [mul4, Int.mul_comm q s]
theorem sq_add (u v : Int) : (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
  simp only [Int.add_mul, Int.mul_add]; rw [Int.mul_comm v u]; omega
theorem sq2 (a b x y : Int) : (a * x + b * y) * (a * x + b * y) =
    (a * a) * (x * x) + (2 * a * b) * (x * y) + (b * b) * (y * y) := by
  simp only [Int.add_mul, Int.mul_add]
  rw [mul4 a x a x, mul4 a x b y, mul4_comm b y a x, mul4 b y b y, Int.mul_comm b a]
  rw [show (2 : Int) * a * b = a * b + a * b from by rw [Int.mul_assoc]; omega]
  rw [Int.add_mul]; omega
theorem sq12 (b x y : Int) : (x + b * y) * (x + b * y) =
    x * x + (2 * b) * (x * y) + (b * b) * (y * y) := by
  rw [show x + b * y = 1 * x + b * y from by omega, sq2 1 b x y]; rw [show (1 : Int) * 1 = 1 from rfl, Int.one_mul, show (2 : Int) * 1 = 2 from rfl]
theorem sq3 (a b c x y z : Int) : (a * x + b * y + c * z) * (a * x + b * y + c * z) =
    (a * a) * (x * x) + (b * b) * (y * y) + (c * c) * (z * z) +
    (2 * a * b) * (x * y) + (2 * a * c) * (x * z) + (2 * b * c) * (y * z) := by
  rw [sq_add (a * x + b * y) (c * z), sq2 a b x y]
  simp only [Int.add_mul]; rw [mul4 a x c z, mul4 b y c z, mul4 c z c z]
  rw [show 2 * ((a * c) * (x * z) + (b * c) * (y * z)) =
    (2 * a * c) * (x * z) + (2 * b * c) * (y * z) from by simp only [Int.mul_add, Int.mul_assoc]]
  omega
theorem sq_nonneg (a : Int) : 0 <= a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 <= -a := by omega
    have hmul := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega
theorem pos_mul_sq_eq_zero {c a : Int} (hc : 0 < c) (h : c * (a * a) = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with hc0 | haa
  · omega
  · rcases Int.mul_eq_zero.mp haa with ha | ha <;> exact ha
def intEqB : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => m == n
  | Int.negSucc m, Int.negSucc n => m == n
  | _, _ => false
def listIntEqB : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => intEqB x y && listIntEqB xs ys
  | _, _ => false
end HodgeVol2.AlgHelpers

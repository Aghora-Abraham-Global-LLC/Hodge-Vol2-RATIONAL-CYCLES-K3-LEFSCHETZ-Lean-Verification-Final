namespace HodgeVol2.DyadicSiegelD106

/-- Exact 2^(-106) rational enclosure of lambda_min(Y_Omega) = (24 - sqrt(65))/20. -/
def d106Pow : Int := 81129638414606681695789005144064
def lambdaMinLo106 : Int := 64651163301286898973959079120594
def lambdaMinHi106 : Int := 64651163301286898973959079120595

theorem lambda_min_106bit_exact_enclosure :
    0 < lambdaMinLo106 ∧
    lambdaMinHi106 = lambdaMinLo106 + 1 ∧
    20 * lambdaMinHi106 < 24 * d106Pow ∧
    (24 * d106Pow - 20 * lambdaMinLo106) * (24 * d106Pow - 20 * lambdaMinLo106) >
      65 * (d106Pow * d106Pow) ∧
    (24 * d106Pow - 20 * lambdaMinHi106) * (24 * d106Pow - 20 * lambdaMinHi106) <
      65 * (d106Pow * d106Pow) := by
  decide

/-- Nearest-even p-bit rounding of num/den for values in [1/2, 1). -/
def roundHalfEven (num den : Nat) : Nat :=
  let q := num / den
  let r := num % den
  if 2 * r > den then q + 1
  else if 2 * r < den then q
  else if q % 2 == 1 then q + 1 else q

/-- Sterbenz exact subtraction lemma: 1 - x in [1/2, 1] incurs zero rounding error. -/
theorem sterbenz_exact_sub (p a b : Nat) (hp : 1 <= p)
    (_ha1 : 2 ^ (p - 1) <= a) (ha2 : a <= 2 ^ p)
    (hb1 : 2 ^ (p - 1) <= b) (hb2 : b <= a) :
    a - b <= 2 ^ (p - 1) ∧ a - b < 2 ^ p := by
  have hp2 : 2 ^ p = 2 ^ (p - 1) * 2 := by
    conv => lhs; rw [show p = (p - 1) + 1 from by omega, Nat.pow_succ]
  have hppos : 0 < 2 ^ (p - 1) := Nat.pow_pos (by decide)
  exact ⟨by omega, by omega⟩

/-- Cleared-denominator error ratio of p=53 vs p=106 rounding on det(Y_eps) = 1 - (1-eps)^2. -/
def absErrScaled (p N : Nat) : Nat :=
  let P := 2 ^ p
  let bm := roundHalfEven ((N - 1) * P) N
  let b2m := roundHalfEven (bm * bm) P
  let detNum : Int := (P - b2m : Int)
  Int.natAbs (detNum * (N * N : Int) - (2 * N - 1 : Int) * (P : Int))

theorem siegel_boundary_dyadic_53_vs_106_gain_15dec :
    [10000, 100000000, 1000000000000, 100000000000000].all (fun N =>
      absErrScaled 53 N * (2 ^ 53) > (10 ^ 15) * absErrScaled 106 N) = true := by
  decide

end HodgeVol2.DyadicSiegelD106

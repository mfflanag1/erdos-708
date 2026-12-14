import SharpWidth

/-!
# Short intervals: bounded integers have vanishing price (end of manuscript Section 6)

"For fixed `y` we now have `W(y) = o(1)`, by applying (9) to arbitrarily large fixed
powers of its prime factors."

* `sum_factorization_lt` : `Ω(x) < x`.
* `sharp_small_mass` : for every bound `Y` and every `η > 0`, eventually every sharp record
  with `Δ ≤ K√n` has `W(x) ≤ η` for all `0 < x ≤ Y`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem sum_factorization_lt (x : ℕ) (hx : 0 < x) :
    ∑ p ∈ x.primeFactors, x.factorization p < x := by
  have h1 : 2 ^ (∑ p ∈ x.primeFactors, x.factorization p) ≤ x := by
    calc 2 ^ (∑ p ∈ x.primeFactors, x.factorization p)
        = ∏ p ∈ x.primeFactors, 2 ^ x.factorization p :=
          (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ x.primeFactors, p ^ x.factorization p :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
            Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _)
      _ = x := (Nat.prod_factorization_eq_prod_primeFactors _).symm.trans
          (Nat.prod_factorization_pow_eq_self hx.ne')
  exact lt_of_lt_of_le Nat.lt_two_pow_self h1

/-- Eventually `n / Y^J` exceeds any fixed `H + c·√n + 2`. -/
theorem div_large (Y J H c : ℕ) (hY : 0 < Y) :
    ∀ᶠ n : ℕ in atTop, H + c * n.sqrt + 2 ≤ n / Y^J := by
  filter_upwards [eventually_ge_atTop ((2 * Y^J * (c + H + 2))^2)] with n hn
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  rw [← ht]
  have yp : 0 < Y^J := pow_pos hY J
  have t0 : 2 * Y^J * (c + H + 2) ≤ t := by
    rw [ht]; exact Nat.le_sqrt.mpr (by rw [← sq]; exact hn)
  have tt : t*t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have t1 : 1 ≤ t := by nlinarith
  apply (Nat.le_div_iff_mul_le yp).mpr
  have a1 : (H + c * t + 2) ≤ (c + H + 2) * t := by nlinarith
  have a2 : (H + c * t + 2) * Y^J ≤ (c + H + 2) * t * Y^J := Nat.mul_le_mul_right _ a1
  have a3 : 2 * ((c + H + 2) * t * Y^J) ≤ t * t := by
    calc 2 * ((c + H + 2) * t * Y^J) = (2 * Y^J * (c + H + 2)) * t := by ring
      _ ≤ t * t := Nat.mul_le_mul_right t t0
  omega

/-- **`W(y) = o(1)` for bounded `y`.** -/
theorem sharp_small_mass (K Y : ℕ) (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      0 < D → (∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p) →
      ∀ x : ℕ, 0 < x → x ≤ Y → mass T.primeFactors z x ≤ η := by
  obtain ⟨H, L, hW⟩ := sharp_width_delta
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · filter_upwards with n A M s T b z D u _ _ _ _ _ _ _ x hx hxY
    omega
  obtain ⟨J, hJ⟩ := exists_nat_gt (3 * (Y:ℝ) / (2 * η))
  have Jpos : (0:ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  filter_upwards [hW K, div_large Y J H (194400 * (18 + 1203 * L * K)) hY] with n hn hdiv
  intro A M s T b z D u r hΔ d al pz posD scaleD x hx hxY
  have width := hn A M s T b z D u r hΔ d al pz posD scaleD (1/2) (by norm_num) (by norm_num)
  -- prices of primes at most Y
  have price : ∀ q ∈ T.primeFactors, q ≤ Y → z q ≤ 3 / (2 * (J:ℝ)) := by
    intro q hq qY
    by_contra hcon
    have hcon' : 3 / (2 * (J:ℝ)) < z q := not_le.mp hcon
    have high : 1 + 1/2 < z q * (J:ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * J)).mp hcon'
      linarith
    have w := width q hq J high
    have qp := (Nat.mem_primeFactors.mp hq).1.pos
    have mono : n / Y^J ≤ M / q^J :=
      Nat.div_le_div r.lt_top.le (Nat.pow_le_pow_left qY J) (pow_pos qp J).ne'
    have big : H + 194400 * (18 + 1203 * L * K) * n.sqrt + 2 ≤ M / q^J := hdiv.trans mono
    have bigR : (H:ℝ) + 194400 * ((18 + 1203 * L * K : ℕ):ℝ) * (n.sqrt:ℝ) + 2 ≤
        ((M / q^J : ℕ):ℝ) := by exact_mod_cast big
    have e : (180000 + 7200 / (1/2:ℝ)) = 194400 := by norm_num
    rw [e] at w
    linarith
  have z0 : ∀ q ∈ T.primeFactors, 0 ≤ z q := fun q hq => (pz.unit q hq).1
  -- sum the prices
  have bound : mass T.primeFactors z x ≤
      3 / (2 * (J:ℝ)) * ((∑ p ∈ T.primeFactors, x.factorization p : ℕ) : ℝ) := by
    unfold mass
    rw [Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    by_cases dv : p ∣ x
    · have pY : p ≤ Y := (Nat.le_of_dvd hx dv).trans hxY
      exact mul_le_mul_of_nonneg_right (price p hp pY) (Nat.cast_nonneg _)
    · rw [Nat.factorization_eq_zero_of_not_dvd dv]; simp
  have omega_le : ∑ p ∈ T.primeFactors, x.factorization p ≤ Y := by
    have sub : ∑ p ∈ T.primeFactors, x.factorization p ≤
        ∑ p ∈ x.primeFactors, x.factorization p := by
      apply Finset.sum_le_sum_of_ne_zero
      intro p _ hne
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hne
    exact (sub.trans (sum_factorization_lt x hx).le).trans hxY
  have omegaR : ((∑ p ∈ T.primeFactors, x.factorization p : ℕ) : ℝ) ≤ Y := by
    exact_mod_cast omega_le
  have c0 : (0:ℝ) ≤ 3 / (2 * (J:ℝ)) := by positivity
  have last : 3 / (2 * (J:ℝ)) * (Y:ℝ) ≤ η := by
    have h1 : 3 * (Y:ℝ) < J * (2 * η) := (div_lt_iff₀ (by positivity)).mp hJ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  exact bound.trans ((mul_le_mul_of_nonneg_left omegaR c0).trans last)

end
end Sharp708

#print axioms Sharp708.sharp_small_mass

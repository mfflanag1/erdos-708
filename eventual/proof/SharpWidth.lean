import SharpResidual

/-!
# Short intervals: the width estimate (9) for every fixed `δ > 0`

Manuscript (9): `j z_p > 1 + δ` implies `M/p^j ≪_δ √n`. Paliy's `uniform_width` has the
fixed threshold `1001/1000`. Its two uses of the threshold generalize:

* `freq_cost'` : the dense case needs only `j z_p > 1` (Paliy's `freq_cost`, same proof).
* `quiet_scaled` (Paliy) is already stated for every `0 < ε ≤ 1/2`.

Hence `uniform_width_delta`, and for sharp records `sharp_width_delta`:
`M/p^j ≤ H + (180000 + 7200/δ)·E`, `E = (18 + 1203·L·K)·√n`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
open scoped Classical
noncomputable section

theorem freq_cost' (P : Finset ℕ) (z : ℕ → ℝ) (M s p j t : ℕ)
    (pr : ∀ q ∈ P, Nat.Prime q) (unit : ∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1)
    (m : p ∈ P) (high : 1 < z p * j) (fit : t*t ≤ M/p^j)
    (big : 1/10000 ≤ freq ((P.erase p).filter (· ≤ t)) z) :
    ((M/p^j:ℕ):ℝ) ≤ 30000 * cost P z M s := by
  let U := (P.erase p).filter (· ≤ t)
  have sub : U ⊆ P.erase p := filter_subset _ _
  have po := pr p m
  have pp := pow_pos po.pos j
  have g (r) (hr : r ∈ U) : r.Prime ∧ r ≤ t :=
    ⟨pr _ (mem_erase.mp (sub hr)).2, (mem_filter.mp hr).2⟩
  let α := (1/10000) / freq U z
  have fp : 0 < freq U z := lt_of_lt_of_le (by norm_num) big
  have ap : 0 ≤ α := by unfold α; positivity
  have al : α ≤ 1 := (div_le_one fp).mpr big
  let w := fun r => α*z r
  have u (r) (hr : r ∈ U) : 0 ≤ w r ∧ w r ≤ z r := by
    have h := (unit r (mem_erase.mp (sub hr)).2).1
    exact ⟨mul_nonneg ap h, mul_le_of_le_one_left h al⟩
  have f : freq U w = 1/10000 := by
    have e : freq U w = α * freq U z := by simp [freq, w, mul_sum, mul_div_assoc]
    exact e.trans (div_mul_cancel₀ _ fp.ne')
  have l := collision_bound M s _ t U w pp fit g
    (fun r hr => ⟨(u r hr).1, (u r hr).2.trans (unit r (mem_erase.mp (sub hr)).2).2⟩)
  rw [f] at l
  have b : (∑ x ∈ Ioc s (s+M), min 1 (∑ r ∈ U, term (p^j) w x r)) ≤ cost P z M s := by
    apply sum_le_sum
    intro x hx
    apply min_le_min le_rfl
    by_cases dv : p^j ∣ x
    · have xp := (Nat.zero_le s).trans_lt (mem_Ioc.mp hx).1
      have vp := (po.pow_dvd_iff_le_factorization xp.ne').mp dv
      have sat := high.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr vp) (unit p m).1)
      unfold hotCapped
      rw [← sum_erase_add _ _ m,
        min_eq_left (by linarith : (1:ℝ) ≤ z p * (x.factorization p:ℝ)),
        add_sub_cancel_right]
      apply le_trans _ (le_max_left _ _)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun r h _ =>
        le_min zero_le_one (mul_nonneg (unit r (mem_erase.mp h).2).1 (by positivity))))
      apply sum_le_sum
      intro r hr
      obtain ⟨rn, rl⟩ := unit r (mem_erase.mp (sub hr)).2
      unfold term
      split
      · rename_i d
        have a : 1 ≤ x.factorization r := ((g r hr).1.pow_dvd_iff_le_factorization xp.ne').mp
          (by simpa using (dvd_mul_left r (p^j)).trans d : r^1 ∣ x)
        exact (u r hr).2.trans (le_min rl (le_mul_of_one_le_right rn (by exact_mod_cast a)))
      · exact le_min zero_le_one (mul_nonneg rn (by positivity))
    · have a : ∀ r, ¬ p^j*r ∣ x := fun r h => dv ((dvd_mul_right _ _).trans h)
      simpa only [term, if_neg (a _), sum_const_zero] using
        (le_max_right (hotCapped P z x-1) (0:ℝ))
  linarith [Nat.cast_nonneg (α := ℝ) (M/p^j)]

/-- The width estimate with a variable threshold `1 + δ`, uniform in the shift. -/
theorem uniform_width_delta :
    ∃ H : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ (P : Finset ℕ) (z : ℕ → ℝ) (M s p j : ℕ),
      (∀ q ∈ P, Nat.Prime q) → (∀ q ∈ P, 0 ≤ z q ∧ z q ≤ 1) →
      p ∈ P → 1 + δ < z p * j →
      ((M/p^j:ℕ):ℝ) ≤ H + 30000 * cost P z M s + 7200 / δ * extraLoss P z M := by
  obtain ⟨t0, h⟩ := eventually_atTop.mp (smooth_size.and (eventually_ge_atTop 3))
  refine ⟨9*(t0*t0), ?_⟩
  intro δ hδ hδ2 P z M s p j pr unit m high
  obtain ⟨N, hN⟩ : ∃ N, N = M/p^j := ⟨_, rfl⟩
  rw [← hN]
  let t := (N/9).sqrt
  have c : 0 ≤ cost P z M s := sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have e := extra_nonneg P z M
  have e' : 0 ≤ 7200 / δ * extraLoss P z M := by positivity
  have pos : (0:ℝ) ≤ ↑(9*(t0*t0):ℕ) := by positivity
  by_cases small : N ≤ 9*(t0*t0)
  · exact (Nat.cast_le.mpr small).trans (by linarith)
  have lt : t0 ≤ t := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr
    (by rw [mul_comm]; omega))
  obtain ⟨sz, ht⟩ := h t lt
  have fit : 9*(t*t) ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mp (Nat.sqrt_le _)
  rcases le_total (1/10000) (freq ((P.erase p).filter (· ≤ t)) z) with b|b
  · have a := freq_cost' P z M s p j t pr unit m (by linarith) (by rw [← hN]; omega) b
    rw [← hN] at a
    linarith
  have q := quiet_scaled P z M p j m (pr p m) unit δ hδ hδ2 high
  have l := freq_quiet P z M p j t pr unit ht (by rw [← hN]; exact fit) sz b
  have bound : N ≤ 36*(t*t) := by
    have ub : N/9 < (t+1)*(t+1) := Nat.lt_succ_sqrt _
    have a := Nat.mul_self_le_mul_self (show t+1 ≤ 2*t by omega)
    have b : (2*t)*(2*t) = 4*(t*t) := by ring
    omega
  have realBound : (N:ℝ) ≤ 36*((t:ℝ)*t) := by exact_mod_cast bound
  have qd : ((quiet P z M p j).card:ℝ) ≤ extraLoss P z M / δ :=
    (le_div_iff₀ hδ).mpr (by linarith)
  have e2 : 7200 / δ * extraLoss P z M = 7200 * (extraLoss P z M / δ) := by ring
  rw [e2]
  linarith

variable {n M s T : ℕ} {A : Finset ℕ}

/-- **Width (9)** for sharp records and every fixed `0 < δ ≤ 1/2`. -/
theorem sharp_width_delta : ∃ H L : ℕ, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      0 < D → (∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ p ∈ T.primeFactors, ∀ j : ℕ, 1 + δ < z p * j →
        ((M/p^j : ℕ) : ℝ) ≤
          H + (180000 + 7200 / δ) * ((18 + 1203 * L * K : ℕ) * (n.sqrt:ℝ)) := by
  obtain ⟨H, hH⟩ := uniform_width_delta
  obtain ⟨L, _, hL⟩ := sharp_remainders
  refine ⟨H, L, fun K => ?_⟩
  filter_upwards [hL K] with n hn
  intro A M s T b z D u r hΔ d al pz posD scaleD δ hδ hδ2 p hp j high
  obtain ⟨h1, _, _, h4⟩ := hn A M s T b z D u r hΔ d al pz posD scaleD
  have w := hH δ hδ hδ2 T.primeFactors z M s p j (fun _ h => (Nat.mem_primeFactors.mp h).1)
    pz.unit hp high
  have dpos : 0 ≤ 7200 / δ := by positivity
  have h4' := mul_le_mul_of_nonneg_left h4 dpos
  linarith

end
end Sharp708

#print axioms Sharp708.uniform_width_delta
#print axioms Sharp708.sharp_width_delta

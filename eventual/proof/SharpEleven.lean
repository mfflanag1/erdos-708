import SharpSemiprime

/-!
# Section 9, equation (11)

For every fixed `C` and `δ > 0` there is `λ` such that, eventually, every sharp record with
`Δ ≤ K√n` **and `λ n ≤ M`** has `W(d) ≤ 1 + δ` for all `d` with `d² ≤ C·M` (i.e. `d ≤ √C·R`).

The hypothesis `λ n ≤ M` stands for the manuscript's `M/n → ∞` (zero density of
semiprimes). It is kept explicit here and is to be discharged at the end.

* `mass_le_hot`  : if every prime power of `d` has `v z ≤ 1 + θ` then `W(d) ≤ (1+θ) V(d)`.
* `floor_big`    : `d² ≤ C M` and `C Y² ≤ M` give `Y ≤ ⌊M/d⌋`.
* `sharp_eleven` : equation (11).
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem mass_le_hot (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (m : ℕ) (θ : ℝ)
    (hθ : 0 ≤ θ) (h : ∀ p ∈ P, z p * (m.factorization p : ℝ) ≤ 1 + θ) :
    mass P z m ≤ (1 + θ) * hotCapped P z m := by
  unfold mass hotCapped
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have t0 : 0 ≤ z p * (m.factorization p : ℝ) := mul_nonneg (hz p hp) (Nat.cast_nonneg _)
  have := h p hp
  rcases le_total (z p * (m.factorization p : ℝ)) 1 with h1 | h1
  · rw [min_eq_right h1]; nlinarith
  · rw [min_eq_left h1]; linarith

theorem floor_big (M d Y C : ℕ) (hd : 0 < d) (h1 : d * d ≤ C * M) (h2 : C * (Y * Y) ≤ M) :
    Y ≤ M / d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  have sq : (Y * d) * (Y * d) ≤ M * M := by
    calc (Y * d) * (Y * d) = (d * d) * (Y * Y) := by ring
      _ ≤ (C * M) * (Y * Y) := Nat.mul_le_mul_right _ h1
      _ = (C * (Y * Y)) * M := by ring
      _ ≤ M * M := Nat.mul_le_mul_right _ h2
  exact Nat.mul_self_le_mul_self_iff.mp sq

/-- **Equation (11).** -/
theorem sharp_eleven (K C : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ lam : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      lam * n ≤ M →
      ∀ d : ℕ, 0 < d → d * d ≤ C * M → mass T.primeFactors z d ≤ 1 + δ := by
  obtain ⟨L1, _, hR⟩ := sharp_remainders
  obtain ⟨H, L2, hW⟩ := sharp_width_delta
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ, c1 = 18 + 1203 * L1 * K := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℕ, c2 = 18 + 1203 * L2 * K := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ := exists_nat_gt (18 * (c1:ℝ) / δ)
  obtain ⟨Aw, hAw⟩ : ∃ Aw : ℝ, Aw = 180000 + 7200 / (δ/3) := ⟨_, rfl⟩
  have Aw0 : 0 ≤ Aw := by rw [hAw]; positivity
  obtain ⟨Y2, hY2⟩ := exists_nat_gt ((H:ℝ) + Aw * c2)
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : ℕ, Y0 = Y1 + Y2 + 1 := ⟨_, rfl⟩
  refine ⟨C * (Y0 * Y0), ?_⟩
  filter_upwards [hR K, hW K, eventually_ge_atTop 1] with n hRn hWn hn
  intro A M s T b z r hΔ d al pz hlam x xpos xsq
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  have t1 : 1 ≤ t := by rw [ht]; exact Nat.le_sqrt.mpr (by omega)
  have tt : t * t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have t1R : (1:ℝ) ≤ t := by exact_mod_cast t1
  have nn : ∀ p ∈ T.primeFactors, 0 ≤ z p := fun p hp => (pz.unit p hp).1
  obtain ⟨cost_le, _⟩ := hRn A M s T b z D u r hΔ d al pz posD scaleD
  rw [← hc1, ← ht] at cost_le
  -- many multiples
  have fl : Y0 * t ≤ M / x := by
    apply floor_big M x (Y0 * t) C xpos xsq
    calc C * (Y0 * t * (Y0 * t)) = C * (Y0 * Y0) * (t * t) := by ring
      _ ≤ C * (Y0 * Y0) * n := Nat.mul_le_mul_left _ tt
      _ ≤ M := hlam
  have flR : ((Y0 * t : ℕ) : ℝ) ≤ ((M / x : ℕ) : ℝ) := by exact_mod_cast fl
  have Y0R : (Y0:ℝ) = Y1 + Y2 + 1 := by rw [hY0]; push_cast; ring
  have c1R : (0:ℝ) ≤ c1 := Nat.cast_nonneg _
  have c2R : (0:ℝ) ≤ c2 := Nat.cast_nonneg _
  have Y1R : (0:ℝ) ≤ Y1 := Nat.cast_nonneg _
  have Y2R : (0:ℝ) ≤ Y2 := Nat.cast_nonneg _
  push_cast at flR
  have tpos : (0:ℝ) < t := by linarith
  have Y1le : (Y1:ℝ) * t ≤ (Y0:ℝ) * t :=
    mul_le_mul_of_nonneg_right (by rw [Y0R]; linarith) tpos.le
  have Y2le : (Y2:ℝ) * t ≤ (Y0:ℝ) * t :=
    mul_le_mul_of_nonneg_right (by rw [Y0R]; linarith) tpos.le
  -- `V(x) ≤ 1 + δ/3`
  have hV : hotCapped T.primeFactors z x ≤ 1 + δ/3 := by
    by_contra hcon
    push Not at hcon
    have mc := multiples_cost T.primeFactors z nn M s x xpos (δ/3) (by linarith) hcon.le
    have h1 := (div_lt_iff₀ hδ).mp hY1
    have b1 : δ/3 * ((Y1:ℝ) * t) ≤ δ/3 * ((M / x : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Y1le.trans flR) (by linarith)
    have b2 : (18 * (c1:ℝ)) * t < ((Y1:ℝ) * δ) * t := mul_lt_mul_of_pos_right h1 tpos
    linarith only [mc, cost_le, b1, b2]
  -- every prime power is nearly uncapped
  have hp : ∀ p ∈ T.primeFactors, z p * (x.factorization p : ℝ) ≤ 1 + δ/3 := by
    intro p pP
    by_contra hcon
    push Not at hcon
    have w := hWn A M s T b z D u r hΔ d al pz posD scaleD (δ/3) (by linarith) (by linarith)
      p pP (x.factorization p) hcon
    rw [← hc2, ← ht, ← hAw] at w
    have dv : p ^ x.factorization p ∣ x := Nat.ordProj_dvd _ _
    have le : p ^ x.factorization p ≤ x := Nat.le_of_dvd xpos dv
    have ppos : 0 < p ^ x.factorization p := pow_pos (Nat.mem_primeFactors.mp pP).1.pos _
    have mono : M / x ≤ M / p ^ x.factorization p := Nat.div_le_div_left le ppos
    have monoR : ((M / x : ℕ) : ℝ) ≤ ((M / p ^ x.factorization p : ℕ) : ℝ) := by
      exact_mod_cast mono
    have h0 : (0:ℝ) ≤ H := Nat.cast_nonneg _
    have h1 : ((H:ℝ) + Aw * c2) * t < (Y2:ℝ) * t := mul_lt_mul_of_pos_right hY2 tpos
    have h2 : (H:ℝ) ≤ (H:ℝ) * t := le_mul_of_one_le_right h0 t1R
    linarith only [w, monoR, flR, h1, h2, Y2le]
  have hm := mass_le_hot T.primeFactors z nn x (δ/3) (by linarith) hp
  have a1 := mul_le_mul_of_nonneg_left hV (by linarith : (0:ℝ) ≤ 1 + δ/3)
  have dd : δ * δ ≤ δ := by
    have := mul_le_mul_of_nonneg_left hδ1 hδ.le
    linarith only [this]
  have e : (1 + δ/3) * (1 + δ/3) = 1 + 2*δ/3 + δ*δ/9 := by ring
  linarith only [hm, a1, dd, e, hδ]

end
end Sharp708

#print axioms Sharp708.sharp_eleven

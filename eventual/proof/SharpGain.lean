import SharpThirteen

/-!
# Section 10: the translated gain of a set of removed primes (record-free)

For `L ⊆ P` let `V₀` be the capped weight with the prices of `L` set to zero, i.e.
`hotCapped (P \ L) z`. `gainAt P L z x = φ(V(x)) − φ(V₀(x))`, and `J = Σ_{x ∈ I} gainAt`.

* `rho_sum_le`     : `Σ_p (z_p + w − 1)₊ ≤ (Σ_p z_p + w − 1)₊` for `w ≤ 1`.
* `removed_site_gain`      : at a site `x` divisible by `b`,
  `Σ_{p ∈ L, p ∣ x} (z_p + V(b) − 1)₊ ≤ gainAt x`.
* `multiples_gain` : `Σ_{p ∈ L} ⌊M/(pb)⌋ (z_p + V(b) − 1)₊ ≤ J` for each fixed `b`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

/-- The gain `φ(V(x)) − φ(V₀(x))` from the primes of `L`. -/
def gainAt (P L : Finset ℕ) (z : ℕ → ℝ) (x : ℕ) : ℝ :=
  max (hotCapped P z x - 1) 0 - max (hotCapped (P \ L) z x - 1) 0

theorem hot_split (P L : Finset ℕ) (z : ℕ → ℝ) (hL : L ⊆ P) (x : ℕ) :
    hotCapped P z x = hotCapped (P \ L) z x + hotCapped L z x := by
  unfold hotCapped
  exact (sum_sdiff hL).symm

theorem hot_nonneg (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (x : ℕ) :
    0 ≤ hotCapped P z x :=
  sum_nonneg fun p hp => le_min zero_le_one (mul_nonneg (hz p hp) (Nat.cast_nonneg _))

theorem gainAt_nonneg (P L : Finset ℕ) (z : ℕ → ℝ) (hL : L ⊆ P) (hz : ∀ p ∈ P, 0 ≤ z p)
    (x : ℕ) : 0 ≤ gainAt P L z x := by
  unfold gainAt
  have h := hot_split P L z hL x
  have h0 := hot_nonneg L z (fun p hp => hz p (hL hp)) x
  have : max (hotCapped (P \ L) z x - 1) 0 ≤ max (hotCapped P z x - 1) 0 :=
    max_le_max (by linarith) le_rfl
  linarith

theorem rho_sum_le (S : Finset ℕ) (z : ℕ → ℝ) (w : ℝ) (w1 : w ≤ 1) (hz : ∀ p ∈ S, 0 ≤ z p) :
    ∑ p ∈ S, max (z p + w - 1) 0 ≤ max (∑ p ∈ S, z p + w - 1) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact le_max_right _ _
  | @insert a S ha ih =>
    have hS := ih (fun p hp => hz p (mem_insert_of_mem hp))
    have za := hz a (mem_insert_self _ _)
    have s0 : 0 ≤ ∑ p ∈ S, z p := sum_nonneg fun p hp => hz p (mem_insert_of_mem hp)
    rw [sum_insert ha, sum_insert ha]
    rcases le_total (z a + w - 1) 0 with h1 | h1
    · rw [max_eq_right h1, zero_add]
      exact hS.trans (max_le_max (by linarith) le_rfl)
    · rw [max_eq_left h1]
      rcases le_total (∑ p ∈ S, z p + w - 1) 0 with h2 | h2
      · rw [max_eq_right h2] at hS
        exact le_trans (by linarith) (le_max_left _ _)
      · rw [max_eq_left h2] at hS
        exact le_trans (by linarith) (le_max_left _ _)

/-- The site inequality behind (14). -/
theorem removed_site_gain (P L : Finset ℕ) (z : ℕ → ℝ) (hL : L ⊆ P) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (x b : ℕ) (hx : 0 < x) (hb : 0 < b) (bx : b ∣ x)
    (hLb : ∀ p ∈ L, ¬ p ∣ b) (w1 : hotCapped P z b ≤ 1) :
    ∑ p ∈ L.filter (fun p => p ∣ x), max (z p + hotCapped P z b - 1) 0 ≤ gainAt P L z x := by
  have wV0 : hotCapped P z b ≤ hotCapped (P \ L) z x := by
    have sb := hot_split P L z hL b
    have zero : hotCapped L z b = 0 := by
      unfold hotCapped
      apply sum_eq_zero
      intro p hp
      rw [Nat.factorization_eq_zero_of_not_dvd (hLb p hp)]; simp
    have mono := hotCapped_mono (P \ L) z (fun p hp => (hz p (mem_sdiff.mp hp).1).1) b x hb hx bx
    rw [sb, zero, add_zero]; exact mono
  obtain ⟨w, hw⟩ : ∃ w, w = hotCapped P z b := ⟨_, rfl⟩
  rw [← hw] at w1 wV0 ⊢
  obtain ⟨S, hS⟩ : ∃ S, S = L.filter (fun p => p ∣ x) := ⟨_, rfl⟩
  rw [← hS]
  have memS : ∀ p ∈ S, p ∈ L ∧ p ∣ x := fun p hp => by
    rw [hS] at hp; exact mem_filter.mp hp
  have zS : ∀ p ∈ S, 0 ≤ z p := fun p hp => (hz p (hL (memS p hp).1)).1
  have r1 := rho_sum_le S z w w1 zS
  have r2 : ∑ p ∈ S, max (z p + w - 1) 0 ≤ ∑ p ∈ S, z p :=
    sum_le_sum fun p hp => max_le (by linarith) (zS p hp)
  have σr : ∑ p ∈ S, z p ≤ hotCapped L z x :=
    site_sum L z (fun p hp => pr p (hL hp)) (fun p hp => hz p (hL hp)) x hx S memS
  have split := hot_split P L z hL x
  unfold gainAt
  rw [split]
  rcases le_total 1 (hotCapped (P \ L) z x) with h | h
  · have l0 := hot_nonneg L z (fun p hp => (hz p (hL hp)).1) x
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [max_eq_right (by linarith : hotCapped (P \ L) z x - 1 ≤ 0), sub_zero]
    exact r1.trans (max_le_max (by linarith) le_rfl)

/-- For each fixed `b`, the weighted losses over the removed primes are at most `J`. -/
theorem multiples_gain (P L : Finset ℕ) (z : ℕ → ℝ) (hL : L ⊆ P) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M s b : ℕ) (hb : 0 < b)
    (hLb : ∀ p ∈ L, ¬ p ∣ b) (w1 : hotCapped P z b ≤ 1) :
    ∑ p ∈ L, ((M / (p * b) : ℕ) : ℝ) * max (z p + hotCapped P z b - 1) 0 ≤
      ∑ x ∈ Ioc s (s+M), gainAt P L z x := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun p => max (z p + hotCapped P z b - 1) 0 := ⟨_, rfl⟩
  have ρe (p : ℕ) : max (z p + hotCapped P z b - 1) 0 = ρ p := by rw [hρ]
  have ρ0 : ∀ p, 0 ≤ ρ p := fun p => by rw [← ρe]; exact le_max_right _ _
  obtain ⟨Ib, hIb⟩ : ∃ Ib, Ib = (Ioc s (s+M)).filter (fun x => b ∣ x) := ⟨_, rfl⟩
  have step1 : ∑ x ∈ Ib, ∑ p ∈ L.filter (fun p => p ∣ x), ρ p ≤
      ∑ x ∈ Ioc s (s+M), gainAt P L z x := by
    calc ∑ x ∈ Ib, ∑ p ∈ L.filter (fun p => p ∣ x), ρ p ≤ ∑ x ∈ Ib, gainAt P L z x := by
          apply sum_le_sum
          intro x hx
          rw [hIb] at hx
          obtain ⟨xI, bx⟩ := mem_filter.mp hx
          have xpos : 0 < x := by have := (mem_Ioc.mp xI).1; omega
          simp only [← ρe]
          exact removed_site_gain P L z hL pr hz x b xpos hb bx hLb w1
      _ ≤ ∑ x ∈ Ioc s (s+M), gainAt P L z x := by
          apply sum_le_sum_of_subset_of_nonneg (by rw [hIb]; exact filter_subset _ _)
          intro x _ _
          exact gainAt_nonneg P L z hL (fun p hp => (hz p hp).1) x
  have swap : ∑ x ∈ Ib, ∑ p ∈ L.filter (fun p => p ∣ x), ρ p =
      ∑ p ∈ L, ((Ib.filter (fun x => p ∣ x)).card : ℝ) * ρ p := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have cnt : ∀ p ∈ L, ((M / (p * b) : ℕ) : ℝ) ≤ ((Ib.filter (fun x => p ∣ x)).card : ℝ) := by
    intro p hp
    have pos : 0 < p * b := Nat.mul_pos (pr p (hL hp)).pos hb
    have h : (range (M / (p * b))).card ≤ (Ib.filter (fun x => p ∣ x)).card := by
      apply card_le_card_of_injOn (fun j => (p * b) * (s / (p * b) + (j + 1)))
      · intro j hj
        have hj' : j < M / (p * b) := mem_range.mp hj
        have mem := multiple_mem M s (p * b) (j + 1) pos (Nat.succ_pos _) (by omega)
        have : (p * b) * (s / (p * b) + (j + 1)) ∈ Ib.filter (fun x => p ∣ x) := by
          rw [hIb]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem, ⟨p * (s / (p * b) + (j + 1)), by ring⟩⟩,
            ⟨b * (s / (p * b) + (j + 1)), by ring⟩⟩
        exact this
      · intro j _ j' _ e
        have := Nat.eq_of_mul_eq_mul_left pos e
        omega
    rw [card_range] at h
    exact_mod_cast h
  calc ∑ p ∈ L, ((M / (p * b) : ℕ) : ℝ) * max (z p + hotCapped P z b - 1) 0
      = ∑ p ∈ L, ((M / (p * b) : ℕ) : ℝ) * ρ p := by simp only [ρe]
    _ ≤ ∑ p ∈ L, ((Ib.filter (fun x => p ∣ x)).card : ℝ) * ρ p :=
        sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (cnt p hp) (ρ0 p))
    _ = ∑ x ∈ Ib, ∑ p ∈ L.filter (fun p => p ∣ x), ρ p := swap.symm
    _ ≤ ∑ x ∈ Ioc s (s+M), gainAt P L z x := step1

end
end Sharp708

#print axioms Sharp708.removed_site_gain
#print axioms Sharp708.multiples_gain

import SharpLedger

/-!
# Section 8, first claim: pointwise lemmas

* `capped_prime`   : if `V(a) < 1.95` and `W(a) ≥ 1.98`, exactly one prime is capped; it has
  `v_p(a) z_p ≥ 1.03`, and `H(a) ≥ 0.03`.
* `assigned_shape` : an assigned integer `stockIndex q' p' j'` in which `p` is repeated is
  `p^j` or `p^j q'` with `j = v_p`.
* `mass_prime_pow` : `W(p^j) = j z_p`.
* `sharp_errorSize`: `E = Δ + 2 + 3 f₀ ≤ (18 + 1203 L K) √n` for sharp records.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem capped_prime (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (a : ℕ)
    (hV : hotCapped P z a < 39/20) (hW : 99/50 ≤ mass P z a) :
    ∃ p, p ∈ P ∧ 103/100 ≤ z p * (a.factorization p : ℝ) ∧ 3/100 ≤ loss P z a := by
  have t0 : ∀ q ∈ P, 0 ≤ min 1 (z q * (a.factorization q : ℝ)) := fun q hq =>
    le_min zero_le_one (mul_nonneg (hz q hq) (Nat.cast_nonneg _))
  have diff : mass P z a - hotCapped P z a = ∑ q ∈ P,
      (z q * (a.factorization q : ℝ) - min 1 (z q * (a.factorization q : ℝ))) := by
    unfold mass hotCapped; rw [sum_sub_distrib]
  have ex : ∃ p ∈ P, 1 < z p * (a.factorization p : ℝ) := by
    by_contra hcon
    push Not at hcon
    have : ∑ q ∈ P, (z q * (a.factorization q : ℝ) -
        min 1 (z q * (a.factorization q : ℝ))) = 0 :=
      sum_eq_zero (fun q hq => by rw [min_eq_right (hcon q hq)]; ring)
    linarith
  obtain ⟨p, hp, big⟩ := ex
  have others : ∀ q ∈ P, q ≠ p → z q * (a.factorization q : ℝ) ≤ 1 := by
    intro q hq ne
    by_contra hcon
    push Not at hcon
    have sub : ({p, q} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · rw [h]; exact hp
      · rw [mem_singleton.mp h]; exact hq
    have h2 := sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => t0 x hx)
      (f := fun x => min 1 (z x * (a.factorization x : ℝ)))
    rw [sum_pair (Ne.symm ne), min_eq_left big.le, min_eq_left hcon.le] at h2
    unfold hotCapped at hV
    linarith
  have single : ∑ q ∈ P, (z q * (a.factorization q : ℝ) -
      min 1 (z q * (a.factorization q : ℝ))) = z p * (a.factorization p : ℝ) - 1 := by
    rw [sum_eq_single p (fun q hq ne => by rw [min_eq_right (others q hq ne)]; ring)
      (fun h => absurd hp h), min_eq_left big.le]
  refine ⟨p, hp, by linarith, ?_⟩
  unfold loss layer
  have a1 : 49/50 ≤ min 1 (max (mass P z a - 1) 0) :=
    le_min (by norm_num) (le_max_of_le_left (by linarith))
  have a2 : min 1 (max (hotCapped P z a - 1) 0) ≤ 19/20 :=
    (min_le_right _ _).trans (max_le (by linarith) (by norm_num))
  linarith

theorem assigned_shape (a p q' p' j' : ℕ) (hq' : q'.Prime) (hp' : p'.Prime)
    (hj' : 2 ≤ j') (h2 : 2 ≤ a.factorization p) (e : a = stockIndex q' p' j') :
    a = p ^ (a.factorization p) ∨ (q' ≠ p ∧ a = p ^ (a.factorization p) * q') := by
  have r1 : p' = p := (stock_repeated hq' hp' hj' p).mp (by rw [← e]; exact h2)
  subst r1
  have f := stock_factorization hq' hp' j' p'
  rw [if_pos rfl, ← e] at f
  rw [f]
  unfold stockIndex at e
  split at e
  · left; exact e
  · rename_i ne
    right; exact ⟨fun h => ne h.symm, e⟩

theorem mass_prime_pow (P : Finset ℕ) (z : ℕ → ℝ) (p j : ℕ) (pp : p.Prime) (hp : p ∈ P) :
    mass P z (p^j) = z p * j := by
  unfold mass
  rw [sum_eq_single p]
  · rw [pp.factorization_pow, Finsupp.single_eq_same]
  · intro q _ ne
    rw [pp.factorization_pow, Finsupp.single_apply, if_neg (Ne.symm ne)]
    simp
  · exact fun h => absurd hp h

/-- `E = Δ + 2 + 3 f₀ = O(√n)` for sharp records. -/
theorem sharp_errorSize : ∃ L : ℕ, 1 ≤ L ∧ ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b →
      errorSize n M T ≤ ((18 + 1203 * L * K : ℕ) : ℝ) * (n.sqrt:ℝ) := by
  obtain ⟨L, lp, hL⟩ := private_count
  refine ⟨L, lp, fun K => ?_⟩
  filter_upwards [hL K, eventually_ge_atTop 2401] with n hcount hn
  intro A M s T b r hΔ d al
  have fr := hcount A M s T b r hΔ d al
  have t1 : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  unfold errorSize
  have a1 : ((fringe T M).card:ℝ) ≤ 5 * (n.sqrt:ℝ) + 400 * L * (deficit n:ℝ) := by
    exact_mod_cast fr
  have a2 : (deficit n:ℝ) ≤ K * (n.sqrt:ℝ) := by exact_mod_cast hΔ
  have a3 : (1:ℝ) ≤ (n.sqrt:ℝ) := by exact_mod_cast t1
  have a4 : (1:ℝ) ≤ L := by exact_mod_cast lp
  have a5 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have a6 : (0:ℝ) ≤ (K:ℝ) * (n.sqrt:ℝ) := by positivity
  have a7 : (K:ℝ) * (n.sqrt:ℝ) ≤ L * (K * (n.sqrt:ℝ)) := by nlinarith
  have a8 : 400 * (L:ℝ) * (deficit n:ℝ) ≤ 400 * (L * (K * (n.sqrt:ℝ))) := by nlinarith
  push_cast
  nlinarith

end
end Sharp708

#print axioms Sharp708.capped_prime
#print axioms Sharp708.assigned_shape
#print axioms Sharp708.sharp_errorSize

import SharpSites

/-!
# Eventual exact value: covers from exponent tables

A family of groups at sites is described here by a table `m x v` (the number of copies of the
prime `v` placed at the site `x`) instead of by individual occurrences. Occurrences with the
same prime label are interchangeable, so only the column sums matter.

* `replicate_list` : a list with `e v` copies of every `v`.
* `cover_of_mult` : if `v ^ m x v ∣ x` and the column sums are at most the supply `N v`, the
  product `∏ v ^ N v` splits into loads `load x ∣ x` and a list of leftover primes, with
  `#leftover + Σ m = Σ N`.
* `pair_supply` : for rows `p a * q a`, `∏ p a * q a = ∏ v ^ N v` with `Σ N = 2·#rows`.
-/

namespace Eventual708
open Finset

/-- A list with `e v` copies of each `v ∈ l`. -/
theorem replicate_list (l : List ℕ) (e : ℕ → ℕ) :
    ∃ L : List ℕ, (∀ d ∈ L, d ∈ l) ∧ L.prod = (l.map (fun v => v ^ e v)).prod ∧
      L.length = (l.map e).sum := by
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons v l ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih
    refine ⟨List.replicate (e v) v ++ L, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · rw [List.eq_of_mem_replicate h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h1 d h)
    · rw [List.prod_append, List.prod_replicate, h2, List.map_cons, List.prod_cons]
    · rw [List.length_append, List.length_replicate, h3, List.map_cons, List.sum_cons]

/-- Loads and leftover primes from an exponent table. -/
theorem cover_of_mult (X Pr : Finset ℕ) (N : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
    (hP : ∀ v ∈ Pr, v.Prime)
    (h1 : ∀ x ∈ X, ∀ v ∈ Pr, v ^ m x v ∣ x)
    (h2 : ∀ v ∈ Pr, ∑ x ∈ X, m x v ≤ N v) :
    ∃ (load : ℕ → ℕ) (L : List ℕ), (∀ x ∈ X, load x ∣ x) ∧
      (∀ x, ∀ v : ℕ, v.Prime → v ∣ load x → v ∈ Pr) ∧ (∀ d ∈ L, d ∈ Pr) ∧
      ∏ v ∈ Pr, v ^ N v = (∏ x ∈ X, load x) * L.prod ∧
      L.length + ∑ x ∈ X, ∑ v ∈ Pr, m x v = ∑ v ∈ Pr, N v := by
  classical
  obtain ⟨L, hL1, hL2, hL3⟩ := replicate_list Pr.toList (fun v => N v - ∑ x ∈ X, m x v)
  refine ⟨fun x => ∏ v ∈ Pr, v ^ m x v, L, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply Sharp708.prod_dvd_of_pairwise_coprime Pr (fun v => v ^ m x v) x (h1 x hx)
    intro i hi j hj hij
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hP i hi) (hP j hj)).mpr hij)
  · intro x v hv hd
    obtain ⟨w, hw, hvw⟩ := (hv.prime.dvd_finsetProd_iff _).mp hd
    have e := (Nat.prime_dvd_prime_iff_eq hv (hP w hw)).mp (hv.dvd_of_dvd_pow hvw)
    rw [e]
    exact hw
  · intro d hd
    exact Finset.mem_toList.mp (hL1 d hd)
  · rw [hL2, Finset.prod_map_toList, Finset.prod_comm, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v hv
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    have := h2 v hv
    omega
  · rw [hL3, Finset.sum_map_toList, Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    have := h2 v hv
    omega

/-- The supply of the prime `v` in the rows `p a * q a`. -/
def supply (R : Finset ℕ) (p q : ℕ → ℕ) (v : ℕ) : ℕ :=
  (R.filter (fun a => p a = v)).card + (R.filter (fun a => q a = v)).card

theorem prod_fiber (R : Finset ℕ) (p : ℕ → ℕ) (Pr : Finset ℕ) (h : ∀ a ∈ R, p a ∈ Pr) :
    ∏ a ∈ R, p a = ∏ v ∈ Pr, v ^ (R.filter (fun a => p a = v)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to h]
  apply Finset.prod_congr rfl
  intro v _
  rw [Finset.prod_congr rfl (fun a ha => (mem_filter.mp ha).2), Finset.prod_const]

theorem pair_supply (R : Finset ℕ) (p q : ℕ → ℕ) (Pr : Finset ℕ)
    (hp : ∀ a ∈ R, p a ∈ Pr) (hq : ∀ a ∈ R, q a ∈ Pr) :
    ∏ a ∈ R, p a * q a = ∏ v ∈ Pr, v ^ supply R p q v ∧
      ∑ v ∈ Pr, supply R p q v = 2 * R.card := by
  constructor
  · rw [Finset.prod_mul_distrib, prod_fiber R p Pr hp, prod_fiber R q Pr hq,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun v _ => (pow_add _ _ _).symm)
  · unfold supply
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_card_fiberwise hp,
      ← Finset.card_eq_sum_card_fiberwise hq]
    omega

end Eventual708

#print axioms Eventual708.cover_of_mult
#print axioms Eventual708.pair_supply

import SharpSmall
import SharpWitness

/-!
# Short intervals: arithmetic and counting lemmas for `U = o(n)`

* `mass_list`      : `W_f(x) = Σ` of `f` over the prime factors of `x` with multiplicity.
* `two_big`, `three_big` : at most two prime occurrences of size `≳ √M / B^{20/19}` in an
  integer `≤ M`, and the cofactor of two of them is at most `B³`.
* `pow_dominates`  : `E^{5B} ≤ 2^{4E}` eventually.
* `big_power`      : `p^{4E} ≥ M^B` for a prime with `B ≤ E` and `M^19 < E^40 p^38`.
* `big_count`      : at most `4n/B` primes have `E_p ≥ B`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem mass_list (P : Finset ℕ) (f : ℕ → ℝ) (x : ℕ) (sub : x.primeFactors ⊆ P) :
    mass P f x = (x.primeFactorsList.map f).sum := by
  rw [Finset.sum_list_map_count]
  change _ = ∑ m ∈ x.primeFactors, _
  unfold mass
  rw [← Finset.sum_subset sub (fun p _ hp => by
    have : x.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
    rw [this]; simp)]
  apply sum_congr rfl
  intro p _
  rw [Nat.primeFactorsList_count_eq, nsmul_eq_mul, mul_comm]

theorem sum_map_ite' (l : List ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ) :
    (l.map (fun x => if p x then f x else 0)).sum =
      ((l.filter (fun x => decide (p x))).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem product_append' (xs ys : List ℕ) : product (xs ++ ys) = product xs * product ys := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp only [List.cons_append, product, ih, Nat.mul_assoc]

theorem product_pos' (xs : List ℕ) (h : ∀ x ∈ xs, 0 < x) : 0 < product xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    exact Nat.mul_pos (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem two_big (M B p q rest : ℕ) (hp : M^19 < B^40 * p^38) (hq : M^19 < B^40 * q^38)
    (hb : p * q * rest ≤ M) (hB : 1 ≤ B) : rest ≤ B^3 := by
  by_contra h
  push Not at h
  have h1 : M^38 < B^80 * (p*q)^38 := by
    calc M^38 = M^19 * M^19 := by ring
      _ < (B^40 * p^38) * (B^40 * q^38) := Nat.mul_lt_mul'' hp hq
      _ = B^80 * (p*q)^38 := by ring
  have h2 : (p*q*rest)^38 ≤ M^38 := Nat.pow_le_pow_left hb 38
  have h3 : (B^3)^38 < rest^38 := Nat.pow_lt_pow_left h (by norm_num)
  have h4 : B^80 ≤ (B^3)^38 := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hB (by norm_num)
  have pq0 : 0 < (p*q)^38 := by
    rcases Nat.eq_zero_or_pos ((p*q)^38) with h0 | h0
    · rw [h0] at h1; simp at h1
    · exact h0
  have h5 : B^80 * (p*q)^38 < rest^38 * (p*q)^38 :=
    Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h4 h3) pq0
  have h6 : (p*q*rest)^38 = rest^38 * (p*q)^38 := by ring
  rw [h6] at h2
  exact absurd (h1.trans h5) (not_lt.mpr h2)

theorem three_big (M B p q t : ℕ) (hp : M^19 < B^40 * p^38) (hq : M^19 < B^40 * q^38)
    (ht : M^19 < B^40 * t^38) (hb : p * q * t ≤ M) (hM : B^120 ≤ M^19) : False := by
  have h1 : M^57 < B^120 * (p*q*t)^38 := by
    calc M^57 = M^19 * M^19 * M^19 := by ring
      _ < (B^40 * p^38) * (B^40 * q^38) * (B^40 * t^38) :=
        Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hp hq) ht
      _ = B^120 * (p*q*t)^38 := by ring
  have h2 : (p*q*t)^38 ≤ M^38 := Nat.pow_le_pow_left hb 38
  have h3 : B^120 * (p*q*t)^38 ≤ M^19 * M^38 := Nat.mul_le_mul hM h2
  have h4 : M^19 * M^38 = M^57 := by ring
  omega

theorem pow_dominates (B : ℕ) : ∀ᶠ E : ℕ in atTop, E^(5*B) ≤ 2^(4*E) := by
  filter_upwards [log_small (5*B)] with E hE
  have h1 : E < 2^(Nat.log 2 E + 1) := Nat.lt_pow_succ_log_self (by norm_num) E
  have h2 : Nat.log 2 E ≤ Nat.log 2 (2*E) := Nat.log_mono_right (by omega)
  have h3 : E.sqrt ≤ E := Nat.sqrt_le_self E
  calc E^(5*B) ≤ (2^(Nat.log 2 E + 1))^(5*B) := Nat.pow_le_pow_left h1.le _
    _ = 2^((Nat.log 2 E + 1) * (5*B)) := by rw [← pow_mul]
    _ ≤ 2^(4*E) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- A prime of multiplicity at least `B` has `p^{4E} ≥ M^B`, once `n` is large. -/
theorem big_power (B : ℕ) : ∃ N : ℕ, ∀ (M p E : ℕ), N ≤ M → 2 ≤ p → B ≤ E →
    M^19 < E^40 * p^38 → M^B ≤ p^(4*E) := by
  obtain ⟨E0, h0⟩ := eventually_atTop.mp (pow_dominates B)
  refine ⟨E0^5 + 1, ?_⟩
  intro M p E hM hp hE hex
  have Mpos : 0 < M := by omega
  rcases le_or_gt M (p^4) with big | small
  · calc M^B ≤ M^E := Nat.pow_le_pow_right Mpos hE
      _ ≤ (p^4)^E := Nat.pow_le_pow_left big E
      _ = p^(4*E) := by rw [← pow_mul]
  · -- `p^4 < M`, so `E^5 > M`
    have h1 : p^38 ≤ M^10 := by
      calc p^38 ≤ p^40 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = (p^4)^10 := by rw [← pow_mul]
        _ ≤ M^10 := Nat.pow_le_pow_left small.le 10
    have h2 : M^19 < E^40 * M^10 := lt_of_lt_of_le hex (Nat.mul_le_mul_left _ h1)
    have h3 : M^8 < E^40 := by
      have e : M^19 = M^9 * M^10 := by ring
      rw [e] at h2
      have h9 : M^9 < E^40 := lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
      exact lt_of_le_of_lt (Nat.pow_le_pow_right Mpos (by norm_num)) h9
    have h4 : M < E^5 := by
      have e : E^40 = (E^5)^8 := by rw [← pow_mul]
      rw [e] at h3
      exact lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _) h3
    have h5 : E0 ≤ E := by
      by_contra hc
      push Not at hc
      have : E^5 ≤ E0^5 := Nat.pow_le_pow_left hc.le 5
      omega
    have h6 := h0 E h5
    calc M^B ≤ (E^5)^B := Nat.pow_le_pow_left h4.le B
      _ = E^(5*B) := by rw [← pow_mul]
      _ ≤ 2^(4*E) := h6
      _ ≤ p^(4*E) := Nat.pow_le_pow_left hp _

/-- At most `4n/B` primes of `T ≤ M^n` have `p^{4E_p} ≥ M^B`. -/
theorem big_count (M n B T : ℕ) (S : Finset ℕ) (hM : 2 ≤ M) (hT : 0 < T) (le : T ≤ M^n)
    (sub : S ⊆ T.primeFactors)
    (h : ∀ p ∈ S, M^B ≤ p^(4 * T.factorization p)) : B * S.card ≤ 4*n := by
  have h1 : ∏ p ∈ S, p^(T.factorization p) ∣ T := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hT.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  have h2 : ∏ p ∈ S, p^(T.factorization p) ≤ M^n := (Nat.le_of_dvd hT h1).trans le
  have h3 : (M^B)^S.card ≤ (∏ p ∈ S, p^(T.factorization p))^4 := by
    rw [← Finset.prod_pow, ← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    rw [← pow_mul, mul_comm]
    exact h p hp
  have h4 : M^(B * S.card) ≤ M^(4*n) := by
    calc M^(B * S.card) = (M^B)^S.card := by rw [pow_mul]
      _ ≤ (∏ p ∈ S, p^(T.factorization p))^4 := h3
      _ ≤ (M^n)^4 := Nat.pow_le_pow_left h2 4
      _ = M^(4*n) := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_right (by omega)).mp h4

end
end Sharp708

#print axioms Sharp708.mass_list
#print axioms Sharp708.two_big
#print axioms Sharp708.big_power
#print axioms Sharp708.big_count

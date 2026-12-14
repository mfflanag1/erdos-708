import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

/-! A finite second moment estimate and zero density for bounded prime support. -/

namespace Sharp708
open Finset Filter

namespace SparsePairs
noncomputable section

def rate (p : Nat.Primes) : ℝ := 1 / (p.val : ℝ)
def hit (p : Nat.Primes) (i : ℕ) : ℝ := if p.val ∣ i+1 then 1 else 0
def mean (P : Finset Nat.Primes) : ℝ := ∑ p ∈ P, rate p
def count (P : Finset Nat.Primes) (i : ℕ) : ℝ := ∑ p ∈ P, hit p i

theorem large_mean (L : ℝ) : ∃ P : Finset Nat.Primes, L < mean P := by
  by_contra! h
  exact Nat.Primes.not_summable_one_div
    (summable_of_sum_le (fun _ => by dsimp; positivity) h)

theorem hit_sum (p : Nat.Primes) (M : ℕ) :
    ∑ i ∈ range M, hit p i = ((M / p.val : ℕ) : ℝ) := by
  simp only [hit, sum_boole, Nat.card_multiples]

theorem first (P : Finset Nat.Primes) (M : ℕ) :
    (M:ℝ) * mean P - P.card ≤ ∑ i ∈ range M, count P i := by
  unfold count mean
  rw [sum_comm, mul_sum]
  have he : (P.card:ℝ) = ∑ _p ∈ P, (1:ℝ) := by simp
  rw [he, ← sum_sub_distrib]
  apply sum_le_sum
  intro p _
  rw [hit_sum, rate, mul_one_div, sub_le_iff_le_add]
  have hp := p.property.pos
  rw [div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < p.val), add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := M) hp).le

theorem two_hits (p q : Nat.Primes) (M : ℕ) :
    (∑ i ∈ range M, hit p i * hit q i) ≤
      M * (rate p * rate q) + (if p = q then M * rate p else 0) := by
  by_cases he : p = q
  · subst q
    rw [if_pos rfl]
    have same : ∀ i, hit p i * hit p i = hit p i := by
      intro i
      unfold hit
      split <;> simp
    simp_rw [same]
    rw [hit_sum]
    unfold rate
    rw [mul_one_div (M:ℝ) (p.val:ℝ)]
    exact le_add_of_nonneg_of_le (by positivity) Nat.cast_div_le
  · have hc := (Nat.coprime_primes p.property q.property).mpr
      (show p.val ≠ q.val from fun h => he (Subtype.ext h))
    have pair : ∀ i, hit p i * hit q i =
        (if p.val * q.val ∣ i+1 then (1:ℝ) else 0) := by
      intro i
      have hiff : p.val * q.val ∣ i+1 ↔ p.val ∣ i+1 ∧ q.val ∣ i+1 :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
         fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [hit, hiff]
      split_ifs <;> first | rfl | simp_all
    simp_rw [pair]
    rw [sum_boole, Nat.card_multiples, if_neg he, add_zero]
    have h : ((M / (p.val*q.val) : ℕ) : ℝ) ≤ M / ((p.val*q.val : ℕ):ℝ) :=
      Nat.cast_div_le
    unfold rate
    rw [Nat.cast_mul] at h
    rw [div_mul_div_comm, one_mul, mul_one_div]
    exact h

theorem second (P : Finset Nat.Primes) (M : ℕ) :
    (∑ i ∈ range M, count P i ^ 2) ≤ M * mean P ^ 2 + M * mean P := by
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ i ∈ range M, hit p i * hit q i := by
      simp only [count, sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        ((M:ℝ) * (rate p * rate q) + (if p = q then M * rate p else 0)) :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => two_hits p q M
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      unfold mean
      rw [sq, sum_mul]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      simp [hp]

theorem variance (P : Finset Nat.Primes) (M : ℕ) :
    (∑ i ∈ range M, (count P i - mean P)^2) ≤ ((M:ℝ) + 2*P.card)*mean P := by
  have hn : 0 ≤ mean P := sum_nonneg fun _ _ => by unfold rate; positivity
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul]
  nlinarith only [second P M, mul_le_mul_of_nonneg_right (first P M) hn]

theorem count_le (P : Finset Nat.Primes) (i : ℕ) :
    count P i ≤ ((i+1).primeFactors.card : ℝ) := by
  let S := P.filter fun p => p.val ∣ i+1
  have sub : S.image Subtype.val ⊆ (i+1).primeFactors := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact Nat.mem_primeFactors.mpr ⟨p.property, (mem_filter.mp hp).2, Nat.succ_ne_zero _⟩
  have hc := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at hc
  simp only [count, hit, sum_boole]
  exact_mod_cast hc

theorem small_support_bound (P : Finset Nat.Primes) (M r : ℕ) (X : Finset ℕ)
    (hX : ∀ x ∈ X, 0 < x ∧ x ≤ M ∧ x.primeFactors.card ≤ r)
    (hr : 2*(r:ℝ) ≤ mean P) :
    X.card * (mean P / 2)^2 ≤ ((M:ℝ) + 2*P.card)*mean P := by
  let f : ℕ → ℕ := fun x => x-1
  have sub : X.image f ⊆ range M := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx0,hxM,_⟩ := hX x hx
    apply mem_range.mpr
    dsimp [f]
    omega
  have inj : Set.InjOn f X := by
    intro x hx y hy he
    have hx0 := (hX x hx).1
    have hy0 := (hX y hy).1
    dsimp [f] at he
    omega
  calc
    _ = ∑ _x ∈ X, (mean P / 2)^2 := by simp
    _ ≤ ∑ i ∈ X.image f, (count P i - mean P)^2 := by
      rw [sum_image inj]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hx0,_,hxr⟩ := hX x hx
      have hx1 : f x + 1 = x := Nat.sub_add_cancel hx0
      have hc := count_le P (f x)
      rw [hx1] at hc
      have hle : (x.primeFactors.card:ℝ) ≤ r := by exact_mod_cast hxr
      rw [← neg_sq (count P (f x) - mean P)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ ≤ ∑ i ∈ range M, (count P i - mean P)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := variance P M

end
end SparsePairs

open SparsePairs

/-- For each fixed support size, the integers of that support size or smaller
have density zero. The threshold is uniform over all sets X in [1,M]. -/
theorem bounded_support_density (r k : ℕ) : ∀ᶠ M : ℕ in atTop,
    ∀ X : Finset ℕ, (∀ x ∈ X, 0 < x ∧ x ≤ M ∧ x.primeFactors.card ≤ r) →
      k * X.card ≤ M := by
  obtain ⟨P,hP⟩ := large_mean (2*(r:ℝ) + 8*k)
  have hpos : 0 < mean P := by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
  have hr : 2*(r:ℝ) ≤ mean P := by linarith [Nat.cast_nonneg (α := ℝ) k]
  filter_upwards [eventually_ge_atTop (2*P.card)] with M hM
  intro X hX
  have hv := small_support_bound P M r X hX hr
  have hM' : 2*(P.card:ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (X.card:ℝ)*mean P ≤ 8*M := by
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [hv, mul_le_mul_of_nonneg_right hM' hpos.le]
  have hk : 8*(k:ℝ) ≤ mean P := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have h2 : (k:ℝ)*X.card ≤ M := by
    nlinarith only [h1, mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg X.card)]
  exact_mod_cast h2

/-- The semiprime density input in §9. This includes squares. -/
theorem semiprime_density (k : ℕ) : ∀ᶠ M : ℕ in atTop,
    ∀ X : Finset ℕ, (∀ x ∈ X, x ≤ M ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x = p*q) →
      k * X.card ≤ M := by
  filter_upwards [bounded_support_density 2 k] with M hM
  intro X hX
  apply hM X
  intro x hx
  obtain ⟨hle,p,q,hp,hq,rfl⟩ := hX x hx
  refine ⟨Nat.mul_pos hp.pos hq.pos, hle, ?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  exact (card_union_le _ _).trans (by simp)

/-- A set of at least n/2 semiprimes forces M/n → ∞. -/
theorem semiprime_width (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ (M : ℕ) (X : Finset ℕ), n ≤ M → n ≤ 2*X.card →
      (∀ x ∈ X, x ≤ M ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x = p*q) → k*n ≤ M := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (semiprime_density (2*k))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro M X hM hsize hX
  calc
    _ ≤ k*(2*X.card) := Nat.mul_le_mul_left _ hsize
    _ = 2*k*X.card := by ring
    _ ≤ M := hN M (hn.trans hM) X hX

end Sharp708

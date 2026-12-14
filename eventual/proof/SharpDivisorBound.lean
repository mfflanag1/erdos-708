import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! Uniform divisor estimates for the list arguments in §§7–8 of Sharp708. -/

namespace Sharp708
open Finset Filter

private theorem local_divisor_bound (p e k : ℕ) (hp : 2 ≤ p) :
    (e+1)^k ≤ (if p < 2^k then k.factorial * 2^k else 1) * p^e := by
  split
  · calc
      _ ≤ (e+1).ascFactorial k := Nat.pow_succ_le_ascFactorial _ _
      _ = k.factorial * (e+k).choose k := Nat.ascFactorial_eq_factorial_mul_choose _ _
      _ ≤ k.factorial * 2^(e+k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = k.factorial * 2^k * 2^e := by rw [add_comm e, pow_add, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e)
  · rename_i h
    rw [one_mul]
    calc
      _ ≤ (2^e)^k := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := e)) k
      _ = (2^k)^e := pow_right_comm _ _ _
      _ ≤ p^e := Nat.pow_le_pow_left (le_of_not_gt h) e

/-- A uniform power bound with a constant independent of m. -/
theorem divisor_power_bound (k m : ℕ) (hm : m ≠ 0) :
    m.divisors.card ^ k ≤ (k.factorial * 2^k) ^ (2^k) * m := by
  let P := m.primeFactors
  let Q := P.filter (fun p => p < 2^k)
  have hq : Q.card ≤ 2^k := by
    have hs : Q ⊆ range (2^k) := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card hs
  have heq : (∏ p ∈ P, p ^ m.factorization p) = m := by
    simpa only [Finsupp.prod, Nat.support_factorization, P] using
      Nat.prod_factorization_pow_eq_self hm
  rw [Nat.card_divisors hm, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ P, (if p < 2^k then k.factorial * 2^k else 1) * p ^ m.factorization p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
        local_divisor_bound p _ k (Nat.mem_primeFactors.mp hp).1.two_le
    _ = (k.factorial * 2^k)^Q.card * m := by
      rw [prod_mul_distrib, heq, ← prod_filter, prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (Nat.mul_pos (Nat.factorial_pos k) (by positivity)) hq)

/-- Use a single threshold for every argument up to n^D, including m = 0. -/
theorem divisor_uniform (k D : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, m ≤ n^D → m.divisors.card ^ k ≤ n := by
  let j := k*(D+1)
  filter_upwards [eventually_ge_atTop ((j.factorial * 2^j) ^ (2^j)),
    eventually_ge_atTop 1] with n hn hn1
  intro m hm
  by_cases hz : m = 0
  · subst m
    rcases k with _ | k
    · simpa using hn1
    · simp
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero D)).mp
  rw [← pow_mul, pow_succ, mul_comm (n^D)]
  exact (divisor_power_bound j m hz).trans (Nat.mul_le_mul hn hm)

/-- Real-exponent version for comparisons with polynomial error budgets. -/
theorem divisor_uniform_rpow (D : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n^D → (m.divisors.card : ℝ) ≤ (n : ℝ)^ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have h : 1 < ε * k := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hk
  have hk0 : k ≠ 0 := by intro hz; norm_num [hz] at h
  filter_upwards [divisor_uniform k D, eventually_ge_atTop 1] with n hn hn1
  intro m hm
  apply le_of_pow_le_pow_left₀ hk0 (by positivity : (0:ℝ) ≤ (n:ℝ)^ε)
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  exact le_trans (show (m.divisors.card:ℝ)^k ≤ n by exact_mod_cast hn m hm)
    (by simpa using Real.rpow_le_rpow_of_exponent_le h1 h.le)

end Sharp708

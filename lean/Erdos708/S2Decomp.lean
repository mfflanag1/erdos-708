import Mathlib
import Erdos708.S2Basic

/-!
# §2.2: the decomposition (8)

For a finite set `S` of primes and exponents `v`, put `Y S v = ∏_{q∈S} q^{v q}`. Then

  Hn(Y S v) = Σ_{p∈S} Hn(p^{v p})
    + Σ_{p∈S} Σ_{r∈S, r<p} Σ_{i<v p} Σ_{j<v r} E_{plist(Y(S_{<r}) v)} ψ_{p,r,i,j},

where `ψ_{p,r,i,j}(s) = E_{plist(p^i r^j)} D2(z_p, z_r)(s + ·) ≥ 0`.
This is the manuscript's (8) with prefixes indexed from zero.
-/

namespace Erdos708

open Finset

noncomputable section

/-- `Y S v = ∏_{q∈S} q^{v q}`. -/
def Y (S : Finset ℕ) (v : ℕ → ℕ) : ℕ := ∏ q ∈ S, q ^ v q

lemma Y_ne_zero {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (v : ℕ → ℕ) : Y S v ≠ 0 :=
  prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (hS q hq).ne_zero

/-- The kernel of a cross term. -/
def psi (z : ℕ → ℝ) (p r i j : ℕ) (s : ℝ) : ℝ :=
  Ex (plist z (p ^ i * r ^ j)) (fun u => D2 (z p) (z r) (s + u))

lemma psi_nonneg {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) (p r i j : ℕ) (s : ℝ) :
    0 ≤ psi z p r i j s :=
  Ex_nonneg _ (plist_nonneg hz _) _ fun _ _ _ => D2_nonneg (hz p).1 (hz r).1 _

lemma tele2 (F : ℕ → ℕ → ℝ) (a b : ℕ) :
    F a b - F a 0 - F 0 b + F 0 0 =
      ∑ i ∈ range a, ∑ j ∈ range b, (F (i + 1) (j + 1) - F (i + 1) j - F i (j + 1) + F i j) := by
  have h : ∀ i, ∑ j ∈ range b, (F (i + 1) (j + 1) - F (i + 1) j - F i (j + 1) + F i j) =
      (F (i + 1) b - F i b) - (F (i + 1) 0 - F i 0) := by
    intro i
    have e : ∀ j, F (i + 1) (j + 1) - F (i + 1) j - F i (j + 1) + F i j =
        (F (i + 1) (j + 1) - F i (j + 1)) - (F (i + 1) j - F i j) := fun j => by ring
    simp only [e]
    exact sum_range_sub (fun j => F (i + 1) j - F i j) b
  simp only [h]
  rw [sum_sub_distrib, sum_range_sub (fun i => F i b), sum_range_sub (fun i => F i 0)]
  ring

/-- Two-dimensional telescoping of the mixed difference of two prime powers. -/
lemma mixed_block (z : ℕ → ℝ) {y p r : ℕ} (hy : y ≠ 0) (hp : p.Prime) (hr : r.Prime) (a b : ℕ) :
    Hn z (y * p ^ a * r ^ b) - Hn z (y * p ^ a) - Hn z (y * r ^ b) + Hn z y =
      ∑ i ∈ range a, ∑ j ∈ range b, Ex (plist z y) (psi z p r i j) := by
  have := tele2 (fun i j => Hn z (y * p ^ i * r ^ j)) a b
  simp only [pow_zero, mul_one] at this
  rw [this]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hy' : y * p ^ i * r ^ j ≠ 0 :=
    mul_ne_zero (mul_ne_zero hy (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hr.ne_zero)
  have hm := Hn_mixed z hy' hp hr
  have e1 : y * p ^ (i + 1) * r ^ (j + 1) = y * p ^ i * r ^ j * p * r := by ring
  have e2 : y * p ^ (i + 1) * r ^ j = y * p ^ i * r ^ j * p := by ring
  have e3 : y * p ^ i * r ^ (j + 1) = y * p ^ i * r ^ j * r := by ring
  simp only [e1, e2, e3]
  rw [hm, mul_assoc, Ex_plist_mul z hy (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hr.ne_zero))]
  rfl

lemma filter_insert_lt {m r : ℕ} (S : Finset ℕ) (h : ¬ m < r) :
    (insert m S).filter (· < r) = S.filter (· < r) := by
  rw [filter_insert, if_neg h]

lemma filter_all_lt {m : ℕ} {S : Finset ℕ} (h : ∀ x ∈ S, x < m) : S.filter (· < m) = S :=
  filter_true_of_mem h

/-- The marginal of one prime power, telescoped over the smaller primes. -/
lemma marginal (z : ℕ → ℝ) {m : ℕ} (hm : m.Prime) (v : ℕ → ℕ) (a : ℕ) :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q < m) →
      Hn z (Y S v * m ^ a) - Hn z (Y S v) = Hn z (m ^ a) +
        ∑ r ∈ S, ∑ i ∈ range a, ∑ j ∈ range (v r),
          Ex (plist z (Y (S.filter (· < r)) v)) (psi z m r i j) := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _; simp [Y, Hn_one]
  | insert r0 S hlt ih =>
    intro hS
    have hr0 := (hS r0 (mem_insert_self _ _)).1
    have hS' : ∀ q ∈ S, q.Prime ∧ q < m := fun q hq => hS q (mem_insert_of_mem hq)
    have hnot : r0 ∉ S := fun h => lt_irrefl _ (hlt r0 h)
    have hy := Y_ne_zero (fun q hq => (hS' q hq).1) v
    have hYi : Y (insert r0 S) v = Y S v * r0 ^ v r0 := by
      rw [Y, prod_insert hnot, mul_comm]; rfl
    have hblock := mixed_block z hy hm hr0 a (v r0)
    rw [sum_insert hnot, hYi, filter_insert_lt S (lt_irrefl r0), filter_all_lt hlt]
    have hrest : ∀ r ∈ S, (insert r0 S).filter (· < r) = S.filter (· < r) := fun r hr =>
      filter_insert_lt S (not_lt.2 (hlt r hr).le)
    have hsumS : ∑ r ∈ S, ∑ i ∈ range a, ∑ j ∈ range (v r),
          Ex (plist z (Y ((insert r0 S).filter (· < r)) v)) (psi z m r i j) =
        ∑ r ∈ S, ∑ i ∈ range a, ∑ j ∈ range (v r),
          Ex (plist z (Y (S.filter (· < r)) v)) (psi z m r i j) :=
      sum_congr rfl fun r hr => by rw [hrest r hr]
    rw [hsumS]
    have e : Y S v * r0 ^ v r0 * m ^ a = Y S v * m ^ a * r0 ^ v r0 := by ring
    rw [e]
    have := ih hS'
    linarith

/-- The decomposition (8) over an explicit prime set. -/
theorem decomp_Y (z : ℕ → ℝ) (v : ℕ → ℕ) :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      Hn z (Y S v) = ∑ p ∈ S, Hn z (p ^ v p) +
        ∑ p ∈ S, ∑ r ∈ S.filter (· < p), ∑ i ∈ range (v p), ∑ j ∈ range (v r),
          Ex (plist z (Y (S.filter (· < r)) v)) (psi z p r i j) := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _; simp [Y, Hn_one]
  | insert m S hlt ih =>
    intro hS
    have hm := hS m (mem_insert_self _ _)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hnot : m ∉ S := fun h => lt_irrefl _ (hlt m h)
    have hYi : Y (insert m S) v = Y S v * m ^ v m := by
      rw [Y, prod_insert hnot, mul_comm]; rfl
    have hmarg := marginal z hm v (v m) S fun q hq => ⟨hS' q hq, hlt q hq⟩
    rw [hYi, sum_insert hnot, sum_insert hnot, filter_insert_lt S (lt_irrefl m),
      filter_all_lt hlt]
    have hrest : ∀ p ∈ S, (insert m S).filter (· < p) = S.filter (· < p) := fun p hp =>
      filter_insert_lt S (not_lt.2 (hlt p hp).le)
    have hsumS : ∑ p ∈ S, ∑ r ∈ (insert m S).filter (· < p), ∑ i ∈ range (v p),
          ∑ j ∈ range (v r), Ex (plist z (Y ((insert m S).filter (· < r)) v)) (psi z p r i j) =
        ∑ p ∈ S, ∑ r ∈ S.filter (· < p), ∑ i ∈ range (v p),
          ∑ j ∈ range (v r), Ex (plist z (Y ((insert m S).filter (· < r)) v)) (psi z p r i j) :=
      sum_congr rfl fun p hp => by rw [hrest p hp]
    rw [hsumS]
    have hrest2 : ∀ p ∈ S, ∀ r ∈ S.filter (· < p),
        ∑ i ∈ range (v p), ∑ j ∈ range (v r),
          Ex (plist z (Y ((insert m S).filter (· < r)) v)) (psi z p r i j) =
        ∑ i ∈ range (v p), ∑ j ∈ range (v r),
          Ex (plist z (Y (S.filter (· < r)) v)) (psi z p r i j) := fun p hp r hr => by
      rw [hrest r (mem_filter.1 hr).1]
    rw [sum_congr rfl fun p hp => sum_congr rfl (hrest2 p hp)]
    have hsumM : ∑ r ∈ S, ∑ i ∈ range (v m), ∑ j ∈ range (v r),
          Ex (plist z (Y ((insert m S).filter (· < r)) v)) (psi z m r i j) =
        ∑ r ∈ S, ∑ i ∈ range (v m), ∑ j ∈ range (v r),
          Ex (plist z (Y (S.filter (· < r)) v)) (psi z m r i j) :=
      sum_congr rfl fun r hr => by rw [hrest r hr]
    rw [hsumM]
    have := ih hS'
    linarith

/-- The `r`-smooth part of `x`: `∏_{q | x, q < r} q^{v_q(x)}`. -/
def sp (r x : ℕ) : ℕ := Y (x.primeFactors.filter (· < r)) x.factorization

lemma Y_primeFactors {x : ℕ} (hx : x ≠ 0) : Y x.primeFactors x.factorization = x := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hx]
  rw [Finsupp.prod, Nat.support_factorization]; rfl

/-- (8) for an integer. -/
theorem decomp (z : ℕ → ℝ) {x : ℕ} (hx : x ≠ 0) :
    Hn z x = ∑ p ∈ x.primeFactors, Hn z (p ^ x.factorization p) +
      ∑ p ∈ x.primeFactors, ∑ r ∈ x.primeFactors.filter (· < p),
        ∑ i ∈ range (x.factorization p), ∑ j ∈ range (x.factorization r),
          Ex (plist z (sp r x)) (psi z p r i j) := by
  have := decomp_Y z x.factorization x.primeFactors fun q hq => Nat.prime_of_mem_primeFactors hq
  rw [Y_primeFactors hx] at this
  exact this

end

end Erdos708

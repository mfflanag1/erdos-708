import Mathlib
import Erdos708.Main

/-!
# The interval lemma (6): definitions and one-step recurrences

`Sm r a b` is the `w_r`-mass of the integers in `(a, b]`; `Fr`, `Gr`, `Rr` are the manuscript's
`F_r`, `G_r`, `R_r` (§3). The cutoff `r` is any natural number: `w_r` only sees primes `< r`,
so passing from `r` to `r + 1` changes nothing unless `r` is prime (`Sm_step`, `Gr_step`).

The last block fixes the interface of §3.3 and §4.1: `Vb`, `Db`, `Tb` are the manuscript's
`V`, `D`, `T` (indexed by `b`), and `RSHyp` collects the Rosser–Schoenfeld (1962) estimates
(3.2), (3.5), (3.17), (3.18), which are assumed, not proved.
-/

namespace Erdos708

open Finset

noncomputable section

/-- `w_r`-mass of the interval `(a, b]`. -/
def Sm (r a b : ℕ) : ℝ := ∑ m ∈ Ioc a b, wr r m

/-- `F_r(N)`. -/
def Fr (r N : ℕ) : ℝ := Sm r 0 N

/-- `G_r(N)`: the mass of the `r`-smooth integers up to `N`. -/
def Gr (r N : ℕ) : ℝ := ∑ m ∈ (Ioc 0 N).filter (Smooth r), wr r m

/-- `R_r(N)`: the mass of the integers up to `N` with a prime factor `≥ r`. -/
def Rr (r N : ℕ) : ℝ := ∑ m ∈ (Ioc 0 N).filter (fun m => ¬ Smooth r m), wr r m

/-- `Ω_{<r}(m)`. -/
def Omr (r m : ℕ) : ℕ := ∑ q ∈ m.primeFactors.filter (· < r), m.factorization q

lemma wr_eq_Omr (r m : ℕ) : wr r m = (1 / 2 : ℝ) ^ Omr r m := wr_eq r m

lemma Omr_eq_range (r m : ℕ) : Omr r m = ∑ q ∈ range r, m.factorization q := by
  rw [Omr]
  have h1 : m.primeFactors.filter (· < r) ⊆ range r := fun q hq => by
    simp only [mem_filter] at hq; exact mem_range.2 hq.2
  refine sum_subset h1 fun q hq hq' => ?_
  have : q ∉ m.primeFactors := fun h => hq' (mem_filter.2 ⟨h, mem_range.1 hq⟩)
  rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at this

lemma wr_eq_range (r m : ℕ) : wr r m = (1 / 2 : ℝ) ^ ∑ q ∈ range r, m.factorization q := by
  rw [wr_eq_Omr, Omr_eq_range]

lemma wr_pos (r m : ℕ) : 0 < wr r m := by rw [wr_eq_Omr]; positivity

lemma wr_nonneg (r m : ℕ) : 0 ≤ wr r m := (wr_pos r m).le

lemma wr_le_one (r m : ℕ) : wr r m ≤ 1 := by
  rw [wr_eq_Omr]; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma lemma6_iff : Lemma6 ↔ ∀ r, r.Prime → ∀ s N, Rr r N ≤ Sm r s (s + N) := by
  have h : ∀ s N : ℕ, Icc (s + 1) (s + N) = Ioc s (s + N) := fun s N => by
    ext x; simp only [mem_Icc, mem_Ioc]; omega
  simp only [Lemma6, Rr, Sm, h, Icc_one_eq_Ioc]

lemma wr_le_two {r : ℕ} (hr : r ≤ 2) (m : ℕ) : wr r m = 1 := by
  rw [wr_eq_range, sum_eq_zero, pow_zero]
  intro q hq
  have : ¬ q.Prime := fun h => by have := h.two_le; simp at hq; omega
  exact Nat.factorization_eq_zero_of_not_prime m this

lemma wr_succ_of_not_prime {r : ℕ} (hr : ¬ r.Prime) (m : ℕ) : wr (r + 1) m = wr r m := by
  rw [wr_eq_range, wr_eq_range, sum_range_succ, Nat.factorization_eq_zero_of_not_prime m hr,
    add_zero]

lemma wr_succ_prime {r : ℕ} (hr : r.Prime) (m : ℕ) :
    wr (r + 1) m = wr r m * (1 / 2 : ℝ) ^ (m.factorization r) := by
  rw [wr_eq_range, wr_eq_range, sum_range_succ, pow_add]

lemma wr_div_pow {r : ℕ} (hr : r.Prime) {j m : ℕ} (hd : r ^ j ∣ m) : wr r (m / r ^ j) = wr r m := by
  rw [wr_eq_range, wr_eq_range, Nat.factorization_div hd]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  rw [hr.factorization_pow, Finsupp.tsub_apply, Finsupp.single_apply,
    if_neg (by simp at hq; omega), Nat.sub_zero]

lemma Sm_nonneg (r a b : ℕ) : 0 ≤ Sm r a b := sum_nonneg fun m _ => wr_nonneg r m

lemma Sm_mono {r a a' b b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') : Sm r a b ≤ Sm r a' b' :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc ha hb) fun m _ _ => wr_nonneg r m

lemma Sm_le (r a b : ℕ) : Sm r a b ≤ ((b - a : ℕ) : ℝ) := by
  calc Sm r a b ≤ ∑ m ∈ Ioc a b, (1 : ℝ) := sum_le_sum fun m _ => wr_le_one r m
    _ = _ := by simp

lemma Sm_le_two {r : ℕ} (hr : r ≤ 2) (a b : ℕ) : Sm r a b = ((b - a : ℕ) : ℝ) := by
  simp [Sm, wr_le_two hr]

lemma Sm_succ_of_not_prime {r : ℕ} (hr : ¬ r.Prime) (a b : ℕ) : Sm (r + 1) a b = Sm r a b := by
  simp only [Sm, wr_succ_of_not_prime hr]

/-- Multiples of `d` in `(a, b]`, indexed by their quotients. -/
lemma sum_Ioc_dvd {d : ℕ} (hd : 0 < d) (a b : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Ioc a b, (if d ∣ m then f (m / d) else 0) = ∑ y ∈ Ioc (a / d) (b / d), f y := by
  rw [← sum_filter]
  refine sum_nbij' (· / d) (d * ·) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_Ioc] at hm
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hm
    simp only [mem_Ioc, Nat.mul_div_cancel_left k hd]
    exact ⟨(Nat.div_lt_iff_lt_mul hd).2 (by linarith [mul_comm d k]),
      (Nat.le_div_iff_mul_le hd).2 (by linarith [mul_comm d k])⟩
  · intro y hy
    simp only [mem_Ioc] at hy
    simp only [mem_filter, mem_Ioc, dvd_mul_right, and_true]
    exact ⟨by have := (Nat.div_lt_iff_lt_mul hd).1 hy.1; linarith [mul_comm d y],
      by have := (Nat.le_div_iff_mul_le hd).1 hy.2; linarith [mul_comm d y]⟩
  · intro m hm
    simp only [mem_filter] at hm
    exact Nat.mul_div_cancel' hm.2
  · intro y _; exact Nat.mul_div_cancel_left y hd
  · intro m _; rfl

/-- `2^{-v} = 1 − Σ_{j ≤ v} 2^{-j}`. -/
lemma half_pow_eq (v : ℕ) : (1 / 2 : ℝ) ^ v = 1 - ∑ j ∈ Icc 1 v, (1 / 2 : ℝ) ^ j := by
  induction v with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), pow_succ]
    linarith

lemma factorization_lt {r m : ℕ} (hr : r.Prime) (hm : m ≠ 0) : m.factorization r < m := by
  have h1 : r ^ m.factorization r ∣ m := Nat.ordProj_dvd m r
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h1
  have h3 : m.factorization r < 2 ^ m.factorization r := Nat.lt_two_pow_self
  have h4 : 2 ^ m.factorization r ≤ r ^ m.factorization r := Nat.pow_le_pow_left hr.two_le _
  omega

/-- The one-step recurrence at a prime cutoff, on an arbitrary interval. -/
lemma Sm_step {r : ℕ} (hr : r.Prime) (a b : ℕ) :
    Sm (r + 1) a b = Sm r a b - ∑ j ∈ Icc 1 b, (1 / 2 : ℝ) ^ j * Sm r (a / r ^ j) (b / r ^ j) := by
  have hpt : ∀ m ∈ Ioc a b, wr (r + 1) m = wr r m -
      ∑ j ∈ Icc 1 b, (if r ^ j ∣ m then (1 / 2 : ℝ) ^ j * wr r (m / r ^ j) else 0) := by
    intro m hm
    have hm0 : m ≠ 0 := by simp at hm; omega
    have hv : m.factorization r ≤ b := by
      have := factorization_lt hr hm0; simp at hm; omega
    rw [wr_succ_prime hr, half_pow_eq, mul_sub, mul_one, mul_sum]
    congr 1
    rw [← sum_subset (Icc_subset_Icc_right hv)]
    · refine sum_congr rfl fun j hj => ?_
      have hj' : r ^ j ∣ m := (hr.pow_dvd_iff_le_factorization hm0).2 (mem_Icc.1 hj).2
      rw [if_pos hj', wr_div_pow hr hj', mul_comm]
    · intro j hj hj'
      have : ¬ r ^ j ∣ m := fun h => hj' (mem_Icc.2 ⟨(mem_Icc.1 hj).1,
        (hr.pow_dvd_iff_le_factorization hm0).1 h⟩)
      rw [if_neg this]
  rw [Sm, sum_congr rfl hpt, sum_sub_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Sm, mul_sum, ← sum_Ioc_dvd (pow_pos hr.pos j)]

lemma smooth_iff_fact (r n : ℕ) : Smooth r n ↔ ∀ q, r ≤ q → n.factorization q = 0 :=
  ⟨fun h _ hq => fact_of_smooth h hq, smooth_of_fact⟩

lemma Gr_le_two {r : ℕ} (hr : r ≤ 2) (N : ℕ) : Gr r N = if N = 0 then 0 else 1 := by
  have hf : (Ioc 0 N).filter (Smooth r) = (Ioc 0 N).filter (· = 1) := by
    ext m; simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hm, hs⟩; refine ⟨hm, ?_⟩
      have : m.primeFactors = ∅ := eq_empty_of_forall_notMem fun q hq => by
        have := hs q hq; have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
      rcases Nat.primeFactors_eq_empty.1 this with h | h <;> omega
    · rintro ⟨hm, rfl⟩; exact ⟨hm, fun q hq => by simp at hq⟩
  rw [Gr, hf, sum_congr rfl fun m _ => wr_le_two hr m, sum_const, nsmul_one, filter_eq']
  split_ifs with h1 h2 h2 <;> simp_all

lemma Gr_succ_of_not_prime {r : ℕ} (hr : ¬ r.Prime) (N : ℕ) : Gr (r + 1) N = Gr r N := by
  have hf : (Ioc 0 N).filter (Smooth (r + 1)) = (Ioc 0 N).filter (Smooth r) := by
    refine filter_congr fun m _ => ⟨fun h q hq => ?_, fun h q hq => by have := h q hq; omega⟩
    have h1 := h q hq
    have h2 : q ≠ r := fun e => hr (e ▸ Nat.prime_of_mem_primeFactors hq)
    omega
  rw [Gr, Gr, hf]
  exact sum_congr rfl fun m _ => wr_succ_of_not_prime hr m

/-- Smooth integers sorted by the exact power of the new prime `r`. -/
lemma Gr_step {r : ℕ} (hr : r.Prime) (N : ℕ) :
    Gr (r + 1) N = Gr r N + ∑ j ∈ Icc 1 N, (1 / 2 : ℝ) ^ j * Gr r (N / r ^ j) := by
  have hfd : ∀ {j m : ℕ}, r ^ j ∣ m → ∀ q, (m / r ^ j).factorization q =
      m.factorization q - if q = r then j else 0 := by
    intro j m h q
    rw [Nat.factorization_div h, hr.factorization_pow, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hq : q = r
    · subst hq; simp
    · rw [if_neg (Ne.symm hq), if_neg hq]
  have hpt : ∀ m ∈ Ioc 0 N, (if Smooth (r + 1) m then wr (r + 1) m else 0) =
      (if Smooth r m then wr r m else 0) + ∑ j ∈ Icc 1 N, (if r ^ j ∣ m then
        (1 / 2 : ℝ) ^ j * (if Smooth r (m / r ^ j) then wr r (m / r ^ j) else 0) else 0) := by
    intro m hm
    have hm0 : m ≠ 0 := by simp at hm; omega
    set v := m.factorization r with hv
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · have hs : Smooth (r + 1) m ↔ Smooth r m := by
        rw [smooth_iff_fact, smooth_iff_fact]
        refine ⟨fun h q hq => ?_, fun h q hq => h q (by omega)⟩
        rcases eq_or_lt_of_le hq with e | e
        · rw [← e, ← hv, h0]
        · exact h q e
      rw [sum_eq_zero, add_zero, wr_succ_prime hr, ← hv, h0, pow_zero, mul_one]
      · simp only [hs]
      · intro j hj
        have : ¬ r ^ j ∣ m := fun h => by
          have := (hr.pow_dvd_iff_le_factorization hm0).1 h; simp at hj; omega
        rw [if_neg this]
    · have hns : ¬ Smooth r m := fun h => by
        have := (smooth_iff_fact r m).1 h r le_rfl; omega
      have hvN : v ≤ N := by have := factorization_lt hr hm0; simp at hm; omega
      have hdv : r ^ v ∣ m := Nat.ordProj_dvd m r
      rw [if_neg hns, zero_add, sum_eq_single v]
      · rw [if_pos hdv, wr_div_pow hr hdv, wr_succ_prime hr, ← hv]
        have hs : Smooth r (m / r ^ v) ↔ Smooth (r + 1) m := by
          rw [smooth_iff_fact, smooth_iff_fact]
          refine ⟨fun h q hq => ?_, fun h q hq => ?_⟩
          · have := h q (by omega); rw [hfd hdv, if_neg (by omega)] at this; simpa using this
          · rw [hfd hdv]
            rcases eq_or_lt_of_le hq with e | e
            · subst e; simp [← hv]
            · rw [if_neg (by omega), h q e]
        by_cases h : Smooth (r + 1) m
        · rw [if_pos h, if_pos (hs.2 h)]; ring
        · rw [if_neg h, if_neg (fun h' => h (hs.1 h')), mul_zero]
      · intro j hj hjv
        by_cases hd : r ^ j ∣ m
        · have hjle := (hr.pow_dvd_iff_le_factorization hm0).1 hd
          have hns' : ¬ Smooth r (m / r ^ j) := fun h => by
            have := (smooth_iff_fact _ _).1 h r le_rfl
            rw [hfd hd, if_pos rfl] at this; omega
          rw [if_pos hd, if_neg hns', mul_zero]
        · rw [if_neg hd]
      · intro h; exact absurd (mem_Icc.2 ⟨hpos, hvN⟩) h
  rw [Gr, Gr, sum_filter, sum_filter, sum_congr rfl hpt, sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Gr, sum_filter, mul_sum]
  have := sum_Ioc_dvd (pow_pos hr.pos j) 0 N
    (fun y => (1 / 2 : ℝ) ^ j * if Smooth r y then wr r y else 0)
  rw [Nat.zero_div] at this
  rw [← this]

lemma Gr_nonneg (r N : ℕ) : 0 ≤ Gr r N := sum_nonneg fun m _ => wr_nonneg r m

lemma Rr_nonneg (r N : ℕ) : 0 ≤ Rr r N := sum_nonneg fun m _ => wr_nonneg r m

lemma Rr_eq (r N : ℕ) : Rr r N = Fr r N - Gr r N := by
  rw [Rr, Fr, Gr, Sm, ← sum_filter_add_sum_filter_not (Ioc 0 N) (Smooth r)]; ring

lemma Rr_eq_zero {r N : ℕ} (h : N < r) : Rr r N = 0 := by
  rw [Rr, filter_false_of_mem, sum_empty]
  intro m hm hns
  apply hns
  intro q hq
  have := Nat.le_of_mem_primeFactors hq
  simp at hm; omega

lemma Rr_mono (r : ℕ) {N N' : ℕ} (h : N ≤ N') : Rr r N ≤ Rr r N' :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right h))
    fun m _ _ => wr_nonneg r m

lemma Gr_mono (r : ℕ) {N N' : ℕ} (h : N ≤ N') : Gr r N ≤ Gr r N' :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right h))
    fun m _ _ => wr_nonneg r m

/-- The quotients of the multiples of `d` in `(a, a + N]` form an interval of length between
`⌊N/d⌋` and `⌈N/d⌉`. -/
lemma div_add_split (a N d : ℕ) (hd : 0 < d) : (a + N) / d = a / d + (a % d + N) / d := by
  conv_lhs => rw [← Nat.div_add_mod a d, add_assoc, Nat.mul_add_div hd]

lemma div_len_le (a N d : ℕ) (hd : 0 < d) : (a + N) / d - a / d ≤ (N + d - 1) / d := by
  rw [div_add_split a N d hd, Nat.add_sub_cancel_left]
  exact Nat.div_le_div_right (by have := Nat.mod_lt a hd; omega)

lemma div_len_ge (a N d : ℕ) (hd : 0 < d) : N / d ≤ (a + N) / d - a / d := by
  rw [div_add_split a N d hd, Nat.add_sub_cancel_left]
  exact Nat.div_le_div_right (by omega)

lemma div_le_div_len (a N d : ℕ) : a / d ≤ (a + N) / d := Nat.div_le_div_right (by omega)

/-! ### Interface for §3.3 and §4.1 -/

/-- `V` for the parameter `b`: the prime factors below `N / b` counted with multiplicity
over `[1, N]`, i.e. `Σ_{p ≤ N/b} Σ_j ⌊N/p^j⌋`. -/
def Vb (b N : ℕ) : ℕ := ∑ p ∈ (Iic (N / b)).filter Nat.Prime, ∑ j ∈ Icc 1 N, N / p ^ j

/-- `D = N − π(N/b)`. -/
def Db (b N : ℕ) : ℕ := N - Nat.primeCounting (N / b)

/-- `T` for `(a, b) = (3, 2)` (`b = 2`) and `(a, b) = (2, 1)` (otherwise). -/
def Tb (b N : ℕ) : ℝ :=
  if b = 2 then
    ((Nat.primeCounting N : ℝ) - Nat.primeCounting (N / 3)) +
      ((Nat.primeCounting (N / 2) : ℝ) - Nat.primeCounting (N / 3)) / 2
  else (Nat.primeCounting N : ℝ) - Nat.primeCounting (N / 2)

/-- The analytic input of §4.1 for one length `N`, in tangent-line form. -/
def TailBound (N : ℕ) : Prop :=
  ∀ b ∈ ({1, 2} : Finset ℕ), ∃ v : ℝ, 0 ≤ v ∧ (Vb b N : ℝ) ≤ v * Db b N ∧
    Tb b N ≤ Db b N * (1 / 2 : ℝ) ^ v

/-- Rosser and Schoenfeld, *Approximate formulas for some functions of prime numbers*,
Illinois J. Math. 6 (1962): (3.2) and (3.5) of Theorem 1 and Corollary 1, and (3.17), (3.18)
of Theorem 5 (with the existence of their constant `B`). Assumed, not proved here. -/
def RSHyp : Prop :=
  (∀ x : ℝ, 1 < x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) < x / Real.log x * (1 + 3 / (2 * Real.log x))) ∧
  (∀ x : ℝ, 17 ≤ x → x / Real.log x < Nat.primeCounting ⌊x⌋₊) ∧
  ∃ B : ℝ,
    (∀ x : ℝ, 1 < x → Real.log (Real.log x) + B - 1 / (2 * Real.log x ^ 2) <
        ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) ∧
    (∀ x : ℝ, 286 ≤ x → ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p <
        Real.log (Real.log x) + B + 1 / (2 * Real.log x ^ 2))

end

end Erdos708

import Mathlib
import Erdos708.Section2

/-!
# Main theorem: the interval lemma (6) implies the Erdős 708 bound

* `first_sums`: the per-prime sums `Σ H(p^{v_p})` transfer from `[1, M]` to the interval.
* `ineq1`: the sampled comparison (1), `Σ_{b∈I} H(b) ≥ Σ_{a≤M} (L(a) − 2)₊`.
* `star_of_lemma6`: (1) and the gap (2) give the interface `Star M K` of §1.
* `erdos708_of_lemma6`: for every width `M`, shift `K` and `A ⊆ [1, M]`, some
  `B ⊆ [K+1, K+M]` with `|B| ≤ 2|A|` has `∏A ∣ ∏B`.
-/

namespace Erdos708

open Finset

noncomputable section

lemma Icc_one_eq_Ioc (M : ℕ) : Icc 1 M = Ioc 0 M := by
  ext x; simp only [mem_Icc, mem_Ioc]; omega

lemma Hn_pow_mono {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    Hn z (p ^ i) ≤ Hn z (p ^ (i + 1)) := by
  simp only [Hn, plist_pow z hp, List.replicate_succ, Ex_cons]
  have hl : ∀ a ∈ List.replicate i (z p), 0 ≤ a := fun a ha => by
    rw [List.eq_of_mem_replicate ha]; exact (hz p).1
  have := Ex_mono _ hl fp (fun x => fp (x + z p)) fun x _ _ => fp_mono (by linarith [(hz p).1])
  linarith

/-- `h(v_p x)` as a sum of increments over the prime powers dividing `x`. -/
lemma Hn_pow_tele (z : ℕ → ℝ) {p x B : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hB : x.factorization p ≤ B) :
    Hn z (p ^ x.factorization p) = ∑ i ∈ range B,
      (if p ^ (i + 1) ∣ x then Hn z (p ^ (i + 1)) - Hn z (p ^ i) else 0) := by
  have h1 : Hn z (p ^ x.factorization p) =
      ∑ i ∈ range (x.factorization p), (Hn z (p ^ (i + 1)) - Hn z (p ^ i)) := by
    rw [sum_range_sub (fun i => Hn z (p ^ i)), pow_zero, Hn_one, sub_zero]
  rw [h1, ← sum_range_add_sum_Ico _ hB]
  have h2 : ∑ i ∈ Ico (x.factorization p) B,
      (if p ^ (i + 1) ∣ x then Hn z (p ^ (i + 1)) - Hn z (p ^ i) else 0) = 0 :=
    sum_eq_zero fun i hi => by
      rw [if_neg]
      rw [hp.pow_dvd_iff_le_factorization hx]
      have := (mem_Ico.1 hi).1
      omega
  rw [h2, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [if_pos ((hp.pow_dvd_iff_le_factorization hx).2 (by have := mem_range.1 hi; omega))]

/-- The per-prime first sums transfer without loss. -/
lemma first_sums {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) {p : ℕ} (hp : p.Prime) (M K : ℕ) :
    ∑ a ∈ Icc 1 M, Hn z (p ^ a.factorization p) ≤
      ∑ b ∈ Icc (K + 1) (K + M), Hn z (p ^ b.factorization p) := by
  set B := K + M
  set δ : ℕ → ℝ := fun i => Hn z (p ^ (i + 1)) - Hn z (p ^ i)
  have hδ : ∀ i, 0 ≤ δ i := fun i => by simp only [δ]; linarith [Hn_pow_mono hz hp i]
  have hrepr : ∀ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ B) →
      ∑ x ∈ S, Hn z (p ^ x.factorization p) =
        ∑ i ∈ range B, δ i * (S.filter (p ^ (i + 1) ∣ ·)).card := by
    intro S hS
    rw [sum_congr rfl fun x hx => Hn_pow_tele z hp (by have := hS x hx; omega)
      (((Nat.factorization_lt p (by have := hS x hx; omega)).le).trans (hS x hx).2)]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hrepr _ (fun x hx => by have := mem_Icc.1 hx; omega),
    hrepr _ (fun x hx => by have := mem_Icc.1 hx; omega)]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hδ i)
  have h1 : ((Icc 1 M).filter (p ^ (i + 1) ∣ ·)).card = M / p ^ (i + 1) := by
    rw [Icc_one_eq_Ioc]; exact Nat.Ioc_filter_dvd_card_eq_div M _
  have h2 := card_multiples_ge K M (p ^ (i + 1)) (pow_pos hp.pos _)
  exact_mod_cast h1 ▸ h2

/-- The sampled comparison (1), with `H = 2 Hn`. -/
theorem ineq1 (h6 : Lemma6) {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) (M K : ℕ) :
    ∑ a ∈ Icc 1 M, max (Ln z a - 2) 0 / 2 ≤ ∑ b ∈ Icc (K + 1) (K + M), Hn z b := by
  set B := K + M
  set I := Icc (K + 1) (K + M)
  have hprime : ∀ t ∈ T4 B, t.1.1.Prime ∧ t.1.2.Prime := fun t ht => by
    simp only [T4, Pset, mem_product, mem_filter] at ht
    exact ⟨ht.1.1.2, ht.1.2.2⟩
  -- the source side
  have hsrc : ∑ a ∈ Icc 1 M, max (Ln z a - 2) 0 / 2 ≤
      ∑ p ∈ Pset B, ∑ a ∈ Icc 1 M, Hn z (p ^ a.factorization p) +
      ∑ t ∈ T4 B, ∑ a ∈ Icc 1 M, (if t.1.2 < t.1.1 ∧ ee t ∣ a ∧ ¬ Smooth t.1.2 (a / ee t)
        then Phi z t a else 0) := by
    rw [sum_comm, sum_comm (s := T4 B), ← sum_add_distrib]
    exact sum_le_sum fun a ha => per_source hz (by have := mem_Icc.1 ha; omega)
      (by have := mem_Icc.1 ha; omega)
  -- the target side
  have htgt : ∑ b ∈ I, Hn z b =
      ∑ p ∈ Pset B, ∑ b ∈ I, Hn z (p ^ b.factorization p) +
      ∑ t ∈ T4 B, ∑ b ∈ I, (if t.1.2 < t.1.1 ∧ ee t ∣ b then Phi z t b else 0) := by
    rw [sum_comm, sum_comm (s := T4 B), ← sum_add_distrib]
    exact sum_congr rfl fun b hb => decomp_flat z (by have := mem_Icc.1 hb; omega)
      (by have := mem_Icc.1 hb; omega)
  rw [htgt]
  refine hsrc.trans (add_le_add (sum_le_sum fun p hp => ?_) (sum_le_sum fun t ht => ?_))
  · exact first_sums hz (mem_filter.1 hp).2 M K
  · obtain ⟨⟨p, r⟩, ⟨i, j⟩⟩ := t
    obtain ⟨hpP, hrP⟩ := hprime _ ht
    simp only
    by_cases hrp : r < p
    · have e1 : ∑ a ∈ Icc 1 M, (if r < p ∧ ee ((p, r), (i, j)) ∣ a ∧
            ¬ Smooth r (a / ee ((p, r), (i, j))) then Phi z ((p, r), (i, j)) a else 0) =
          ∑ a ∈ (Icc 1 M).filter (fun a => ee ((p, r), (i, j)) ∣ a ∧
            ¬ Smooth r (a / ee ((p, r), (i, j)))), Phi z ((p, r), (i, j)) a := by
        rw [sum_filter]
        exact sum_congr rfl fun a _ => by
          by_cases hc : ee ((p, r), (i, j)) ∣ a ∧ ¬ Smooth r (a / ee ((p, r), (i, j)))
          · rw [if_pos ⟨hrp, hc⟩, if_pos hc]
          · rw [if_neg (fun h => hc h.2), if_neg hc]
      have e2 : ∑ b ∈ I, (if r < p ∧ ee ((p, r), (i, j)) ∣ b then Phi z ((p, r), (i, j)) b
            else 0) = ∑ b ∈ I.filter (ee ((p, r), (i, j)) ∣ ·), Phi z ((p, r), (i, j)) b := by
        rw [sum_filter]
        exact sum_congr rfl fun b _ => by
          by_cases hc : ee ((p, r), (i, j)) ∣ b
          · rw [if_pos ⟨hrp, hc⟩, if_pos hc]
          · rw [if_neg (fun h => hc h.2), if_neg hc]
      rw [e1, e2]
      have hrough : ∀ q ∈ (ee ((p, r), (i, j))).primeFactors, r ≤ q := by
        intro q hq
        rw [primeFactors_ee hpP hrP] at hq
        rcases mem_insert.1 hq with rfl | h
        · exact hrp.le
        · rw [mem_singleton.1 h]
      exact transfer h6 z hz hrP _ (fun s => psi_nonneg hz p r i j s)
        (Nat.pos_of_ne_zero (ee_ne_zero hpP hrP)) hrough K M
    · have h0 : ∀ a, (if r < p ∧ ee ((p, r), (i, j)) ∣ a ∧
          ¬ Smooth r (a / ee ((p, r), (i, j))) then Phi z ((p, r), (i, j)) a else 0) = 0 :=
        fun a => if_neg fun h => hrp h.1
      have h1 : ∀ b, (if r < p ∧ ee ((p, r), (i, j)) ∣ b then Phi z ((p, r), (i, j)) b
          else 0) = 0 := fun b => if_neg fun h => hrp h.1
      simp only [h0, h1, sum_const_zero, le_refl]

lemma Om_Y {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (v : ℕ → ℕ) : Om (Y S v) = ∑ q ∈ S, v q := by
  induction S using Finset.induction_on with
  | empty => simp [Y, Om_one]
  | insert q S hq ih =>
    have hq' := hS q (mem_insert_self _ _)
    have hS' : ∀ x ∈ S, x.Prime := fun x hx => hS x (mem_insert_of_mem hx)
    rw [Y, prod_insert hq, ← Y, Om_mul (pow_ne_zero _ hq'.ne_zero) (Y_ne_zero hS' v),
      Om_pow hq', ih hS', sum_insert hq]

/-- The weight in `Lemma6` is the manuscript's `w_r(m) = 2^{−Σ_{q<r} v_q(m)}`. -/
lemma wr_eq (r m : ℕ) :
    wr r m = (1 / 2 : ℝ) ^ (∑ q ∈ m.primeFactors.filter (· < r), m.factorization q) := by
  rw [wr, sp, Om_Y fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.1 hq).1]

/-- `¬ Smooth r m` says that `m` has a prime factor at least `r`, i.e. `P⁺(m) ≥ r`. -/
lemma not_smooth_iff (r m : ℕ) : ¬ Smooth r m ↔ ∃ q ∈ m.primeFactors, r ≤ q := by
  simp only [Smooth, not_forall, not_lt, exists_prop]

/-- §1's total price agrees with `Ln` for the prices extended by zero above `M`. -/
lemma Lz_eq_Ln (M : ℕ) (z : ℕ → ℝ) (x : ℕ) :
    Lz M z x = Ln (fun q => if q ≤ M then z q else 0) x := by
  classical
  unfold Lz Ln plist
  rw [Finset.sum_list_map_count, Nat.toFinset_factors]
  simp only [Nat.primeFactorsList_count_eq, nsmul_eq_mul]
  have h1 : ∑ q ∈ x.primeFactors, (x.factorization q : ℝ) * (if q ≤ M then z q else 0) =
      ∑ q ∈ x.primeFactors.filter (· ≤ M), z q * (x.factorization q : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [h1]
  symm
  refine sum_subset (fun q hq => ?_) (fun q hq hq' => ?_)
  · obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
    simp only [mem_filter, mem_range]
    exact ⟨by omega, Nat.prime_of_mem_primeFactors hq1⟩
  · have hqM : q ≤ M := by have := mem_range.1 (mem_filter.1 hq).1; omega
    have hnot : q ∉ x.primeFactors := fun h => hq' (mem_filter.2 ⟨h, hqM⟩)
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnot
    simp [hnot]

/-- (1) and (2) give the interface (★) of §1. -/
theorem star_of_lemma6 (h6 : Lemma6) (M K : ℕ) : Star M K := by
  intro z hz
  set z' : ℕ → ℝ := fun q => if q ≤ M then z q else 0 with hz'def
  have hz' : ∀ q, 0 ≤ z' q ∧ z' q ≤ 1 := fun q => by
    simp only [z']; split_ifs
    · exact hz q
    · exact ⟨le_rfl, zero_le_one⟩
  simp only [Lz_eq_Ln M z]
  have h1 := ineq1 h6 hz' M K
  have h2 : ∀ b, min 1 (fp (Ln z' b)) ≤ 2 * (fp (Ln z' b) - 2 * Hn z' b) := fun b =>
    gap (plist z' b) (plist_unit hz' b)
  have h3 : ∑ b ∈ Icc (K + 1) (K + M), min 1 (fp (Ln z' b)) ≤
      ∑ b ∈ Icc (K + 1) (K + M), 2 * (fp (Ln z' b) - 2 * Hn z' b) := sum_le_sum fun b _ => h2 b
  rw [← mul_sum, sum_sub_distrib, ← mul_sum] at h3
  have h4 : ∑ a ∈ Icc 1 M, max (Ln z' a - 2) 0 = 2 * ∑ a ∈ Icc 1 M, max (Ln z' a - 2) 0 / 2 := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [h4]
  linarith

/-- **Erdős 708 from the interval lemma (6).** For every width `M ≥ 1`, shift `K` and set
`A ⊆ [1, M]`, some `B ⊆ [K+1, K+M]` with `|B| ≤ 2|A|` has `∏A ∣ ∏B`. -/
theorem erdos708_of_lemma6 (h6 : Lemma6) (M K : ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    ∃ B ⊆ Icc (K + 1) (K + M), B.card ≤ 2 * A.card ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b :=
  sec1 M K (star_of_lemma6 h6 M K) A hA

end

end Erdos708

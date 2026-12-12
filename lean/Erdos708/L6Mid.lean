import Mathlib
import Erdos708.L6Basic

/-!
# §3.2: the interval lemma for cutoffs `r ≤ N/3`, by induction on the length

Assuming (6) at all shorter lengths, the shifted recurrence gives (11):
`Σ_J w_r − R_r(N) ≥ 1 + Σ_{p<r} t_p`. We show `t_2 ≥ −1/2` and `t_p ≥ 0` for `p ≥ 3`.
For `p ≥ 3` with `p² ≤ N` the first saving `C_p ≥ 1/2` suffices; for `p² > N` we need
`C_p(H) ≥ 1` at `H = ⌊N/p⌋ ≥ 3`, which holds except at `H = 4`. There we bound the five
quotients directly by their residues mod 12 (`five_le`), which replaces the manuscript's
prime-counting inequality (12). This argument needs no lower bound on `N`.
-/

namespace Erdos708

open Finset

noncomputable section

/-- Primes below `r`. -/
abbrev PB (r : ℕ) : Finset ℕ := (range r).filter Nat.Prime

lemma PB_succ (r : ℕ) : PB (r + 1) = if r.Prime then insert r (PB r) else PB r := by
  rw [PB, range_add_one, filter_insert]

lemma not_mem_PB (r : ℕ) : r ∉ PB r := by simp

/-! ### Full recurrences -/

lemma Sm_full (r a b : ℕ) : Sm r a b = ((b - a : ℕ) : ℝ) -
    ∑ q ∈ PB r, ∑ j ∈ Icc 1 b, (1 / 2 : ℝ) ^ j * Sm q (a / q ^ j) (b / q ^ j) := by
  induction r with
  | zero => simp [Sm_le_two (by norm_num : 0 ≤ 2), PB]
  | succ r ih =>
    rw [PB_succ]
    split_ifs with hr
    · rw [sum_insert (not_mem_PB r), Sm_step hr, ih]; ring
    · rw [Sm_succ_of_not_prime hr, ih]

lemma Fr_zero (r : ℕ) : Fr r 0 = 0 := by simp [Fr, Sm]

lemma Gr_zero (r : ℕ) : Gr r 0 = 0 := by simp [Gr]

lemma Rr_zero (r : ℕ) : Rr r 0 = 0 := by simp [Rr]

lemma Fr_full (r N : ℕ) : Fr r N = (N : ℝ) -
    ∑ q ∈ PB r, ∑ j ∈ Icc 1 N, (1 / 2 : ℝ) ^ j * Fr q (N / q ^ j) := by
  rw [Fr, Sm_full]; simp [Fr]

lemma Gr_full (r : ℕ) {N : ℕ} (hN : 1 ≤ N) : Gr r N = 1 +
    ∑ q ∈ PB r, ∑ j ∈ Icc 1 N, (1 / 2 : ℝ) ^ j * Gr q (N / q ^ j) := by
  induction r with
  | zero => rw [Gr_le_two (by norm_num : 0 ≤ 2), if_neg (by omega)]; simp [PB]
  | succ r ih =>
    rw [PB_succ]
    split_ifs with hr
    · rw [sum_insert (not_mem_PB r), Gr_step hr, ih]; ring
    · rw [Gr_succ_of_not_prime hr, ih]

lemma FG_full (r : ℕ) {N : ℕ} (hN : 1 ≤ N) : Fr r N + Gr r N = ((N : ℝ) + 1) -
    ∑ q ∈ PB r, ∑ j ∈ Icc 1 N, (1 / 2 : ℝ) ^ j * Rr q (N / q ^ j) := by
  rw [Fr_full, Gr_full r hN]
  simp only [Rr_eq, mul_sub, sum_sub_distrib]; ring

lemma R_full (r : ℕ) {N : ℕ} (hN : 1 ≤ N) : Rr r N = ((N : ℝ) - 1) -
    ∑ q ∈ PB r, ∑ j ∈ Icc 1 N, (1 / 2 : ℝ) ^ j * (Fr q (N / q ^ j) + Gr q (N / q ^ j)) := by
  rw [Rr_eq, Fr_full, Gr_full r hN]
  simp only [mul_add, sum_add_distrib]; ring

/-! ### Small facts -/

lemma Fr_mono (r : ℕ) {N N' : ℕ} (h : N ≤ N') : Fr r N ≤ Fr r N' := Sm_mono le_rfl h

lemma Gr_one (r : ℕ) : Gr r 1 = 1 := by
  have : (Ioc 0 1).filter (Smooth r) = {1} := by
    ext m; simp only [mem_filter, mem_Ioc, mem_singleton]
    constructor
    · rintro ⟨h, _⟩; omega
    · rintro rfl; exact ⟨by norm_num, fun q hq => by simp at hq⟩
  rw [Gr, this, sum_singleton, wr_eq_Omr]; simp [Omr]

lemma Fr_one (r : ℕ) : Fr r 1 = 1 := by
  rw [Fr, Sm]; simp [wr_eq_Omr, Omr]

lemma Fr_two (u : ℕ) : Fr 2 u = u := by rw [Fr, Sm_le_two le_rfl]; simp

lemma Rr_two (u : ℕ) : Rr 2 u = if u = 0 then 0 else (u : ℝ) - 1 := by
  rw [Rr_eq, Fr_two, Gr_le_two le_rfl]; split_ifs with h <;> simp [h]

lemma Gr_three_two : Gr 3 2 = 3 / 2 := by
  have := Gr_step Nat.prime_two 2
  rw [show (2 : ℕ) + 1 = 3 from rfl] at this
  rw [this, Gr_le_two le_rfl]
  norm_num [sum_Icc_succ_top, Gr_le_two le_rfl]

lemma geom_Icc_eq (M : ℕ) : ∑ j ∈ Icc 1 M, (1 / 2 : ℝ) ^ j = 1 - (1 / 2) ^ M := by
  induction M with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, pow_succ]; ring

lemma geom_Icc (M : ℕ) : ∑ j ∈ Icc 1 M, (1 / 2 : ℝ) ^ j ≤ 1 := by
  rw [geom_Icc_eq]; have : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
  linarith

lemma geom_tail_mid (k M : ℕ) : ∑ j ∈ Icc (k + 1) M, (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases le_or_gt (k + 1) (M + 1) with h | h
    · rcases eq_or_lt_of_le h with e | e
      · rw [← e, Icc_self, sum_singleton, pow_succ]; linarith [show (0:ℝ) ≤ (1/2)^k by positivity]
      · rw [sum_Icc_succ_top h]
        have h2 : ∑ j ∈ Icc (k + 1) M, (1 / 2 : ℝ) ^ j = (1 / 2) ^ k - (1 / 2) ^ M := by
          clear ih h
          induction M with
          | zero => omega
          | succ M ih2 =>
            rcases eq_or_lt_of_le (show k + 1 ≤ M + 1 by omega) with e2 | e2
            · rw [← e2, Icc_self, sum_singleton, pow_succ]; ring
            · rw [sum_Icc_succ_top (by omega), ih2 (by omega), pow_succ]; ring
        rw [h2, pow_succ]; linarith [show (0:ℝ) ≤ (1/2)^M by positivity]
    · rw [Icc_eq_empty (by omega), sum_empty]; positivity

/-- On any interval, `Σ w_3 ≥ F_3(u) − 1`. -/
lemma S3_lb (a u : ℕ) : Fr 3 u - 1 ≤ Sm 3 a (a + u) := by
  have h1 := Sm_step Nat.prime_two a (a + u)
  have h0 := Sm_step Nat.prime_two 0 u
  rw [show (2 : ℕ) + 1 = 3 from rfl] at h1 h0
  rw [Fr, h0, h1]
  simp only [Sm_le_two le_rfl, Nat.zero_div, Nat.sub_zero]
  have hle : ∀ j ∈ Icc 1 (a + u), (((a + u) / 2 ^ j - a / 2 ^ j : ℕ) : ℝ) ≤ (u / 2 ^ j : ℕ) + 1 := by
    intro j _
    have := div_len_le a u (2 ^ j) (by positivity)
    have h2 : (u + 2 ^ j - 1) / 2 ^ j ≤ u / 2 ^ j + 1 :=
      calc (u + 2 ^ j - 1) / 2 ^ j ≤ (u + 2 ^ j) / 2 ^ j := Nat.div_le_div_right (Nat.sub_le _ 1)
        _ = u / 2 ^ j + 1 := Nat.add_div_right u (by positivity)
    exact_mod_cast this.trans h2
  have hext : ∑ j ∈ Icc 1 u, (1 / 2 : ℝ) ^ j * ((u / 2 ^ j : ℕ) : ℝ) =
      ∑ j ∈ Icc 1 (a + u), (1 / 2 : ℝ) ^ j * ((u / 2 ^ j : ℕ) : ℝ) := by
    refine sum_subset (Icc_subset_Icc_right (by omega)) fun j hj hj' => ?_
    have : u < 2 ^ j := by
      have := Nat.lt_two_pow_self (n := j); simp at hj hj'; omega
    rw [Nat.div_eq_of_lt this]; simp
  rw [hext]
  have hsum : ∑ j ∈ Icc 1 (a + u), (1 / 2 : ℝ) ^ j * (((a + u) / 2 ^ j - a / 2 ^ j : ℕ) : ℝ) ≤
      ∑ j ∈ Icc 1 (a + u), (1 / 2 : ℝ) ^ j * ((u / 2 ^ j : ℕ) : ℝ) +
        ∑ j ∈ Icc 1 (a + u), (1 / 2 : ℝ) ^ j := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun j hj => by
      have := hle j hj; have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
      nlinarith
  have := geom_Icc (a + u)
  simp only [Nat.add_sub_cancel_left] at hsum ⊢
  linarith

/-! ### The saving `C_q(h)` -/

/-- Lower bound used for quotient sums at cutoff `p`: exact for `p = 2`, `F_3 − 1` for `p = 3`,
and `R_p` (the induction hypothesis) otherwise. -/
def LB (p u : ℕ) : ℝ :=
  if p = 2 then u else if p = 3 then (if u = 0 then 0 else Fr 3 u - 1) else Rr p u

lemma LB_two (u : ℕ) : LB 2 u = u := by simp [LB]

lemma LB_three {u : ℕ} (hu : u ≠ 0) : LB 3 u = Fr 3 u - 1 := by simp [LB, hu]

def Cq (q h : ℕ) : ℝ :=
  ∑ p ∈ PB q, ∑ i ∈ Icc 1 (h + 1), (1 / 2 : ℝ) ^ i * (LB p ((h + 1) / p ^ i) - Rr p (h / p ^ i))

section IH

variable {N : ℕ} (IH : ∀ N' < N, ∀ q, q.Prime → ∀ s, Rr q N' ≤ Sm q s (s + N'))
include IH

lemma LB_le {p : ℕ} (hp : p.Prime) {u : ℕ} (hu : u < N) (a L : ℕ) (hL : u ≤ L) :
    LB p u ≤ Sm p a (a + L) := by
  unfold LB
  split_ifs with h2 h3 h0
  · subst h2; rw [Sm_le_two le_rfl]; simp; exact_mod_cast hL
  · exact Sm_nonneg _ _ _
  · subst h3; exact (S3_lb a u).trans (Sm_mono le_rfl (by omega))
  · exact (IH u hu p hp a).trans (Sm_mono le_rfl (by omega))

/-- The shifted recurrence bounded by the induction hypothesis: the manuscript's
`Σ_{H+1 consecutive} w_q ≤ F_q(H) + G_q(H) − C_q(H)`. -/
lemma upper_X {q : ℕ} (h : ℕ) (hh : 1 ≤ h) (hN : h + 1 < N) (a : ℕ) :
    Sm q a (a + (h + 1)) ≤ Fr q h + Gr q h - Cq q h := by
  rw [Sm_full, FG_full q hh, Cq]
  have hR : ∀ p ∈ PB q, ∑ i ∈ Icc 1 (h + 1), (1 / 2 : ℝ) ^ i * Rr p (h / p ^ i) =
      ∑ i ∈ Icc 1 h, (1 / 2 : ℝ) ^ i * Rr p (h / p ^ i) := by
    intro p hp
    have hp' : p.Prime := (mem_filter.1 hp).2
    rw [sum_Icc_succ_top (by omega)]
    have : h / p ^ (h + 1) = 0 := Nat.div_eq_of_lt (by
      have := Nat.lt_pow_self (n := h + 1) hp'.one_lt; omega)
    rw [this, Rr_zero, mul_zero, add_zero]
  have key : ∀ p ∈ PB q, ∑ i ∈ Icc 1 (h + 1), (1 / 2 : ℝ) ^ i * LB p ((h + 1) / p ^ i) ≤
      ∑ i ∈ Icc 1 (a + (h + 1)), (1 / 2 : ℝ) ^ i *
        Sm p (a / p ^ i) ((a + (h + 1)) / p ^ i) := by
    intro p hp
    have hp' : p.Prime := (mem_filter.1 hp).2
    calc _ ≤ ∑ i ∈ Icc 1 (h + 1), (1 / 2 : ℝ) ^ i * Sm p (a / p ^ i) ((a + (h + 1)) / p ^ i) := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hd : 0 < p ^ i := pow_pos hp'.pos i
          have h1 := div_len_ge a (h + 1) (p ^ i) hd
          have h2 := div_le_div_len a (h + 1) (p ^ i)
          have hu : (h + 1) / p ^ i < N := lt_of_le_of_lt (Nat.div_le_self _ _) hN
          have := LB_le IH hp' hu (a / p ^ i) ((a + (h + 1)) / p ^ i - a / p ^ i) h1
          rwa [Nat.add_sub_cancel' h2] at this
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
          fun i _ _ => mul_nonneg (by positivity) (Sm_nonneg _ _ _)
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_congr rfl hR]
  have := sum_le_sum key
  simp only [Nat.add_sub_cancel_left]
  push_cast
  linarith

end IH

lemma LB_sub_nonneg {p : ℕ} (hp : p.Prime) (h i : ℕ) :
    0 ≤ LB p ((h + 1) / p ^ i) - Rr p (h / p ^ i) := by
  have hmono : h / p ^ i ≤ (h + 1) / p ^ i := Nat.div_le_div_right (by omega)
  unfold LB
  split_ifs with h2 h3 h0
  · subst h2
    have : Rr 2 (h / 2 ^ i) ≤ ((h / 2 ^ i : ℕ) : ℝ) := by
      rw [Rr_eq, Fr_two]; linarith [Gr_nonneg 2 (h / 2 ^ i)]
    have : ((h / 2 ^ i : ℕ) : ℝ) ≤ (((h + 1) / 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hmono
    linarith
  · have : h / p ^ i = 0 := Nat.le_zero.1 (h0 ▸ hmono)
    rw [this, Rr_zero]; simp
  · subst h3
    rcases Nat.eq_zero_or_pos (h / 3 ^ i) with hz | hz
    · rw [hz, Rr_zero]
      have := Fr_mono 3 (show 1 ≤ (h + 1) / 3 ^ i by omega); rw [Fr_one] at this; linarith
    · rw [Rr_eq]
      have := Fr_mono 3 hmono
      have := Gr_mono 3 (show 1 ≤ h / 3 ^ i by omega); rw [Gr_one] at this
      linarith
  · linarith [Rr_mono p hmono]

lemma Cq_nonneg (q h : ℕ) : 0 ≤ Cq q h :=
  sum_nonneg fun p hp => sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (LB_sub_nonneg (mem_filter.1 hp).2 h i)

/-- The `p = 2, i = 1` term of `C_q(h)`. -/
lemma Cq_ge_first {q : ℕ} (hq : 3 ≤ q) (h : ℕ) :
    (1 / 2 : ℝ) * ((((h + 1) / 2 : ℕ) : ℝ) - Rr 2 (h / 2)) ≤ Cq q h := by
  have h2 : 2 ∈ PB q := mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩
  rw [Cq, ← add_sum_erase _ _ h2]
  have hrest := sum_nonneg fun p (hp : p ∈ (PB q).erase 2) => sum_nonneg fun i (_ : i ∈ Icc 1 (h + 1)) =>
    mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ i)
      (LB_sub_nonneg (mem_filter.1 (mem_of_mem_erase hp)).2 h i)
  have hi : 1 ∈ Icc 1 (h + 1) := by simp
  rw [← add_sum_erase _ _ hi]
  have hrest2 := sum_nonneg fun i (_ : i ∈ (Icc 1 (h + 1)).erase 1) =>
    mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ i) (LB_sub_nonneg Nat.prime_two h i)
  simp only [LB_two, pow_one] at hrest2 ⊢
  linarith

lemma Cq_ge_half {q : ℕ} (hq : 3 ≤ q) {h : ℕ} (hh : 1 ≤ h) : 1 / 2 ≤ Cq q h := by
  refine le_trans ?_ (Cq_ge_first hq h)
  rw [Rr_two]
  split_ifs with h0
  · have : 1 ≤ (h + 1) / 2 := by omega
    have : (1 : ℝ) ≤ (((h + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  · have : h / 2 ≤ (h + 1) / 2 := Nat.div_le_div_right (by omega)
    have : ((h / 2 : ℕ) : ℝ) ≤ (((h + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith

lemma Cq_ge_one_odd {q : ℕ} (hq : 3 ≤ q) {h : ℕ} (hh : 3 ≤ h) (hodd : h % 2 = 1) :
    1 ≤ Cq q h := by
  refine le_trans ?_ (Cq_ge_first hq h)
  rw [Rr_two, if_neg (by omega)]
  have : (h + 1) / 2 = h / 2 + 1 := by omega
  rw [this]; push_cast; linarith

lemma Cq_ge_one_big {q : ℕ} (hq : 5 ≤ q) {h : ℕ} (hh : 6 ≤ h) : 1 ≤ Cq q h := by
  have h2 : 2 ∈ PB q := mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩
  have h3 : 3 ∈ (PB q).erase 2 :=
    mem_erase.2 ⟨by norm_num, mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_three⟩⟩
  have hnn : ∀ p ∈ PB q, ∀ i, 0 ≤ (1 / 2 : ℝ) ^ i * (LB p ((h + 1) / p ^ i) - Rr p (h / p ^ i)) :=
    fun p hp i => mul_nonneg (by positivity) (LB_sub_nonneg (mem_filter.1 hp).2 h i)
  rw [Cq, ← add_sum_erase _ _ h2, ← add_sum_erase _ _ h3]
  have hrest := sum_nonneg fun p (hp : p ∈ ((PB q).erase 2).erase 3) =>
    sum_nonneg fun i (_ : i ∈ Icc 1 (h + 1)) =>
      hnn p (mem_of_mem_erase (mem_of_mem_erase hp)) i
  -- p = 2: terms i = 1, 2
  have hi1 : 1 ∈ Icc 1 (h + 1) := by simp
  have hi2 : 2 ∈ (Icc 1 (h + 1)).erase 1 := by simp; omega
  have e2 := add_sum_erase (Icc 1 (h + 1))
    (fun i => (1 / 2 : ℝ) ^ i * (LB 2 ((h + 1) / 2 ^ i) - Rr 2 (h / 2 ^ i))) hi1
  have e2' := add_sum_erase ((Icc 1 (h + 1)).erase 1)
    (fun i => (1 / 2 : ℝ) ^ i * (LB 2 ((h + 1) / 2 ^ i) - Rr 2 (h / 2 ^ i))) hi2
  have r2 := sum_nonneg fun i (_ : i ∈ ((Icc 1 (h + 1)).erase 1).erase 2) => hnn 2 h2 i
  -- p = 3: term i = 1
  have e3 := add_sum_erase (Icc 1 (h + 1))
    (fun i => (1 / 2 : ℝ) ^ i * (LB 3 ((h + 1) / 3 ^ i) - Rr 3 (h / 3 ^ i))) hi1
  have r3 := sum_nonneg fun i (_ : i ∈ (Icc 1 (h + 1)).erase 1) =>
    hnn 3 (mem_of_mem_erase h3) i
  rw [← e2, ← e2', ← e3]
  -- the three explicit terms
  have t1 : 1 ≤ (((h + 1) / 2 ^ 1 : ℕ) : ℝ) - Rr 2 (h / 2 ^ 1) := by
    rw [Rr_two, if_neg (by omega)]
    have : h / 2 ≤ (h + 1) / 2 := Nat.div_le_div_right (by omega)
    have : ((h / 2 : ℕ) : ℝ) ≤ (((h + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    simp only [pow_one]; linarith
  have t2 : 1 ≤ (((h + 1) / 2 ^ 2 : ℕ) : ℝ) - Rr 2 (h / 2 ^ 2) := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Rr_two, if_neg (by omega)]
    have : h / 4 ≤ (h + 1) / 4 := Nat.div_le_div_right (by omega)
    have : ((h / 4 : ℕ) : ℝ) ≤ (((h + 1) / 4 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have t3 : 1 / 2 ≤ Fr 3 ((h + 1) / 3 ^ 1) - 1 - Rr 3 (h / 3 ^ 1) := by
    rw [Rr_eq]
    have := Fr_mono 3 (show h / 3 ^ 1 ≤ (h + 1) / 3 ^ 1 from Nat.div_le_div_right (by omega))
    have := Gr_mono 3 (show 2 ≤ h / 3 ^ 1 by simp; omega)
    rw [Gr_three_two] at this
    linarith
  rw [LB_three (show (h + 1) / 3 ^ 1 ≠ 0 by simp; omega)]
  simp only [LB_two] at r2 ⊢
  nlinarith

/-! ### Five consecutive integers (the case `⌊N/p⌋ = 4`) -/

/-- Exponent of `2^{-·}` seen through residues mod 12. -/
def e12 (m : ℕ) : ℕ :=
  (if m % 2 = 0 then 1 else 0) + (if m % 4 = 0 then 1 else 0) + (if m % 3 = 0 then 1 else 0)

lemma e12_mod (m : ℕ) : e12 m = e12 (m % 12) := by
  unfold e12
  rw [show m % 12 % 2 = m % 2 by omega, show m % 12 % 4 = m % 4 by omega,
    show m % 12 % 3 = m % 3 by omega]

lemma wr_le_e12 {q : ℕ} (hq : 5 ≤ q) {m : ℕ} (hm : m ≠ 0) : wr q m ≤ (1 / 2 : ℝ) ^ e12 m := by
  rw [wr_eq_range]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have h2 : 2 ∈ range q := by simp; omega
  have h3 : 3 ∈ (range q).erase 2 := by simp; omega
  rw [← add_sum_erase _ _ h2, ← add_sum_erase _ _ h3]
  have f2 : (if m % 2 = 0 then 1 else 0) + (if m % 4 = 0 then 1 else 0) ≤ m.factorization 2 := by
    split_ifs with a b b
    · have : 2 ^ 2 ∣ m := Nat.dvd_of_mod_eq_zero b
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hm).1 this
    · have : 2 ^ 1 ∣ m := by simpa using Nat.dvd_of_mod_eq_zero a
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hm).1 this; omega
    · omega
    · omega
  have f3 : (if m % 3 = 0 then 1 else 0) ≤ m.factorization 3 := by
    split_ifs with a
    · have : 3 ^ 1 ∣ m := by simpa using Nat.dvd_of_mod_eq_zero a
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hm).1 this; omega
    · omega
  unfold e12; omega

lemma five_sum (c : ℕ) (hc : c < 12) :
    ∑ i ∈ range 5, (1 / 2 : ℚ) ^ e12 ((c + 1 + i) % 12) ≤ 13 / 4 := by
  interval_cases c <;> simp [sum_range_succ, e12] <;> norm_num

lemma five_le {q : ℕ} (hq : 5 ≤ q) (a L : ℕ) (hL : L ≤ 5) : Sm q a (a + L) ≤ 13 / 4 := by
  calc Sm q a (a + L) ≤ Sm q a (a + 5) := Sm_mono le_rfl (by omega)
    _ = ∑ i ∈ range 5, wr q (a + 1 + i) := by
        rw [Sm, show Ioc a (a + 5) = Ico (a + 1) (a + 1 + 5) by ext; simp; omega,
          sum_Ico_eq_sum_range]
        simp
    _ ≤ ∑ i ∈ range 5, (1 / 2 : ℝ) ^ e12 ((a % 12 + 1 + i) % 12) := by
        refine sum_le_sum fun i _ => ?_
        rw [show (a % 12 + 1 + i) % 12 = (a + 1 + i) % 12 by omega, ← e12_mod]
        exact wr_le_e12 hq (by omega)
    _ ≤ 13 / 4 := by
        have := five_sum (a % 12) (Nat.mod_lt _ (by norm_num))
        have : ((∑ i ∈ range 5, (1 / 2 : ℚ) ^ e12 ((a % 12 + 1 + i) % 12) : ℚ) : ℝ) ≤
            ((13 / 4 : ℚ) : ℝ) := by exact_mod_cast this
        push_cast at this; exact this

lemma FG_four {q : ℕ} (hq : 5 ≤ q) : 9 / 2 ≤ Fr q 4 + Gr q 4 := by
  rw [FG_full q (by norm_num)]
  have h2 : 2 ∈ PB q := mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩
  rw [← add_sum_erase _ _ h2]
  have hz : ∑ p ∈ (PB q).erase 2, ∑ j ∈ Icc 1 4, (1 / 2 : ℝ) ^ j * Rr p (4 / p ^ j) = 0 := by
    refine sum_eq_zero fun p hp => sum_eq_zero fun j hj => ?_
    have hp' := (mem_filter.1 (mem_of_mem_erase hp)).2
    have hp3 : 3 ≤ p := by have := hp'.two_le; have := ne_of_mem_erase hp; omega
    rw [Rr_eq_zero, mul_zero]
    have : 4 / p ^ j ≤ 4 / p := Nat.div_le_div_left (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp'.pos (mem_Icc.1 hj).1) hp'.pos
    have : 4 / p ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hp'.pos]; omega
    omega
  rw [hz, show (Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide]
  simp [Rr_two]
  norm_num

/-! ### The induction step -/

lemma ceil_div_le_mid (N d : ℕ) (hd : 0 < d) : (N + d - 1) / d ≤ N / d + 1 :=
  calc (N + d - 1) / d ≤ (N + d) / d := Nat.div_le_div_right (Nat.sub_le _ 1)
    _ = N / d + 1 := Nat.add_div_right N hd

lemma sum_Icc_split (f : ℕ → ℝ) {k M : ℕ} (hk : k ≤ M) :
    ∑ j ∈ Icc 1 M, f j = ∑ j ∈ Icc 1 k, f j + ∑ j ∈ Icc (k + 1) M, f j := by
  have h1 : ∀ n, Icc 1 n = Ioc 0 n := fun n => by ext; simp only [mem_Icc, mem_Ioc]; omega
  have h2 : Icc (k + 1) M = Ioc k M := by ext; simp only [mem_Icc, mem_Ioc]; omega
  rw [h1, h1, h2, sum_Ioc_consecutive _ (Nat.zero_le k) hk]

/-- One term of (11). -/
def tm (q s N j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ j * (Fr q (N / q ^ j) + Gr q (N / q ^ j) - Sm q (s / q ^ j) ((s + N) / q ^ j))

lemma tm_big {N q : ℕ} (hq : q.Prime) (s j : ℕ) (hj : N < q ^ j) : -(1 / 2 : ℝ) ^ j ≤ tm q s N j := by
  unfold tm
  rw [Nat.div_eq_of_lt hj, Fr_zero, Gr_zero]
  have hd : 0 < q ^ j := pow_pos hq.pos j
  have hlen := div_len_le s N (q ^ j) hd
  have h1 : (N + q ^ j - 1) / q ^ j ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hd]; omega
  have := Sm_le q (s / q ^ j) ((s + N) / q ^ j)
  have : (((s + N) / q ^ j - s / q ^ j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hlen.trans h1
  have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
  nlinarith

lemma tm_four {N q : ℕ} (hq : 5 ≤ q) (s j : ℕ) (hj : N / q ^ j = 4) (hpos : 0 < q ^ j) :
    (1 / 2 : ℝ) ^ j * (5 / 4) ≤ tm q s N j := by
  unfold tm
  rw [hj]
  have hlen := div_len_le s N (q ^ j) hpos
  have hc : (N + q ^ j - 1) / q ^ j ≤ 5 := by
    have := ceil_div_le_mid N _ hpos; rw [hj] at this; exact this
  have h5 := five_le hq (s / q ^ j) ((s + N) / q ^ j - s / q ^ j) (by omega)
  rw [Nat.add_sub_cancel' (div_le_div_len s N (q ^ j))] at h5
  have := FG_four hq
  have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
  nlinarith

section Step

variable {N : ℕ} (IH : ∀ N' < N, ∀ q, q.Prime → ∀ s, Rr q N' ≤ Sm q s (s + N'))
include IH

lemma tm_small {q : ℕ} (hq : q.Prime) (hN6 : 6 ≤ N) (s j : ℕ) (hj1 : 1 ≤ j) (hj : q ^ j ≤ N) :
    (1 / 2 : ℝ) ^ j * Cq q (N / q ^ j) ≤ tm q s N j := by
  unfold tm
  have hd : 0 < q ^ j := pow_pos hq.pos j
  set h := N / q ^ j
  have hh : 1 ≤ h := (Nat.one_le_div_iff hd).2 hj
  have hq2 : 2 ≤ q ^ j := le_trans hq.two_le (by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ j := Nat.pow_le_pow_right hq.pos hj1)
  have hh2 : h ≤ N / 2 := Nat.div_le_div_left hq2 (by norm_num)
  have hlen := div_len_le s N (q ^ j) hd
  have hc : (N + q ^ j - 1) / q ^ j ≤ h + 1 := ceil_div_le_mid N _ hd
  have hX := upper_X IH (q := q) h hh (by omega) (s / q ^ j)
  have hmono : Sm q (s / q ^ j) ((s + N) / q ^ j) ≤ Sm q (s / q ^ j) (s / q ^ j + (h + 1)) :=
    Sm_mono le_rfl (by have := div_le_div_len s N (q ^ j); omega)
  have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
  nlinarith

/-- The total contribution of one prime `q` to (11). -/
lemma tq_bound {q r : ℕ} (hq : q.Prime) (hqr : q < r) (h3 : 3 * r ≤ N) (s : ℕ) :
    (if q = 2 then -(1 / 2 : ℝ) else 0) ≤ ∑ j ∈ Icc 1 (s + N), tm q s N j := by
  have hN6 : 6 ≤ N := by have := hq.two_le; omega
  have hN0 : N ≠ 0 := by omega
  have hqN : q ^ 1 ≤ N := by rw [pow_one]; omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.log q N = k := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ Nat.log_pos hq.one_lt (by omega)
  have hkN : q ^ k ≤ N := hk ▸ Nat.pow_log_le_self q hN0
  have hNk : N < q ^ (k + 1) := hk ▸ Nat.lt_pow_succ_log_self hq.one_lt N
  have hks : k ≤ s + N := by
    have := Nat.lt_pow_self (n := k) hq.one_lt; omega
  rw [sum_Icc_split _ hks]
  -- the tail `j > k`
  have htail : -(1 / 2 : ℝ) ^ k ≤ ∑ j ∈ Icc (k + 1) (s + N), tm q s N j := by
    have := geom_tail_mid k (s + N)
    have : ∑ j ∈ Icc (k + 1) (s + N), -(1 / 2 : ℝ) ^ j ≤ ∑ j ∈ Icc (k + 1) (s + N), tm q s N j :=
      sum_le_sum fun j hj => tm_big hq s j (lt_of_lt_of_le hNk
        (Nat.pow_le_pow_right hq.pos (mem_Icc.1 hj).1))
    rw [sum_neg_distrib] at this; linarith
  -- the head `1 ≤ j ≤ k`: all terms nonnegative
  have hpow : ∀ j ∈ Icc 1 k, q ^ j ≤ N := fun j hj =>
    le_trans (Nat.pow_le_pow_right hq.pos (mem_Icc.1 hj).2) hkN
  have hnn : ∀ j ∈ Icc 1 k, 0 ≤ tm q s N j := fun j hj =>
    le_trans (mul_nonneg (by positivity) (Cq_nonneg _ _))
      (tm_small IH hq hN6 s j (mem_Icc.1 hj).1 (hpow j hj))
  have hhead : tm q s N 1 ≤ ∑ j ∈ Icc 1 k, tm q s N j :=
    single_le_sum hnn (by simp; omega)
  have hfirst := tm_small IH hq hN6 s 1 le_rfl hqN
  simp only [pow_one] at hfirst
  split_ifs with hq2
  · have : -(1 / 2 : ℝ) ≤ -(1 / 2) ^ k := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk1
      simp at this ⊢; linarith
    have := sum_nonneg hnn
    linarith
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    rcases eq_or_lt_of_le hk1 with hk' | hk'
    · -- `q² > N`: here `q ≥ 5` and `h = ⌊N/q⌋ ≥ 3`
      subst hk'
      have hq5 : 5 ≤ q := by
        by_contra hc
        have : q = 3 ∨ q = 4 := by omega
        rcases this with rfl | rfl
        · simp at hNk; omega
        · exact absurd hq (by decide)
      have hh3 : 3 ≤ N / q := (Nat.le_div_iff_mul_le hq.pos).2 (by omega)
      have hstep : (1 / 2 : ℝ) ≤ tm q s N 1 := by
        rcases Nat.lt_or_ge (N / q) 6 with h6 | h6
        · interval_cases hv : N / q
          · have := Cq_ge_one_odd hq3 (h := 3) le_rfl (by norm_num)
            nlinarith
          · have := tm_four hq5 s 1 (by simpa using hv) (by simpa using hq.pos)
            norm_num at this ⊢; linarith
          · have := Cq_ge_one_odd hq3 (h := 5) (by norm_num) (by norm_num)
            nlinarith
        · have := Cq_ge_one_big hq5 h6
          nlinarith
      simp only [pow_one] at htail; linarith
    · have := Cq_ge_half hq3 (h := N / q) ((Nat.one_le_div_iff hq.pos).2 (by simpa using hqN))
      have : (1 / 2 : ℝ) ^ k ≤ 1 / 4 := by
        calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk'
          _ = 1 / 4 := by norm_num
      nlinarith

end Step

/-- §3.2: the interval lemma for `r ≤ N/3`, assuming it at all shorter lengths. -/
theorem mid_case {N : ℕ} (IH : ∀ N' < N, ∀ q, q.Prime → ∀ s, Rr q N' ≤ Sm q s (s + N'))
    {r : ℕ} (hr : r.Prime) (h3 : 3 * r ≤ N) (s : ℕ) : Rr r N ≤ Sm r s (s + N) := by
  have hN1 : 1 ≤ N := by have := hr.two_le; omega
  -- (11): `Σ_J w_r − R_r(N) = 1 + Σ_{q<r} Σ_j tm`
  have hR := R_full r hN1
  have hS := Sm_full r s (s + N)
  have hext : ∀ q ∈ PB r, ∑ j ∈ Icc 1 N, (1 / 2 : ℝ) ^ j * (Fr q (N / q ^ j) + Gr q (N / q ^ j)) =
      ∑ j ∈ Icc 1 (s + N), (1 / 2 : ℝ) ^ j * (Fr q (N / q ^ j) + Gr q (N / q ^ j)) := by
    intro q hq
    have hq' := (mem_filter.1 hq).2
    refine sum_subset (Icc_subset_Icc_right (by omega)) fun j hj hj' => ?_
    have : N < q ^ j := by
      have := Nat.lt_pow_self (n := j) hq'.one_lt; simp at hj hj'; omega
    rw [Nat.div_eq_of_lt this, Fr_zero, Gr_zero]; simp
  rw [sum_congr rfl hext] at hR
  have heq : Sm r s (s + N) - Rr r N = 1 + ∑ q ∈ PB r, ∑ j ∈ Icc 1 (s + N), tm q s N j := by
    rw [hS, hR]
    simp only [tm, Nat.add_sub_cancel_left, mul_sub, sum_sub_distrib]
    ring
  have hsum : ∑ q ∈ PB r, (if q = 2 then -(1 / 2 : ℝ) else 0) ≤
      ∑ q ∈ PB r, ∑ j ∈ Icc 1 (s + N), tm q s N j :=
    sum_le_sum fun q hq => tq_bound IH (mem_filter.1 hq).2 (mem_range.1 (mem_filter.1 hq).1) h3 s
  have : -(1 / 2 : ℝ) ≤ ∑ q ∈ PB r, (if q = 2 then -(1 / 2 : ℝ) else 0) := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  linarith

end

end Erdos708

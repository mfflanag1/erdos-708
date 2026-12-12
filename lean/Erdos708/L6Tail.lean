import Erdos708.L6Basic

/-!
# §4.1: the analytic tail of the interval lemma (6), `N > 2·10⁶`

From the Rosser–Schoenfeld estimates `RSHyp` we prove `TailBound N` for every `N > 2·10⁶`:
for both choices of `b` there is a tangent point `v` with `V ≤ v·D` and `T ≤ D·2^{-v}`.

Writing `t = log N ≥ 14` and `s = log t ≥ 2.62`:
* `π(N) < 1.11 N/t`, `π(N/2) < 0.59 N/t` by (3.2), and `π(N/a) > N/(a t)` by (3.5);
* `Σ_{p ≤ N} 1/(p−1) ≤ s + 1.06` by (3.17) at `x = 8192` (which gives `B < 0.2756`), (3.18) at
  `x = N`, and `Σ_p 1/(p(p−1)) < 0.7741`, so `V ≤ N (s + 1.06)`;
* `v = (s + 1.06)/b₀` with `b₀ = 1 − d/14`, and `e^y ≥ 1 + y` closes the comparison.
The two finite prime sums are evaluated exactly in `ℚ` by `native_decide`.
-/

namespace Erdos708

open Finset Real

noncomputable section

/-! ### Exact finite sums -/

lemma recip_sum_8192_q : (∑ p ∈ (Iic 8192).filter Nat.Prime, (1 : ℚ) / p) < 2461 / 1000 := by
  native_decide

lemma pp_sum_1000_q :
    (∑ p ∈ (Iic 1000).filter Nat.Prime, (1 : ℚ) / (p * (p - 1))) < 7731 / 10000 := by
  native_decide

lemma recip_sum_8192 : (∑ p ∈ (Iic 8192).filter Nat.Prime, (1 : ℝ) / p) < 2461 / 1000 := by
  have h := (Rat.cast_lt (K := ℝ)).2 recip_sum_8192_q
  push_cast at h
  exact h

lemma pp_sum_1000 :
    (∑ p ∈ (Iic 1000).filter Nat.Prime, (1 : ℝ) / (p * (p - 1))) < 7731 / 10000 := by
  have h := (Rat.cast_lt (K := ℝ)).2 pp_sum_1000_q
  push_cast at h
  exact h

/-- Telescoping: `Σ_{1000 < n ≤ M} 1/(n(n−1)) = 1/1000 − 1/M`. -/
lemma tele_sum (M : ℕ) (hM : 1000 ≤ M) :
    ∑ n ∈ Ioc 1000 M, (1 : ℝ) / (n * (n - 1)) = 1 / 1000 - 1 / M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [sum_Ioc_succ_top (by omega), ih]
    have h1 : (1000 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : (M : ℝ) ≠ 0 := by positivity
    have h3 : (M : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show ((M : ℝ) + 1) - 1 = M by ring]
    field_simp
    ring

/-! ### Numerical constants -/

lemma log_fourteen_le_log {N : ℕ} (hN : 2000000 < N) : 14 ≤ log N := by
  have h1 : exp 14 < 2000000 := by
    have h := exp_one_lt_d9
    have he : exp 14 = exp 1 ^ 14 := by rw [← exp_nat_mul]; norm_num
    rw [he]
    calc exp 1 ^ 14 < (2.7182818286 : ℝ) ^ 14 := by gcongr
      _ < 2000000 := by norm_num
  have h2 : (2000000 : ℝ) < N := by exact_mod_cast hN
  rw [← log_exp 14]
  exact log_le_log (exp_pos 14) (by linarith)

lemma log_log_ge {t : ℝ} (ht : 14 ≤ t) : 2.62 ≤ log t := by
  have h16 : log 16 = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  have hd : log (16 / 14) ≤ 16 / 14 - 1 := log_le_sub_one_of_pos (by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at hd
  have h14 : log 14 ≤ log t := log_le_log (by norm_num) ht
  have := log_two_gt_d9
  linarith

/-- `B < 0.2756`, from (3.17) at `x = 8192 = 2¹³`. -/
lemma B_lt {B : ℝ}
    (h17 : ∀ x : ℝ, 1 < x → Real.log (Real.log x) + B - 1 / (2 * Real.log x ^ 2) <
        ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) : B < 0.2756 := by
  have h := h17 8192 (by norm_num)
  have hfl : ⌊(8192 : ℝ)⌋₊ = 8192 := by exact_mod_cast Nat.floor_natCast (R := ℝ) 8192
  rw [hfl] at h
  have hl : log (8192 : ℝ) = 13 * log 2 := by
    rw [show (8192 : ℝ) = 2 ^ 13 by norm_num, log_pow]; norm_num
  rw [hl] at h
  have hL1 := log_two_gt_d9
  have hL2 := log_two_lt_d9
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  set L := log 2
  have hy : (9.0109 : ℝ) ≤ 13 * L := by linarith
  -- log(13 L) ≥ 3 log 2 + 1 − 8/(13 L)
  have hlog : 3 * L + (1 - 8 / (13 * L)) ≤ log (13 * L) := by
    have hpos : 0 < 13 * L / 8 := by positivity
    have := one_sub_inv_le_log_of_pos hpos
    have hsplit : log (13 * L) = log 8 + log (13 * L / 8) := by
      rw [← log_mul (by norm_num) hpos.ne']; congr 1; ring
    rw [hsplit, h8]
    have hinv : (13 * L / 8)⁻¹ = 8 / (13 * L) := by rw [inv_div]
    rw [hinv] at this; linarith
  have h8L : 8 / (13 * L) ≤ 8 / 9.0109 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy
  have hsq : 1 / (2 * (13 * L) ^ 2) ≤ 1 / (2 * 9.0109 ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (9.0109 : ℝ) ^ 2 ≤ (13 * L) ^ 2 := by gcongr
    linarith
  have hsum := recip_sum_8192
  norm_num at h8L ⊢
  have hsq' : 1 / (2 * (13 * L) ^ 2) ≤ 50000000 / 8119631881 := by
    refine hsq.trans (le_of_eq ?_); norm_num
  linarith

/-- `Σ_{p ≤ N} 1/(p − 1) ≤ log log N + 1.06`. -/
lemma S_bound (h : RSHyp) {N : ℕ} (hN : 2000000 < N) :
    ∑ p ∈ (Iic N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤ log (log N) + 1.06 := by
  obtain ⟨_, _, B, h17, h18⟩ := h
  have hB := B_lt h17
  have ht := log_fourteen_le_log hN
  have hx : (286 : ℝ) ≤ N := by
    have : (2000000 : ℝ) < N := by exact_mod_cast hN
    linarith
  have h1 := h18 N hx
  rw [Nat.floor_natCast] at h1
  have herr : 1 / (2 * log (N : ℝ) ^ 2) ≤ 1 / 392 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith
  -- split 1/(p−1) = 1/p + 1/(p(p−1))
  have hsplit : ∑ p ∈ (Iic N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) =
      ∑ p ∈ (Iic N).filter Nat.Prime, (1 : ℝ) / p +
        ∑ p ∈ (Iic N).filter Nat.Prime, (1 : ℝ) / (p * (p - 1)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hnn : ∀ p ∈ (Iic N).filter Nat.Prime, 0 ≤ (1 : ℝ) / (p * (p - 1)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
    have : 0 ≤ (p : ℝ) * (p - 1) := by nlinarith
    positivity
  have hpp : ∑ p ∈ (Iic N).filter Nat.Prime, (1 : ℝ) / (p * (p - 1)) ≤ 7731 / 10000 + 1 / 1000 := by
    rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ 1000)]
    have hA : ∑ p ∈ ((Iic N).filter Nat.Prime).filter (fun p => p ≤ 1000),
        (1 : ℝ) / (p * (p - 1)) ≤ ∑ p ∈ (Iic 1000).filter Nat.Prime, (1 : ℝ) / (p * (p - 1)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter, mem_Iic] at hp ⊢
        exact ⟨hp.2, hp.1.2⟩
      · intro p hp _
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
        have : 0 ≤ (p : ℝ) * (p - 1) := by nlinarith
        positivity
    have hB2 : ∑ p ∈ ((Iic N).filter Nat.Prime).filter (fun p => ¬ p ≤ 1000),
        (1 : ℝ) / (p * (p - 1)) ≤ ∑ n ∈ Ioc 1000 N, (1 : ℝ) / (n * (n - 1)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter, mem_Iic, mem_Ioc] at hp ⊢
        omega
      · intro n hn _
        have hn2 : (1000 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
        have : 0 ≤ (n : ℝ) * (n - 1) := by nlinarith
        positivity
    have htele := tele_sum N (by omega)
    have hNpos : (0 : ℝ) < 1 / (N : ℝ) := by
      have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      positivity
    have := pp_sum_1000
    linarith
  rw [hsplit]
  linarith

/-! ### Prime counting bounds -/

lemma floor_div_nat (N a : ℕ) : ⌊(N : ℝ) / a⌋₊ = N / a := Nat.floor_div_eq_div N a

lemma natsub_cast_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    simp only [Nat.cast_zero]; linarith

/-- The tangent-line choice of `v`. -/
lemma choose_v {x t V D T b0 c K : ℝ} (hx : 0 < x) (ht : 0 < t) (hb0 : 0 < b0)
    (hV : V ≤ x * (log t + K)) (hD : b0 * x ≤ D) (hT : T ≤ c * x / t)
    (hK : 0 ≤ log t + K) (hc : c ≤ b0 * (1 + log t) - log 2 * (log t + K)) :
    ∃ v : ℝ, 0 ≤ v ∧ V ≤ v * D ∧ T ≤ D * (1 / 2 : ℝ) ^ v := by
  set v := (log t + K) / b0 with hv
  have hv0 : 0 ≤ v := div_nonneg hK hb0.le
  refine ⟨v, hv0, ?_, ?_⟩
  · calc V ≤ x * (log t + K) := hV
      _ = v * (b0 * x) := by rw [hv]; field_simp
      _ ≤ v * D := mul_le_mul_of_nonneg_left hD hv0
  · have hE : (1 / 2 : ℝ) ^ v = exp (-(log 2 * v)) := by
      rw [rpow_def_of_pos (by norm_num), one_div, log_inv]; ring_nf
    have hEpos : 0 < (1 / 2 : ℝ) ^ v := by rw [hE]; exact exp_pos _
    have hkey : c ≤ b0 * t * (1 / 2 : ℝ) ^ v := by
      have h1 : t * (1 / 2 : ℝ) ^ v = exp (log t - log 2 * v) := by
        rw [hE, sub_eq_add_neg, exp_add, exp_log ht]
      have h2 := add_one_le_exp (log t - log 2 * v)
      have h3 : b0 * (log t - log 2 * v + 1) = b0 * (1 + log t) - log 2 * (log t + K) := by
        rw [hv]; field_simp; ring
      calc c ≤ b0 * (log t - log 2 * v + 1) := by rw [h3]; exact hc
        _ ≤ b0 * exp (log t - log 2 * v) := mul_le_mul_of_nonneg_left h2 hb0.le
        _ = b0 * t * (1 / 2 : ℝ) ^ v := by rw [mul_assoc, h1]
    calc T ≤ c * x / t := hT
      _ ≤ b0 * t * (1 / 2 : ℝ) ^ v * x / t := by gcongr
      _ = b0 * x * (1 / 2 : ℝ) ^ v := by field_simp
      _ ≤ D * (1 / 2 : ℝ) ^ v := mul_le_mul_of_nonneg_right hD hEpos.le

/-- `V ≤ N Σ_{p ≤ N} 1/(p−1)`. -/
lemma Vb_le (b N : ℕ) (_hb : 1 ≤ b) :
    (Vb b N : ℝ) ≤ N * ∑ p ∈ (Iic N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) := by
  unfold Vb
  push_cast
  rw [mul_sum]
  have hinner : ∀ p ∈ (Iic (N / b)).filter Nat.Prime,
      ∑ j ∈ Icc 1 N, ((N / p ^ j : ℕ) : ℝ) ≤ N * (1 / ((p : ℝ) - 1)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
    have hx0 : (0 : ℝ) ≤ 1 / p := by positivity
    have hx1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    calc ∑ j ∈ Icc 1 N, ((N / p ^ j : ℕ) : ℝ)
        ≤ ∑ j ∈ Icc 1 N, (N : ℝ) * (1 / p) ^ j := by
          refine sum_le_sum fun j _ => ?_
          calc ((N / p ^ j : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ j : ℕ) : ℝ) := Nat.cast_div_le
            _ = (N : ℝ) * (1 / p) ^ j := by push_cast; rw [div_pow, one_pow]; ring
      _ = N * ∑ j ∈ Ico 1 (N + 1), (1 / (p : ℝ)) ^ j := by
          rw [← mul_sum]; congr 1
      _ ≤ N * ((1 / (p : ℝ)) ^ 1 / (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hx0 hx1) (by positivity)
      _ = N * (1 / ((p : ℝ) - 1)) := by
          congr 1
          have : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp
  calc ∑ p ∈ (Iic (N / b)).filter Nat.Prime, ∑ j ∈ Icc 1 N, ((N / p ^ j : ℕ) : ℝ)
      ≤ ∑ p ∈ (Iic (N / b)).filter Nat.Prime, (N : ℝ) * (1 / ((p : ℝ) - 1)) := sum_le_sum hinner
    _ ≤ ∑ p ∈ (Iic N).filter Nat.Prime, (N : ℝ) * (1 / ((p : ℝ) - 1)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter, mem_Iic] at hp ⊢
        exact ⟨hp.1.trans (Nat.div_le_self _ _), hp.2⟩
      · intro p hp _
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
        have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
        positivity

theorem tail_bound (h : RSHyp) {N : ℕ} (hN : 2000000 < N) : TailBound N := by
  have hS := S_bound h hN
  obtain ⟨h32, h35, _⟩ := h
  set x : ℝ := ((N : ℕ) : ℝ) with hxdef
  have hxbig : (2000000 : ℝ) < x := by rw [hxdef]; exact_mod_cast hN
  have hx : 0 < x := by linarith
  set t := log x with htdef
  have ht14 : 14 ≤ t := log_fourteen_le_log hN
  have ht : 0 < t := by linarith
  have hs := log_log_ge ht14
  have hL1 := log_two_gt_d9
  have hL2 := log_two_lt_d9
  -- π(N) < 1.11 N / t
  have hpiN : (Nat.primeCounting N : ℝ) < 1.11 * x / t := by
    have h1 := h32 x (by linarith)
    rw [hxdef, Nat.floor_natCast] at h1
    have h2 : x / t * (1 + 3 / (2 * t)) ≤ 1.11 * x / t := by
      have : 3 / (2 * t) ≤ 0.11 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hxt : 0 < x / t := div_pos hx ht
      calc x / t * (1 + 3 / (2 * t)) ≤ x / t * 1.11 := by gcongr; linarith
        _ = 1.11 * x / t := by ring
    linarith
  -- π(N/2) < 0.59 N / t
  have hlog2 : log (x / 2) = t - log 2 := log_div hx.ne' (by norm_num)
  have hpi2 : (Nat.primeCounting (N / 2) : ℝ) < 0.59 * x / t := by
    have h1 := h32 (x / 2) (by linarith)
    rw [hxdef, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, floor_div_nat] at h1
    rw [show (((2 : ℕ) : ℝ)) = 2 by norm_num, ← hxdef, hlog2] at h1
    set u := t - log 2 with hu
    have hu0 : 13.3 ≤ u := by linarith
    have h2 : x / 2 / u * (1 + 3 / (2 * u)) ≤ 0.59 * x / t := by
      have e : x / 2 / u * (1 + 3 / (2 * u)) = x * (2 * u + 3) / (4 * u ^ 2) := by
        field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) ht]
      have key : t * (2 * u + 3) ≤ 2.36 * u ^ 2 := by
        have htu : t = u + log 2 := by rw [hu]; ring
        rw [htu]; nlinarith
      nlinarith
    linarith
  -- lower bounds π(N/a) > N/(a t)
  have hpil : ∀ a : ℕ, 2 ≤ a → a ≤ 3 → x / a / t < (Nat.primeCounting (N / a) : ℝ) := by
    intro a ha2 ha3
    have ha : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    have ha' : (a : ℝ) ≤ 3 := by exact_mod_cast ha3
    have hxa : 17 ≤ x / a := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have h1 := h35 (x / a) hxa
    rw [hxdef, floor_div_nat] at h1
    have hlpos : 0 < log (x / a) := log_pos (by linarith)
    have hlt : log (x / a) ≤ t := by
      rw [htdef]; exact log_le_log (by positivity) (div_le_self hx.le (by linarith))
    calc x / a / t ≤ x / a / log (x / a) :=
          div_le_div_of_nonneg_left (by positivity) hlpos hlt
      _ < _ := h1
  have hpi2l := hpil 2 le_rfl (by norm_num)
  have hpi3l := hpil 3 (by norm_num) le_rfl
  push_cast at hpi2l hpi3l
  have ey : ∀ c : ℝ, c * x / t = c * (x / t) := fun c => by ring
  have e2 : x / 2 / t = 0.5 * (x / t) := by ring
  have e3 : x / 3 / t = (1 / 3) * (x / t) := by ring
  rw [ey] at hpiN hpi2
  rw [e2] at hpi2l
  rw [e3] at hpi3l
  -- V ≤ x (log t + 1.06)
  have hV : ∀ b, 1 ≤ b → (Vb b N : ℝ) ≤ x * (log t + 1.06) := by
    intro b hb
    calc (Vb b N : ℝ) ≤ N * ∑ p ∈ (Iic N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) := Vb_le b N hb
      _ ≤ x * (log t + 1.06) := mul_le_mul_of_nonneg_left hS hx.le
  have hK : 0 ≤ log t + 1.06 := by linarith
  have hxt : 0 ≤ x / t := (div_pos hx ht).le
  have hdt : ∀ d : ℝ, 0 ≤ d → d * x / t ≤ d * x / 14 := fun d hd =>
    div_le_div_of_nonneg_left (by positivity) (by norm_num) ht14
  intro b hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl
  · -- (a, b) = (2, 1)
    apply choose_v (b0 := 1289 / 1400) (c := 0.61) hx ht (by norm_num) (hV 1 le_rfl)
    · have hD := natsub_cast_ge N (Nat.primeCounting (N / 1))
      rw [Nat.div_one] at hD
      unfold Db; rw [Nat.div_one]
      have := hdt 1.11 (by norm_num)
      rw [ey] at this; rw [← hxdef] at hD
      linarith
    · unfold Tb; simp only [show (1 : ℕ) ≠ 2 by norm_num, if_false]
      rw [ey]; linarith
    · exact hK
    · nlinarith [mul_nonneg (sub_nonneg.2 hs) (show (0 : ℝ) ≤ 1289 / 1400 - log 2 by linarith)]
  · -- (a, b) = (3, 2)
    apply choose_v (b0 := 1341 / 1400) (c := 0.905) hx ht (by norm_num) (hV 2 (by norm_num))
    · have hD := natsub_cast_ge N (Nat.primeCounting (N / 2))
      unfold Db
      have := hdt 0.59 (by norm_num)
      rw [ey] at this; rw [← hxdef] at hD
      linarith
    · unfold Tb; simp only [if_true]
      rw [ey]; linarith
    · exact hK
    · nlinarith [mul_nonneg (sub_nonneg.2 hs) (show (0 : ℝ) ≤ 1341 / 1400 - log 2 by linarith)]

end

end Erdos708

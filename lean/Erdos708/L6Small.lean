import Erdos708.L6Basic

/-!
# The interval lemma (6) for `N ≤ 2500`

§3.1 of the manuscript: recursive lower and upper bounds `B_r(N) ≤ Σ_{m∈J} w_r(m) ≤ U_r(N)`
for every interval `J` of length `N`, built one prime cutoff at a time (with the lower bound
clipped at zero after every step, which only strengthens it), and a finite check
`B_r(N) ≥ F_r(N) − G_r(N) = R_r(N)` for all primes `r ≤ N ≤ 2500`, run by `native_decide`.
-/

namespace Erdos708

open Finset

/-- Four values at one length: the lower and upper interval bounds, `F` and `G`. -/
structure V4 where
  b : ℚ
  u : ℚ
  f : ℚ
  g : ℚ

instance : Inhabited V4 := ⟨⟨0, 0, 0, 0⟩⟩

/-- Passing the cutoff over the prime `r`. -/
def step6 (r : ℕ) (R : ℕ → V4) (N : ℕ) : V4 :=
  ⟨max 0 ((R N).b - ∑ j ∈ Icc 1 (Nat.log r N), (1 / 2 : ℚ) ^ j * (R ((N + r ^ j - 1) / r ^ j)).u
      - (1 / 2 : ℚ) ^ Nat.log r N),
   (R N).u - ∑ j ∈ Icc 1 (Nat.log r N), (1 / 2 : ℚ) ^ j * (R (N / r ^ j)).b,
   (R N).f - ∑ j ∈ Icc 1 (Nat.log r N), (1 / 2 : ℚ) ^ j * (R (N / r ^ j)).f,
   (R N).g + ∑ j ∈ Icc 1 (Nat.log r N), (1 / 2 : ℚ) ^ j * (R (N / r ^ j)).g⟩

def row0 (N : ℕ) : V4 := ⟨N, N, N, if N = 0 then 0 else 1⟩

/-- The four values at cutoff `r` (primes `< r`), as a function of the length. -/
def rowAt : ℕ → ℕ → V4
  | 0 => row0
  | r + 1 => if r.Prime then step6 r (rowAt r) else rowAt r

/-! ### Real-valued meaning -/

lemma log_le_self' {r : ℕ} (hr : 1 < r) (N : ℕ) : Nat.log r N ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact ((Nat.lt_pow_self hr).trans_le (Nat.pow_log_le_self r hN.ne')).le

lemma lt_pow_of_log_lt {r : ℕ} (hr : 1 < r) {N j : ℕ} (hj : Nat.log r N < j) : N < r ^ j :=
  (Nat.lt_pow_succ_log_self hr N).trans_le (Nat.pow_le_pow_right (by omega) hj)

lemma geom_tail (L M : ℕ) (h : L ≤ M) :
    ∑ j ∈ Ioc L M, (1 / 2 : ℝ) ^ j = (1 / 2) ^ L - (1 / 2) ^ M := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hLM ih => rw [Finset.sum_Ioc_succ_top hLM, ih]; ring

lemma ceil_div_le (N d : ℕ) : (N + d - 1) / d ≤ N := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd]
    have h1 : N ≤ N * d := Nat.le_mul_of_pos_right N hd
    have h2 : (N + 1) * d = N * d + d := by ring
    rw [h2]
    generalize N * d = P at *
    omega

theorem bounds (r : ℕ) :
    ∀ a N, ((rowAt r N).b : ℝ) ≤ Sm r a (a + N) ∧ Sm r a (a + N) ≤ (rowAt r N).u := by
  induction r with
  | zero =>
    intro a N
    rw [Sm_le_two (by norm_num)]
    simp [rowAt, row0]
  | succ r ih =>
    intro a N
    by_cases hp : r.Prime
    swap
    · simp only [rowAt, hp, if_false, Sm_succ_of_not_prime hp]; exact ih a N
    have hr1 : 1 < r := hp.one_lt
    have hLN : Nat.log r N ≤ a + N := (log_le_self' hr1 N).trans (by omega)
    have hd : ∀ j, 0 < r ^ j := fun j => pow_pos hp.pos j
    have h0 := Sm_nonneg (r + 1) a (a + N)
    rw [Sm_step hp] at h0
    rw [Sm_step hp]
    simp only [rowAt, hp, if_true, step6]
    push_cast
    constructor
    · apply max_le h0
      have hS : ∑ j ∈ Icc 1 (a + N), (1 / 2 : ℝ) ^ j * Sm r (a / r ^ j) ((a + N) / r ^ j) ≤
          ∑ j ∈ Icc 1 (Nat.log r N), (1 / 2 : ℝ) ^ j * ((rowAt r ((N + r ^ j - 1) / r ^ j)).u : ℝ)
            + (1 / 2) ^ Nat.log r N := by
        rw [Icc_one_eq_Ioc, Icc_one_eq_Ioc,
          ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hLN]
        apply add_le_add
        · apply sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 := div_len_le a N (r ^ j) (hd j)
          have h2 := div_le_div_len a N (r ^ j)
          calc Sm r (a / r ^ j) ((a + N) / r ^ j)
              ≤ Sm r (a / r ^ j) (a / r ^ j + (N + r ^ j - 1) / r ^ j) := Sm_mono le_rfl (by omega)
            _ ≤ _ := (ih _ _).2
        · calc ∑ j ∈ Ioc (Nat.log r N) (a + N), (1 / 2 : ℝ) ^ j * Sm r (a / r ^ j) ((a + N) / r ^ j)
              ≤ ∑ j ∈ Ioc (Nat.log r N) (a + N), (1 / 2 : ℝ) ^ j := by
                apply sum_le_sum
                intro j hj
                rw [mem_Ioc] at hj
                have hNj : N < r ^ j := lt_pow_of_log_lt hr1 hj.1
                have h1 := div_len_le a N (r ^ j) (hd j)
                have h3 : (N + r ^ j - 1) / r ^ j < 2 := by
                  rw [Nat.div_lt_iff_lt_mul (hd j)]
                  generalize r ^ j = d at *
                  omega
                have h4 : (((a + N) / r ^ j - a / r ^ j : ℕ) : ℝ) ≤ 1 := by
                  exact_mod_cast (by omega : (a + N) / r ^ j - a / r ^ j ≤ 1)
                have h5 := Sm_le r (a / r ^ j) ((a + N) / r ^ j)
                have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
                nlinarith
            _ = (1 / 2) ^ Nat.log r N - (1 / 2) ^ (a + N) := geom_tail _ _ hLN
            _ ≤ (1 / 2) ^ Nat.log r N := by
                have : (0 : ℝ) ≤ (1 / 2) ^ (a + N) := by positivity
                linarith
      have := (ih a N).1
      linarith
    · have hS : ∑ j ∈ Icc 1 (Nat.log r N), (1 / 2 : ℝ) ^ j * ((rowAt r (N / r ^ j)).b : ℝ) ≤
          ∑ j ∈ Icc 1 (a + N), (1 / 2 : ℝ) ^ j * Sm r (a / r ^ j) ((a + N) / r ^ j) := by
        calc _ ≤ ∑ j ∈ Icc 1 (Nat.log r N), (1 / 2 : ℝ) ^ j * Sm r (a / r ^ j) ((a + N) / r ^ j) := by
              apply sum_le_sum
              intro j _
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have h1 := div_len_ge a N (r ^ j) (hd j)
              have h2 := div_le_div_len a N (r ^ j)
              calc ((rowAt r (N / r ^ j)).b : ℝ) ≤ Sm r (a / r ^ j) (a / r ^ j + N / r ^ j) :=
                    (ih _ _).1
                _ ≤ _ := Sm_mono le_rfl (by omega)
          _ ≤ _ := by
              apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hLN)
              intro j _ _
              exact mul_nonneg (by positivity) (Sm_nonneg _ _ _)
      have := (ih a N).2
      linarith

lemma sum_cut {r : ℕ} (hr : 1 < r) (N : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    ∑ j ∈ Icc 1 N, (1 / 2 : ℝ) ^ j * f (N / r ^ j) =
      ∑ j ∈ Icc 1 (Nat.log r N), (1 / 2 : ℝ) ^ j * f (N / r ^ j) := by
  symm
  apply sum_subset (Icc_subset_Icc le_rfl (log_le_self' hr N))
  intro j hj hj'
  simp only [mem_Icc, not_and, not_le] at hj hj'
  rw [Nat.div_eq_of_lt (lt_pow_of_log_lt hr (hj' hj.1)), hf, mul_zero]

theorem fg (r : ℕ) : ∀ N, ((rowAt r N).f : ℝ) = Fr r N ∧ ((rowAt r N).g : ℝ) = Gr r N := by
  induction r with
  | zero =>
    intro N
    refine ⟨?_, ?_⟩
    · simp [rowAt, row0, Fr, Sm_le_two]
    · rw [Gr_le_two (by norm_num)]; simp only [rowAt, row0]; split_ifs <;> simp
  | succ r ih =>
    intro N
    by_cases hp : r.Prime
    swap
    · simp only [rowAt, hp, if_false, Fr, Sm_succ_of_not_prime hp, Gr_succ_of_not_prime hp]
      exact ih N
    simp only [rowAt, hp, if_true, step6]
    push_cast
    simp only [(ih _).1, (ih _).2]
    refine ⟨?_, ?_⟩
    · show _ = Sm (r + 1) 0 N
      rw [Sm_step hp]
      simp only [Fr, Nat.zero_div]
      rw [sum_cut hp.one_lt N (fun x => Sm r 0 x) (by simp [Sm])]
    · rw [Gr_step hp, sum_cut hp.one_lt N (Gr r) (by simp [Gr])]

/-! ### Efficient evaluation -/

def getV (A : Array V4) (k : ℕ) : V4 := A.getD k default

def arrStep (r : ℕ) (A : Array V4) : Array V4 :=
  Array.ofFn (n := 2501) fun i => step6 r (getV A) i

def arr0 : Array V4 := Array.ofFn (n := 2501) fun i => row0 i

def arrAt : ℕ → Array V4
  | 0 => arr0
  | r + 1 => if r.Prime then arrStep r (arrAt r) else arrAt r

lemma getV_ofFn {n : ℕ} (f : Fin n → V4) {k : ℕ} (hk : k < n) :
    getV (Array.ofFn f) k = f ⟨k, hk⟩ := by
  simp [getV, Array.getD, hk]

lemma step6_congr (r N : ℕ) {R R' : ℕ → V4} (h : ∀ k ≤ N, R k = R' k) :
    step6 r R N = step6 r R' N := by
  have h1 : ∀ j, R (N / r ^ j) = R' (N / r ^ j) := fun j => h _ (Nat.div_le_self _ _)
  have h2 : ∀ j, R ((N + r ^ j - 1) / r ^ j) = R' ((N + r ^ j - 1) / r ^ j) :=
    fun j => h _ (ceil_div_le _ _)
  simp only [step6, h1, h2, h N le_rfl]

lemma arrAt_get (r : ℕ) : ∀ k ≤ 2500, getV (arrAt r) k = rowAt r k := by
  induction r with
  | zero => intro k hk; rw [arrAt, arr0, getV_ofFn _ (by omega)]; rfl
  | succ r ih =>
    intro k hk
    by_cases hp : r.Prime
    · simp only [arrAt, rowAt, hp, if_true, arrStep]
      rw [getV_ofFn _ (by omega)]
      exact step6_congr r k fun i hi => ih i (by omega)
    · simp only [arrAt, rowAt, hp, if_false]; exact ih k hk

def checkRow (r : ℕ) (A : Array V4) : Bool :=
  (List.range 2501).all fun N =>
    decide (N < r) || decide ((getV A N).f - (getV A N).g ≤ (getV A N).b)

def checkAll : ℕ → ℕ → Array V4 → Bool
  | 0, _, _ => true
  | k + 1, r, A =>
    if r.Prime then (checkRow r A && checkAll k (r + 1) (arrStep r A))
    else checkAll k (r + 1) A

lemma checkAll_sound : ∀ k r, checkAll k r (arrAt r) = true →
    ∀ r', r ≤ r' → r' < r + k → r'.Prime → ∀ N, N ≤ 2500 → r' ≤ N →
      (rowAt r' N).f - (rowAt r' N).g ≤ (rowAt r' N).b := by
  intro k
  induction k with
  | zero => intro r _ r' h1 h2; omega
  | succ k ih =>
    intro r h r' h1 h2 hp' N hN hrN
    by_cases hp : r.Prime
    · simp only [checkAll, hp, if_true, Bool.and_eq_true] at h
      have hA : arrStep r (arrAt r) = arrAt (r + 1) := by simp [arrAt, hp]
      rw [hA] at h
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · have := h.1
        simp only [checkRow, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          decide_eq_true_eq] at this
        rcases this N (by omega) with h3 | h3
        · omega
        · rwa [arrAt_get r N hN] at h3
      · exact ih (r + 1) h.2 r' hlt (by omega) hp' N hN hrN
    · simp only [checkAll, hp, if_false] at h
      have hA : arrAt r = arrAt (r + 1) := by simp [arrAt, hp]
      rw [hA] at h
      have : r ≠ r' := fun e => hp (e ▸ hp')
      exact ih (r + 1) h r' (by omega) (by omega) hp' N hN hrN

/-- The finite check of §3.1: `B_r(N) ≥ R_r(N)` for all primes `r ≤ N ≤ 2500`. -/
theorem check_ok : checkAll 2501 0 (arrAt 0) = true := by native_decide

/-- The interval lemma (6) for `N ≤ 2500`. -/
theorem small_N {r : ℕ} (hr : r.Prime) {N : ℕ} (hN : N ≤ 2500) (s : ℕ) :
    Rr r N ≤ Sm r s (s + N) := by
  by_cases hrN : N < r
  · rw [Rr_eq_zero hrN]; exact Sm_nonneg _ _ _
  rw [not_lt] at hrN
  have hc := checkAll_sound 2501 0 check_ok r (Nat.zero_le _) (by omega) hr N hN hrN
  have hc' : ((rowAt r N).f : ℝ) - (rowAt r N).g ≤ (rowAt r N).b := by exact_mod_cast hc
  rw [Rr_eq, ← (fg r N).1, ← (fg r N).2]
  exact hc'.trans (bounds r s N).1

end Erdos708

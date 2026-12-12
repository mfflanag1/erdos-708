import Erdos708.L6Basic

/-!
# §3.3: the interval lemma (6) when `N/3 < r ≤ N` and `N > 2500`

Only `p` and `2p` with `p ≥ r` carry mass in `R_r(N)` (`Rr_le_Tb`). On the interval, remove for
each prime `p < r` one site of maximal `p`-valuation (`sites`); the rest carry few prime factors
below `r`, and the chord bound (`chord`, for `N ≤ 2·10⁶`, checked by `native_decide`) or the
tangent bound (`tangent`, for larger `N`, fed by `TailBound`) finishes.
-/

namespace Erdos708

open Finset

/-! ### The finite check for `2500 < N ≤ 2·10⁶` -/

/-- One step of the state `(n, π n, π (n/2), π (n/3), Σ_{m ≤ n} Ω(m))`. -/
def lstep (st : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let n := st.1 + 1
  (n, st.2.1 + (if n.Prime then 1 else 0),
    st.2.2.1 + (if n % 2 = 0 ∧ (n / 2).Prime then 1 else 0),
    st.2.2.2.1 + (if n % 3 = 0 ∧ (n / 3).Prime then 1 else 0),
    st.2.2.2.2 + Om n)

/-- The chord inequality `(k+2)D − V ≥ 2^{k+1} T` for some `k ≤ 6`, for both `b`, doubled. -/
def chordOK (st : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let n := st.1; let p1 := st.2.1; let p2 := st.2.2.1; let p3 := st.2.2.2.1; let O := st.2.2.2.2
  ((List.range 7).any fun k =>
      decide ((2 : ℤ) ^ (k + 1) * (2 * ((p1 : ℤ) - p3) + ((p2 : ℤ) - p3)) ≤
        2 * ((k + 2) * ((n - p2 : ℕ) : ℤ) - ((O : ℤ) - ((p1 : ℤ) - p2))))) &&
  ((List.range 7).any fun k =>
      decide ((2 : ℤ) ^ (k + 1) * (2 * ((p1 : ℤ) - p2)) ≤ 2 * ((k + 2) * ((n - p1 : ℕ) : ℤ) - O)))

def lcheck : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  | 0, _ => true
  | k + 1, st =>
    let st' := lstep st
    if 2500 < st'.1 → chordOK st' = true then lcheck k st' else false

theorem lcheck_ok : lcheck 2000000 (0, 0, 0, 0, 0) = true := by native_decide

def lspec (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (n, Nat.primeCounting n, Nat.primeCounting (n / 2), Nat.primeCounting (n / 3),
    ∑ m ∈ Ioc 0 n, Om m)

lemma pi_succ (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 := by
  simp only [Nat.primeCounting, Nat.primeCounting']; exact Nat.count_succ _ _

lemma pi_div_step (n d : ℕ) (hd : d = 2 ∨ d = 3) :
    Nat.primeCounting (n / d) + (if (n + 1) % d = 0 ∧ ((n + 1) / d).Prime then 1 else 0) =
      Nat.primeCounting ((n + 1) / d) := by
  by_cases h : (n + 1) % d = 0
  · have e : (n + 1) / d = n / d + 1 := by rcases hd with rfl | rfl <;> omega
    simp only [h, true_and, e, pi_succ]
  · have e : (n + 1) / d = n / d := by rcases hd with rfl | rfl <;> omega
    simp [h, e]

lemma lstep_spec (n : ℕ) : lstep (lspec n) = lspec (n + 1) := by
  simp only [lstep, lspec, Prod.mk.injEq, true_and]
  refine ⟨(pi_succ n).symm, pi_div_step n 2 (Or.inl rfl), pi_div_step n 3 (Or.inr rfl), ?_⟩
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]

lemma lcheck_spec : ∀ k n, lcheck k (lspec n) = true →
    ∀ m, n < m → m ≤ n + k → 2500 < m → chordOK (lspec m) = true := by
  intro k
  induction k with
  | zero => intro n _ m h1 h2; omega
  | succ k ih =>
    intro n h m h1 h2 h3
    simp only [lcheck, lstep_spec] at h
    split_ifs at h with hc
    rcases Nat.lt_or_ge (n + 1) m with hm | hm
    · exact ih (n + 1) h m hm (by omega) h3
    · have : m = n + 1 := by omega
      subst this; exact hc h3

lemma lspec_zero : lspec 0 = (0, 0, 0, 0, 0) := by simp [lspec]

theorem chord_data {N : ℕ} (h1 : 2500 < N) (h2 : N ≤ 2000000) : chordOK (lspec N) = true :=
  lcheck_spec 2000000 0 (lspec_zero ▸ lcheck_ok) N (by omega) (by omega) h1

/-! ### Prime counts and weights -/

lemma pi_eq_card (n : ℕ) : Nat.primeCounting n = ((range (n + 1)).filter Nat.Prime).card := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma card_primes_Ioc {A B : ℕ} (h : A ≤ B) :
    ((Ioc A B).filter Nat.Prime).card + Nat.primeCounting A = Nat.primeCounting B := by
  have hu : (range (B + 1)).filter Nat.Prime =
      (range (A + 1)).filter Nat.Prime ∪ (Ioc A B).filter Nat.Prime := by
    ext x; simp only [mem_filter, mem_range, mem_union, mem_Ioc]; constructor
    · rintro ⟨hx, hp⟩
      by_cases hxA : x < A + 1
      exacts [Or.inl ⟨hxA, hp⟩, Or.inr ⟨⟨by omega, by omega⟩, hp⟩]
    · rintro (⟨hx, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      exacts [⟨by omega, hp⟩, ⟨by omega, hp⟩]
  have hd : Disjoint ((range (A + 1)).filter Nat.Prime) ((Ioc A B).filter Nat.Prime) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_filter, mem_range, mem_Ioc] at h1 h2; omega
  rw [pi_eq_card, pi_eq_card, hu, card_union_of_disjoint hd]; ring

lemma card_primes_Ioc_real {A B : ℕ} (h : A ≤ B) :
    (((Ioc A B).filter Nat.Prime).card : ℝ) = Nat.primeCounting B - Nat.primeCounting A := by
  rw [← card_primes_Ioc h]; push_cast; ring

lemma wr_two_mul {r q : ℕ} (hr : 2 < r) (hq : q.Prime) : wr r (2 * q) ≤ 1 / 2 := by
  rw [wr_eq_Omr]
  have h2q : 2 * q ≠ 0 := by have := hq.pos; omega
  have h1 : 1 ≤ Omr r (2 * q) := by
    unfold Omr
    have hmem : 2 ∈ (2 * q).primeFactors.filter (· < r) := by
      simp only [mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨Nat.prime_two, dvd_mul_right 2 q, h2q⟩, hr⟩
    calc 1 ≤ (2 * q).factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization h2q).1 (by simp)
      _ ≤ _ := single_le_sum (f := fun p => (2 * q).factorization p)
          (fun _ _ => Nat.zero_le _) hmem
  calc (1 / 2 : ℝ) ^ Omr r (2 * q) ≤ (1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
    _ = 1 / 2 := by norm_num

/-- (a): `R_r(N) ≤ T`. -/
lemma Rr_le_Tb {N r : ℕ} (h3 : N < 3 * r) (h2 : 2 < r) :
    Rr r N ≤ Tb (if 2 * r ≤ N then 2 else 1) N := by
  classical
  set P1 := (Icc r N).filter Nat.Prime with hP1
  set P2 := (Icc r (N / 2)).filter Nat.Prime with hP2
  have hsub : (Ioc 0 N).filter (fun m => ¬ Smooth r m) ⊆ P1 ∪ P2.image (2 * ·) := by
    intro m hm
    simp only [mem_filter, mem_Ioc] at hm
    obtain ⟨⟨hm0, hmN⟩, hns⟩ := hm
    obtain ⟨q, hq, hrq⟩ := (not_smooth_iff r m).1 hns
    have hqp := Nat.prime_of_mem_primeFactors hq
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mem_primeFactors hq
    have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
    have hc3 : c < 3 := by
      by_contra hc; push Not at hc
      have : q * 3 ≤ q * c := Nat.mul_le_mul_left q hc
      omega
    interval_cases c
    · apply mem_union_left
      simp only [hP1, mem_filter, mem_Icc, mul_one]; exact ⟨⟨hrq, by omega⟩, hqp⟩
    · apply mem_union_right; rw [mem_image]
      exact ⟨q, by simp only [hP2, mem_filter, mem_Icc]; exact ⟨⟨hrq, by omega⟩, hqp⟩, by ring⟩
  have hU : ∑ m ∈ P1 ∪ P2.image (2 * ·), wr r m ≤
      ∑ m ∈ P1, wr r m + ∑ m ∈ P2.image (2 * ·), wr r m := by
    rw [← sum_union_inter]
    have : 0 ≤ ∑ m ∈ P1 ∩ P2.image (2 * ·), wr r m := sum_nonneg fun _ _ => wr_nonneg _ _
    linarith
  have hA : ∑ m ∈ P1, wr r m ≤ P1.card := by
    calc ∑ m ∈ P1, wr r m ≤ ∑ m ∈ P1, (1 : ℝ) := sum_le_sum fun m _ => wr_le_one r m
      _ = P1.card := by simp
  have hB : ∑ m ∈ P2.image (2 * ·), wr r m ≤ P2.card / 2 := by
    rw [sum_image (fun a _ b _ h => by simpa using h)]
    calc ∑ q ∈ P2, wr r (2 * q) ≤ ∑ q ∈ P2, (1 / 2 : ℝ) :=
          sum_le_sum fun q hq => wr_two_mul h2 (mem_filter.1 hq).2
      _ = P2.card / 2 := by simp; ring
  have hR : Rr r N ≤ P1.card + P2.card / 2 := by
    calc Rr r N ≤ ∑ m ∈ P1 ∪ P2.image (2 * ·), wr r m :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wr_nonneg _ _
      _ ≤ _ := by linarith
  refine hR.trans ?_
  by_cases hb : 2 * r ≤ N
  · rw [if_pos hb]
    have c1 : P1.card ≤ ((Ioc (N / 3) N).filter Nat.Prime).card := card_le_card fun q hq => by
      simp only [hP1, mem_filter, mem_Icc, mem_Ioc] at hq ⊢; exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    have c2 : P2.card ≤ ((Ioc (N / 3) (N / 2)).filter Nat.Prime).card := card_le_card fun q hq => by
      simp only [hP2, mem_filter, mem_Icc, mem_Ioc] at hq ⊢; exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    have c1' : (P1.card : ℝ) ≤ _ := Nat.cast_le.2 c1
    have c2' : (P2.card : ℝ) ≤ _ := Nat.cast_le.2 c2
    rw [card_primes_Ioc_real (by omega)] at c1' c2'
    simp only [Tb, if_true]; linarith
  · rw [if_neg hb]
    have c1 : P1.card ≤ ((Ioc (N / 2) N).filter Nat.Prime).card := card_le_card fun q hq => by
      simp only [hP1, mem_filter, mem_Icc, mem_Ioc] at hq ⊢; exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    have c2 : P2 = ∅ := by
      rw [hP2, filter_eq_empty_iff]; intro q hq; simp only [mem_Icc] at hq; omega
    have c1' : (P1.card : ℝ) ≤ _ := Nat.cast_le.2 c1
    rw [card_primes_Ioc_real (by omega)] at c1'
    simp only [Tb, c2, card_empty]; norm_num; linarith

/-! ### Removing one site of maximal valuation per prime -/

lemma Omr_eq_sum (r x : ℕ) : Omr r x = ∑ p ∈ (range r).filter Nat.Prime, x.factorization p := by
  unfold Omr
  apply sum_subset
  · intro q hq
    simp only [mem_filter, mem_range] at hq ⊢
    exact ⟨hq.2, Nat.prime_of_mem_primeFactors hq.1⟩
  · intro q hq hq'
    simp only [mem_filter, mem_range] at hq hq'
    by_contra h
    exact hq' ⟨by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 h, hq.1⟩

lemma card_mult_Ioc (s N d : ℕ) : ((Ioc s (s + N)).filter (d ∣ ·)).card = (s + N) / d - s / d := by
  have h := Nat.Ioc_filter_dvd_card_eq_div (s + N) d
  have h' := Nat.Ioc_filter_dvd_card_eq_div s d
  have hu : (Ioc 0 (s + N)).filter (d ∣ ·) =
      (Ioc 0 s).filter (d ∣ ·) ∪ (Ioc s (s + N)).filter (d ∣ ·) := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (by omega)]
  have hd : Disjoint ((Ioc 0 s).filter (d ∣ ·)) ((Ioc s (s + N)).filter (d ∣ ·)) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_filter, mem_Ioc] at h1 h2; omega
  rw [hu, card_union_of_disjoint hd] at h
  omega

/-- After removing a site of maximal `p`-valuation, the `p`-valuations on `N` consecutive
integers add up to at most `Σ_j ⌊N/p^j⌋`. -/
lemma erase_max_le {p : ℕ} (hp : p.Prime) (s N : ℕ) {e : ℕ} (he : e ∈ Ioc s (s + N))
    (hmax : ∀ x ∈ Ioc s (s + N), x.factorization p ≤ e.factorization p) :
    ∑ x ∈ (Ioc s (s + N)).erase e, x.factorization p ≤ ∑ j ∈ Icc 1 N, N / p ^ j := by
  classical
  set J := Ioc s (s + N) with hJ
  have he' := he
  rw [hJ, mem_Ioc] at he'
  have he0 : e ≠ 0 := by omega
  have h1 : ∀ x ∈ J.erase e,
      x.factorization p ≤ ((Icc 1 N).filter (fun j => p ^ j ∣ x)).card := by
    intro x hx
    obtain ⟨hxe, hxJ⟩ := mem_erase.1 hx
    have hxJ' := hxJ
    rw [hJ, mem_Ioc] at hxJ'
    set v := x.factorization p
    have hdx : p ^ v ∣ x := Nat.ordProj_dvd x p
    have hde : p ^ v ∣ e := (Nat.pow_dvd_pow p (hmax x hxJ)).trans (Nat.ordProj_dvd e p)
    have hlt : v < p ^ v := Nat.lt_pow_self hp.one_lt
    have hvN : v < N := by
      rcases lt_or_gt_of_ne hxe with h | h
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hde hdx); omega
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdx hde); omega
    calc v = (Icc 1 v).card := by simp
      _ ≤ _ := card_le_card fun j hj => by
          simp only [mem_Icc] at hj
          simp only [mem_filter, mem_Icc]
          exact ⟨⟨hj.1, by omega⟩, (Nat.pow_dvd_pow p hj.2).trans hdx⟩
  calc ∑ x ∈ J.erase e, x.factorization p
      ≤ ∑ x ∈ J.erase e, ((Icc 1 N).filter (fun j => p ^ j ∣ x)).card := sum_le_sum h1
    _ = ∑ j ∈ Icc 1 N, ((J.erase e).filter (fun x => p ^ j ∣ x)).card := by
        simp only [card_filter]; exact sum_comm
    _ ≤ ∑ j ∈ Icc 1 N, N / p ^ j := sum_le_sum fun j _ => ?_
  by_cases hex : ∃ x ∈ J.erase e, p ^ j ∣ x
  · obtain ⟨x, hx, hdx⟩ := hex
    obtain ⟨_, hxJ⟩ := mem_erase.1 hx
    have hx0 : x ≠ 0 := by rw [hJ, mem_Ioc] at hxJ; omega
    have hde : p ^ j ∣ e :=
      (hp.pow_dvd_iff_le_factorization he0).2
        (((hp.pow_dvd_iff_le_factorization hx0).1 hdx).trans (hmax x hxJ))
    have heF : e ∈ J.filter (fun x => p ^ j ∣ x) := mem_filter.2 ⟨he, hde⟩
    have hcard : ((J.erase e).filter (fun x => p ^ j ∣ x)).card + 1 =
        (J.filter (fun x => p ^ j ∣ x)).card := by
      rw [filter_erase, card_erase_of_mem heF]
      have := card_pos.2 ⟨e, heF⟩
      omega
    have hd : 0 < p ^ j := pow_pos hp.pos j
    have h2 := card_mult_Ioc s N (p ^ j)
    have h3 := div_len_le s N (p ^ j) hd
    have h4 : (N + p ^ j - 1) / p ^ j ≤ N / p ^ j + 1 := by
      rw [← Nat.add_div_right N hd]; exact Nat.div_le_div_right (by omega)
    rw [← hJ] at h2
    omega
  · push Not at hex
    rw [filter_false_of_mem fun x hx => hex x hx, card_empty]; exact Nat.zero_le _

/-- (b): the remaining sites. -/
lemma sites {r s N b : ℕ} (hN : 0 < N) (hrb : r ≤ N / b + 1) :
    ∃ X ⊆ Ioc s (s + N), Db b N ≤ X.card ∧ ∑ x ∈ X, Omr r x ≤ Vb b N := by
  classical
  set J := Ioc s (s + N) with hJ
  set P := (range r).filter Nat.Prime with hP
  have hJne : J.Nonempty := ⟨s + 1, by rw [hJ, mem_Ioc]; omega⟩
  have hex : ∀ p, ∃ e ∈ J, ∀ x ∈ J, x.factorization p ≤ e.factorization p :=
    fun p => exists_max_image J _ hJne
  choose e he hmax using hex
  refine ⟨J \ P.image e, sdiff_subset, ?_, ?_⟩
  · have h1 := le_card_sdiff (P.image e) J
    have h2 : (P.image e).card ≤ P.card := card_image_le
    have h3 : P.card ≤ Nat.primeCounting (N / b) := by
      rw [pi_eq_card]; apply card_le_card; intro p hp
      simp only [hP, mem_filter, mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
    have hJc : J.card = N := by rw [hJ, Nat.card_Ioc]; omega
    unfold Db; omega
  · calc ∑ x ∈ J \ P.image e, Omr r x = ∑ p ∈ P, ∑ x ∈ J \ P.image e, x.factorization p := by
          simp only [Omr_eq_sum]; exact sum_comm
      _ ≤ ∑ p ∈ P, ∑ j ∈ Icc 1 N, N / p ^ j := sum_le_sum fun p hp => by
          have hpP : p.Prime := (mem_filter.1 hp).2
          calc _ ≤ ∑ x ∈ J.erase (e p), x.factorization p := by
                apply sum_le_sum_of_subset
                intro x hx; rw [mem_sdiff] at hx
                exact mem_erase.2 ⟨fun h => hx.2 (h ▸ mem_image_of_mem e hp), hx.1⟩
            _ ≤ _ := erase_max_le hpP s N (he p) (hmax p)
      _ ≤ Vb b N := by
          unfold Vb; apply sum_le_sum_of_subset; intro p hp
          simp only [hP, mem_filter, mem_range, mem_Iic] at hp ⊢; exact ⟨by omega, hp.2⟩

/-! ### Chord and tangent bounds for `Σ 2^{-s_x}` -/

lemma chord (X : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) :
    ((k : ℝ) + 2) * X.card - ∑ x ∈ X, (f x : ℝ) ≤ 2 ^ (k + 1) * ∑ x ∈ X, (1 / 2 : ℝ) ^ (f x) := by
  have key : ∀ x, ((k : ℝ) + 2) - f x ≤ 2 ^ (k + 1) * (1 / 2 : ℝ) ^ (f x) := by
    intro x
    by_cases h : k + 2 ≤ f x
    · have : ((k : ℝ) + 2) ≤ f x := by exact_mod_cast h
      have : 0 ≤ (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (f x) := by positivity
      linarith
    · push Not at h
      obtain ⟨t, ht⟩ : ∃ t, k + 1 = f x + t := ⟨k + 1 - f x, by omega⟩
      have h2 : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (f x) = 2 ^ t := by
        rw [ht, pow_add, mul_comm ((2 : ℝ) ^ (f x)), mul_assoc, ← mul_pow]; norm_num
      rw [h2]
      have h3 : t < 2 ^ t := Nat.lt_two_pow_self
      have h4 : ((t : ℝ) + 1) ≤ 2 ^ t := by exact_mod_cast h3
      have h5 : ((k : ℝ) + 1) = f x + t := by exact_mod_cast ht
      linarith
  calc ((k : ℝ) + 2) * X.card - ∑ x ∈ X, (f x : ℝ) = ∑ x ∈ X, (((k : ℝ) + 2) - f x) := by
        rw [sum_sub_distrib]; simp; ring
    _ ≤ ∑ x ∈ X, 2 ^ (k + 1) * (1 / 2 : ℝ) ^ (f x) := sum_le_sum fun x _ => key x
    _ = _ := by rw [mul_sum]

lemma tangent (X : Finset ℕ) (f : ℕ → ℕ) (v : ℝ) (hv : ∑ x ∈ X, (f x : ℝ) ≤ v * X.card) :
    (X.card : ℝ) * (1 / 2 : ℝ) ^ v ≤ ∑ x ∈ X, (1 / 2 : ℝ) ^ (f x) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ x, (1 / 2 : ℝ) ^ v * (1 - Real.log 2 * ((f x : ℝ) - v)) ≤ (1 / 2 : ℝ) ^ (f x) := by
    intro x
    have e1 : (1 / 2 : ℝ) ^ v = Real.exp (-(Real.log 2) * v) := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
    have e2 : (1 / 2 : ℝ) ^ (f x) =
        Real.exp (-(Real.log 2) * v) * Real.exp (-(Real.log 2) * ((f x : ℝ) - v)) := by
      rw [← Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), one_div,
        Real.log_inv]
      congr 1; ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have := Real.add_one_le_exp (-(Real.log 2) * ((f x : ℝ) - v)); linarith
  have hs : ∑ x ∈ X, (1 - Real.log 2 * ((f x : ℝ) - v)) =
      X.card - Real.log 2 * (∑ x ∈ X, (f x : ℝ) - v * X.card) := by
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib]; simp [mul_comm]
  calc (X.card : ℝ) * (1 / 2 : ℝ) ^ v
      ≤ (1 / 2 : ℝ) ^ v * ∑ x ∈ X, (1 - Real.log 2 * ((f x : ℝ) - v)) := by
        rw [hs]
        have hc : 0 ≤ (1 / 2 : ℝ) ^ v := by positivity
        have : 0 ≤ -(Real.log 2 * (∑ x ∈ X, (f x : ℝ) - v * X.card)) := by nlinarith
        nlinarith
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun x _ => key x

/-! ### `V` against `Σ Ω` -/

lemma sum_div_pow_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ j ∈ Icc 1 N, N / p ^ j ≤ ∑ m ∈ Ioc 0 N, m.factorization p := by
  classical
  calc ∑ j ∈ Icc 1 N, N / p ^ j
      = ∑ j ∈ Icc 1 N, ((Ioc 0 N).filter (fun m => p ^ j ∣ m)).card :=
        sum_congr rfl fun j _ => (Nat.Ioc_filter_dvd_card_eq_div N (p ^ j)).symm
    _ = ∑ m ∈ Ioc 0 N, ((Icc 1 N).filter (fun j => p ^ j ∣ m)).card := by
        simp only [card_filter]; exact sum_comm
    _ ≤ _ := sum_le_sum fun m hm => by
        have hm0 : m ≠ 0 := by rw [mem_Ioc] at hm; omega
        calc _ ≤ (Icc 1 (m.factorization p)).card := card_le_card fun j hj => by
                simp only [mem_filter, mem_Icc] at hj ⊢
                exact ⟨hj.1.1, (hp.pow_dvd_iff_le_factorization hm0).1 hj.2⟩
          _ = _ := by simp

lemma Om_eq_sum {m : ℕ} (hm : m ≠ 0) : Om m = ∑ p ∈ m.primeFactors, m.factorization p := by
  conv_lhs => rw [← Y_primeFactors hm]
  exact Om_Y (fun q hq => Nat.prime_of_mem_primeFactors hq) _

lemma Vb_one_le (N : ℕ) : Vb 1 N ≤ ∑ m ∈ Ioc 0 N, Om m := by
  unfold Vb
  calc ∑ p ∈ (Iic (N / 1)).filter Nat.Prime, ∑ j ∈ Icc 1 N, N / p ^ j
      ≤ ∑ p ∈ (Iic (N / 1)).filter Nat.Prime, ∑ m ∈ Ioc 0 N, m.factorization p :=
        sum_le_sum fun p hp => sum_div_pow_le (mem_filter.1 hp).2 N
    _ = ∑ m ∈ Ioc 0 N, ∑ p ∈ (Iic (N / 1)).filter Nat.Prime, m.factorization p := sum_comm
    _ = _ := sum_congr rfl fun m hm => by
        have hm' := mem_Ioc.1 hm
        rw [Om_eq_sum (by omega)]
        symm; apply sum_subset
        · intro q hq
          simp only [mem_filter, mem_Iic, Nat.div_one]
          exact ⟨(Nat.le_of_mem_primeFactors hq).trans hm'.2, Nat.prime_of_mem_primeFactors hq⟩
        · intro q _ hq
          by_contra h
          exact hq (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 h)

lemma Vb_two_add_le (N : ℕ) : Vb 2 N + ((Ioc (N / 2) N).filter Nat.Prime).card ≤ Vb 1 N := by
  unfold Vb
  have hu : (Iic (N / 1)).filter Nat.Prime =
      (Iic (N / 2)).filter Nat.Prime ∪ (Ioc (N / 2) N).filter Nat.Prime := by
    rw [← filter_union]; congr 1; ext x; simp only [mem_Iic, mem_union, mem_Ioc]; omega
  have hd : Disjoint ((Iic (N / 2)).filter Nat.Prime) ((Ioc (N / 2) N).filter Nat.Prime) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_filter, mem_Iic, mem_Ioc] at h1 h2; omega
  rw [hu, sum_union hd, add_le_add_iff_left, card_eq_sum_ones]
  apply sum_le_sum; intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  have hp0 : 0 < p := hp.2.pos
  calc 1 ≤ N / p ^ 1 := by rw [pow_one]; exact (Nat.one_le_div_iff hp0).2 hp.1.2
    _ ≤ _ := single_le_sum (f := fun j => N / p ^ j) (fun _ _ => Nat.zero_le _)
        (by rw [mem_Icc]; have := hp.2.two_le; omega)

/-- The finite check, in the form used below. -/
lemma chord_cert {N b : ℕ} (h1 : 2500 < N) (h2 : N ≤ 2000000) (hb : b = 1 ∨ b = 2) :
    ∃ k : ℕ, (2 : ℝ) ^ (k + 1) * Tb b N ≤ ((k : ℝ) + 2) * Db b N - Vb b N := by
  have hc := chord_data h1 h2
  simp only [chordOK, lspec, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨⟨k2, -, H2⟩, ⟨k1, -, H1⟩⟩ := hc
  have hO := Vb_one_le N
  have hV2 := Vb_two_add_le N
  have hcp := card_primes_Ioc (show N / 2 ≤ N by omega)
  rcases hb with rfl | rfl
  · refine ⟨k1, ?_⟩
    have H := (Int.cast_le (R := ℝ)).2 H1
    push_cast at H
    have hO' : (Vb 1 N : ℝ) ≤ ∑ m ∈ Ioc 0 N, (Om m : ℝ) := by exact_mod_cast hO
    have hD : (Db 1 N : ℝ) = ((N - Nat.primeCounting N : ℕ) : ℝ) := by simp [Db]
    simp only [Tb, if_neg (show (1 : ℕ) ≠ 2 by norm_num), hD]
    nlinarith
  · refine ⟨k2, ?_⟩
    have H := (Int.cast_le (R := ℝ)).2 H2
    push_cast at H
    have hO' : (Vb 2 N : ℝ) + (Nat.primeCounting N - Nat.primeCounting (N / 2)) ≤
        ∑ m ∈ Ioc 0 N, (Om m : ℝ) := by
      have : Vb 2 N + ((Ioc (N / 2) N).filter Nat.Prime).card ≤ ∑ m ∈ Ioc 0 N, Om m :=
        hV2.trans hO
      have h' : ((Vb 2 N + ((Ioc (N / 2) N).filter Nat.Prime).card : ℕ) : ℝ) ≤
          ((∑ m ∈ Ioc 0 N, Om m : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      rw [card_primes_Ioc_real (by omega)] at h'
      linarith
    have hD : (Db 2 N : ℝ) = ((N - Nat.primeCounting (N / 2) : ℕ) : ℝ) := by simp [Db]
    simp only [Tb, if_true, hD]
    nlinarith

/-! ### The case `N/3 < r ≤ N` -/

theorem large_r {N : ℕ} (hN : 2500 < N) (htail : 2000000 < N → TailBound N) {r : ℕ}
    (_hr : r.Prime) (h3 : N < 3 * r) (hrN : r ≤ N) (s : ℕ) : Rr r N ≤ Sm r s (s + N) := by
  have hr2 : 2 < r := by omega
  set b := if 2 * r ≤ N then 2 else 1 with hbdef
  have hb : b = 1 ∨ b = 2 := by rw [hbdef]; split_ifs <;> simp
  have hrb : r ≤ N / b + 1 := by
    rw [hbdef]; split_ifs with h
    · omega
    · rw [Nat.div_one]; omega
  obtain ⟨X, hXJ, hXc, hXs⟩ := sites (s := s) (by omega : 0 < N) hrb
  have hSX : ∑ x ∈ X, (1 / 2 : ℝ) ^ (Omr r x) ≤ Sm r s (s + N) := by
    unfold Sm
    simp only [← wr_eq_Omr]
    exact sum_le_sum_of_subset_of_nonneg hXJ fun _ _ _ => wr_nonneg _ _
  have hXc' : (Db b N : ℝ) ≤ X.card := by exact_mod_cast hXc
  have hXs' : ∑ x ∈ X, (Omr r x : ℝ) ≤ Vb b N := by exact_mod_cast hXs
  refine (Rr_le_Tb h3 hr2).trans (le_trans ?_ hSX)
  by_cases hbig : 2000000 < N
  · obtain ⟨v, hv0, hvV, hvT⟩ :=
      htail hbig b (by rcases hb with h | h <;> simp [h])
    have ht := tangent X (Omr r) v (by
      calc ∑ x ∈ X, (Omr r x : ℝ) ≤ Vb b N := hXs'
        _ ≤ v * Db b N := hvV
        _ ≤ v * X.card := mul_le_mul_of_nonneg_left hXc' hv0)
    calc Tb b N ≤ Db b N * (1 / 2 : ℝ) ^ v := hvT
      _ ≤ X.card * (1 / 2 : ℝ) ^ v := mul_le_mul_of_nonneg_right hXc' (by positivity)
      _ ≤ _ := ht
  · obtain ⟨k, hk⟩ := chord_cert hN (by omega) hb
    have hc := chord X (Omr r) k
    have hpos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : ((k : ℝ) + 2) * Db b N - Vb b N ≤ ((k : ℝ) + 2) * X.card - ∑ x ∈ X, (Omr r x : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_left (by linarith) hpos

end Erdos708

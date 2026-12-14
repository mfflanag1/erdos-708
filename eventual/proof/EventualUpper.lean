import EventualClassify

/-!
# Eventual exact value: the least-prime demand (manuscript (15), (16))

* `et_split` : `E_t ≤ 5 Σ_I (V−1)_+ + 12 (5·cost)²/t + log₂M · #(A \ R1)` (manuscript (15),
  the `R1` rows through the marked pairs of Section 10.1).
* `omega_split` : `x Σ_{a∉C} Ω(b_a) ≤ (2x + x²) #(A \ C) + 3 (5·cost)² + x log₂M #(A \ R1)`
  (manuscript (16), with an explicit `x` in place of `A_0`).
* `r4_count` : `t · #R4 ≤ ⌊√((W₀+1) M)⌋` (manuscript (13)).
-/

namespace Eventual708
open Finset Filter Erdos708.IntegralBound Erdos708.IntegralBound.Root Sharp708

theorem pair_minFac {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) :
    ((p*q).minFac = p ∧ (p*q) / (p*q).minFac = q) ∨
      ((p*q).minFac = q ∧ (p*q) / (p*q).minFac = p) := by
  have h1 : (p*q) ≠ 1 := by have := Nat.mul_le_mul pp.two_le qp.two_le; omega
  have mp := Nat.minFac_prime h1
  rcases (Nat.Prime.dvd_mul mp).mp (Nat.minFac_dvd (p*q)) with h | h
  · have e := (Nat.prime_dvd_prime_iff_eq mp pp).mp h
    left; rw [e]; exact ⟨rfl, Nat.mul_div_cancel_left q pp.pos⟩
  · have e := (Nat.prime_dvd_prime_iff_eq mp qp).mp h
    right; rw [e]; exact ⟨rfl, Nat.mul_div_cancel p qp.pos⟩

theorem pairD_of {M p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) (bp : M^26 < p^100)
    (bq : M^26 < q^100) :
    IsPairD M Nat.minFac (fun d => d / d.minFac) (p*q) := by
  unfold IsPairD
  beta_reduce
  rcases pair_minFac pp qp ne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, h1]; exact ⟨rfl, pp, qp, ne, bp, bq⟩
  · rw [h2, h1]; exact ⟨mul_comm p q, qp, pp, ne.symm, bq, bp⟩

theorem vt_pair {t p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) :
    (p*q).factorization t ≤ 1 := by
  rw [Nat.factorization_mul pp.ne_zero qp.ne_zero, Finsupp.add_apply, pp.factorization,
    qp.factorization]
  simp only [Finsupp.single_apply]
  split_ifs <;> omega

theorem sq_le_pow (j : ℕ) : j * j + 4 ≤ 4 * 2^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; nlinarith

/-- `x log₂ K ≤ x² + K − 1`. -/
theorem log_lin (x K : ℕ) (hK : 1 ≤ K) : x * Nat.log 2 K + 1 ≤ x * x + K := by
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 K := ⟨_, rfl⟩
  have h2 : 2^j ≤ K := hj ▸ Nat.pow_log_le_self 2 (by omega)
  have h3 := sq_le_pow j
  have h4 : 4 * (x * j) ≤ 4 * (x * x) + j * j := by
    have h := sq_nonneg ((2 * (x:ℤ)) - j)
    have : (4 * (x * j) : ℤ) ≤ 4 * (x * x) + j * j := by nlinarith
    exact_mod_cast this
  rw [← hj]
  omega

theorem group_le (M : ℕ) (R : Finset ℕ) (dd f : ℕ → ℕ)
    (hR : ∀ a ∈ R, 0 < dd a ∧ dd a ∣ a ∧ 0 < a ∧ a ≤ M) :
    ∑ a ∈ R, f (dd a) ≤ ∑ d ∈ R.image dd, (M / d) * f d := by
  classical
  rw [sum_comp f dd]
  apply sum_le_sum
  intro d hd
  rw [smul_eq_mul]
  apply Nat.mul_le_mul_right
  obtain ⟨a0, ha0, rfl⟩ := mem_image.mp hd
  rw [← Nat.Ioc_filter_dvd_card_eq_div M (dd a0)]
  apply card_le_card
  intro a ha
  obtain ⟨haR, e⟩ := mem_filter.mp ha
  obtain ⟨_, dva, apos, aM⟩ := hR a haR
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨apos, aM⟩, e ▸ dva⟩

theorem vt_le_log {t m M : ℕ} (tp : t.Prime) (hm : 0 < m) (hM : m ≤ M) :
    m.factorization t ≤ Nat.log 2 M := by
  have h1 : t ^ m.factorization t ≤ M := (Nat.le_of_dvd hm (Nat.ordProj_dvd m t)).trans hM
  have h2 : 2 ^ m.factorization t ≤ M := (Nat.pow_le_pow_left tp.two_le _).trans h1
  exact Nat.le_log_of_pow_le (by norm_num) h2

theorem omega_le_log' {m M : ℕ} (hm : 0 < m) (hM : m ≤ M) :
    ArithmeticFunction.cardFactors m ≤ Nat.log 2 M := by
  rw [ArithmeticFunction.cardFactors_apply]
  exact (omega_le_log m hm).trans (Nat.log_mono_right hM)

variable {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ}

/-- Pairs for the `R1` rows, chosen once. -/
theorem r1_pairs (r : SharpRecord n A M s) (pz : Prices T M s (g n) z)
    (tinyH : ∀ y, 0 < y → y ≤ M → (∀ p ∈ y.primeFactors, p^100 ≤ M^26) →
      mass T.primeFactors z y ≤ 1/20) :
    ∀ a ∈ R1 A T.primeFactors z, ∃ p q, p ∈ T.primeFactors ∧ q ∈ T.primeFactors ∧ p ≠ q ∧
      p * q ∣ a ∧ M^26 < p^100 ∧ M^26 < q^100 ∧ 6/5 ≤ z p + z q := by
  classical
  intro a ha
  obtain ⟨haA, hV⟩ := mem_filter.mp ha
  have prP : ∀ p ∈ T.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have apos : 0 < a := by have := (r.bound a haA).1; omega
  have aM := (r.bound a haA).2
  obtain ⟨St, hSt⟩ : ∃ St, St = T.primeFactors.filter (fun p => ¬ M^26 < p^100) := ⟨_, rfl⟩
  have StP : St ⊆ T.primeFactors := by rw [hSt]; exact filter_subset _ _
  have hSp : ∀ p ∈ St, p.Prime := fun p hp => prP p (StP hp)
  have tiny := tinyH (qpart St a) (qpart_pos St hSp a) ((qpart_le apos).trans aM) (fun p hp => by
    have := primeFactors_qpart hSp a hp
    rw [hSt] at this
    exact not_lt.mp (mem_filter.mp this).2)
  rw [mass_qpart _ St StP hSp] at tiny
  rw [hSt] at tiny
  exact two_large T.primeFactors z prP pz.unit M a apos aM (1/20) le_rfl tiny hV

/-- Manuscript (15) before counting the exceptional rows. -/
theorem et_split (r : SharpRecord n A M s) (d : Demand A M s (g n) T) (al : Allocation A T b)
    (pz : Prices T M s (g n) z)
    (tinyH : ∀ y, 0 < y → y ≤ M → (∀ p ∈ y.primeFactors, p^100 ≤ M^26) →
      mass T.primeFactors z y ≤ 1/20)
    {t : ℕ} (tp : t.Prime) (tT : t ∣ T) :
    (T.factorization t : ℝ) * t ≤
      5 * (∑ y ∈ Ioc s (s+M), max (hotCapped T.primeFactors z y - 1) 0) * t +
      12 * (5 * cost T.primeFactors z M s)^2 +
      (Nat.log 2 M : ℝ) * ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ) * t := by
  classical
  set P := T.primeFactors with hP
  have prP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hz := pz.unit
  have Tpos := d.pos
  have tP : t ∈ P := Nat.mem_primeFactors.mpr ⟨tp, tT, Tpos.ne'⟩
  have pairs := r1_pairs r pz tinyH
  choose! pa qa hpa hqa hne hdv hbp hbq hzz using pairs
  set R := R1 A P z with hR
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ → ℕ, dd = fun a => pa a * qa a := ⟨_, rfl⟩
  have RA : R ⊆ A := filter_subset _ _
  have ainfo : ∀ a ∈ A, 0 < a ∧ a ≤ M := fun a ha => ⟨by have := (r.bound a ha).1; omega,
    (r.bound a ha).2⟩
  have bpos : ∀ a ∈ A, b a ≠ 0 := fun a ha =>
    (Nat.pos_of_dvd_of_pos (al.divides a ha) (ainfo a ha).1).ne'
  have ddpos : ∀ a ∈ R, 0 < dd a := fun a ha => by
    rw [hdd]; exact Nat.mul_pos (prP _ (hpa a ha)).pos (prP _ (hqa a ha)).pos
  have dda : ∀ a ∈ R, dd a ∣ a := fun a ha => by rw [hdd]; exact hdv a ha
  -- the valuation of `T` at `t`
  have Et : T.factorization t = ∑ a ∈ A, (b a).factorization t := by
    rw [← al.total, Nat.factorization_prod_apply bpos]
  -- rows through a pair
  obtain ⟨Ra, hRa⟩ : ∃ Ra, Ra = R.filter (fun a => t ∣ dd a ∧ ¬ t ∣ a / dd a) := ⟨_, rfl⟩
  obtain ⟨Rb, hRb⟩ : ∃ Rb, Rb = R.filter (fun a => t ∣ a / dd a) := ⟨_, rfl⟩
  have rowR : ∀ a ∈ R, (b a).factorization t ≤
      (if a ∈ Ra then 1 else 0) + (if a ∈ Rb then 1 + (a / dd a).factorization t else 0) := by
    intro a ha
    have haA := RA ha
    obtain ⟨apos, aM⟩ := ainfo a haA
    have h1 : (b a).factorization t ≤ a.factorization t :=
      (Nat.factorization_le_iff_dvd (bpos a haA) apos.ne').mpr (al.divides a haA) t
    have q0 : a / dd a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd apos (dda a ha)) (ddpos a ha)).ne'
    have e : a = dd a * (a / dd a) := (Nat.mul_div_cancel' (dda a ha)).symm
    have h2 : a.factorization t = (dd a).factorization t + (a / dd a).factorization t := by
      conv_lhs => rw [e]
      rw [Nat.factorization_mul (ddpos a ha).ne' q0, Finsupp.add_apply]
    have h3 : (dd a).factorization t ≤ 1 := by
      rw [hdd]; exact vt_pair (prP _ (hpa a ha)) (prP _ (hqa a ha)) (hne a ha)
    by_cases tb : t ∣ a / dd a
    · have m : a ∈ Rb := by rw [hRb]; exact mem_filter.mpr ⟨ha, tb⟩
      rw [if_pos m]; split_ifs <;> omega
    · have m : a ∉ Rb := by rw [hRb]; intro h; exact tb (mem_filter.mp h).2
      rw [if_neg m]
      rw [Nat.factorization_eq_zero_of_not_dvd tb] at h2
      by_cases td : t ∣ dd a
      · have m' : a ∈ Ra := by rw [hRa]; exact mem_filter.mpr ⟨ha, td, tb⟩
        rw [if_pos m']; omega
      · rw [Nat.factorization_eq_zero_of_not_dvd td] at h2; omega
  have RaR : Ra ⊆ R := by rw [hRa]; exact filter_subset _ _
  have RbR : Rb ⊆ R := by rw [hRb]; exact filter_subset _ _
  have sumR : ∑ a ∈ R, (b a).factorization t ≤
      Ra.card + ∑ a ∈ Rb, (1 + (a / dd a).factorization t) := by
    calc ∑ a ∈ R, (b a).factorization t
        ≤ ∑ a ∈ R, ((if a ∈ Ra then 1 else 0) +
            (if a ∈ Rb then 1 + (a / dd a).factorization t else 0)) := sum_le_sum rowR
      _ = Ra.card + ∑ a ∈ Rb, (1 + (a / dd a).factorization t) := by
          rw [sum_add_distrib, sum_boole, ← sum_filter]
          congr 1
          · rw [filter_mem_eq_inter, inter_eq_right.mpr RaR]; simp
          · rw [filter_mem_eq_inter, inter_eq_right.mpr RbR]
  have sumNot : ∑ a ∈ A.filter (fun a => a ∉ R), (b a).factorization t ≤
      (A.filter (fun a => a ∉ R)).card * Nat.log 2 M := by
    rw [card_eq_sum_ones, sum_mul]
    apply sum_le_sum
    intro a ha
    have haA := (mem_filter.mp ha).1
    rw [one_mul]
    exact vt_le_log tp (Nat.pos_of_ne_zero (bpos a haA))
      ((Nat.le_of_dvd (ainfo a haA).1 (al.divides a haA)).trans (ainfo a haA).2)
  have splitA : ∑ a ∈ A, (b a).factorization t = ∑ a ∈ R, (b a).factorization t +
      ∑ a ∈ A.filter (fun a => a ∉ R), (b a).factorization t := by
    rw [← sum_filter_add_sum_filter_not A (fun a => a ∈ R)]
    congr 1
    rw [filter_mem_eq_inter, inter_eq_right.mpr RA]
  -- alpha rows
  have alpha := alpha_count P z (fun p hp => ⟨(hz p hp).1, (hz p hp).2⟩) M s t tP tp Ra
    (fun a => if pa a = t then qa a else pa a) (by
      intro a ha
      have haR := RaR ha
      have td : t ∣ dd a := by rw [hRa] at ha; exact (mem_filter.mp ha).2.1
      rw [hdd] at td
      obtain ⟨apos, aM⟩ := ainfo a (RA haR)
      rcases (Nat.Prime.dvd_mul tp).mp td with h | h
      · have e := (Nat.prime_dvd_prime_iff_eq tp (prP _ (hpa a haR))).mp h
        simp only [← e, if_true]
        refine ⟨hqa a haR, prP _ (hqa a haR), fun h' => hne a haR (e ▸ h'.symm ▸ rfl), ?_, apos,
          aM, ?_⟩
        · rw [e]; exact hdv a haR
        · rw [e]; exact hzz a haR
      · have e := (Nat.prime_dvd_prime_iff_eq tp (prP _ (hqa a haR))).mp h
        by_cases e' : pa a = t
        · exact absurd (e'.trans e) (hne a haR)
        simp only [e', if_false]
        refine ⟨hpa a haR, prP _ (hpa a haR), e', ?_, apos, aM, ?_⟩
        · rw [e, mul_comm]; exact hdv a haR
        · rw [e]; linarith [hzz a haR])
  -- beta rows
  obtain ⟨Dset, hDset⟩ : ∃ Dset, Dset = Rb.image dd := ⟨_, rfl⟩
  have beta := beta_bound M t tp Dset Rb dd (by
    intro a ha
    have haR := RbR ha
    obtain ⟨apos, aM⟩ := ainfo a (RA haR)
    refine ⟨by rw [hDset]; exact mem_image_of_mem dd ha, ddpos a haR, dda a haR, apos, aM, ?_⟩
    rw [hRb] at ha; exact (mem_filter.mp ha).2)
  obtain ⟨Mk, hMk⟩ : ∃ Mk, Mk = (Ioc s (s+M)).filter (fun y => 6/5 ≤ hotCapped P z y) :=
    ⟨_, rfl⟩
  have ksq := ksq_bound M s Mk Dset (by rw [hMk]; exact filter_subset _ _) Nat.minFac
    (fun d => d / d.minFac) (by
      intro e he
      rw [hDset] at he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      have haR := RbR ha
      rw [hdd]
      exact pairD_of (prP _ (hpa a haR)) (prP _ (hqa a haR)) (hne a haR) (hbp a haR) (hbq a haR))
    (by
      intro e he y hy dy
      rw [hDset] at he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      have haR := RbR ha
      rw [hMk]
      refine mem_filter.mpr ⟨hy, ?_⟩
      have y0 : y ≠ 0 := by have := (mem_Ioc.mp hy).1; omega
      rw [hdd] at dy
      have := hot_ge_sum P z (fun p hp => ⟨(hz p hp).1, (hz p hp).2⟩) {pa a, qa a}
        (by intro p hp; rcases mem_insert.mp hp with rfl | hp
            · exact hpa a haR
            · rw [mem_singleton.mp hp]; exact hqa a haR) y y0 (by
          intro p hp
          rcases mem_insert.mp hp with rfl | hp
          · exact ⟨prP _ (hpa a haR), (Dvd.intro _ rfl).trans dy⟩
          · rw [mem_singleton.mp hp]; exact ⟨prP _ (hqa a haR), (Dvd.intro_left _ rfl).trans dy⟩)
      rw [sum_pair (hne a haR)] at this
      linarith [hzz a haR])
  have marked := marked_le_cost P z M s
  rw [← hMk] at marked
  -- assemble
  have c0 : 0 ≤ cost P z M s := sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have mk2 : ((Mk.card * Mk.card : ℕ) : ℝ) ≤ (5 * cost P z M s)^2 := by
    push_cast
    have : (0:ℝ) ≤ Mk.card := Nat.cast_nonneg _
    nlinarith
  have betaR : (t : ℝ) * (∑ a ∈ Rb, (1 + (a / dd a).factorization t) : ℕ) ≤
      12 * (5 * cost P z M s)^2 := by
    have h : t * ∑ a ∈ Rb, (1 + (a / dd a).factorization t) ≤ 12 * (Mk.card * Mk.card) := by
      omega
    have h' : ((t * ∑ a ∈ Rb, (1 + (a / dd a).factorization t) : ℕ) : ℝ) ≤
        ((12 * (Mk.card * Mk.card) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h' mk2 ⊢
    linarith
  have total : T.factorization t ≤ Ra.card + ∑ a ∈ Rb, (1 + (a / dd a).factorization t) +
      (A.filter (fun a => a ∉ R)).card * Nat.log 2 M := by
    rw [Et, splitA]; omega
  have totalR : (T.factorization t : ℝ) ≤ Ra.card +
      ((∑ a ∈ Rb, (1 + (a / dd a).factorization t) : ℕ) : ℝ) +
      ((A.filter (fun a => a ∉ R)).card : ℝ) * (Nat.log 2 M : ℝ) := by exact_mod_cast total
  have tpos : (0:ℝ) < t := by exact_mod_cast tp.pos
  have Ov0 : 0 ≤ ∑ y ∈ Ioc s (s+M), max (hotCapped P z y - 1) 0 :=
    sum_nonneg fun _ _ => le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_right totalR tpos.le
  have h2 := mul_le_mul_of_nonneg_right alpha tpos.le
  nlinarith

theorem card_omega_mul {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    ArithmeticFunction.cardFactors (m * k) =
      ArithmeticFunction.cardFactors m + ArithmeticFunction.cardFactors k :=
  ArithmeticFunction.cardFactors_mul hm hk

theorem omega_dvd_le {m a : ℕ} (ha : 0 < a) (dv : m ∣ a) :
    ArithmeticFunction.cardFactors m ≤ ArithmeticFunction.cardFactors a := by
  obtain ⟨c, rfl⟩ := dv
  have hm : m ≠ 0 := fun h => by subst h; simp at ha
  have hc : c ≠ 0 := fun h => by subst h; simp at ha
  rw [card_omega_mul hm hc]; omega

/-- Manuscript (16) before counting the exceptional rows, with `x` in place of `A_0`. -/
theorem omega_split (r : SharpRecord n A M s) (d : Demand A M s (g n) T) (al : Allocation A T b)
    (pz : Prices T M s (g n) z)
    (tinyH : ∀ y, 0 < y → y ≤ M → (∀ p ∈ y.primeFactors, p^100 ≤ M^26) →
      mass T.primeFactors z y ≤ 1/20)
    (C : Finset ℕ) (x : ℕ) :
    (x : ℝ) * ((∑ a ∈ A \ C, ArithmeticFunction.cardFactors (b a) : ℕ) : ℝ) ≤
      (2 * x + x * x) * ((A \ C).card : ℝ) + 3 * (5 * cost T.primeFactors z M s)^2 +
      x * (Nat.log 2 M : ℝ) * ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ) := by
  classical
  set P := T.primeFactors with hP
  have prP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hz := pz.unit
  have pairs := r1_pairs r pz tinyH
  choose! pa qa hpa hqa hne hdv hbp hbq hzz using pairs
  set R := R1 A P z with hR
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ → ℕ, dd = fun a => pa a * qa a := ⟨_, rfl⟩
  have RA : R ⊆ A := filter_subset _ _
  have ainfo : ∀ a ∈ A, 0 < a ∧ a ≤ M := fun a ha => ⟨by have := (r.bound a ha).1; omega,
    (r.bound a ha).2⟩
  have ddpos : ∀ a ∈ R, 0 < dd a := fun a ha => by
    rw [hdd]; exact Nat.mul_pos (prP _ (hpa a ha)).pos (prP _ (hqa a ha)).pos
  have dda : ∀ a ∈ R, dd a ∣ a := fun a ha => by rw [hdd]; exact hdv a ha
  -- one row through a pair
  have row : ∀ a ∈ R, x * ArithmeticFunction.cardFactors (b a) ≤
      (2 * x + x * x) + (M / dd a - 1) := by
    intro a ha
    obtain ⟨apos, aM⟩ := ainfo a (RA ha)
    have dpos := ddpos a ha
    have q0 : 0 < a / dd a := Nat.div_pos (Nat.le_of_dvd apos (dda a ha)) dpos
    have e : a = dd a * (a / dd a) := (Nat.mul_div_cancel' (dda a ha)).symm
    have o1 : ArithmeticFunction.cardFactors (b a) ≤ ArithmeticFunction.cardFactors a :=
      omega_dvd_le apos (al.divides a (RA ha))
    have o2 : ArithmeticFunction.cardFactors a =
        2 + ArithmeticFunction.cardFactors (a / dd a) := by
      conv_lhs => rw [e]
      rw [card_omega_mul dpos.ne' q0.ne', hdd]
      simp only
      rw [card_omega_mul (prP _ (hpa a ha)).ne_zero (prP _ (hqa a ha)).ne_zero,
        ArithmeticFunction.cardFactors_apply_prime (prP _ (hpa a ha)),
        ArithmeticFunction.cardFactors_apply_prime (prP _ (hqa a ha))]
    have qK : a / dd a ≤ M / dd a := Nat.div_le_div_right aM
    have K1 : 1 ≤ M / dd a := le_trans q0 qK
    have o3 : ArithmeticFunction.cardFactors (a / dd a) ≤ Nat.log 2 (M / dd a) :=
      omega_le_log' q0 qK
    have l := log_lin x (M / dd a) K1
    have : x * ArithmeticFunction.cardFactors (b a) ≤ x * (2 + Nat.log 2 (M / dd a)) :=
      Nat.mul_le_mul_left x (by omega)
    rw [mul_add] at this
    omega
  -- grouping by pairs and (14)
  obtain ⟨Dset, hDset⟩ : ∃ Dset, Dset = R.image dd := ⟨_, rfl⟩
  have grp := group_le M R dd (fun e => M / e - 1) (fun a ha =>
    ⟨ddpos a ha, dda a ha, ainfo a (RA ha)⟩)
  obtain ⟨Mk, hMk⟩ : ∃ Mk, Mk = (Ioc s (s+M)).filter (fun y => 6/5 ≤ hotCapped P z y) :=
    ⟨_, rfl⟩
  have pb := pairs_bound M s Mk Dset (by rw [hMk]; exact filter_subset _ _) Nat.minFac
    (fun d => d / d.minFac) (by
      intro e he
      rw [hDset] at he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      rw [hdd]
      exact pairD_of (prP _ (hpa a ha)) (prP _ (hqa a ha)) (hne a ha) (hbp a ha) (hbq a ha))
    (by
      intro e he y hy dy
      rw [hDset] at he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      rw [hMk]
      refine mem_filter.mpr ⟨hy, ?_⟩
      have y0 : y ≠ 0 := by have := (mem_Ioc.mp hy).1; omega
      rw [hdd] at dy
      have := hot_ge_sum P z (fun p hp => ⟨(hz p hp).1, (hz p hp).2⟩) {pa a, qa a}
        (by intro p hp; rcases mem_insert.mp hp with rfl | hp
            · exact hpa a ha
            · rw [mem_singleton.mp hp]; exact hqa a ha) y y0 (by
          intro p hp
          rcases mem_insert.mp hp with rfl | hp
          · exact ⟨prP _ (hpa a ha), (Dvd.intro _ rfl).trans dy⟩
          · rw [mem_singleton.mp hp]; exact ⟨prP _ (hqa a ha), (Dvd.intro_left _ rfl).trans dy⟩)
      rw [sum_pair (hne a ha)] at this
      linarith [hzz a ha])
  have Kle : ∑ e ∈ Dset, (M / e) * (M / e - 1) ≤ 3 * (Mk.card * Mk.card) := by
    refine le_trans (sum_le_sum ?_) pb
    intro e he
    rw [hDset] at he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    have m := multiples_ge M s (dd a) (ddpos a ha)
    exact Nat.mul_le_mul m (Nat.sub_le_sub_right m 1)
  rw [← hDset] at grp
  beta_reduce at grp
  have sumR : ∑ a ∈ (A \ C).filter (fun a => a ∈ R), x * ArithmeticFunction.cardFactors (b a) ≤
      (2 * x + x * x) * ((A \ C).filter (fun a => a ∈ R)).card + 3 * (Mk.card * Mk.card) := by
    calc ∑ a ∈ (A \ C).filter (fun a => a ∈ R), x * ArithmeticFunction.cardFactors (b a)
        ≤ ∑ a ∈ (A \ C).filter (fun a => a ∈ R), ((2 * x + x * x) + (M / dd a - 1)) :=
          sum_le_sum (fun a ha => row a (mem_filter.mp ha).2)
      _ = (2 * x + x * x) * ((A \ C).filter (fun a => a ∈ R)).card +
            ∑ a ∈ (A \ C).filter (fun a => a ∈ R), (M / dd a - 1) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      _ ≤ (2 * x + x * x) * ((A \ C).filter (fun a => a ∈ R)).card +
            ∑ a ∈ R, (M / dd a - 1) := by
          apply Nat.add_le_add_left
          exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
            (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := by omega
  have sumN : ∑ a ∈ (A \ C).filter (fun a => a ∉ R), x * ArithmeticFunction.cardFactors (b a) ≤
      x * Nat.log 2 M * (A.filter (fun a => a ∉ R)).card := by
    calc ∑ a ∈ (A \ C).filter (fun a => a ∉ R), x * ArithmeticFunction.cardFactors (b a)
        ≤ ∑ a ∈ (A \ C).filter (fun a => a ∉ R), x * Nat.log 2 M := by
          apply sum_le_sum
          intro a ha
          have haA := (mem_sdiff.mp (mem_filter.mp ha).1).1
          obtain ⟨apos, aM⟩ := ainfo a haA
          exact Nat.mul_le_mul_left x (omega_le_log'
            (Nat.pos_of_dvd_of_pos (al.divides a haA) apos)
            ((Nat.le_of_dvd apos (al.divides a haA)).trans aM))
      _ = x * Nat.log 2 M * ((A \ C).filter (fun a => a ∉ R)).card := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ x * Nat.log 2 M * (A.filter (fun a => a ∉ R)).card := by
          apply Nat.mul_le_mul_left
          exact card_le_card (fun a ha => mem_filter.mpr
            ⟨(mem_sdiff.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩)
  have cardR : ((A \ C).filter (fun a => a ∈ R)).card ≤ (A \ C).card := card_filter_le _ _
  have totalN : x * ∑ a ∈ A \ C, ArithmeticFunction.cardFactors (b a) ≤
      (2 * x + x * x) * (A \ C).card + 3 * (Mk.card * Mk.card) +
        x * Nat.log 2 M * (A.filter (fun a => a ∉ R)).card := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not (A \ C) (fun a => a ∈ R)]
    have := Nat.mul_le_mul_left (2 * x + x * x) cardR
    omega
  have marked := marked_le_cost P z M s
  rw [← hMk] at marked
  have c0 : 0 ≤ cost P z M s := sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have mk2 : ((Mk.card * Mk.card : ℕ) : ℝ) ≤ (5 * cost P z M s)^2 := by
    push_cast
    have : (0:ℝ) ≤ Mk.card := Nat.cast_nonneg _
    nlinarith
  have totalR : ((x * ∑ a ∈ A \ C, ArithmeticFunction.cardFactors (b a) : ℕ) : ℝ) ≤
      (((2 * x + x * x) * (A \ C).card + 3 * (Mk.card * Mk.card) +
        x * Nat.log 2 M * (A.filter (fun a => a ∉ R)).card : ℕ) : ℝ) := by exact_mod_cast totalN
  push_cast at totalR mk2 ⊢
  nlinarith

/-- Manuscript (13): the private rows `b = q p w` are few. -/
theorem r4_count (al : Allocation A T b) (Tpos : 0 < T) (hb : ∀ a ∈ A, 0 < b a ∧ b a ≤ M)
    {t : ℕ} (tp : t.Prime) (least : ∀ q, q.Prime → q ∣ T → t ≤ q) (W0 : ℕ)
    (width : ∀ p ∈ T.primeFactors, 9/10 < z p → M / p^2 ≤ W0)
    (root : ∀ q ∈ T.primeFactors, T.factorization q = 1 → M < 2 * q^2) :
    t * (rowsR4 A T b z).card ≤ Nat.sqrt ((W0 + 1) * M) := by
  classical
  have info : ∀ a ∈ rowsR4 A T b z, ∃ q p w, b a = q * p * w ∧ q ∈ T.primeFactors ∧
      T.factorization q = 1 ∧ p ∈ T.primeFactors ∧ 9/10 < z p ∧ 2 ≤ w := fun a ha =>
    (mem_filter.mp ha).2
  choose! qf pf wf he hq hEq hp hzp hw using info
  have RA : rowsR4 A T b z ⊆ A := filter_subset _ _
  have bT : ∀ a ∈ A, b a ∣ T := fun a ha => by rw [← al.total]; exact dvd_prod_of_mem b ha
  obtain ⟨S, hS⟩ : ∃ S, S = Nat.sqrt ((W0 + 1) * M) := ⟨_, rfl⟩
  have bound : ∀ a ∈ rowsR4 A T b z, qf a * t ≤ S := by
    intro a ha
    obtain ⟨b0, bM⟩ := hb a (RA ha)
    have qp := (Nat.mem_primeFactors.mp (hq a ha)).1
    have pp := (Nat.mem_primeFactors.mp (hp a ha)).1
    have e := he a ha
    have w2 := hw a ha
    have rq := root _ (hq a ha) (hEq a ha)
    -- `t ≤ w`
    have wT : wf a ∣ T := (Dvd.intro_left _ e.symm).trans (bT a (RA ha))
    have tw : t ≤ wf a := by
      have mp := Nat.minFac_prime (show wf a ≠ 1 by omega)
      exact (least _ mp ((Nat.minFac_dvd _).trans wT)).trans
        (Nat.minFac_le (by omega))
    -- `2 p² < M`
    have p2 : 2 * (pf a)^2 < M := by
      have h1 : (qf a * (pf a * wf a)) * (qf a * (pf a * wf a)) ≤ M * M := by
        have : qf a * (pf a * wf a) ≤ M := by rw [← mul_assoc, ← e]; exact bM
        exact Nat.mul_le_mul this this
      have h2 : M * ((pf a * wf a) * (pf a * wf a)) < (2 * (qf a)^2) * ((pf a * wf a) * (pf a * wf a)) :=
        Nat.mul_lt_mul_of_pos_right rq (Nat.mul_pos (Nat.mul_pos pp.pos (by omega))
          (Nat.mul_pos pp.pos (by omega)))
      have h3 : M * ((pf a * wf a) * (pf a * wf a)) < M * (2 * M) := by
        calc M * ((pf a * wf a) * (pf a * wf a))
            < (2 * (qf a)^2) * ((pf a * wf a) * (pf a * wf a)) := h2
          _ = 2 * ((qf a * (pf a * wf a)) * (qf a * (pf a * wf a))) := by ring
          _ ≤ 2 * (M * M) := Nat.mul_le_mul_left 2 h1
          _ = M * (2 * M) := by ring
      have h4 := Nat.lt_of_mul_lt_mul_left h3
      have h5 : 4 * (pf a * pf a) ≤ (pf a * wf a) * (pf a * wf a) := by
        have : 4 ≤ wf a * wf a := by nlinarith
        nlinarith
      nlinarith
    have Mp : M < (W0 + 1) * (pf a)^2 := by
      have := width _ (hp a ha) (hzp a ha)
      have h := (Nat.div_lt_iff_lt_mul (pow_pos pp.pos 2)).mp (by omega : M / (pf a)^2 < W0 + 1)
      exact h
    have qpt : qf a * pf a * t ≤ M := by
      calc qf a * pf a * t ≤ qf a * pf a * wf a := Nat.mul_le_mul_left _ tw
        _ = b a := e.symm
        _ ≤ M := bM
    rw [hS, Nat.le_sqrt]
    by_contra! hc
    have h1 : (W0 + 1) * M * (pf a)^2 < (qf a * t) * (qf a * t) * (pf a)^2 :=
      Nat.mul_lt_mul_of_pos_right hc (pow_pos pp.pos 2)
    have h2 : (qf a * t) * (qf a * t) * (pf a)^2 = (qf a * pf a * t) * (qf a * pf a * t) := by ring
    have h3 : (qf a * pf a * t) * (qf a * pf a * t) ≤ M * M := Nat.mul_le_mul qpt qpt
    have h4 : M * M < M * ((W0 + 1) * (pf a)^2) := Nat.mul_lt_mul_of_pos_left Mp (by omega)
    have h5 : M * ((W0 + 1) * (pf a)^2) = (W0 + 1) * M * (pf a)^2 := by ring
    omega
  -- the private primes are distinct
  have inj : Set.InjOn qf (rowsR4 A T b z) := by
    intro a ha a' ha' e
    by_contra ne
    have qp := (Nat.mem_primeFactors.mp (hq a ha)).1
    have bpos : ∀ c ∈ A, b c ≠ 0 := fun c hc => (hb c hc).1.ne'
    have Et : T.factorization (qf a) = ∑ c ∈ A, (b c).factorization (qf a) := by
      rw [← al.total, Nat.factorization_prod_apply bpos]
    have d1 : 1 ≤ (b a).factorization (qf a) := (qp.dvd_iff_one_le_factorization (bpos a (RA ha))).mp
      (by rw [he a ha, mul_assoc]; exact dvd_mul_right _ _)
    have d2 : 1 ≤ (b a').factorization (qf a) :=
      (qp.dvd_iff_one_le_factorization (bpos a' (RA ha'))).mp
      (by rw [he a' ha', mul_assoc, ← e]; exact dvd_mul_right _ _)
    have two : (b a).factorization (qf a) + (b a').factorization (qf a) ≤
        ∑ c ∈ A, (b c).factorization (qf a) := by
      rw [← sum_pair (f := fun c => (b c).factorization (qf a)) ne]
      exact sum_le_sum_of_subset_of_nonneg (by
        intro c hc; rcases mem_insert.mp hc with rfl | hc
        · exact RA ha
        · rw [mem_singleton.mp hc]; exact RA ha') (fun _ _ _ => Nat.zero_le _)
    have := hEq a ha
    omega
  have sub : (rowsR4 A T b z).image qf ⊆ Icc 1 (S / t) := by
    intro q hqm
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hqm
    have qp := (Nat.mem_primeFactors.mp (hq a ha)).1
    exact mem_Icc.mpr ⟨qp.one_lt.le, (Nat.le_div_iff_mul_le tp.pos).mpr (bound a ha)⟩
  have c1 := card_le_card sub
  rw [card_image_of_injOn inj, Nat.card_Icc] at c1
  have : t * (S / t) ≤ S := Nat.mul_div_le S t
  calc t * (rowsR4 A T b z).card ≤ t * (S / t + 1 - 1) := Nat.mul_le_mul_left t c1
    _ = t * (S / t) := by rw [Nat.add_sub_cancel]
    _ ≤ S := this
    _ = Nat.sqrt ((W0 + 1) * M) := hS

end Eventual708

#print axioms Eventual708.et_split
#print axioms Eventual708.omega_split
#print axioms Eventual708.r4_count

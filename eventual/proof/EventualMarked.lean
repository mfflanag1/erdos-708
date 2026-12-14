import EventualTCover
import WeightedCount

/-!
# Eventual exact value: marked pairs (manuscript (14)) and rows through a pair `d`

Record-free counting. A *pair* `d = p q` has distinct primes `p, q > M^{0.26}` (written
`M^26 < p^100`) with `z_p + z_q ≥ 6/5`; all its multiples in the interval are *marked*
(`V ≥ 6/5`).

* `big_three` : a positive `m ≤ M` has at most three distinct prime factors `> M^{0.26}`.
* `pairs_bound`, `ksq_bound` : (14), `Σ_{d, K_d ≥ 2} K_d² ≤ 6 · #marked²`, `K_d = ⌊M/d⌋`.
* `beta_bound` : rows `a` through `d` with `t ∣ a/d` carry `t·Σ(1 + v_t(a/d)) ≤ 2 Σ K_d²`.
* `alpha_count` : rows `a` with `t q ∣ a`, `z_t + z_q ≥ 6/5`, number at most `5 Σ_I (V-1)_+`.
* `marked_le_cost` : `#{V ≥ 6/5} ≤ 5 · cost`.
-/

namespace Eventual708
open Finset Erdos708.IntegralBound Erdos708.IntegralBound.Root

theorem big_three {M m : ℕ} (hm : 0 < m) (hmM : m ≤ M) :
    (m.primeFactors.filter (fun p => M^26 < p^100)).card ≤ 3 := by
  classical
  by_contra! h
  obtain ⟨S, hS⟩ : ∃ S, S = m.primeFactors.filter (fun p => M^26 < p^100) := ⟨_, rfl⟩
  rw [← hS] at h
  have dv : ∏ p ∈ S, p ∣ m :=
    (prod_dvd_prod_of_subset _ _ _ (by rw [hS]; exact filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd m)
  have le : ∏ p ∈ S, p ≤ M := (Nat.le_of_dvd hm dv).trans hmM
  have lo : (M^26)^S.card ≤ (∏ p ∈ S, p)^100 := by
    rw [← prod_pow, ← prod_const]
    exact prod_le_prod' (fun p hp => by rw [hS] at hp; exact (mem_filter.mp hp).2.le)
  have up : (∏ p ∈ S, p)^100 ≤ M^100 := Nat.pow_le_pow_left le _
  rcases Nat.lt_or_ge M 2 with hM | hM
  · have m1 : m = 1 := by omega
    rw [hS, m1, Nat.primeFactors_one, filter_empty, card_empty] at h
    omega
  · have : M^100 < (M^26)^S.card := by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right hM (by omega)
    omega

/-- A pair `d = pp d * qq d` of distinct large primes. -/
def IsPairD (M : ℕ) (pp qq : ℕ → ℕ) (d : ℕ) : Prop :=
  d = pp d * qq d ∧ (pp d).Prime ∧ (qq d).Prime ∧ pp d ≠ qq d ∧
    M^26 < (pp d)^100 ∧ M^26 < (qq d)^100

theorem pair_fiber {M s y y' : ℕ} (hy : y ∈ Ioc s (s+M)) (hy' : y' ∈ Ioc s (s+M)) (ne : y ≠ y')
    (Dset : Finset ℕ) (pp qq : ℕ → ℕ) (hD : ∀ d ∈ Dset, IsPairD M pp qq d) :
    (Dset.filter (fun d => d ∣ y ∧ d ∣ y')).card ≤ 3 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = max y y' - min y y' := ⟨_, rfl⟩
  have lt : min y y' < max y y' := min_lt_max.mpr ne
  have hmax : max y y' ≤ s + M := max_le (mem_Ioc.mp hy).2 (mem_Ioc.mp hy').2
  have hmin : s < min y y' := lt_min (mem_Ioc.mp hy).1 (mem_Ioc.mp hy').1
  have m0 : 0 < m := by omega
  have mM : m ≤ M := by omega
  obtain ⟨S, hS⟩ : ∃ S, S = m.primeFactors.filter (fun p => M^26 < p^100) := ⟨_, rfl⟩
  have S3 : S.card ≤ 3 := hS ▸ big_three m0 mM
  have inj : Set.InjOn (fun d => ({pp d, qq d} : Finset ℕ))
      (Dset.filter (fun d => d ∣ y ∧ d ∣ y')) := by
    intro d hd d' hd' e
    obtain ⟨h1, _, _, n1, _⟩ := hD d (mem_filter.mp hd).1
    obtain ⟨h2, _, _, n2, _⟩ := hD d' (mem_filter.mp hd').1
    have := congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) e
    simp only at this
    rw [prod_pair n1, prod_pair n2] at this
    rw [h1, h2, this]
  have sub : (Dset.filter (fun d => d ∣ y ∧ d ∣ y')).image
      (fun d => ({pp d, qq d} : Finset ℕ)) ⊆ S.powersetCard 2 := by
    intro X hX
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hX
    obtain ⟨hdD, dy, dy'⟩ : d ∈ Dset ∧ d ∣ y ∧ d ∣ y' := mem_filter.mp hd
    obtain ⟨e, p1, q1, ne', b1, b2⟩ := hD d hdD
    have dmax : d ∣ max y y' := by rcases max_choice y y' with h | h <;> rw [h] <;> assumption
    have dmin : d ∣ min y y' := by rcases min_choice y y' with h | h <;> rw [h] <;> assumption
    have dm : d ∣ m := hm ▸ Nat.dvd_sub dmax dmin
    rw [mem_powersetCard]
    refine ⟨?_, card_pair ne'⟩
    intro p hp
    rw [hS, mem_filter, Nat.mem_primeFactors]
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨⟨p1, (Dvd.intro _ e.symm).trans dm, m0.ne'⟩, b1⟩
    · rw [mem_singleton.mp hp]
      exact ⟨⟨q1, (Dvd.intro_left _ e.symm).trans dm, m0.ne'⟩, b2⟩
  calc (Dset.filter (fun d => d ∣ y ∧ d ∣ y')).card
      = ((Dset.filter (fun d => d ∣ y ∧ d ∣ y')).image
          (fun d => ({pp d, qq d} : Finset ℕ))).card := (card_image_of_injOn inj).symm
    _ ≤ (S.powersetCard 2).card := card_le_card sub
    _ = S.card.choose 2 := card_powersetCard 2 S
    _ ≤ (3:ℕ).choose 2 := Nat.choose_le_choose 2 S3
    _ = 3 := by decide

/-- (14), pair form. -/
theorem pairs_bound (M s : ℕ) (Mk Dset : Finset ℕ) (hMk : Mk ⊆ Ioc s (s+M)) (pp qq : ℕ → ℕ)
    (hD : ∀ d ∈ Dset, IsPairD M pp qq d)
    (hmk : ∀ d ∈ Dset, ∀ y ∈ Ioc s (s+M), d ∣ y → y ∈ Mk) :
    ∑ d ∈ Dset, ((Ioc s (s+M)).filter (fun y => d ∣ y)).card *
      (((Ioc s (s+M)).filter (fun y => d ∣ y)).card - 1) ≤ 3 * (Mk.card * Mk.card) := by
  classical
  calc ∑ d ∈ Dset, ((Ioc s (s+M)).filter (fun y => d ∣ y)).card *
        (((Ioc s (s+M)).filter (fun y => d ∣ y)).card - 1)
      = ∑ d ∈ Dset, (((Ioc s (s+M)).filter (fun y => d ∣ y)).offDiag).card := by
        apply sum_congr rfl
        intro d _
        rw [offDiag_card, Nat.mul_sub_one]
    _ ≤ ∑ d ∈ Dset, (Mk.offDiag.filter (fun p => d ∣ p.1 ∧ d ∣ p.2)).card := by
        apply sum_le_sum
        intro d hd
        apply card_le_card
        intro p hp
        rw [mem_offDiag] at hp
        obtain ⟨h1, h2, h3⟩ := hp
        obtain ⟨i1, d1⟩ := mem_filter.mp h1
        obtain ⟨i2, d2⟩ := mem_filter.mp h2
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hmk d hd _ i1 d1, hmk d hd _ i2 d2, h3⟩, d1, d2⟩
    _ = ∑ p ∈ Mk.offDiag, (Dset.filter (fun d => d ∣ p.1 ∧ d ∣ p.2)).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ p ∈ Mk.offDiag, 3 := by
        apply sum_le_sum
        intro p hp
        rw [mem_offDiag] at hp
        exact pair_fiber (hMk hp.1) (hMk hp.2.1) hp.2.2 Dset pp qq hD
    _ = 3 * Mk.offDiag.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 3 * (Mk.card * Mk.card) := by rw [offDiag_card]; exact Nat.mul_le_mul_left 3 (Nat.sub_le _ _)

theorem multiples_ge (M s d : ℕ) (hd : 0 < d) :
    M / d ≤ ((Ioc s (s+M)).filter (fun y => d ∣ y)).card := by
  rw [Erdos708.IntervalLevelCover.countMultiples s M d hd]
  have : s/d + M/d ≤ (s+M)/d := Nat.div_add_div_le_add_div
  omega

theorem two_sq {K : ℕ} (h : 2 ≤ K) : K * K ≤ 2 * (K * (K - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega]
  nlinarith

theorem ksq_bound (M s : ℕ) (Mk Dset : Finset ℕ) (hMk : Mk ⊆ Ioc s (s+M)) (pp qq : ℕ → ℕ)
    (hD : ∀ d ∈ Dset, IsPairD M pp qq d)
    (hmk : ∀ d ∈ Dset, ∀ y ∈ Ioc s (s+M), d ∣ y → y ∈ Mk) :
    ∑ d ∈ Dset.filter (fun d => 2 ≤ M / d), (M/d) * (M/d) ≤ 6 * (Mk.card * Mk.card) := by
  classical
  have pb := pairs_bound M s Mk Dset hMk pp qq hD hmk
  calc ∑ d ∈ Dset.filter (fun d => 2 ≤ M / d), (M/d) * (M/d)
      ≤ ∑ d ∈ Dset.filter (fun d => 2 ≤ M / d), 2 * (((Ioc s (s+M)).filter (fun y => d ∣ y)).card *
          (((Ioc s (s+M)).filter (fun y => d ∣ y)).card - 1)) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hdD, k2⟩ := mem_filter.mp hd
        obtain ⟨e, p1, q1, _⟩ := hD d hdD
        have dpos : 0 < d := by rw [e]; exact Nat.mul_pos p1.pos q1.pos
        have hN := multiples_ge M s d dpos
        have a1 := Nat.mul_le_mul hN (Nat.sub_le_sub_right hN 1)
        exact (two_sq k2).trans (Nat.mul_le_mul_left 2 a1)
    _ = 2 * ∑ d ∈ Dset.filter (fun d => 2 ≤ M / d), (((Ioc s (s+M)).filter (fun y => d ∣ y)).card *
          (((Ioc s (s+M)).filter (fun y => d ∣ y)).card - 1)) := by rw [mul_sum]
    _ ≤ 2 * ∑ d ∈ Dset, (((Ioc s (s+M)).filter (fun y => d ∣ y)).card *
          (((Ioc s (s+M)).filter (fun y => d ∣ y)).card - 1)) :=
        Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (filter_subset _ _))
    _ ≤ 6 * (Mk.card * Mk.card) := by omega

theorem lin_pow (t : ℕ) (ht : 2 ≤ t) : ∀ v : ℕ, 1 ≤ v → t * (1 + v) ≤ 2 * t^v
  | 0, h => absurd h (by omega)
  | 1, _ => by rw [pow_one]; omega
  | v+2, _ => by
    have ih := lin_pow t ht (v+1) (by omega)
    have h2 := Nat.mul_le_mul_right t ih
    have h3 : 1 + (v+2) ≤ (1 + (v+1)) * t := by nlinarith
    calc t * (1 + (v+2)) ≤ t * ((1 + (v+1)) * t) := Nat.mul_le_mul_left t h3
      _ = t * (1 + (v+1)) * t := by ring
      _ ≤ 2 * t^(v+1) * t := h2
      _ = 2 * t^(v+2) := by ring

theorem beta_bound (M t : ℕ) (tp' : t.Prime) (Dset R : Finset ℕ) (dd : ℕ → ℕ)
    (hR : ∀ a ∈ R, dd a ∈ Dset ∧ 0 < dd a ∧ dd a ∣ a ∧ 0 < a ∧ a ≤ M ∧ t ∣ a / dd a) :
    t * ∑ a ∈ R, (1 + (a / dd a).factorization t) ≤
      2 * ∑ d ∈ Dset.filter (fun d => 2 ≤ M / d), (M/d) * (M/d) := by
  classical
  have ht : 2 ≤ t := tp'.two_le
  have row : ∀ a ∈ R, t * (1 + (a / dd a).factorization t) ≤ 2 * (M / dd a) := by
    intro a ha
    obtain ⟨_, dpos, dva, apos, aM, tdv⟩ := hR a ha
    have q0 : a / dd a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd apos dva) dpos).ne'
    obtain ⟨v, hv⟩ : ∃ v, v = (a / dd a).factorization t := ⟨_, rfl⟩
    rw [← hv]
    have tpr : t ^ v ∣ a / dd a := hv ▸ Nat.ordProj_dvd _ _
    have v1 : 1 ≤ v := hv ▸ (tp'.dvd_iff_one_le_factorization q0).mp tdv
    have le1 : t ^ v ≤ a / dd a := Nat.le_of_dvd (Nat.pos_of_ne_zero q0) tpr
    have le2 : a / dd a ≤ M / dd a := Nat.div_le_div_right aM
    exact (lin_pow t ht v v1).trans (Nat.mul_le_mul_left 2 (le1.trans le2))
  have rowsd : ∀ d ∈ R.image dd, (R.filter (fun a => dd a = d)).card ≤ M / d := by
    intro d hd
    obtain ⟨a0, ha0, rfl⟩ := mem_image.mp hd
    rw [← Nat.Ioc_filter_dvd_card_eq_div M (dd a0)]
    apply card_le_card
    intro a ha
    obtain ⟨haR, e⟩ := mem_filter.mp ha
    obtain ⟨_, _, dva, apos, aM, _⟩ := hR a haR
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨apos, aM⟩, e ▸ dva⟩
  have imsub : R.image dd ⊆ Dset.filter (fun d => 2 ≤ M / d) := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    obtain ⟨hD, dpos, dva, apos, aM, tdv⟩ := hR a ha
    have q0 : 0 < a / dd a := Nat.div_pos (Nat.le_of_dvd apos dva) dpos
    have : t ≤ a / dd a := Nat.le_of_dvd q0 tdv
    exact mem_filter.mpr ⟨hD, by have := Nat.div_le_div_right (c := dd a) aM; omega⟩
  calc t * ∑ a ∈ R, (1 + (a / dd a).factorization t)
      = ∑ a ∈ R, t * (1 + (a / dd a).factorization t) := by rw [mul_sum]
    _ ≤ ∑ a ∈ R, 2 * (M / dd a) := sum_le_sum row
    _ = ∑ d ∈ R.image dd, (R.filter (fun a => dd a = d)).card • (2 * (M / d)) :=
        sum_comp (fun d => 2 * (M / d)) dd
    _ ≤ ∑ d ∈ R.image dd, 2 * ((M / d) * (M / d)) := by
        apply sum_le_sum
        intro d hd
        rw [smul_eq_mul]
        have := rowsd d hd
        nlinarith
    _ ≤ ∑ d ∈ Dset.filter (fun d => 2 ≤ M / d), 2 * ((M / d) * (M / d)) :=
        sum_le_sum_of_subset imsub
    _ = 2 * ∑ d ∈ Dset.filter (fun d => 2 ≤ M / d), (M/d) * (M/d) := by rw [mul_sum]

theorem hot_ge_sum (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (S : Finset ℕ)
    (hS : S ⊆ P) (y : ℕ) (hy : y ≠ 0) (h : ∀ p ∈ S, p.Prime ∧ p ∣ y) :
    ∑ p ∈ S, z p ≤ hotCapped P z y := by
  unfold hotCapped
  calc ∑ p ∈ S, z p ≤ ∑ p ∈ S, min 1 (z p * (y.factorization p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨pp, pd⟩ := h p hp
        have v1 : (1:ℝ) ≤ y.factorization p := by
          exact_mod_cast (pp.dvd_iff_one_le_factorization hy).mp pd
        obtain ⟨z0, z1⟩ := hz p (hS hp)
        exact le_min z1 (by nlinarith)
    _ ≤ ∑ p ∈ P, min 1 (z p * (y.factorization p : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg hS
        intro p hp _
        exact le_min zero_le_one (mul_nonneg (hz p hp).1 (Nat.cast_nonneg _))

theorem alpha_count (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M s t : ℕ)
    (tP : t ∈ P) (tp : t.Prime) (R : Finset ℕ) (q : ℕ → ℕ)
    (hR : ∀ a ∈ R, q a ∈ P ∧ (q a).Prime ∧ q a ≠ t ∧ t * q a ∣ a ∧ 0 < a ∧ a ≤ M ∧
      6/5 ≤ z t + z (q a)) :
    (R.card : ℝ) ≤ 5 * ∑ y ∈ Ioc s (s+M), max (hotCapped P z y - 1) 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun a => Sharp708.top s (t * q a) a := ⟨_, rfl⟩
  have maps : ∀ a ∈ R, f a ∈ Ioc s (s+M) := by
    intro a ha
    obtain ⟨_, qp, _, dv, apos, aM, _⟩ := hR a ha
    rw [hf]
    exact Sharp708.top_mem (Nat.mul_pos tp.pos qp.pos) (Nat.le_of_dvd apos dv) aM
  have hc := card_eq_sum_card_fiberwise maps
  rw [hc, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro y hy
  obtain ⟨Fy, hFy⟩ : ∃ F, F = R.filter (fun a => f a = y) := ⟨_, rfl⟩
  rw [← hFy]
  rcases Nat.eq_zero_or_pos Fy.card with h0 | hpos
  · rw [h0, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  have y0 : y ≠ 0 := by have := (mem_Ioc.mp hy).1; omega
  have inj : Set.InjOn q Fy := by
    intro a ha a' ha' e
    have h1 := (mem_filter.mp (hFy ▸ ha : a ∈ R.filter _)).2
    have h2 := (mem_filter.mp (hFy ▸ ha' : a' ∈ R.filter _)).2
    rw [hf] at h1 h2
    simp only at h1 h2
    have : Sharp708.top s (t * q a) a = Sharp708.top s (t * q a) a' := by
      rw [h1, e, h2]
    exact Sharp708.top_inj this
  have mem : ∀ a ∈ Fy, a ∈ R ∧ f a = y := fun a ha => mem_filter.mp (hFy ▸ ha)
  have tdy : t ∣ y := by
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    obtain ⟨haR, e⟩ := mem a ha
    rw [← e, hf]
    exact (dvd_mul_right t _).trans (Sharp708.top_dvd (hR a haR).2.2.2.1)
  have tQ : t ∉ Fy.image q := by
    intro h
    obtain ⟨a, ha, e⟩ := mem_image.mp h
    exact (hR a (mem a ha).1).2.2.1 e
  have sub : insert t (Fy.image q) ⊆ P := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact tP
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      exact (hR a (mem a ha).1).1
  have hv := hot_ge_sum P z hz _ sub y y0 (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨tp, tdy⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      obtain ⟨haR, e⟩ := mem a ha
      refine ⟨(hR a haR).2.1, ?_⟩
      rw [← e, hf]
      exact (dvd_mul_left _ t).trans (Sharp708.top_dvd (hR a haR).2.2.2.1))
  rw [sum_insert tQ, sum_image (fun a ha a' ha' e => inj ha ha' e)] at hv
  have each : ∀ a ∈ Fy, 6/5 - z t ≤ z (q a) := fun a ha => by
    have := (hR a (mem a ha).1).2.2.2.2.2.2
    linarith
  have hs : (Fy.card : ℝ) * (6/5 - z t) ≤ ∑ a ∈ Fy, z (q a) := by
    have := sum_le_sum each
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have zt1 := (hz t tP).2
  have c1 : (1:ℝ) ≤ Fy.card := by exact_mod_cast hpos
  have := le_max_left (hotCapped P z y - 1) 0
  nlinarith

theorem marked_le_cost (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :
    ((((Ioc s (s+M)).filter (fun y => 6/5 ≤ hotCapped P z y)).card : ℕ) : ℝ) ≤
      5 * cost P z M s := by
  classical
  unfold cost
  rw [card_filter, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro y _
  split_ifs with h
  · simp only [Nat.cast_one]
    have : (1:ℝ)/5 ≤ min 1 (max (hotCapped P z y - 1) 0) :=
      le_min (by norm_num) (le_max_of_le_left (by linarith))
    linarith
  · simp only [Nat.cast_zero]
    exact mul_nonneg (by norm_num) (le_min zero_le_one (le_max_right _ _))

end Eventual708

#print axioms Eventual708.ksq_bound
#print axioms Eventual708.beta_bound
#print axioms Eventual708.alpha_count
#print axioms Eventual708.marked_le_cost

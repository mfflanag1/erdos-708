import EventualWitness

/-!
# Eventual exact value: single-row estimates (manuscript Section 10, record-free)

* `mult_bound` : prime powers above a threshold fit at most a bounded number of times.
* `two_large` : `V(a) ≥ 1.95` with negligible tiny mass gives distinct primes `p, q > M^{0.26}`
  with `p q ∣ a` and `z_p + z_q ≥ 6/5` ("Two large factors").
* `np_bound` : rows without a private prime have `σ(b) ≤ u(b)/2 + δ + ε/2` ("No private factor").
* `priv_bound` : rows `b = q y` with `q` private either have `u − σ ≥ 1/20 − ε − δ`, or are of
  the shape (13) `b = q p w`, `z_p > 9/10`, `w ≥ 2`, or are `q p` ("Private factors").
-/

namespace Eventual708
open Finset Erdos708.IntegralBound Erdos708.IntegralBound.Root

theorem factorization_qpart {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (m p : ℕ) :
    (qpart S m).factorization p = if p ∈ S then m.factorization p else 0 := by
  classical
  unfold qpart
  rw [Nat.factorization_prod_apply (fun q hq => (pow_pos (hS q hq).pos _).ne')]
  rw [sum_congr rfl (fun q hq => by rw [(hS q hq).factorization_pow])]
  simp [Finsupp.single_apply]

theorem mass_qpart (P S : Finset ℕ) (hSP : S ⊆ P) (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℝ) (m : ℕ) :
    mass P f (qpart S m) = ∑ p ∈ S, f p * (m.factorization p : ℝ) := by
  classical
  unfold mass
  rw [sum_congr rfl (fun p _ => by rw [factorization_qpart hS])]
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  rw [sum_ite_mem, inter_eq_right.mpr hSP]

theorem primeFactors_qpart {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (m : ℕ) :
    (qpart S m).primeFactors ⊆ S := by
  intro r hr
  have pos := Nat.pos_of_mem_primeFactors hr
  have h1 : 0 < (qpart S m).factorization r :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hr))
  rw [factorization_qpart hS] at h1
  by_contra h; rw [if_neg h] at h1; omega

theorem qpart_le {S : Finset ℕ} {m : ℕ} (hm : 0 < m) : qpart S m ≤ m :=
  Nat.le_of_dvd hm (qpart_dvd S hm)

theorem mult_lower {S : Finset ℕ} {M a α β : ℕ} (big : ∀ p ∈ S, M^α < p^β) :
    (M^α + 1)^(qcount S a) ≤ (qpart S a)^β := by
  unfold qcount
  rw [← prod_pow_eq_pow_sum]
  calc ∏ p ∈ S, (M^α + 1)^(a.factorization p)
      ≤ ∏ p ∈ S, (p^β)^(a.factorization p) :=
        prod_le_prod' (fun p hp => Nat.pow_le_pow_left (big p hp) _)
    _ = (qpart S a)^β := by
        unfold qpart; rw [← prod_pow]
        exact prod_congr rfl (fun p _ => by rw [← pow_mul, ← pow_mul, mul_comm])

/-- Primes above a threshold fit a bounded number of times into `a ≤ M`. -/
theorem mult_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {M a α β : ℕ} (ha : 0 < a)
    (haM : a ≤ M) (big : ∀ p ∈ S, M^α < p^β) :
    (M^α + 1)^(qcount S a) ≤ M^β :=
  (mult_lower big).trans (Nat.pow_le_pow_left ((qpart_le ha).trans haM) _)

theorem mult_three {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {M a : ℕ} (ha : 0 < a)
    (haM : a ≤ M) (big : ∀ p ∈ S, M^26 < p^100) : qcount S a ≤ 3 := by
  have h := mult_bound hS ha haM big
  by_contra! h4
  have h1 : (M^26 + 1)^4 ≤ (M^26 + 1)^(qcount S a) := Nat.pow_le_pow_right (by omega) h4
  have h2 : M^100 < (M^26 + 1)^4 := by
    have : M^25 < M^26 + 1 := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; simp
      · have := Nat.pow_le_pow_right h0 (show 25 ≤ 26 by norm_num); omega
    calc M^100 = (M^25)^4 := by rw [← pow_mul]
      _ < (M^26 + 1)^4 := Nat.pow_lt_pow_left this (by norm_num)
  omega

theorem mult_two {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {M a : ℕ} (ha : 0 < a)
    (haM : a ≤ M) (big : ∀ p ∈ S, M^3 < p^8) : qcount S a ≤ 2 := by
  have h := mult_bound hS ha haM big
  by_contra! h3
  have h1 : (M^3 + 1)^3 ≤ (M^3 + 1)^(qcount S a) := Nat.pow_le_pow_right (by omega) h3
  have h2 : M^8 < (M^3 + 1)^3 := by
    have : M^8 ≤ M^9 := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; simp
      · exact Nat.pow_le_pow_right h0 (by norm_num)
    calc M^8 ≤ M^9 := this
      _ = (M^3)^3 := by rw [← pow_mul]
      _ < (M^3 + 1)^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  omega

/-- "Two large factors". -/
theorem two_large (P : Finset ℕ) (z : ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M a : ℕ) (ha : 0 < a) (haM : a ≤ M) (ε : ℝ)
    (hε : ε ≤ 1/20)
    (tiny : ∑ p ∈ P.filter (fun p => ¬ M^26 < p^100), z p * (a.factorization p : ℝ) ≤ ε)
    (hV : 39/20 ≤ hotCapped P z a) :
    ∃ p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ p * q ∣ a ∧ M^26 < p^100 ∧ M^26 < q^100 ∧
      6/5 ≤ z p + z q := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨S, hS⟩ : ∃ S, S = (P.filter (fun p => M^26 < p^100)).filter (fun p => p ∣ a) :=
    ⟨_, rfl⟩
  have SP : ∀ p ∈ S, p ∈ P ∧ M^26 < p^100 ∧ p ∣ a := fun p hp => by
    rw [hS] at hp; obtain ⟨h1, h2⟩ := mem_filter.mp hp; exact ⟨(mem_filter.mp h1).1,
      (mem_filter.mp h1).2, h2⟩
  have m0 : ∀ p, 0 ≤ min 1 (z p * (a.factorization p : ℝ)) ∨ p ∉ P := fun p => by
    by_cases hp : p ∈ P
    · exact Or.inl (le_min zero_le_one (mul_nonneg (hz p hp).1 (Nat.cast_nonneg _)))
    · exact Or.inr hp
  -- split the capped sum
  have split := sum_filter_add_sum_filter_not P (fun p => M^26 < p^100)
    (fun p => min 1 (z p * (a.factorization p : ℝ)))
  have small : ∑ p ∈ P.filter (fun p => ¬ M^26 < p^100), min 1 (z p * (a.factorization p : ℝ))
      ≤ ε := (sum_le_sum (fun p _ => min_le_right _ _)).trans tiny
  have bigS : ∑ p ∈ P.filter (fun p => M^26 < p^100), min 1 (z p * (a.factorization p : ℝ)) =
      ∑ p ∈ S, min 1 (z p * (a.factorization p : ℝ)) := by
    rw [hS]
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    have : ¬ p ∣ a := fun h => hn (mem_filter.mpr ⟨hp, h⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd this]; simp
  unfold hotCapped at hV
  have hsum : 19/10 ≤ ∑ p ∈ S, min 1 (z p * (a.factorization p : ℝ)) := by linarith
  have hS3 : qcount S a ≤ 3 :=
    mult_three (fun p hp => hP p (SP p hp).1) ha haM (fun p hp => (SP p hp).2.1)
  have ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum
    linarith
  obtain ⟨p0, hp0, hmax⟩ := exists_max_image S z ne
  obtain ⟨p0P, p0b, p0a⟩ := SP p0 hp0
  have pr0 := hP p0 p0P
  obtain ⟨c, hc⟩ : ∃ c, c = min (z p0) (6/5 - z p0) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; exact le_min (hz p0 p0P).1 (by linarith [(hz p0 p0P).2])
  have other : ∀ q ∈ S.erase p0, min 1 (z q * (a.factorization q : ℝ)) ≤
      c * (a.factorization q : ℝ) := by
    intro q hq
    obtain ⟨ne', hqS⟩ := mem_erase.mp hq
    obtain ⟨qP, qb, qa⟩ := SP q hqS
    have prq := hP q qP
    have cop : Nat.Coprime p0 q := (Nat.coprime_primes pr0 prq).mpr (Ne.symm ne')
    have h1 := hno p0 q p0P qP (Ne.symm ne') (cop.mul_dvd_of_dvd_of_dvd p0a qa) p0b qb
    have h2 := hmax q hqS
    have hzq : z q ≤ c := by rw [hc]; exact le_min h2 (by linarith)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hzq (Nat.cast_nonneg _))
  have sumv : ∑ q ∈ S.erase p0, (a.factorization q : ℝ) + (a.factorization p0 : ℝ) =
      (qcount S a : ℝ) := by
    unfold qcount; rw [Nat.cast_sum]; exact sum_erase_add S _ hp0
  have hS3' : (qcount S a : ℝ) ≤ 3 := by exact_mod_cast hS3
  have rest : ∑ q ∈ S.erase p0, min 1 (z q * (a.factorization q : ℝ)) ≤
      c * (3 - (a.factorization p0 : ℝ)) := by
    calc ∑ q ∈ S.erase p0, min 1 (z q * (a.factorization q : ℝ))
        ≤ ∑ q ∈ S.erase p0, c * (a.factorization q : ℝ) := sum_le_sum other
      _ = c * ∑ q ∈ S.erase p0, (a.factorization q : ℝ) := by rw [mul_sum]
      _ ≤ c * (3 - (a.factorization p0 : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) c0
  have tot := add_sum_erase S (fun p => min 1 (z p * (a.factorization p : ℝ))) hp0
  have v1 : 1 ≤ a.factorization p0 := (pr0.dvd_iff_one_le_factorization ha.ne').mp p0a
  have v3 : a.factorization p0 ≤ 3 := by
    have : a.factorization p0 ≤ qcount S a := single_le_sum (fun _ _ => Nat.zero_le _) hp0
    omega
  have cz : c ≤ z p0 := by rw [hc]; exact min_le_left _ _
  have cz' : c ≤ 6/5 - z p0 := by rw [hc]; exact min_le_right _ _
  have z1 := (hz p0 p0P).2
  have key : ∀ v : ℕ, 1 ≤ v → v ≤ 3 →
      min 1 (z p0 * (v : ℝ)) + c * (3 - (v : ℝ)) < 19/10 := by
    intro v h1 h3
    have m1 : min 1 (z p0 * (v : ℝ)) ≤ 1 := min_le_left _ _
    have m2 : min 1 (z p0 * (v : ℝ)) ≤ z p0 * (v : ℝ) := min_le_right _ _
    rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with h | h | h <;> subst h <;>
      push_cast at m1 m2 ⊢ <;> linarith
  have := key _ v1 v3
  linarith

/-- "No private factor": `σ(b) ≤ u(b)/2 + δ + ε/2`. -/
theorem np_bound (P : Finset ℕ) (z σ : ℕ → ℝ) (E : ℕ → ℕ) (M : ℕ) (δ ε : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (hσ0 : ∀ p ∈ P, 0 ≤ σ p)
    (hσE : ∀ p ∈ P, σ p * E p ≤ 1 - z p)
    (small : ∀ y, 0 < y → y ≤ M → (∀ p ∈ y.primeFactors, p^8 ≤ M^3) → mass P σ y ≤ δ)
    (tiny : ∀ y, 0 < y → y ≤ M → (∀ p ∈ y.primeFactors, p^100 ≤ M^26) → mass P z y ≤ ε)
    (b : ℕ) (hb : 0 < b) (hbM : b ≤ M) (sub : b.primeFactors ⊆ P)
    (hres : ∀ p ∈ P, p ∣ b → σ p * E p ≤ max (2 - mass P z b) 0)
    (np : ∀ p ∈ P, p ∣ b → 2 ≤ E p) :
    mass P σ b ≤ max (2 - mass P z b) 0 / 2 + δ + ε / 2 := by
  classical
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = P.filter (fun p => M^3 < p^8) := ⟨_, rfl⟩
  have LgP : Lg ⊆ P := by rw [hLg]; exact filter_subset _ _
  have hLp : ∀ p ∈ Lg, p.Prime := fun p hp => hP p (LgP hp)
  have hSp : ∀ p ∈ P \ Lg, p.Prime := fun p hp => hP p (mem_sdiff.mp hp).1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = qpart Lg b := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = qpart (P \ Lg) b := ⟨_, rfl⟩
  have e : ℓ * y = b := by rw [hℓ, hy]; exact qpart_split hb.ne' LgP sub
  have ℓ0 : 0 < ℓ := hℓ ▸ qpart_pos Lg hLp b
  have y0 : 0 < y := hy ▸ qpart_pos _ hSp b
  have yM : y ≤ M := (hy ▸ qpart_le hb).trans hbM
  have split (f : ℕ → ℝ) : mass P f b = mass P f ℓ + mass P f y := by
    rw [← e, mass_mul P f ℓ0.ne' y0.ne']
  have ℓsum (f : ℕ → ℝ) : mass P f ℓ = ∑ p ∈ Lg, f p * (b.factorization p : ℝ) := by
    rw [hℓ]; exact mass_qpart P Lg LgP hLp f b
  have yprimes : ∀ p ∈ y.primeFactors, p ∈ P \ Lg := fun p hp =>
    primeFactors_qpart hSp b (hy ▸ hp)
  have ysmall : mass P σ y ≤ δ := small y y0 yM (fun p hp => by
    have := mem_sdiff.mp (yprimes p hp)
    rw [hLg, mem_filter] at this
    push_neg at this
    exact this.2 this.1)
  have N2 : qcount Lg b ≤ 2 :=
    mult_two hLp hb hbM (fun p hp => by rw [hLg] at hp; exact (mem_filter.mp hp).2)
  obtain ⟨u, hu⟩ : ∃ u, u = max (2 - mass P z b) 0 := ⟨_, rfl⟩
  rw [← hu] at hres ⊢
  have u0 : 0 ≤ u := hu ▸ le_max_right _ _
  have u2 : 2 - mass P z b ≤ u := hu ▸ le_max_left _ _
  rw [split σ]
  have Nsum : (qcount Lg b : ℝ) = ∑ p ∈ Lg, (b.factorization p : ℝ) := by
    unfold qcount; push_cast; rfl
  rcases Nat.lt_or_ge (qcount Lg b) 2 with h1 | h2
  · -- at most one large occurrence
    have bound : ∀ p ∈ Lg, σ p * (b.factorization p : ℝ) ≤ u / 2 * (b.factorization p : ℝ) := by
      intro p hp
      by_cases dv : p ∣ b
      · have hE := np p (LgP hp) dv
        have hr := hres p (LgP hp) dv
        have s0 := hσ0 p (LgP hp)
        have : σ p ≤ u / 2 := by
          have h2 : (2:ℝ) ≤ E p := by exact_mod_cast hE
          nlinarith
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      · rw [Nat.factorization_eq_zero_of_not_dvd dv]; simp
    have hl : mass P σ ℓ ≤ u / 2 := by
      rw [ℓsum]
      calc ∑ p ∈ Lg, σ p * (b.factorization p : ℝ)
          ≤ ∑ p ∈ Lg, u / 2 * (b.factorization p : ℝ) := sum_le_sum bound
        _ = u / 2 * (qcount Lg b : ℝ) := by rw [Nsum, mul_sum]
        _ ≤ u / 2 * 1 := mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : qcount Lg b ≤ 1))
            (by linarith)
        _ = u / 2 := by ring
    have : 0 ≤ ε := (show (0:ℝ) ≤ mass P z 1 by simp [mass]).trans (tiny 1 one_pos (by omega)
      (by simp))
    linarith
  · -- exactly two large occurrences
    have N : qcount Lg b = 2 := by omega
    have bound : ∀ p ∈ Lg, σ p * (b.factorization p : ℝ) ≤
        (1 - z p) / 2 * (b.factorization p : ℝ) := by
      intro p hp
      by_cases dv : p ∣ b
      · have hE := np p (LgP hp) dv
        have hr := hσE p (LgP hp)
        have s0 := hσ0 p (LgP hp)
        have : σ p ≤ (1 - z p) / 2 := by
          have h2 : (2:ℝ) ≤ E p := by exact_mod_cast hE
          nlinarith
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      · rw [Nat.factorization_eq_zero_of_not_dvd dv]; simp
    have hl : mass P σ ℓ ≤ 1 - mass P z ℓ / 2 := by
      rw [ℓsum, ℓsum]
      have : ∑ p ∈ Lg, (1 - z p) / 2 * (b.factorization p : ℝ) =
          (qcount Lg b : ℝ) / 2 - (∑ p ∈ Lg, z p * (b.factorization p : ℝ)) / 2 := by
        rw [Nsum, sum_div, sum_div, ← sum_sub_distrib]
        exact sum_congr rfl (fun p _ => by ring)
      rw [N] at this
      linarith [sum_le_sum bound]
    -- the rest is tiny
    have big8 : M^6 < ℓ^8 := by
      have h := mult_lower (S := Lg) (M := M) (a := b) (α := 3) (β := 8)
        (fun p hp => by rw [hLg] at hp; exact (mem_filter.mp hp).2)
      rw [N, ← hℓ] at h
      have : M^6 < (M^3 + 1)^2 := by
        rw [show M^6 = (M^3)^2 by rw [← pow_mul]]
        exact Nat.pow_lt_pow_left (by omega) (by norm_num)
      omega
    have M0 : 0 < M := lt_of_lt_of_le hb hbM
    have y8 : y^8 < M^2 := by
      have h1 : (ℓ * y)^8 ≤ M^8 := Nat.pow_le_pow_left (e ▸ hbM) _
      rw [mul_pow] at h1
      have h2 : M^6 * y^8 < ℓ^8 * y^8 := Nat.mul_lt_mul_of_pos_right big8 (pow_pos y0 _)
      have h3 : M^6 * y^8 < M^6 * M^2 := by
        calc M^6 * y^8 < ℓ^8 * y^8 := h2
          _ ≤ M^8 := h1
          _ = M^6 * M^2 := by rw [← pow_add]
      exact Nat.lt_of_mul_lt_mul_left h3
    have ytiny : mass P z y ≤ ε := tiny y y0 yM (fun p hp => by
      have pp := Nat.prime_of_mem_primeFactors hp
      have py : p ≤ y := Nat.le_of_dvd y0 (Nat.dvd_of_mem_primeFactors hp)
      have p8 : p^8 < M^2 := lt_of_le_of_lt (Nat.pow_le_pow_left py _) y8
      have h1 : p^100 ≤ p^104 := Nat.pow_le_pow_right pp.pos (by norm_num)
      have h2 : p^104 < M^26 := by
        calc p^104 = (p^8)^13 := by rw [← pow_mul]
          _ < (M^2)^13 := Nat.pow_lt_pow_left p8 (by norm_num)
          _ = M^26 := by rw [← pow_mul]
      omega)
    have Wsplit := split z
    linarith

/-- "Private factors". -/
theorem priv_bound (P : Finset ℕ) (z σ : ℕ → ℝ) (E : ℕ → ℕ) (M : ℕ) (δ ε : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (hσ0 : ∀ p ∈ P, 0 ≤ σ p)
    (hσE : ∀ p ∈ P, σ p * E p ≤ 1 - z p) (hE1 : ∀ p ∈ P, 1 ≤ E p)
    (small : ∀ y, 0 < y → y ≤ M → (∀ p ∈ y.primeFactors, p^8 ≤ M^3) → mass P σ y ≤ δ)
    (tiny : ∀ y, 0 < y → y ≤ M → (∀ p ∈ y.primeFactors, p^100 ≤ M^26) → mass P z y ≤ ε)
    (root : ∀ p ∈ P, E p = 1 → M < 2 * p^2) (bigM : 2^25 ≤ M)
    (b : ℕ) (hb : 0 < b) (hbM : b ≤ M) (sub : b.primeFactors ⊆ P)
    (q : ℕ) (hq : q ∈ P) (qb : q ∣ b) (Eq : E q = 1) :
    (1/20 - ε - δ ≤ max (2 - mass P z b) 0 - mass P σ b) ∨
    (∃ p w, b = q * p * w ∧ p ∈ P ∧ 9/10 < z p ∧ 2 ≤ w) ∨
    (∃ p, p.Prime ∧ b = q * p) := by
  classical
  have qp := hP q hq
  obtain ⟨y, rfl⟩ := qb
  have y0 : 0 < y := Nat.pos_of_mul_pos_left hb
  have rq := root q hq Eq
  have yM : y ≤ M := (Nat.le_mul_of_pos_left y qp.pos).trans hbM
  have ysub : y.primeFactors ⊆ P := (Nat.primeFactors_mono (Dvd.intro_left q rfl) hb.ne').trans sub
  -- `y² < 2M`
  have y2 : y^2 < 2 * M := by
    have h1 : (q*y)^2 ≤ M^2 := Nat.pow_le_pow_left hbM 2
    have h2 : M * y^2 < 2 * q^2 * y^2 := Nat.mul_lt_mul_of_pos_right rq (pow_pos y0 2)
    have h3 : M * y^2 < M * (2 * M) := by
      calc M * y^2 < 2 * q^2 * y^2 := h2
        _ = 2 * (q*y)^2 := by ring
        _ ≤ 2 * M^2 := Nat.mul_le_mul_left 2 h1
        _ = M * (2 * M) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  have splitb (f : ℕ → ℝ) : mass P f (q * y) = f q + mass P f y := by
    rw [mass_mul P f qp.ne_zero y0.ne', prime_mass P f qp, if_pos hq]
  have sq : σ q ≤ 1 - z q := by have := hσE q hq; rw [Eq] at this; simpa using this
  have base : 1 - mass P z y - mass P σ y ≤ max (2 - mass P z (q*y)) 0 - mass P σ (q*y) := by
    rw [splitb, splitb]
    have := le_max_left (2 - (z q + mass P z y)) 0
    linarith
  -- split `y` into its non-tiny and tiny parts
  obtain ⟨Nt, hNt⟩ : ∃ Nt, Nt = P.filter (fun p => M^26 < p^100) := ⟨_, rfl⟩
  have NtP : Nt ⊆ P := by rw [hNt]; exact filter_subset _ _
  have hNp : ∀ p ∈ Nt, p.Prime := fun p hp => hP p (NtP hp)
  have hSp : ∀ p ∈ P \ Nt, p.Prime := fun p hp => hP p (mem_sdiff.mp hp).1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = qpart Nt y := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = qpart (P \ Nt) y := ⟨_, rfl⟩
  have e : ℓ * w = y := by rw [hℓ, hw]; exact qpart_split y0.ne' NtP ysub
  have ℓ0 : 0 < ℓ := hℓ ▸ qpart_pos Nt hNp y
  have w0 : 0 < w := hw ▸ qpart_pos _ hSp y
  have wM : w ≤ M := (hw ▸ qpart_le y0).trans yM
  have wt : ∀ p ∈ w.primeFactors, p^100 ≤ M^26 := by
    intro p hp
    have := mem_sdiff.mp (primeFactors_qpart hSp y (hw ▸ hp))
    rw [hNt, mem_filter] at this
    push_neg at this
    exact this.2 this.1
  have wtiny : mass P z w ≤ ε := tiny w w0 wM wt
  have wsmall : mass P σ w ≤ δ := small w w0 wM (fun p hp => by
    have h := wt p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    by_contra! h8
    have h1 : (M^3)^25 < (p^8)^25 := Nat.pow_lt_pow_left h8 (by norm_num)
    have h2 : (p^8)^25 ≤ (M^26)^2 := by
      calc (p^8)^25 = p^200 := by rw [← pow_mul]
        _ = (p^100)^2 := by rw [← pow_mul]
        _ ≤ (M^26)^2 := Nat.pow_le_pow_left h 2
    have h3 : (M^26)^2 ≤ (M^3)^25 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by norm_num)
    omega)
  have ysplit (f : ℕ → ℝ) : mass P f y = mass P f ℓ + mass P f w := by
    rw [← e, mass_mul P f ℓ0.ne' w0.ne']
  have N1 : qcount Nt y ≤ 1 := by
    have h := mult_lower (S := Nt) (M := M) (a := y) (α := 26) (β := 100)
        (fun p hp => by rw [hNt] at hp; exact (mem_filter.mp hp).2)
    by_contra! h2
    have h3 : (M^26 + 1)^2 ≤ (qpart Nt y)^100 :=
      (Nat.pow_le_pow_right (by omega) h2).trans h
    have h4 : (qpart Nt y)^100 ≤ y^100 := Nat.pow_le_pow_left (qpart_le y0) _
    have h5 : y^100 < (2*M)^50 := by
      calc y^100 = (y^2)^50 := by rw [← pow_mul]
        _ < (2*M)^50 := Nat.pow_lt_pow_left y2 (by norm_num)
    have h6 : (2*M)^50 ≤ (M^26)^2 := by
      rw [mul_pow, ← pow_mul]
      have : 2^50 ≤ M^2 := by
        calc (2:ℕ)^50 = (2^25)^2 := by rw [← pow_mul]
          _ ≤ M^2 := Nat.pow_le_pow_left bigM 2
      calc 2^50 * M^50 ≤ M^2 * M^50 := Nat.mul_le_mul_right _ this
        _ = M^(26*2) := by rw [← pow_add]
    have h7 : (M^26)^2 < (M^26 + 1)^2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  rcases Nat.lt_or_ge (qcount Nt y) 1 with h0 | h1
  · -- no large prime in `y`
    left
    have ℓ1 : ℓ = 1 := by
      rw [hℓ]; unfold qpart
      apply prod_eq_one
      intro p hp
      have : y.factorization p = 0 := by
        have : y.factorization p ≤ ∑ q ∈ Nt, y.factorization q :=
          single_le_sum (fun _ _ => Nat.zero_le _) hp
        unfold qcount at h0; omega
      rw [this, pow_zero]
    have e1 : y = w := by rw [← e, ℓ1, one_mul]
    rw [e1] at base ⊢
    linarith
  · have N : qcount Nt y = 1 := by omega
    obtain ⟨p, hpN, hpv⟩ : ∃ p ∈ Nt, y.factorization p ≠ 0 := by
      by_contra! h
      unfold qcount at N
      rw [sum_eq_zero h] at N
      omega
    have pp := hNp p hpN
    have pdy : p ∣ y := Nat.dvd_of_factorization_pos hpv
    have ℓp : ℓ = p := by rw [hℓ]; exact qpart_of_one y0.ne' N hpN pp pdy
    rw [ℓp] at e ysplit
    have pz : mass P z p = z p := by rw [prime_mass P z pp, if_pos (NtP hpN)]
    have ps : mass P σ p = σ p := by rw [prime_mass P σ pp, if_pos (NtP hpN)]
    by_cases w1 : w = 1
    · right; right
      exact ⟨p, pp, by rw [← e, w1, mul_one]⟩
    by_cases Ep : E p = 1
    · -- two private primes leave `b = q p`
      exfalso
      have rp := root p (NtP hpN) Ep
      have hb' : q * (p * w) ≤ M := e ▸ hbM
      have h1 : (q * (p * w)) * (q * (p * w)) ≤ M * M := Nat.mul_le_mul hb' hb'
      have h2 : M * M < (2*q^2) * (2*p^2) := Nat.mul_lt_mul'' rq rp
      have w2 : 2 ≤ w := by omega
      have h3 : (2*q^2) * (2*p^2) ≤ (q * (p * w)) * (q * (p * w)) := by
        have : 4 ≤ w * w := by nlinarith
        calc (2*q^2) * (2*p^2) = 4 * (q^2 * p^2) := by ring
          _ ≤ (w * w) * (q^2 * p^2) := Nat.mul_le_mul_right _ this
          _ = (q * (p * w)) * (q * (p * w)) := by ring
      omega
    have E2 : 2 ≤ E p := by have := hE1 p (NtP hpN); omega
    have sp : σ p ≤ (1 - z p) / 2 := by
      have h := hσE p (NtP hpN)
      have h2 : (2:ℝ) ≤ E p := by exact_mod_cast E2
      have := hσ0 p (NtP hpN)
      nlinarith
    by_cases zp : z p ≤ 9/10
    · left
      rw [ysplit z, ysplit σ, pz, ps] at base
      linarith
    · right; left
      exact ⟨p, w, by rw [← e, mul_assoc], NtP hpN, by linarith, by omega⟩

end Eventual708

#print axioms Eventual708.two_large
#print axioms Eventual708.np_bound
#print axioms Eventual708.priv_bound

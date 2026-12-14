import SharpGain

/-!
# Section 10, equation (14): structure, summation and count (record-free)

`L` is the set of bright primes `p` (`z_p ≥ 9/10`) with `M < c·p²`, and
`T⋆ = Σ_{i ≤ M} {(V(i) − 2)₊ − (V₀(i) − 2)₊}`.

* `positive_summand` : a positive summand is `i = p·q·b` with `p ∈ L`, `q` bright,
  `b` free of primes of `L`, `V(b) ≤ 1`, `(qb)² ≤ cM`, and the summand is at most
  `(z_p + V(b) − 1)₊`.
* `fourteen_sum`     : hence `T⋆ ≤ J · Σ_{(q,b)} 1/q`.
* `fourteen_count`   : `Σ_{(q,b)} 1/q ≤ (√(cM)/M)·2·Σ_{q ≤ √M} ⌊M/q²⌋ + c/k`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem positive_summand (P : Finset ℕ) (z : ℕ → ℝ) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M c : ℕ) (hMc : c^50 ≤ M^2) (Mpos : 0 < M)
    (L : Finset ℕ) (hLdef : ∀ p, p ∈ L ↔ p ∈ P ∧ 9/10 ≤ z p ∧ M < c * (p * p))
    (htiny : ∀ y : ℕ, 0 < y → y ≤ M → (∀ t ∈ y.primeFactors, t^100 ≤ M^26) →
      mass P z y ≤ 1/10)
    (i : ℕ) (ipos : 0 < i) (iM : i ≤ M)
    (hpos : 0 < max (hotCapped P z i - 2) 0 - max (hotCapped (P \ L) z i - 2) 0) :
    ∃ p q b, p ∈ L ∧ q ∈ P ∧ 9/10 ≤ z q ∧ 0 < b ∧ i = p * q * b ∧
      (q * b) * (q * b) ≤ c * M ∧ (∀ p' ∈ L, ¬ p' ∣ b) ∧ hotCapped P z b ≤ 1 ∧
      max (hotCapped P z i - 2) 0 - max (hotCapped (P \ L) z i - 2) 0 ≤
        max (z p + hotCapped P z b - 1) 0 := by
  have LP : L ⊆ P := fun p hp => ((hLdef p).mp hp).1
  have nn : ∀ p ∈ P, 0 ≤ z p := fun p hp => (hz p hp).1
  have V0n : 0 ≤ max (hotCapped (P \ L) z i - 2) 0 := le_max_right _ _
  have Vi : 2 < hotCapped P z i := by
    by_contra h
    push Not at h
    rw [max_eq_right (by linarith)] at hpos
    linarith
  have exL : ∃ p ∈ L, p ∣ i := by
    by_contra h
    push Not at h
    have zero : hotCapped L z i = 0 := by
      unfold hotCapped
      apply sum_eq_zero
      intro p hp
      rw [Nat.factorization_eq_zero_of_not_dvd (h p hp)]; simp
    have e := hot_split P L z LP i
    rw [zero, add_zero] at e
    rw [e] at hpos
    linarith
  obtain ⟨p, pL, pi⟩ := exL
  obtain ⟨pP, zp, pbig⟩ := (hLdef p).mp pL
  have pp := pr p pP
  obtain ⟨d, rfl⟩ := pi
  have dpos : 0 < d := Nat.pos_of_mul_pos_left ipos
  have dM : d ≤ M := (Nat.le_mul_of_pos_left d pp.pos).trans iM
  have dsq : d * d ≤ c * M := by
    have h1 : p * d < p * (c * p) := by
      calc p * d ≤ M := iM
        _ < c * (p * p) := pbig
        _ = p * (c * p) := by ring
    have h2 : d < c * p := Nat.lt_of_mul_lt_mul_left h1
    calc d * d ≤ (c * p) * d := Nat.mul_le_mul_right d h2.le
      _ = c * (p * d) := by ring
      _ ≤ c * M := Nat.mul_le_mul_left c iM
  have Vd : 1 < hotCapped P z d := by
    have := hot_mul_prime P z nn p d pp dpos
    linarith
  have notTiny : ∀ p' ∈ L, M^26 < p'^100 := by
    intro p' hp'
    obtain ⟨_, _, big'⟩ := (hLdef p').mp hp'
    by_contra h
    push Not at h
    have h1 : M^50 < (c * (p' * p'))^50 := Nat.pow_lt_pow_left big' (by norm_num)
    have h2 : (c * (p' * p'))^50 = c^50 * p'^100 := by ring
    have h3 : c^50 * p'^100 ≤ M^2 * M^26 := Nat.mul_le_mul hMc h
    have h4 : M^2 * M^26 ≤ M^50 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right Mpos (by norm_num)
    omega
  have exq : ∃ q ∈ d.primeFactors, M^26 < q^100 := by
    by_contra h
    push Not at h
    have m := htiny d dpos dM h
    have := capped_le P z d
    linarith
  obtain ⟨q, hq, qbig⟩ := exq
  have qp := (Nat.mem_primeFactors.mp hq).1
  obtain ⟨b, rfl⟩ := (Nat.mem_primeFactors.mp hq).2.1
  have bpos : 0 < b := Nat.pos_of_mul_pos_left dpos
  have bM : b ≤ M := (Nat.le_mul_of_pos_left b qp.pos).trans dM
  have btiny : ∀ t ∈ b.primeFactors, t^100 ≤ M^26 := by
    intro t ht
    by_contra h
    push Not at h
    obtain ⟨tp, tb, _⟩ := Nat.mem_primeFactors.mp ht
    obtain ⟨e, he⟩ := tb
    have epos : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · rw [h0, mul_zero] at he; omega
      · exact h0
    have h1 : (q * t) * (q * t) ≤ c * M := by
      have : q * t ≤ q * b := by
        rw [he]; exact Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right t epos)
      exact (Nat.mul_le_mul this this).trans dsq
    have h2 : ((q * t) * (q * t))^50 ≤ (c * M)^50 := Nat.pow_le_pow_left h1 _
    have h3 : ((q * t) * (q * t))^50 = q^100 * t^100 := by ring
    have h4 : M^26 * M^26 < q^100 * t^100 := Nat.mul_lt_mul'' qbig h
    have h5 : (c * M)^50 = c^50 * M^50 := by ring
    have h6 : c^50 * M^50 ≤ M^2 * M^50 := Nat.mul_le_mul_right _ hMc
    have h7 : M^26 * M^26 = M^2 * M^50 := by rw [← pow_add, ← pow_add]
    omega
  have Wb : mass P z b ≤ 1/10 := htiny b bpos bM btiny
  have Vb : hotCapped P z b ≤ 1/10 := (capped_le P z b).trans Wb
  have qfacts : q ∈ P ∧ 9/10 ≤ z q := by
    have h1 := hot_le_add_mass P z nn q b qp.pos bpos
    have h2 := capped_le P z q
    rw [prime_mass P z qp] at h2
    by_cases qP : q ∈ P
    · rw [if_pos qP] at h2
      exact ⟨qP, by linarith⟩
    · rw [if_neg qP] at h2
      linarith
  obtain ⟨qP, zq⟩ := qfacts
  have pq : p ≠ q := by
    intro e
    have e2 : p * (q * b) = q^2 * b := by rw [e]; ring
    rw [e2] at Vi
    have h := hot_le_add_mass P z nn (q^2) b (pow_pos qp.pos 2) bpos
    rw [hot_prime_sq P z q qp qP] at h
    have := min_le_left (1:ℝ) (z q * 2)
    linarith
  have Lb : ∀ p' ∈ L, ¬ p' ∣ b := by
    intro p' hp' h
    have p'p := pr p' (LP hp')
    have := btiny p' (Nat.mem_primeFactors.mpr ⟨p'p, h, bpos.ne'⟩)
    have := notTiny p' hp'
    omega
  have pqb : ¬ p ∣ q * b := by
    intro h
    rcases (Nat.Prime.dvd_mul pp).mp h with h | h
    · exact pq ((Nat.prime_dvd_prime_iff_eq pp qp).mp h)
    · exact Lb p pL h
  have Vi' : hotCapped P z (p * (q * b)) ≤ hotCapped P z b + 1 + z p := by
    have e := hot_mul_prime_eq P z p (q * b) pp (Nat.mul_pos qp.pos bpos)
    rw [if_pos pP, Nat.factorization_eq_zero_of_not_dvd pqb] at e
    simp only [zero_add, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero] at e
    have h1 := hot_mul_prime P z nn q b qp bpos
    have h2 : min 1 (z p) ≤ z p := min_le_right _ _
    have h3 : min (1:ℝ) 0 = 0 := by norm_num
    rw [h3] at e
    linarith
  refine ⟨p, q, b, pL, qP, zq, bpos, by ring, dsq, Lb, by linarith, ?_⟩
  have h1 : max (hotCapped P z (p * (q * b)) - 2) 0 ≤ max (z p + hotCapped P z b - 1) 0 :=
    max_le_max (by linarith) le_rfl
  linarith

theorem fourteen_sum (P L : Finset ℕ) (z : ℕ → ℝ) (hL : L ⊆ P) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M s c : ℕ)
    (f : ℕ → ℝ) (Pos : Finset ℕ) (pc qc bc : ℕ → ℕ)
    (hs : ∀ i ∈ Pos, pc i ∈ L ∧ qc i ∈ P ∧ 9/10 ≤ z (qc i) ∧ 0 < bc i ∧
      i = pc i * qc i * bc i ∧ i ≤ M ∧ (qc i * bc i) * (qc i * bc i) ≤ c * M ∧
      (∀ p' ∈ L, ¬ p' ∣ bc i) ∧ hotCapped P z (bc i) ≤ 1 ∧
      f i ≤ max (z (pc i) + hotCapped P z (bc i) - 1) 0) :
    ∑ i ∈ Pos, f i ≤ (∑ x ∈ Ioc s (s+M), gainAt P L z x) *
      ∑ qb ∈ ((P.filter (fun q => 9/10 ≤ z q)) ×ˢ Ioc 0 M).filter
        (fun qb : ℕ × ℕ => (qb.1 * qb.2) * (qb.1 * qb.2) ≤ c * M), (1 : ℝ) / qb.1 := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J, J = ∑ x ∈ Ioc s (s+M), gainAt P L z x := ⟨_, rfl⟩
  rw [← hJ]
  have J0 : 0 ≤ J := by
    rw [hJ]; exact sum_nonneg fun x _ => gainAt_nonneg P L z hL (fun p hp => (hz p hp).1) x
  obtain ⟨QB, hQB⟩ : ∃ QB, QB = ((P.filter (fun q => 9/10 ≤ z q)) ×ˢ Ioc 0 M).filter
      (fun qb : ℕ × ℕ => (qb.1 * qb.2) * (qb.1 * qb.2) ≤ c * M) := ⟨_, rfl⟩
  rw [← hQB]
  have maps : ∀ i ∈ Pos, (qc i, bc i) ∈ QB := by
    intro i hi
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hs i hi
    rw [hQB]
    have bM : bc i ≤ M := by
      calc bc i ≤ pc i * qc i * bc i :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos (pr _ (hL h1)).pos (pr _ h2).pos)
        _ = i := h5.symm
        _ ≤ M := h6
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h2, h3⟩, mem_Ioc.mpr ⟨h4, bM⟩⟩, h7⟩
  calc ∑ i ∈ Pos, f i ≤ ∑ i ∈ Pos, max (z (pc i) + hotCapped P z (bc i) - 1) 0 :=
        sum_le_sum fun i hi => (hs i hi).2.2.2.2.2.2.2.2.2
    _ = ∑ qb ∈ QB, ∑ i ∈ Pos.filter (fun i => (qc i, bc i) = qb),
          max (z (pc i) + hotCapped P z (bc i) - 1) 0 :=
        (sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ qb ∈ QB, J * ((1 : ℝ) / qb.1) := by
        apply sum_le_sum
        rintro ⟨q, b⟩ _
        obtain ⟨Fq, hFq⟩ : ∃ Fq, Fq = Pos.filter (fun i => (qc i, bc i) = (q, b)) := ⟨_, rfl⟩
        rw [← hFq]
        have memF : ∀ i ∈ Fq, i ∈ Pos ∧ qc i = q ∧ bc i = b := by
          intro i hi
          rw [hFq] at hi
          have e := (mem_filter.mp hi).2
          exact ⟨(mem_filter.mp hi).1, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩
        rcases Finset.eq_empty_or_nonempty Fq with he | ⟨i0, hi0⟩
        · rw [he, sum_empty]
          exact mul_nonneg J0 (by positivity)
        · obtain ⟨i0P, q0, b0⟩ := memF i0 hi0
          obtain ⟨_, h2, _, h4, _, _, _, h8, h9, _⟩ := hs i0 i0P
          rw [q0] at h2
          rw [b0] at h4 h8 h9
          have qpos : (0:ℝ) < q := by exact_mod_cast (pr q h2).pos
          obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun p => max (z p + hotCapped P z b - 1) 0 :=
            ⟨_, rfl⟩
          have ρe (p : ℕ) : max (z p + hotCapped P z b - 1) 0 = ρ p := by rw [hρ]
          have ρ0 : ∀ p, 0 ≤ ρ p := fun p => by rw [← ρe]; exact le_max_right _ _
          have e1 : ∑ i ∈ Fq, max (z (pc i) + hotCapped P z (bc i) - 1) 0 =
              ∑ i ∈ Fq, ρ (pc i) := by
            apply sum_congr rfl
            intro i hi
            rw [(memF i hi).2.2, ρe]
          have inj : Set.InjOn pc (Fq : Set ℕ) := by
            intro i hi i' hi' e
            obtain ⟨iP, qi, bi⟩ := memF i hi
            obtain ⟨i'P, qi', bi'⟩ := memF i' hi'
            have a1 := (hs i iP).2.2.2.2.1
            have a2 := (hs i' i'P).2.2.2.2.1
            rw [a1, a2, qi, bi, qi', bi', e]
          have sub : Fq.image pc ⊆ L.filter (fun p => p * q * b ≤ M) := by
            intro p hp
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
            obtain ⟨iP, qi, bi⟩ := memF i hi
            obtain ⟨h1, _, _, _, h5, h6, _⟩ := hs i iP
            refine mem_filter.mpr ⟨h1, ?_⟩
            rw [← qi, ← bi, ← h5]; exact h6
          have key := multiples_gain P L z hL pr hz M s b h4 h8 h9
          rw [← hJ] at key
          simp only [ρe] at key
          have chain : (q:ℝ) * ∑ p ∈ L.filter (fun p => p * q * b ≤ M), ρ p ≤ J := by
            calc (q:ℝ) * ∑ p ∈ L.filter (fun p => p * q * b ≤ M), ρ p
                = ∑ p ∈ L.filter (fun p => p * q * b ≤ M), (q:ℝ) * ρ p := by rw [mul_sum]
              _ ≤ ∑ p ∈ L.filter (fun p => p * q * b ≤ M), ((M / (p * b) : ℕ) : ℝ) * ρ p := by
                  apply sum_le_sum
                  intro p hp
                  obtain ⟨pL, le⟩ := mem_filter.mp hp
                  have pos : 0 < p * b := Nat.mul_pos (pr p (hL pL)).pos h4
                  have : q ≤ M / (p * b) :=
                    (Nat.le_div_iff_mul_le pos).mpr (by
                      calc q * (p * b) = p * q * b := by ring
                        _ ≤ M := le)
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (ρ0 p)
              _ ≤ ∑ p ∈ L, ((M / (p * b) : ℕ) : ℝ) * ρ p :=
                  sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                    (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (ρ0 p))
              _ ≤ J := key
          rw [e1, ← sum_image inj]
          have h10 : ∑ p ∈ Fq.image pc, ρ p ≤ ∑ p ∈ L.filter (fun p => p * q * b ≤ M), ρ p :=
            sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => ρ0 p)
          have h11 : ∑ p ∈ L.filter (fun p => p * q * b ≤ M), ρ p ≤ J / q := by
            rw [le_div_iff₀ qpos, mul_comm]; exact chain
          calc ∑ p ∈ Fq.image pc, ρ p ≤ J / q := h10.trans h11
            _ = J * (1 / (q:ℝ)) := by ring
    _ = J * ∑ qb ∈ QB, (1 : ℝ) / qb.1 := by rw [mul_sum]

theorem fourteen_count (P : Finset ℕ) (z : ℕ → ℝ) (pr : ∀ p ∈ P, p.Prime) (M c : ℕ)
    (Mpos : 0 < M) :
    ∑ qb ∈ ((P.filter (fun q => 9/10 ≤ z q)) ×ˢ Ioc 0 M).filter
        (fun qb : ℕ × ℕ => (qb.1 * qb.2) * (qb.1 * qb.2) ≤ c * M), (1 : ℝ) / qb.1 ≤
      (2 * (Nat.sqrt (c*M) : ℝ) / M) *
          ∑ q ∈ P.filter (fun q => q * q ≤ M ∧ 9/10 ≤ z q), ((M/(q*q) : ℕ) : ℝ) +
        (Nat.sqrt (c*M) : ℝ) / M * ((Nat.primesLE (Nat.sqrt (c*M))).card : ℝ) := by
  classical
  obtain ⟨Rc, hRc⟩ : ∃ Rc, Rc = Nat.sqrt (c*M) := ⟨_, rfl⟩
  rw [← hRc]
  obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq = P.filter (fun q => 9/10 ≤ z q) := ⟨_, rfl⟩
  rw [← hBq]
  have MR : (0:ℝ) < M := by exact_mod_cast Mpos
  have R0 : (0:ℝ) ≤ Rc := Nat.cast_nonneg _
  have e : ∑ qb ∈ (Bq ×ˢ Ioc 0 M).filter
        (fun qb : ℕ × ℕ => (qb.1 * qb.2) * (qb.1 * qb.2) ≤ c * M), (1 : ℝ) / qb.1 =
      ∑ q ∈ Bq, ∑ _b ∈ (Ioc 0 M).filter (fun b => (q*b)*(q*b) ≤ c*M), (1:ℝ)/q := by
    simp only [sum_filter]
    rw [sum_product]
  rw [e]
  have term : ∀ q ∈ Bq, ∑ _b ∈ (Ioc 0 M).filter (fun b => (q*b)*(q*b) ≤ c*M), (1:ℝ)/q ≤
      (if q * q ≤ M then (2 * (Rc:ℝ) / M) * ((M/(q*q) : ℕ) : ℝ) else 0) +
      (if ¬ q * q ≤ M ∧ q ≤ Rc then (Rc:ℝ)/M else 0) := by
    intro q hq
    have qP : q ∈ P := by rw [hBq] at hq; exact (mem_filter.mp hq).1
    have qpos := (pr q qP).pos
    have qR : (0:ℝ) < q := by exact_mod_cast qpos
    have sub : (Ioc 0 M).filter (fun b => (q*b)*(q*b) ≤ c*M) ⊆ Ioc 0 (Rc/q) := by
      intro b hb
      obtain ⟨bI, le⟩ := mem_filter.mp hb
      have : q * b ≤ Rc := by rw [hRc]; exact Nat.le_sqrt.mpr le
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp bI).1,
        (Nat.le_div_iff_mul_le qpos).mpr (by rw [mul_comm]; exact this)⟩
    have card := card_le_card sub
    rw [Nat.card_Ioc, Nat.sub_zero] at card
    rw [sum_const, nsmul_eq_mul]
    obtain ⟨cd, hcd⟩ : ∃ cd, cd = ((Ioc 0 M).filter (fun b => (q*b)*(q*b) ≤ c*M)).card :=
      ⟨_, rfl⟩
    rw [← hcd] at card ⊢
    have cardR : (cd : ℝ) ≤ ((Rc/q : ℕ) : ℝ) := by exact_mod_cast card
    have divR : ((Rc/q : ℕ) : ℝ) ≤ (Rc:ℝ)/q := Nat.cast_div_le
    have inner : (cd : ℝ) * ((1:ℝ)/q) ≤ (Rc:ℝ)/((q:ℝ)*q) := by
      calc (cd : ℝ) * ((1:ℝ)/q) ≤ ((Rc:ℝ)/q) * ((1:ℝ)/q) :=
            mul_le_mul_of_nonneg_right (cardR.trans divR) (by positivity)
        _ = (Rc:ℝ)/((q:ℝ)*q) := by field_simp
    by_cases hsm : q * q ≤ M
    · rw [if_pos hsm, if_neg (by tauto), add_zero]
      have qq : 0 < q * q := Nat.mul_pos qpos qpos
      have fl : 1 ≤ M/(q*q) := (Nat.one_le_div_iff qq).mpr hsm
      have lt := Nat.lt_mul_div_succ M qq
      have le2 : M ≤ (q*q) * (2 * (M/(q*q))) :=
        lt.le.trans (Nat.mul_le_mul_left _ (by omega))
      have le2R : (M:ℝ) ≤ ((q:ℝ)*q) * (2 * ((M/(q*q) : ℕ) : ℝ)) := by exact_mod_cast le2
      refine inner.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have e2 : 2 * (Rc:ℝ) / M * ((M/(q*q) : ℕ) : ℝ) * ((q:ℝ)*q) =
          (Rc:ℝ) * (((q:ℝ)*q) * (2 * ((M/(q*q) : ℕ) : ℝ))) / M := by ring
      rw [e2, le_div_iff₀ MR]
      exact mul_le_mul_of_nonneg_left le2R R0
    · rw [if_neg hsm, zero_add]
      by_cases hqR : q ≤ Rc
      · rw [if_pos ⟨hsm, hqR⟩]
        have h : (M:ℝ) ≤ (q:ℝ)*q := by exact_mod_cast (not_le.mp hsm).le
        exact inner.trans (div_le_div_of_nonneg_left R0 MR h)
      · rw [if_neg (by tauto)]
        have h0 : Rc / q = 0 := Nat.div_eq_of_lt (not_le.mp hqR)
        rw [h0] at card
        have c0 : cd = 0 := by omega
        rw [c0, Nat.cast_zero, zero_mul]
  have fe : Bq.filter (fun q => q*q ≤ M) = P.filter (fun q => q*q ≤ M ∧ 9/10 ≤ z q) := by
    rw [hBq]; ext q; simp only [mem_filter]; tauto
  have h1 : ∑ q ∈ Bq, (if q * q ≤ M then (2 * (Rc:ℝ) / M) * ((M/(q*q) : ℕ) : ℝ) else 0) =
      (2 * (Rc:ℝ) / M) * ∑ q ∈ P.filter (fun q => q*q ≤ M ∧ 9/10 ≤ z q),
        ((M/(q*q) : ℕ) : ℝ) := by
    rw [← sum_filter, fe, mul_sum]
  have h2 : ∑ q ∈ Bq, (if ¬ q * q ≤ M ∧ q ≤ Rc then (Rc:ℝ)/M else 0) ≤
      (Rc:ℝ) / M * ((Nat.primesLE Rc).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg R0 MR.le)
    have sub : Bq.filter (fun q => ¬ q * q ≤ M ∧ q ≤ Rc) ⊆ Nat.primesLE Rc := by
      intro q hq
      obtain ⟨qB, _, qR⟩ := mem_filter.mp hq
      have qP : q ∈ P := by rw [hBq] at qB; exact (mem_filter.mp qB).1
      exact Nat.mem_primesLE.mpr ⟨qR, pr q qP⟩
    exact_mod_cast card_le_card sub
  calc ∑ q ∈ Bq, ∑ _b ∈ (Ioc 0 M).filter (fun b => (q*b)*(q*b) ≤ c*M), (1:ℝ)/q
      ≤ ∑ q ∈ Bq, ((if q * q ≤ M then (2 * (Rc:ℝ) / M) * ((M/(q*q) : ℕ) : ℝ) else 0) +
          (if ¬ q * q ≤ M ∧ q ≤ Rc then (Rc:ℝ)/M else 0)) := sum_le_sum term
    _ = ∑ q ∈ Bq, (if q * q ≤ M then (2 * (Rc:ℝ) / M) * ((M/(q*q) : ℕ) : ℝ) else 0) +
          ∑ q ∈ Bq, (if ¬ q * q ≤ M ∧ q ≤ Rc then (Rc:ℝ)/M else 0) := sum_add_distrib
    _ ≤ _ := by rw [h1]; exact add_le_add le_rfl h2

end
end Sharp708

#print axioms Sharp708.positive_summand
#print axioms Sharp708.fourteen_sum
#print axioms Sharp708.fourteen_count

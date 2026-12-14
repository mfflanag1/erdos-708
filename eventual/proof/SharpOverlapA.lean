import SharpDivisor

/-!
# The bounded overlap estimate (10), record-free part (manuscript Section 7)

For arbitrary prime prices `0 ≤ z_p` on `P` and every shift `s`:

* `excess_le`   : `Σ_{i ≤ M} (V(i) - 2)_+ ≤ Σ_{d ∈ 𝒟} ⌊M/d⌋ (V(d) - 1)_+`, where `𝒟`
  (`smoothSet M`) is the set of `d ≤ M` all of whose primes are at most `⌊M/d⌋`
  (remove the largest prime factor of `i`).
* `layer_log`   : `(V(d) - 1)_+ ≤ (log₂ M + 1) · G(V(d))`.
* `smooth_cost` : `Σ_{d ∈ 𝒟} ⌊M/d⌋ G(V(d)) ≤ 2 · D · S` with `D^k ≤ k^(k 2^k) · M^5`
  (retained multiples and the divisor bound).
* `excess_bound`: `Σ_{i ≤ M} (V(i) - 2)_+ ≤ (log₂ M + 1) · 2 · D · S`.
-/

namespace Sharp708
open Finset Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem hot_mul_prime (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (p d : ℕ)
    (pp : p.Prime) (hd : 0 < d) : hotCapped P z (p*d) ≤ hotCapped P z d + 1 := by
  unfold hotCapped
  have h1 : ∀ q ∈ P, min 1 (z q * ((p*d).factorization q : ℝ)) ≤
      min 1 (z q * (d.factorization q : ℝ)) + (if p = q then 1 else 0) := by
    intro q hq
    rw [Nat.factorization_mul pp.ne_zero hd.ne', Finsupp.coe_add, Pi.add_apply,
      pp.factorization, Finsupp.single_apply]
    by_cases h : p = q
    · simp only [if_pos h]
      have a := min_le_left (1:ℝ) (z q * ((1 + d.factorization q : ℕ) : ℝ))
      have h0 : 0 ≤ min 1 (z q * (d.factorization q : ℝ)) :=
        le_min zero_le_one (mul_nonneg (hz q hq) (Nat.cast_nonneg _))
      linarith
    · simp [h]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, Finset.sum_ite_eq]
  split <;> linarith

theorem hot_le_log (P : Finset ℕ) (z : ℕ → ℝ) (pr : ∀ p ∈ P, p.Prime) (d : ℕ) (hd : 0 < d) :
    hotCapped P z d ≤ (Nat.log 2 d : ℝ) := by
  have h1 : hotCapped P z d ≤ ((P.filter (fun q => q ∣ d)).card : ℝ) := by
    unfold hotCapped
    rw [Finset.card_filter, Nat.cast_sum]
    apply sum_le_sum
    intro q _
    by_cases h : q ∣ d
    · simp [h]
    · rw [Nat.factorization_eq_zero_of_not_dvd h]; simp [h]
  have h2 : (P.filter (fun q => q ∣ d)).card ≤ d.primeFactors.card :=
    card_le_card (fun q hq => by
      obtain ⟨qP, dv⟩ := mem_filter.mp hq
      exact Nat.mem_primeFactors.mpr ⟨pr q qP, dv, hd.ne'⟩)
  have h3 : 2 ^ d.primeFactors.card ≤ d := by
    calc 2 ^ d.primeFactors.card = ∏ _q ∈ d.primeFactors, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ q ∈ d.primeFactors, q ^ d.factorization q :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => by
          have qp := Nat.prime_of_mem_primeFactors hq
          have : 1 ≤ d.factorization q :=
            qp.factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors hq)
          calc 2 ≤ q := qp.two_le
            _ = q^1 := (pow_one q).symm
            _ ≤ q ^ d.factorization q := Nat.pow_le_pow_right qp.pos this)
      _ = d := (Nat.prod_factorization_eq_prod_primeFactors _).symm.trans
          (Nat.prod_factorization_pow_eq_self hd.ne')
  have h4 : d.primeFactors.card ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) h3
  exact h1.trans (by exact_mod_cast h2.trans h4)

/-- The largest prime factor. -/
def bigP (i : ℕ) : ℕ := i.primeFactors.sup id

theorem bigP_spec (i : ℕ) (hi : 2 ≤ i) :
    (bigP i).Prime ∧ bigP i ∣ i ∧ ∀ q : ℕ, q.Prime → q ∣ i → q ≤ bigP i := by
  have ne : i.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp, e⟩ := Finset.exists_mem_eq_sup _ ne id
  have e' : bigP i = p := e
  rw [e']
  refine ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp,
    fun q qp qd => ?_⟩
  rw [← e']
  exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨qp, qd, by omega⟩)

/-- `𝒟`: the `d ≤ M` all of whose prime factors are at most `⌊M/d⌋`. -/
def smoothSet (M : ℕ) : Finset ℕ :=
  (Ioc 0 M).filter (fun d => ∀ q ∈ d.primeFactors, q ≤ M / d)

theorem excess_le (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) (hz : ∀ p ∈ P, 0 ≤ z p) :
    excess P z M ≤
      ∑ d ∈ smoothSet M, ((M / d : ℕ) : ℝ) * max (hotCapped P z d - 1) 0 := by
  obtain ⟨S, hS⟩ : ∃ S, S = (Ioc 0 M).filter (fun i => 2 < hotCapped P z i) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ × ℕ, φ = fun i => (i / bigP i, bigP i) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ × ℕ → ℝ, h = fun x => max (hotCapped P z x.1 - 1) 0 := ⟨_, rfl⟩
  have facts : ∀ i ∈ S, 2 ≤ i ∧ i ≤ M := by
    intro i hi
    rw [hS] at hi
    obtain ⟨m, v⟩ := mem_filter.mp hi
    obtain ⟨i0, iM⟩ := mem_Ioc.mp m
    refine ⟨?_, iM⟩
    by_contra hc
    have i1 : i = 1 := by omega
    rw [i1] at v
    have : hotCapped P z 1 = 0 := by simp [hotCapped]
    linarith
  have e1 : excess P z M = ∑ i ∈ S, max (hotCapped P z i - 2) 0 := by
    unfold excess
    rw [hS, Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · rfl
    · rename_i hn
      exact max_eq_right (by linarith [not_lt.mp hn])
  have spec : ∀ i ∈ S, (bigP i).Prime ∧ bigP i * (i / bigP i) = i ∧ 0 < i / bigP i ∧
      (∀ q : ℕ, q.Prime → q ∣ i → q ≤ bigP i) := by
    intro i hi
    obtain ⟨i2, _⟩ := facts i hi
    obtain ⟨pp, pd, mx⟩ := bigP_spec i i2
    exact ⟨pp, Nat.mul_div_cancel' pd, Nat.div_pos (Nat.le_of_dvd (by omega) pd) pp.pos, mx⟩
  have e2 : ∀ i ∈ S, max (hotCapped P z i - 2) 0 ≤ h (φ i) := by
    intro i hi
    obtain ⟨pp, eq, dpos, _⟩ := spec i hi
    have := hot_mul_prime P z hz (bigP i) (i / bigP i) pp dpos
    rw [eq] at this
    rw [hh, hφ]
    exact max_le_max (by linarith) le_rfl
  have inj : Set.InjOn φ (S : Set ℕ) := by
    intro i hi j hj e
    obtain ⟨_, eqi, _, _⟩ := spec i (mem_coe.mp hi)
    obtain ⟨_, eqj, _, _⟩ := spec j (mem_coe.mp hj)
    rw [hφ] at e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    simp only at a b
    rw [← eqi, ← eqj, a, b]
  obtain ⟨Tgt, hT⟩ : ∃ Tgt, Tgt = ((smoothSet M) ×ˢ (Ioc 0 M)).filter
    (fun x => x.2 ≤ M / x.1) := ⟨_, rfl⟩
  have mem : S.image φ ⊆ Tgt := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨i2, iM⟩ := facts i hi
    obtain ⟨pp, eq, dpos, mx⟩ := spec i hi
    have dle : i / bigP i ≤ M := (Nat.div_le_self _ _).trans iM
    have ple : bigP i ≤ M / (i / bigP i) :=
      (Nat.le_div_iff_mul_le dpos).mpr (by rw [eq]; exact iM)
    rw [hT, hφ]
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ple⟩
    · refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨dpos, dle⟩, fun q hq => ?_⟩
      have qp := Nat.prime_of_mem_primeFactors hq
      have qd : q ∣ i := (Nat.dvd_of_mem_primeFactors hq).trans (Dvd.intro_left _ eq)
      exact (mx q qp qd).trans ple
    · exact mem_Ioc.mpr ⟨pp.pos, (Nat.le_of_dvd (by omega)
        (Dvd.intro _ eq : bigP i ∣ i)).trans iM⟩
  have hnn : ∀ x, 0 ≤ h x := fun x => by rw [hh]; exact le_max_right _ _
  have e3 : ∑ x ∈ Tgt, h x =
      ∑ d ∈ smoothSet M, ((M / d : ℕ) : ℝ) * max (hotCapped P z d - 1) 0 := by
    rw [hT, Finset.sum_filter, Finset.sum_product]
    apply sum_congr rfl
    intro d _
    rw [← Finset.sum_filter, hh]
    simp only
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 2
    have : (Ioc 0 M).filter (fun p => p ≤ M / d) = Ioc 0 (M / d) := by
      ext p
      simp only [mem_filter, mem_Ioc]
      have := Nat.div_le_self M d
      omega
    rw [this, Nat.card_Ioc, Nat.sub_zero]
  rw [e1, ← e3]
  calc ∑ i ∈ S, max (hotCapped P z i - 2) 0 ≤ ∑ i ∈ S, h (φ i) := sum_le_sum e2
    _ = ∑ x ∈ S.image φ, h x := (Finset.sum_image inj).symm
    _ ≤ ∑ x ∈ Tgt, h x := Finset.sum_le_sum_of_subset_of_nonneg mem (fun x _ _ => hnn x)

theorem layer_log (P : Finset ℕ) (z : ℕ → ℝ) (pr : ∀ p ∈ P, p.Prime) (M d : ℕ)
    (hd : 0 < d) (dM : d ≤ M) :
    max (hotCapped P z d - 1) 0 ≤
      ((Nat.log 2 M + 1 : ℕ) : ℝ) * min 1 (max (hotCapped P z d - 1) 0) := by
  have h1 := hot_le_log P z pr d hd
  have h2 : (Nat.log 2 d : ℝ) ≤ (Nat.log 2 M : ℝ) := by
    exact_mod_cast Nat.log_mono_right dM
  have l0 : (0:ℝ) ≤ (Nat.log 2 M : ℝ) := Nat.cast_nonneg _
  push_cast
  rcases le_total (max (hotCapped P z d - 1) 0) 1 with h | h
  · rw [min_eq_right h]
    have t0 : 0 ≤ max (hotCapped P z d - 1) 0 := le_max_right _ _
    nlinarith
  · rw [min_eq_left h, mul_one]
    exact max_le (by linarith) (by linarith)

/-- The retained quotients `y` for the divisor `d`: `d y ∈ I` and `L_K(y) ≤ M^4`. -/
def retained (M s d : ℕ) : Finset ℕ :=
  (Ioc (s/d) (s/d + M/d)).filter (fun y => smoothPart (M/d) M y ≤ M^4)

theorem smooth_cost (k : ℕ) (hk : 0 < k) (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ)
    (hM : 2 ≤ M) (hz : ∀ p ∈ P, 0 ≤ z p) :
    ∃ Dm : ℕ, Dm^k ≤ k^(k*2^k) * M^5 ∧
      ∑ d ∈ smoothSet M, ((M/d : ℕ) : ℝ) * min 1 (max (hotCapped P z d - 1) 0) ≤
        2 * Dm * cost P z M s := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun x => min 1 (max (hotCapped P z x - 1) 0) :=
    ⟨_, rfl⟩
  have G0 : ∀ x, 0 ≤ G x := fun x => by
    rw [hG]; exact le_min zero_le_one (le_max_right _ _)
  have Gmono : ∀ d x : ℕ, 0 < d → 0 < x → d ∣ x → G d ≤ G x := by
    intro d x hd hx dv
    rw [hG]
    exact min_le_min le_rfl (max_le_max
      (sub_le_sub_right (hotCapped_mono P z hz d x hd hx dv) 1) le_rfl)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Finset ℕ, F = fun x =>
    (smoothSet M).filter (fun d => d ∣ x ∧ x / d ∈ retained M s d) := ⟨_, rfl⟩
  obtain ⟨Dm, hDm⟩ : ∃ Dm, Dm = (Ioc s (s+M)).sup (fun x => (F x).card) := ⟨_, rfl⟩
  have dfacts : ∀ d ∈ smoothSet M, 0 < d ∧ d ≤ M ∧
      ∀ q : ℕ, q.Prime → q ∣ d → q ≤ M / d := by
    intro d hd
    obtain ⟨m, sm⟩ := mem_filter.mp hd
    obtain ⟨d0, dM⟩ := mem_Ioc.mp m
    exact ⟨d0, dM, fun q qp qd => sm q (Nat.mem_primeFactors.mpr ⟨qp, qd, d0.ne'⟩)⟩
  refine ⟨Dm, ?_, ?_⟩
  · -- the divisor bound
    have ne : (Ioc s (s+M)).Nonempty := ⟨s+1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨x, hx, e⟩ := Finset.exists_mem_eq_sup _ ne (fun x => (F x).card)
    rw [hDm, e]
    have xpos : 0 < x := by have := (mem_Ioc.mp hx).1; omega
    rcases (F x).eq_empty_or_nonempty with emp | nonempty
    · rw [emp, card_empty, zero_pow hk.ne']; exact Nat.zero_le _
    obtain ⟨d0, hd0, dmin⟩ := Finset.exists_min_image (F x) id nonempty
    have memF : ∀ d ∈ F x, d ∈ smoothSet M ∧ d ∣ x ∧ x / d ∈ retained M s d := by
      intro d hd
      rw [hF] at hd
      exact mem_filter.mp hd
    obtain ⟨d0S, d0x, d0r⟩ := memF d0 hd0
    obtain ⟨d0pos, d0M, _⟩ := dfacts d0 d0S
    obtain ⟨N, hN⟩ : ∃ N, N = smoothPart (M/d0) M x := ⟨_, rfl⟩
    have Npos : 0 < N := by rw [hN]; exact smoothPart_pos _ _ _
    have NM : N ≤ M^5 := by
      have ypos : 0 < x / d0 := Nat.div_pos (Nat.le_of_dvd xpos d0x) d0pos
      have a := smoothPart_mul_le (M/d0) M d0 (x/d0) d0pos ypos
      rw [Nat.mul_div_cancel' d0x] at a
      have b : smoothPart (M/d0) M (x/d0) ≤ M^4 := (mem_filter.mp d0r).2
      rw [hN]
      calc smoothPart (M/d0) M x ≤ d0 * smoothPart (M/d0) M (x/d0) := a
        _ ≤ M * M^4 := Nat.mul_le_mul d0M b
        _ = M^5 := by ring
    have sub : F x ⊆ N.divisors := by
      intro d hd
      obtain ⟨dS, dx, _⟩ := memF d hd
      obtain ⟨dpos, dM, sm⟩ := dfacts d dS
      have le : d0 ≤ d := dmin d hd
      have a := smoothPart_dvd (M/d) M d x dpos dM xpos dx sm
      have b := smoothPart_nested (K := M/d) (K' := M/d0) (Nat.div_le_div_left le d0pos) M x
      rw [hN]
      exact Nat.mem_divisors.mpr ⟨a.trans b, (smoothPart_pos _ _ _).ne'⟩
    calc (F x).card ^ k ≤ N.divisors.card ^ k := Nat.pow_le_pow_left (card_le_card sub) k
      _ ≤ k^(k*2^k) * N := divisor_bound k hk N Npos
      _ ≤ k^(k*2^k) * M^5 := Nat.mul_le_mul_left _ NM
  · -- the double count
    have step : ∀ d ∈ smoothSet M, ((M/d : ℕ) : ℝ) * G d ≤
        2 * ∑ x ∈ Ioc s (s+M), (if d ∣ x ∧ x / d ∈ retained M s d then G x else 0) := by
      intro d hd
      obtain ⟨dpos, dM, _⟩ := dfacts d hd
      have half := retained_half (M/d) M (s/d) hM (Nat.div_le_self M d)
      have half' : ((M/d : ℕ) : ℝ) ≤ 2 * ((retained M s d).card : ℝ) := by
        exact_mod_cast half
      have yrange : ∀ y ∈ retained M s d, s / d < y ∧ y ≤ s / d + M / d := fun y hy =>
        mem_Ioc.mp (mem_filter.mp hy).1
      have ypos : ∀ y ∈ retained M s d, 0 < y := fun y hy =>
        (Nat.zero_le _).trans_lt (yrange y hy).1
      have a1 : ((retained M s d).card : ℝ) * G d ≤ ∑ y ∈ retained M s d, G (d*y) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact sum_le_sum (fun y hy => Gmono d (d*y) dpos (Nat.mul_pos dpos (ypos y hy))
          (dvd_mul_right _ _))
      have a2 : ∑ y ∈ retained M s d, G (d*y) =
          ∑ x ∈ (retained M s d).image (fun y => d*y), G x :=
        (Finset.sum_image (fun y _ y' _ e => Nat.eq_of_mul_eq_mul_left dpos e)).symm
      have a3 : (retained M s d).image (fun y => d*y) ⊆
          (Ioc s (s+M)).filter (fun x => d ∣ x ∧ x / d ∈ retained M s d) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        have ylo : s / d < y := (yrange y hy).1
        have yhi : y ≤ s / d + M / d := (yrange y hy).2
        have lo : s < d * y := by
          have := Nat.lt_mul_div_succ s dpos
          have : d * (s/d + 1) ≤ d * y := Nat.mul_le_mul_left d (by omega)
          omega
        have hi : d * y ≤ s + M := by
          have h1 : d * y ≤ d * (s/d + M/d) := Nat.mul_le_mul_left d yhi
          have h2 : d * (s/d) ≤ s := Nat.mul_div_le s d
          have h3 : d * (M/d) ≤ M := Nat.mul_div_le M d
          have h4 : d * (s/d + M/d) = d * (s/d) + d * (M/d) := Nat.mul_add _ _ _
          omega
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo, hi⟩, dvd_mul_right _ _, ?_⟩
        rw [Nat.mul_div_cancel_left y dpos]
        exact hy
      have a4 : ∑ x ∈ (retained M s d).image (fun y => d*y), G x ≤
          ∑ x ∈ Ioc s (s+M), (if d ∣ x ∧ x / d ∈ retained M s d then G x else 0) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg a3 (fun x _ _ => G0 x)
      have g0 := G0 d
      nlinarith
    have swap : ∑ d ∈ smoothSet M, ∑ x ∈ Ioc s (s+M),
        (if d ∣ x ∧ x / d ∈ retained M s d then G x else 0) =
        ∑ x ∈ Ioc s (s+M), ((F x).card : ℝ) * G x := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hF]
    have bound : ∑ x ∈ Ioc s (s+M), ((F x).card : ℝ) * G x ≤ (Dm : ℝ) * cost P z M s := by
      unfold cost
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro x hx
      have le : (F x).card ≤ Dm := by
        rw [hDm]; exact Finset.le_sup (f := fun x => (F x).card) hx
      have le' : ((F x).card : ℝ) ≤ Dm := by exact_mod_cast le
      have := G0 x
      rw [hG] at this ⊢
      exact mul_le_mul_of_nonneg_right le' this
    have total := sum_le_sum step
    rw [← Finset.mul_sum, swap] at total
    have conv : ∑ d ∈ smoothSet M,
        ((M/d : ℕ) : ℝ) * min 1 (max (hotCapped P z d - 1) 0) =
        ∑ d ∈ smoothSet M, ((M/d : ℕ) : ℝ) * G d := by rw [hG]
    rw [conv]
    linarith

/-- **The translated excess is at most `(log₂ M + 1)·2·D·S`** with `D^k ≪_k M^5`. -/
theorem excess_bound (k : ℕ) (hk : 0 < k) (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ)
    (hM : 2 ≤ M) (hz : ∀ p ∈ P, 0 ≤ z p) (pr : ∀ p ∈ P, p.Prime) :
    ∃ Dm : ℕ, Dm^k ≤ k^(k*2^k) * M^5 ∧
      excess P z M ≤ ((Nat.log 2 M + 1 : ℕ) : ℝ) * (2 * Dm * cost P z M s) := by
  obtain ⟨Dm, h1, h2⟩ := smooth_cost k hk P z M s hM hz
  refine ⟨Dm, h1, ?_⟩
  have a := excess_le P z M hz
  have b : ∑ d ∈ smoothSet M, ((M / d : ℕ) : ℝ) * max (hotCapped P z d - 1) 0 ≤
      ∑ d ∈ smoothSet M, ((M / d : ℕ) : ℝ) *
        (((Nat.log 2 M + 1 : ℕ) : ℝ) * min 1 (max (hotCapped P z d - 1) 0)) := by
    apply sum_le_sum
    intro d hd
    obtain ⟨m, _⟩ := mem_filter.mp hd
    obtain ⟨d0, dM⟩ := mem_Ioc.mp m
    exact mul_le_mul_of_nonneg_left (layer_log P z pr M d d0 dM) (Nat.cast_nonneg _)
  have c : ∑ d ∈ smoothSet M, ((M / d : ℕ) : ℝ) *
        (((Nat.log 2 M + 1 : ℕ) : ℝ) * min 1 (max (hotCapped P z d - 1) 0)) =
      ((Nat.log 2 M + 1 : ℕ) : ℝ) *
        ∑ d ∈ smoothSet M, ((M/d : ℕ) : ℝ) * min 1 (max (hotCapped P z d - 1) 0) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  have l0 : (0:ℝ) ≤ ((Nat.log 2 M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc excess P z M ≤ _ := a
    _ ≤ _ := b
    _ = _ := c
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 l0

end
end Sharp708

#print axioms Sharp708.excess_le
#print axioms Sharp708.smooth_cost
#print axioms Sharp708.excess_bound

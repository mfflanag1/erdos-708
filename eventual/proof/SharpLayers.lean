import SharpLow

/-!
# Section 8, second claim: choice of the divisor (pointwise, record-free)

For a row `a` with `V(a) ≥ 1.95` the manuscript distinguishes "few small layers" and
"many small layers". Here the dichotomy is made on primes: `Q` = primes of `P` with price
at least `1/20` ("heavy"), `P \ Q` = "light".

* `few_divisor`  : if the heavy primes carry capped weight `≥ 1.75` and `Ω(a) ≥ 3`, then `a`
  has a proper divisor `d` with `V(d) ≥ 1.1`, all primes heavy and `Ω(d) ≤ 840`.
* `many_divisor` : otherwise `a = d·b` with `W(b) ≥ 0.1` and `V(d) ≥ 1.8`.
* `heavy_labels` : a site `x` has at most `20·V(x)` heavy prime divisors.
* `count_products` : at most `(|S|+1)^N` integers are products of at most `N` primes of `S`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem hot_mul_prime_eq (P : Finset ℕ) (z : ℕ → ℝ) (p d : ℕ) (pp : p.Prime) (hd : 0 < d) :
    hotCapped P z (p*d) = hotCapped P z d +
      (if p ∈ P then min 1 (z p * ((d.factorization p + 1 : ℕ) : ℝ)) -
        min 1 (z p * (d.factorization p : ℝ)) else 0) := by
  unfold hotCapped
  have h1 : ∀ q ∈ P, min 1 (z q * ((p*d).factorization q : ℝ)) =
      min 1 (z q * (d.factorization q : ℝ)) +
        (if p = q then min 1 (z p * ((d.factorization p + 1 : ℕ) : ℝ)) -
          min 1 (z p * (d.factorization p : ℝ)) else 0) := by
    intro q _
    rw [Nat.factorization_mul pp.ne_zero hd.ne', Finsupp.coe_add, Pi.add_apply,
      pp.factorization, Finsupp.single_apply]
    by_cases h : p = q
    · subst h
      rw [if_pos rfl, if_pos rfl, Nat.add_comm 1 _]
      ring
    · rw [if_neg h, if_neg h, Nat.zero_add, add_zero]
  rw [sum_congr rfl h1, sum_add_distrib, Finset.sum_ite_eq]

theorem hot_div_prime (P : Finset ℕ) (z : ℕ → ℝ) (p a : ℕ) (pp : p.Prime) (ha : 0 < a)
    (pd : p ∣ a) :
    hotCapped P z a = hotCapped P z (a/p) +
      (if p ∈ P then min 1 (z p * (((a/p).factorization p + 1 : ℕ) : ℝ)) -
        min 1 (z p * ((a/p).factorization p : ℝ)) else 0) := by
  have pos : 0 < a/p := Nat.div_pos (Nat.le_of_dvd ha pd) pp.pos
  have := hot_mul_prime_eq P z p (a/p) pp pos
  rwa [Nat.mul_div_cancel' pd] at this

theorem fact_div_prime (p a : ℕ) (pp : p.Prime) (ha : 0 < a) (pd : p ∣ a) :
    a.factorization p = (a/p).factorization p + 1 := by
  have pos : 0 < a/p := Nat.div_pos (Nat.le_of_dvd ha pd) pp.pos
  have h := congrArg (fun f => f p) (Nat.factorization_mul pp.ne_zero pos.ne')
  simp only [Finsupp.coe_add, Pi.add_apply, pp.factorization, Finsupp.single_eq_same] at h
  rw [Nat.mul_div_cancel' pd] at h
  omega

theorem hot_le_add_mass (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (d b : ℕ)
    (hd : 0 < d) (hb : 0 < b) : hotCapped P z (d*b) ≤ hotCapped P z d + mass P z b := by
  unfold hotCapped mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  rw [Nat.factorization_mul hd.ne' hb.ne', Finsupp.coe_add, Pi.add_apply, Nat.cast_add, mul_add]
  have y0 : 0 ≤ z q * (b.factorization q : ℝ) := mul_nonneg (hz q hq) (Nat.cast_nonneg _)
  rcases le_total (z q * (d.factorization q : ℝ)) 1 with h | h
  · rw [min_eq_right h]; exact min_le_right _ _
  · rw [min_eq_left h]
    linarith [min_le_left (1:ℝ)
      (z q * (d.factorization q : ℝ) + z q * (b.factorization q : ℝ))]

theorem omega_eq (d : ℕ) :
    d.primeFactorsList.length = ∑ p ∈ d.primeFactors, d.factorization p := by
  rw [← List.sum_toFinset_count_eq_length]
  apply sum_congr rfl
  intro p _
  exact Nat.primeFactorsList_count_eq

theorem hot_sub (P Q : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (QP : Q ⊆ P) (a : ℕ) :
    hotCapped Q z a ≤ hotCapped P z a :=
  sum_le_sum_of_subset_of_nonneg QP (fun p hp _ =>
    le_min zero_le_one (mul_nonneg (hz p hp) (Nat.cast_nonneg _)))

/-- A divisor of light primes with weight in `[0.1, 0.15]`. -/
theorem light_divisor (P' : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P', z p ≤ 1/20) :
    ∀ a : ℕ, 0 < a → 1/10 ≤ mass P' z a →
      ∃ b, b ∣ a ∧ 1/10 ≤ mass P' z b ∧ mass P' z b ≤ 3/20 ∧
        ∀ q ∈ b.primeFactors, q ∈ P' := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha hW
    by_cases all : (∀ q ∈ a.primeFactors, q ∈ P') ∧ mass P' z a ≤ 3/20
    · exact ⟨a, dvd_rfl, hW, all.2, all.1⟩
    · have step : ∃ p, p.Prime ∧ p ∣ a ∧ 1/10 ≤ mass P' z (a/p) := by
        have split : ∀ p, p.Prime → p ∣ a →
            mass P' z a = (if p ∈ P' then z p else 0) + mass P' z (a/p) := by
          intro p pp pd
          have pos : 0 < a/p := Nat.div_pos (Nat.le_of_dvd ha pd) pp.pos
          rw [← prime_mass P' z pp, ← mass_mul P' z pp.ne_zero pos.ne',
            Nat.mul_div_cancel' pd]
        rcases not_and_or.mp all with h | h
        · push Not at h
          obtain ⟨q, hq, qn⟩ := h
          have qp := Nat.prime_of_mem_primeFactors hq
          have qd := Nat.dvd_of_mem_primeFactors hq
          refine ⟨q, qp, qd, ?_⟩
          have := split q qp qd
          rw [if_neg qn, zero_add] at this
          rw [← this]; exact hW
        · push Not at h
          have ne : a ≠ 1 := by
            intro e
            rw [e] at h
            have : mass P' z 1 = 0 := by simp [mass]
            linarith
          obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd ne
          refine ⟨p, pp, pd, ?_⟩
          have := split p pp pd
          by_cases m : p ∈ P'
          · rw [if_pos m] at this
            have := hz p m
            linarith
          · rw [if_neg m] at this
            linarith
      obtain ⟨p, pp, pd, hm⟩ := step
      have lt : a/p < a := Nat.div_lt_self ha pp.one_lt
      have pos : 0 < a/p := Nat.div_pos (Nat.le_of_dvd ha pd) pp.pos
      obtain ⟨b, bd, r⟩ := ih (a/p) lt pos hm
      exact ⟨b, bd.trans (Nat.div_dvd_of_dvd pd), r⟩

/-- A minimal divisor with `V_Q ≥ 1.1`. -/
theorem heavy_divisor (Q : Finset ℕ) (z : ℕ → ℝ) :
    ∀ a : ℕ, 0 < a → 11/10 ≤ hotCapped Q z a →
      ∃ d, 0 < d ∧ d ∣ a ∧ 11/10 ≤ hotCapped Q z d ∧
        ∀ p, p.Prime → p ∣ d → hotCapped Q z (d/p) < 11/10 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha hV
    by_cases ex : ∃ p, p.Prime ∧ p ∣ a ∧ 11/10 ≤ hotCapped Q z (a/p)
    · obtain ⟨p, pp, pd, hm⟩ := ex
      have lt : a/p < a := Nat.div_lt_self ha pp.one_lt
      have pos : 0 < a/p := Nat.div_pos (Nat.le_of_dvd ha pd) pp.pos
      obtain ⟨d, dpos, dd, r⟩ := ih (a/p) lt pos hm
      exact ⟨d, dpos, dd.trans (Nat.div_dvd_of_dvd pd), r⟩
    · push Not at ex
      exact ⟨a, ha, dvd_rfl, hV, fun p pp pd => ex p pp pd⟩

/-- Structure of a minimal divisor: heavy primes only, bounded exponents, bounded weight. -/
theorem heavy_minimal (Q : Finset ℕ) (z : ℕ → ℝ) (hQ : ∀ p ∈ Q, 1/20 ≤ z p)
    (d : ℕ) (hd : 0 < d) (hV : 11/10 ≤ hotCapped Q z d)
    (hmin : ∀ p, p.Prime → p ∣ d → hotCapped Q z (d/p) < 11/10) :
    (∀ p ∈ d.primeFactors, p ∈ Q) ∧ d.primeFactorsList.length ≤ 840 := by
  have top : ∀ p ∈ d.primeFactors, p ∈ Q ∧ d.factorization p ≤ 20 ∧
      hotCapped Q z d < 21/10 := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have e := hot_div_prime Q z p d pp hd pd
    have m := hmin p pp pd
    by_cases pQ : p ∈ Q
    · rw [if_pos pQ] at e
      have zp := hQ p pQ
      obtain ⟨v, hv⟩ : ∃ v, v = (d/p).factorization p := ⟨_, rfl⟩
      rw [← hv] at e
      have fe := fact_div_prime p d pp hd pd
      rw [← hv] at fe
      have v0 : (0:ℝ) ≤ v := Nat.cast_nonneg _
      have l1 : min 1 (z p * ((v + 1 : ℕ) : ℝ)) ≤ 1 := min_le_left _ _
      have l0 : 0 ≤ min 1 (z p * (v : ℝ)) := le_min zero_le_one (by positivity)
      have lam : 0 < min 1 (z p * ((v + 1 : ℕ) : ℝ)) - min 1 (z p * (v : ℝ)) := by linarith
      have small : z p * (v : ℝ) < 1 := by
        by_contra hc
        push Not at hc
        rw [min_eq_left hc] at lam
        linarith
      have v20 : v < 20 := by
        by_contra hc
        push Not at hc
        have : (20:ℝ) ≤ v := by exact_mod_cast hc
        nlinarith
      exact ⟨pQ, by omega, by linarith⟩
    · rw [if_neg pQ, add_zero] at e
      linarith
  have sub : ∀ p ∈ d.primeFactors, p ∈ Q := fun p hp => (top p hp).1
  refine ⟨sub, ?_⟩
  rcases d.primeFactors.eq_empty_or_nonempty with emp | ⟨p0, hp0⟩
  · rw [omega_eq, emp, sum_empty]; exact Nat.zero_le _
  have lt := (top p0 hp0).2.2
  have count : ((d.primeFactors.card : ℝ)) ≤ 20 * hotCapped Q z d := by
    have h1 : ∑ _p ∈ d.primeFactors, (1/20 : ℝ) ≤ hotCapped Q z d := by
      unfold hotCapped
      refine (sum_le_sum (fun p hp => ?_)).trans
        (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ =>
          le_min zero_le_one (mul_nonneg (by linarith [hQ p hp]) (Nat.cast_nonneg _))))
      have pp := Nat.prime_of_mem_primeFactors hp
      have v1 : 1 ≤ d.factorization p :=
        pp.factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors hp)
      have v1' : (1:ℝ) ≤ d.factorization p := by exact_mod_cast v1
      have zp := hQ p (sub p hp)
      exact le_min (by norm_num) (by nlinarith)
    rw [sum_const, nsmul_eq_mul] at h1
    linarith
  have card41 : d.primeFactors.card ≤ 42 := by
    have : (d.primeFactors.card : ℝ) ≤ 42 := by linarith
    exact_mod_cast this
  rw [omega_eq]
  calc ∑ p ∈ d.primeFactors, d.factorization p ≤ ∑ _p ∈ d.primeFactors, 20 :=
        sum_le_sum (fun p hp => (top p hp).2.1)
    _ = d.primeFactors.card * 20 := by rw [sum_const, smul_eq_mul]
    _ ≤ 840 := by omega

/-- Not every prime can be indispensable when `Ω(a) ≥ 3` and `V_Q(a) ≥ 1.95`. -/
theorem heavy_proper (Q : Finset ℕ) (z : ℕ → ℝ) (hQ : ∀ p ∈ Q, 0 ≤ z p)
    (a : ℕ) (ha : 0 < a) (h3 : 3 ≤ a.primeFactorsList.length)
    (hV : 39/20 ≤ hotCapped Q z a) :
    ∃ p, p.Prime ∧ p ∣ a ∧ 11/10 ≤ hotCapped Q z (a/p) := by
  by_contra hcon
  push Not at hcon
  have top : ∀ p ∈ a.primeFactors, p ∈ Q ∧
      17/20 * (a.factorization p : ℝ) ≤ min 1 (z p * (a.factorization p : ℝ)) ∧
      hotCapped Q z a < 21/10 := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have e := hot_div_prime Q z p a pp ha pd
    have m := hcon p pp pd
    by_cases pQ : p ∈ Q
    · rw [if_pos pQ] at e
      have zp := hQ p pQ
      obtain ⟨v, hv⟩ : ∃ v, v = (a/p).factorization p := ⟨_, rfl⟩
      rw [← hv] at e
      have fe := fact_div_prime p a pp ha pd
      rw [← hv] at fe
      rw [fe]
      have v0 : (0:ℝ) ≤ v := Nat.cast_nonneg _
      have l1 : min 1 (z p * ((v + 1 : ℕ) : ℝ)) ≤ 1 := min_le_left _ _
      have l0 : 0 ≤ min 1 (z p * (v : ℝ)) := le_min zero_le_one (by positivity)
      have lam : 17/20 < min 1 (z p * ((v + 1 : ℕ) : ℝ)) - min 1 (z p * (v : ℝ)) := by
        linarith
      refine ⟨pQ, ?_, by linarith⟩
      rcases Nat.eq_zero_or_pos v with v00 | vpos
      · rw [v00] at lam ⊢
        simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one] at lam ⊢
        have : min (1:ℝ) 0 = 0 := min_eq_right zero_le_one
        rw [this] at lam
        linarith
      · exfalso
        have v1 : (1:ℝ) ≤ v := by exact_mod_cast vpos
        have small : min 1 (z p * (v : ℝ)) < 3/20 := by linarith
        have zv : z p * (v : ℝ) < 3/20 := by
          by_contra hc
          push Not at hc
          have : (3/20 : ℝ) ≤ min 1 (z p * (v : ℝ)) := le_min (by norm_num) hc
          linarith
        have zle : z p ≤ z p * (v : ℝ) := by nlinarith
        have up : min 1 (z p * ((v + 1 : ℕ) : ℝ)) ≤ z p * (v : ℝ) + z p := by
          refine (min_le_right _ _).trans ?_
          push_cast; linarith
        rw [min_eq_right (by linarith : z p * (v : ℝ) ≤ 1)] at lam
        linarith
    · rw [if_neg pQ, add_zero] at e
      linarith
  have ne : a.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro emp
    rw [omega_eq, emp, sum_empty] at h3
    omega
  obtain ⟨p0, hp0⟩ := ne
  have lt := (top p0 hp0).2.2
  have h1 : ∑ p ∈ a.primeFactors, 17/20 * (a.factorization p : ℝ) ≤ hotCapped Q z a := by
    unfold hotCapped
    exact (sum_le_sum (fun p hp => (top p hp).2.1)).trans
      (sum_le_sum_of_subset_of_nonneg (fun p hp => (top p hp).1) (fun p hp _ =>
        le_min zero_le_one (mul_nonneg (hQ p hp) (Nat.cast_nonneg _))))
  rw [← mul_sum, ← Nat.cast_sum, ← omega_eq] at h1
  have h3' : (3:ℝ) ≤ (a.primeFactorsList.length : ℝ) := by exact_mod_cast h3
  linarith

/-- **Few small layers.** -/
theorem few_divisor (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (a : ℕ) (ha : 0 < a)
    (h3 : 3 ≤ a.primeFactorsList.length) (hV : 39/20 ≤ hotCapped P z a)
    (few : 7/4 ≤ hotCapped (P.filter (fun p => 1/20 ≤ z p)) z a) :
    ∃ d, 0 < d ∧ d ∣ a ∧ d < a ∧ 11/10 ≤ hotCapped P z d ∧
      d.primeFactorsList.length ≤ 840 ∧
      ∀ p ∈ d.primeFactors, p ∈ P.filter (fun p => 1/20 ≤ z p) := by
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = P.filter (fun p => 1/20 ≤ z p) := ⟨_, rfl⟩
  rw [← hQdef] at few ⊢
  have QP : Q ⊆ P := by rw [hQdef]; exact filter_subset _ _
  have hQ : ∀ p ∈ Q, 1/20 ≤ z p := fun p hp => by
    rw [hQdef] at hp; exact (mem_filter.mp hp).2
  have hQ0 : ∀ p ∈ Q, 0 ≤ z p := fun p hp => hz p (QP hp)
  have step : ∃ p, p.Prime ∧ p ∣ a ∧ 11/10 ≤ hotCapped Q z (a/p) := by
    by_cases all : ∀ q ∈ a.primeFactors, q ∈ Q
    · have eq : hotCapped P z a = hotCapped Q z a := by
        unfold hotCapped
        rw [hQdef, ← sum_filter_add_sum_filter_not P (fun p => 1/20 ≤ z p), add_eq_left]
        apply sum_eq_zero
        intro p hp
        obtain ⟨pP, nh⟩ := mem_filter.mp hp
        have : p ∉ a.primeFactors := fun h => nh (by
          have := all p h; rw [hQdef] at this; exact (mem_filter.mp this).2)
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at this
        rw [this]; simp
      exact heavy_proper Q z hQ0 a ha h3 (by rw [← eq]; exact hV)
    · push Not at all
      obtain ⟨q, hq, qn⟩ := all
      have qp := Nat.prime_of_mem_primeFactors hq
      have qd := Nat.dvd_of_mem_primeFactors hq
      refine ⟨q, qp, qd, ?_⟩
      have e := hot_div_prime Q z q a qp ha qd
      rw [if_neg qn, add_zero] at e
      rw [← e]; linarith
  obtain ⟨p, pp, pd, hm⟩ := step
  have lt : a/p < a := Nat.div_lt_self ha pp.one_lt
  have pos : 0 < a/p := Nat.div_pos (Nat.le_of_dvd ha pd) pp.pos
  obtain ⟨d, dpos, dd, dV, dmin⟩ := heavy_divisor Q z (a/p) pos hm
  obtain ⟨sub, len⟩ := heavy_minimal Q z hQ d dpos dV dmin
  exact ⟨d, dpos, dd.trans (Nat.div_dvd_of_dvd pd), (Nat.le_of_dvd pos dd).trans_lt lt,
    dV.trans (hot_sub P Q z hz QP d), len, sub⟩

/-- **Many small layers.** -/
theorem many_divisor (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (a : ℕ) (ha : 0 < a)
    (hV : 39/20 ≤ hotCapped P z a)
    (many : hotCapped (P.filter (fun p => 1/20 ≤ z p)) z a < 7/4) :
    ∃ b, 0 < b ∧ b ∣ a ∧ 1/10 ≤ mass P z b ∧ 9/5 ≤ hotCapped P z (a/b) := by
  obtain ⟨P', hP'⟩ : ∃ P', P' = P.filter (fun p => ¬ 1/20 ≤ z p) := ⟨_, rfl⟩
  have PP : P' ⊆ P := by rw [hP']; exact filter_subset _ _
  have hl : ∀ p ∈ P', z p ≤ 1/20 := fun p hp => by
    rw [hP'] at hp; exact (not_le.mp (mem_filter.mp hp).2).le
  have split : hotCapped P z a =
      hotCapped (P.filter (fun p => 1/20 ≤ z p)) z a + hotCapped P' z a := by
    unfold hotCapped
    rw [hP', sum_filter_add_sum_filter_not]
  have light : 1/10 ≤ mass P' z a := by
    have h1 : hotCapped P' z a ≤ mass P' z a := sum_le_sum (fun p _ => min_le_right _ _)
    linarith
  obtain ⟨b, bd, b1, b2, bp⟩ := light_divisor P' z hl a ha light
  have bpos : 0 < b := Nat.pos_of_dvd_of_pos bd ha
  have eq : mass P z b = mass P' z b := by
    rw [mass_list P z b (fun q hq => PP (bp q hq)), mass_list P' z b bp]
  have dpos : 0 < a/b := Nat.div_pos (Nat.le_of_dvd ha bd) bpos
  have h := hot_le_add_mass P z hz (a/b) b dpos bpos
  rw [Nat.div_mul_cancel bd] at h
  exact ⟨b, bpos, bd, by rw [eq]; exact b1, by rw [eq] at h; linarith⟩

/-- A site has at most `20·V(x)` heavy prime divisors. -/
theorem heavy_labels (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p)
    (pr : ∀ p ∈ P, p.Prime) (x : ℕ) (hx : 0 < x) :
    (((P.filter (fun p => 1/20 ≤ z p)).filter (fun p => p ∣ x)).card : ℝ) ≤
      20 * hotCapped P z x := by
  have sub : (P.filter (fun p => 1/20 ≤ z p)).filter (fun p => p ∣ x) ⊆ P :=
    (filter_subset _ _).trans (filter_subset _ _)
  have h1 : ∑ _p ∈ (P.filter (fun p => 1/20 ≤ z p)).filter (fun p => p ∣ x), (1/20 : ℝ) ≤
      hotCapped P z x := by
    unfold hotCapped
    refine (sum_le_sum (fun p hp => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ =>
        le_min zero_le_one (mul_nonneg (hz p hp) (Nat.cast_nonneg _))))
    obtain ⟨hp1, pd⟩ := mem_filter.mp hp
    obtain ⟨pP, zp⟩ := mem_filter.mp hp1
    have v1 : 1 ≤ x.factorization p := (pr p pP).factorization_pos_of_dvd hx.ne' pd
    have v1' : (1:ℝ) ≤ x.factorization p := by exact_mod_cast v1
    exact le_min (by norm_num) (by nlinarith)
  rw [sum_const, nsmul_eq_mul] at h1
  linarith

theorem prod_getD (l : List ℕ) : ∀ N, l.length ≤ N → ∏ i ∈ range N, l.getD i 1 = l.prod := by
  induction l with
  | nil => intro N _; simp
  | cons a l ih =>
    intro N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.prod_range_succ', List.getD_cons_zero, List.prod_cons, mul_comm]
    congr 1
    simp only [List.getD_cons_succ]
    exact ih N' (by simpa using hN)

/-- At most `(|S|+1)^N` integers are products of at most `N` primes of `S`. -/
theorem count_products (S : Finset ℕ) (N : ℕ) (Ds : Finset ℕ)
    (h : ∀ d ∈ Ds, 0 < d ∧ d.primeFactorsList.length ≤ N ∧ ∀ p ∈ d.primeFactors, p ∈ S) :
    Ds.card ≤ (S.card + 1) ^ N := by
  classical
  have sub : Ds ⊆ (Fintype.piFinset (fun _ : Fin N => insert 1 S)).image
      (fun w => ∏ i, w i) := by
    intro d hd
    obtain ⟨dpos, len, pf⟩ := h d hd
    refine mem_image.mpr ⟨fun i => d.primeFactorsList.getD i 1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      by_cases lt : (i : ℕ) < d.primeFactorsList.length
      · rw [List.getD_eq_getElem _ _ lt]
        exact mem_insert_of_mem (pf _ (List.mem_toFinset.mpr (List.getElem_mem lt)))
      · rw [List.getD_eq_default _ _ (not_lt.mp lt)]
        exact mem_insert_self _ _
    · rw [Fin.prod_univ_eq_prod_range (fun i => d.primeFactorsList.getD i 1) N,
        prod_getD _ N len, Nat.prod_primeFactorsList dpos.ne']
  calc Ds.card ≤ _ := card_le_card sub
    _ ≤ (Fintype.piFinset (fun _ : Fin N => insert 1 S)).card := card_image_le
    _ = (insert 1 S).card ^ N := Fintype.card_piFinset_const _ _
    _ ≤ (S.card + 1)^N := Nat.pow_le_pow_left (card_insert_le _ _) _

end
end Sharp708

#print axioms Sharp708.few_divisor
#print axioms Sharp708.many_divisor
#print axioms Sharp708.heavy_labels
#print axioms Sharp708.count_products

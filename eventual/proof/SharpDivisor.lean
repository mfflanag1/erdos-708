import SharpShortA

/-!
# Number-theoretic inputs for the bounded overlap estimate (10)

Neither Mathlib nor Paliy's sources contain a divisor bound, so it is proved here.

* `divisor_bound` : `d(m)^k ≤ k^(k·2^k) · m` for every `k ≥ 1`, i.e. `d(m) ≪_k m^{1/k}`.
* `block_count`   : a block of `K` consecutive integers has at most `K/m + 1` multiples of `m`.
* `smoothPart K M x` : the manuscript's `L_K(x) = ∏_{q ≤ K} q^{min(v_q(x), ⌊log M / log q⌋)}`.
* `smoothPart_dvd`, `smoothPart_nested`, `smoothPart_mul_le`.
* `block_product` : `∏_{y ∈ block of length K} L_K(y) ≤ K! · M^K`. This replaces the
  manuscript's mean of `log L_K(y)` and needs no Mertens estimate: Legendre's formula
  bounds the uncapped part by `K!`, and the caps contribute at most `M^{π(K)}`.
* `retained_half` : at least half of the block has `L_K(y) ≤ M^4`.
-/

namespace Sharp708
open Finset

theorem succ_pow_le (k e : ℕ) (hk : 0 < k) : (e+1)^k ≤ k^k * 2^e := by
  have h1 : e + 1 ≤ k * 2^(e/k) := by
    have a : e < k * (e/k + 1) := Nat.lt_mul_div_succ e hk
    have b : e/k + 1 ≤ 2^(e/k) := Nat.lt_two_pow_self
    calc e + 1 ≤ k * (e/k + 1) := a
      _ ≤ k * 2^(e/k) := Nat.mul_le_mul_left k b
  calc (e+1)^k ≤ (k * 2^(e/k))^k := Nat.pow_le_pow_left h1 k
    _ = k^k * 2^(e/k*k) := by rw [mul_pow, ← pow_mul]
    _ ≤ k^k * 2^e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self e k))

/-- **Divisor bound**: `d(m)^k ≤ k^(k 2^k) m`. -/
theorem divisor_bound (k : ℕ) (hk : 0 < k) (m : ℕ) (hm : 0 < m) :
    m.divisors.card ^ k ≤ k^(k * 2^k) * m := by
  rw [Nat.card_divisors hm.ne', ← Finset.prod_pow]
  have key : ∀ p ∈ m.primeFactors, (m.factorization p + 1)^k ≤
      (if p < 2^k then k^k else 1) * p^(m.factorization p) := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    split
    · exact (succ_pow_le k _ hk).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pp.two_le _))
    · rename_i h
      push Not at h
      rw [one_mul]
      calc (m.factorization p + 1)^k ≤ (2^(m.factorization p))^k :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2^k)^(m.factorization p) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p^(m.factorization p) := Nat.pow_le_pow_left h _
  calc ∏ p ∈ m.primeFactors, (m.factorization p + 1)^k
      ≤ ∏ p ∈ m.primeFactors, ((if p < 2^k then k^k else 1) * p^(m.factorization p)) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) key
    _ = (∏ p ∈ m.primeFactors, (if p < 2^k then k^k else 1)) * m := by
        rw [Finset.prod_mul_distrib]
        congr 1
        exact (Nat.prod_factorization_eq_prod_primeFactors _).symm.trans
          (Nat.prod_factorization_pow_eq_self hm.ne')
    _ ≤ k^(k * 2^k) * m := by
        apply Nat.mul_le_mul_right
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, pow_mul]
        apply Nat.pow_le_pow_right (pow_pos hk k)
        calc (m.primeFactors.filter (fun p => p < 2^k)).card ≤ (range (2^k)).card :=
              card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
          _ = 2^k := card_range _

theorem block_count (y0 K m : ℕ) (hm : 0 < m) :
    ((Ioc y0 (y0+K)).filter (fun y => m ∣ y)).card ≤ K / m + 1 := by
  have h1 : ((Ioc 0 (y0+K)).filter (fun y => m ∣ y)).card = (y0+K)/m :=
    Nat.Ioc_filter_dvd_card_eq_div _ _
  have h2 : ((Ioc 0 y0).filter (fun y => m ∣ y)).card = y0/m :=
    Nat.Ioc_filter_dvd_card_eq_div _ _
  have h3 : (Ioc 0 (y0+K)).filter (fun y => m ∣ y) =
      (Ioc 0 y0).filter (fun y => m ∣ y) ∪ (Ioc y0 (y0+K)).filter (fun y => m ∣ y) := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.le_add_right _ _)]
  have h4 : Disjoint ((Ioc 0 y0).filter (fun y => m ∣ y))
      ((Ioc y0 (y0+K)).filter (fun y => m ∣ y)) := by
    rw [disjoint_left]
    intro a ha hb
    have := (mem_Ioc.mp (mem_filter.mp ha).1).2
    have := (mem_Ioc.mp (mem_filter.mp hb).1).1
    omega
  have h5 := card_union_of_disjoint h4
  rw [← h3, h1, h2] at h5
  have h6 : (y0+K)/m ≤ y0/m + K/m + 1 := by
    rw [Nat.add_div hm]; split <;> omega
  omega

/-- The manuscript's `L_K(x)`: the `K`-smooth part of `x` with exponents capped at
`⌊log M / log q⌋`. -/
def smoothPart (K M x : ℕ) : ℕ :=
  ∏ q ∈ Nat.primesLE K, q ^ min (x.factorization q) (Nat.log q M)

theorem smoothPart_pos (K M x : ℕ) : 0 < smoothPart K M x :=
  Finset.prod_pos (fun _ hq => pow_pos (Nat.mem_primesLE.mp hq).2.pos _)

theorem smoothPart_nested {K K' : ℕ} (h : K ≤ K') (M x : ℕ) :
    smoothPart K M x ∣ smoothPart K' M x :=
  Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp => by
    have := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨this.1.trans h, this.2⟩)

theorem prod_factorization_dvd (S : Finset ℕ) (N : ℕ) (hN : 0 < N) :
    ∏ q ∈ S, q ^ N.factorization q ∣ N := by
  have h : ∏ q ∈ S, q ^ N.factorization q =
      ∏ q ∈ S ∩ N.primeFactors, q ^ N.factorization q := by
    symm
    apply Finset.prod_subset inter_subset_left
    intro q hq hnot
    have : N.factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact fun h => hnot (mem_inter.mpr ⟨hq, h⟩)
    rw [this, pow_zero]
  rw [h]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hN.ne']
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_right

/-- A `K`-smooth `d ≤ M` dividing `x` divides `L_K(x)`. -/
theorem smoothPart_dvd (K M d x : ℕ) (hd : 0 < d) (dM : d ≤ M) (hx : 0 < x) (dv : d ∣ x)
    (smooth : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ K) : d ∣ smoothPart K M x := by
  have h1 : d = ∏ q ∈ d.primeFactors, q ^ d.factorization q :=
    ((Nat.prod_factorization_eq_prod_primeFactors _).symm.trans
      (Nat.prod_factorization_pow_eq_self hd.ne')).symm
  have h2 : ∏ q ∈ d.primeFactors, q ^ d.factorization q ∣
      ∏ q ∈ d.primeFactors, q ^ min (x.factorization q) (Nat.log q M) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    apply pow_dvd_pow
    refine le_min ?_ ?_
    · exact (Nat.factorization_le_iff_dvd hd.ne' hx.ne').mpr dv q
    · apply Nat.le_log_of_pow_le qp.one_lt
      exact (Nat.le_of_dvd hd (Nat.ordProj_dvd d q)).trans dM
  have h3 : ∏ q ∈ d.primeFactors, q ^ min (x.factorization q) (Nat.log q M) ∣
      smoothPart K M x :=
    Finset.prod_dvd_prod_of_subset _ _ _ (fun q hq => by
      have qp := Nat.prime_of_mem_primeFactors hq
      exact Nat.mem_primesLE.mpr ⟨smooth q qp (Nat.dvd_of_mem_primeFactors hq), qp⟩)
  rw [h1]
  exact h2.trans h3

/-- `L_K(d y) ≤ d · L_K(y)`. -/
theorem smoothPart_mul_le (K M d y : ℕ) (hd : 0 < d) (hy : 0 < y) :
    smoothPart K M (d*y) ≤ d * smoothPart K M y := by
  have h1 : smoothPart K M (d*y) ≤
      (∏ q ∈ Nat.primesLE K, q ^ d.factorization q) * smoothPart K M y := by
    unfold smoothPart
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have qp := (Nat.mem_primesLE.mp hq).2
    rw [← pow_add]
    apply Nat.pow_le_pow_right qp.pos
    rw [Nat.factorization_mul hd.ne' hy.ne']
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  exact h1.trans (Nat.mul_le_mul_right _
    (Nat.le_of_dvd hd (prod_factorization_dvd _ d hd)))

theorem min_eq_card (q : ℕ) (hq : q.Prime) (y c : ℕ) (hy : 0 < y) :
    min (y.factorization q) c = ∑ j ∈ Ioc 0 c, if q^j ∣ y then 1 else 0 := by
  rw [← Finset.card_filter]
  have : (Ioc 0 c).filter (fun j => q^j ∣ y) = Ioc 0 (min (y.factorization q) c) := by
    ext j
    simp only [mem_filter, mem_Ioc, hq.pow_dvd_iff_le_factorization hy.ne']
    omega
  rw [this]; simp

theorem prime_block_sum (q : ℕ) (hq : q.Prime) (y0 K c : ℕ) :
    ∑ y ∈ Ioc y0 (y0+K), min (y.factorization q) c ≤ (K.factorial).factorization q + c := by
  have h1 : ∑ y ∈ Ioc y0 (y0+K), min (y.factorization q) c =
      ∑ j ∈ Ioc 0 c, ((Ioc y0 (y0+K)).filter (fun y => q^j ∣ y)).card := by
    rw [Finset.sum_congr rfl (fun y hy => min_eq_card q hq y c
      (by have := (mem_Ioc.mp hy).1; omega))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_filter]
  rw [h1]
  have h2 : ∑ j ∈ Ioc 0 c, ((Ioc y0 (y0+K)).filter (fun y => q^j ∣ y)).card ≤
      ∑ j ∈ Ioc 0 c, (K / q^j + 1) :=
    Finset.sum_le_sum (fun j _ => block_count y0 K (q^j) (pow_pos hq.pos j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, smul_eq_mul, mul_one,
    Nat.sub_zero] at h2
  have h3 : ∑ j ∈ Ioc 0 c, K / q^j ≤ (K.factorial).factorization q := by
    rw [Nat.factorization_factorial hq (b := max c (Nat.log q K) + 1) (by omega)]
    apply Finset.sum_le_sum_of_subset
    intro j hj
    simp only [mem_Ioc, mem_Ico] at hj ⊢
    omega
  omega

/-- The product of `L_K` over a block of `K` consecutive integers is at most `K!·M^K`. -/
theorem block_product (K M y0 : ℕ) (hM : 0 < M) :
    ∏ y ∈ Ioc y0 (y0+K), smoothPart K M y ≤ K.factorial * M^K := by
  unfold smoothPart
  rw [Finset.prod_comm]
  have h1 : ∀ q ∈ Nat.primesLE K,
      ∏ y ∈ Ioc y0 (y0+K), q ^ min (y.factorization q) (Nat.log q M) ≤
      q ^ ((K.factorial).factorization q) * M := by
    intro q hq
    have qp := (Nat.mem_primesLE.mp hq).2
    rw [Finset.prod_pow_eq_pow_sum]
    calc q ^ (∑ y ∈ Ioc y0 (y0+K), min (y.factorization q) (Nat.log q M))
        ≤ q ^ ((K.factorial).factorization q + Nat.log q M) :=
          Nat.pow_le_pow_right qp.pos (prime_block_sum q qp y0 K _)
      _ = q ^ ((K.factorial).factorization q) * q ^ (Nat.log q M) := pow_add _ _ _
      _ ≤ q ^ ((K.factorial).factorization q) * M :=
          Nat.mul_le_mul_left _ (Nat.pow_log_le_self q hM.ne')
  calc ∏ q ∈ Nat.primesLE K, ∏ y ∈ Ioc y0 (y0+K),
        q ^ min (y.factorization q) (Nat.log q M)
      ≤ ∏ q ∈ Nat.primesLE K, (q ^ ((K.factorial).factorization q) * M) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h1
    _ = (∏ q ∈ Nat.primesLE K, q ^ ((K.factorial).factorization q)) *
          M ^ (Nat.primesLE K).card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ K.factorial * M^K := by
        apply Nat.mul_le_mul
        · exact Nat.le_of_dvd (Nat.factorial_pos K)
            (prod_factorization_dvd _ _ (Nat.factorial_pos K))
        · apply Nat.pow_le_pow_right hM
          calc (Nat.primesLE K).card ≤ (Ioc 0 K).card := card_le_card (fun q hq => by
                have := Nat.mem_primesLE.mp hq
                exact mem_Ioc.mpr ⟨this.2.pos, this.1⟩)
            _ = K := by simp

/-- At least half of a block of `K ≤ M` consecutive integers has `L_K(y) ≤ M^4`. -/
theorem retained_half (K M y0 : ℕ) (hM : 2 ≤ M) (hK : K ≤ M) :
    K ≤ 2 * ((Ioc y0 (y0+K)).filter (fun y => smoothPart K M y ≤ M^4)).card := by
  have hc : (Ioc y0 (y0+K)).card = K := by simp
  have h1 : (M^4)^((Ioc y0 (y0+K)).filter (fun y => ¬ smoothPart K M y ≤ M^4)).card ≤
      ∏ y ∈ (Ioc y0 (y0+K)).filter (fun y => ¬ smoothPart K M y ≤ M^4), smoothPart K M y :=
    Finset.pow_card_le_prod _ _ _ (fun y hy => (not_le.mp (mem_filter.mp hy).2).le)
  have h2 : ∏ y ∈ (Ioc y0 (y0+K)).filter (fun y => ¬ smoothPart K M y ≤ M^4),
      smoothPart K M y ≤ ∏ y ∈ Ioc y0 (y0+K), smoothPart K M y := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Ioc y0 (y0+K))
      (fun y => ¬ smoothPart K M y ≤ M^4)]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun y _ => smoothPart_pos K M y))
  have h3 := block_product K M y0 (by omega)
  have h4 : K.factorial * M^K ≤ M^(2*K) := by
    calc K.factorial * M^K ≤ K^K * M^K := Nat.mul_le_mul_right _ (Nat.factorial_le_pow K)
      _ ≤ M^K * M^K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK K)
      _ = M^(2*K) := by rw [← pow_add]; congr 1; omega
  have h5 : M^(4 * ((Ioc y0 (y0+K)).filter
      (fun y => ¬ smoothPart K M y ≤ M^4)).card) ≤ M^(2*K) := by
    rw [pow_mul]; exact h1.trans (h2.trans (h3.trans h4))
  have h6 := (Nat.pow_le_pow_iff_right (by omega : 1 < M)).mp h5
  have h7 := card_filter_add_card_filter_not (s := Ioc y0 (y0+K))
    (fun y => smoothPart K M y ≤ M^4)
  omega

end Sharp708

#print axioms Sharp708.divisor_bound
#print axioms Sharp708.smoothPart_dvd
#print axioms Sharp708.block_product
#print axioms Sharp708.retained_half

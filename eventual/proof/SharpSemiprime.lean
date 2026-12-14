import SharpTriples

/-!
# Section 8, conclusion: almost every source is a product of two priced primes

`GoodRow P z b η a` : `a = p·q` with `p ≠ q` in `P`, `b_a = a`, and `z_p, z_q ≥ 1 − η`.

* `semiprime_row`   : a row with `V(a) > 1`, `Ω(a) ≤ 2` and `W(b_a) ≥ 2 − η` is good.
* `sharp_semiprime` : for every `K`, `ε > 0`, `0 < η ≤ 1/2`, eventually every sharp record
  with `Δ ≤ K√n` has at most `ε n` rows that are not good.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

def GoodRow (P : Finset ℕ) (z : ℕ → ℝ) (b : ℕ → ℕ) (η : ℝ) (a : ℕ) : Prop :=
  ∃ p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ a = p * q ∧ b a = a ∧ 1 - η ≤ z p ∧ 1 - η ≤ z q

theorem omega_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a*b).primeFactorsList.length =
      a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha.ne' hb.ne').length_eq, List.length_append]

theorem omega_zero (c : ℕ) (hc : 0 < c) (h : c.primeFactorsList.length = 0) : c = 1 := by
  rcases (Nat.primeFactorsList_eq_nil c).mp (List.length_eq_zero_iff.mp h) with h0 | h1
  · omega
  · exact h1

theorem mass_le_one (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, z p ≤ 1) (y : ℕ) (hy : 0 < y)
    (h : y.primeFactorsList.length ≤ 1) : mass P z y ≤ 1 := by
  rcases Nat.eq_zero_or_pos y.primeFactorsList.length with h0 | h1
  · rw [omega_zero y hy h0]
    have : mass P z 1 = 0 := by simp [mass]
    linarith
  · have len : y.primeFactorsList.length = 1 := by omega
    obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp len
    have rp : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hr]; simp)
    have e : y = r := by
      have := Nat.prod_primeFactorsList hy.ne'
      rw [hr] at this
      simpa using this.symm
    rw [e, prime_mass P z rp]
    split
    · exact hz r (by assumption)
    · norm_num

theorem hot_le_card (P : Finset ℕ) (z : ℕ → ℝ) (a : ℕ) :
    hotCapped P z a ≤ ((P.filter (fun q => q ∣ a)).card : ℝ) := by
  unfold hotCapped
  rw [Finset.card_filter, Nat.cast_sum]
  apply sum_le_sum
  intro q _
  by_cases h : q ∣ a
  · simp [h]
  · rw [Nat.factorization_eq_zero_of_not_dvd h]; simp [h]

theorem semiprime_row (P : Finset ℕ) (z : ℕ → ℝ) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, z p ≤ 1) (b : ℕ → ℕ) (η : ℝ) (hη : η < 1) (a : ℕ) (ha : 0 < a)
    (bd : b a ∣ a) (hV : 1 < hotCapped P z a) (om : a.primeFactorsList.length ≤ 2)
    (hW : 2 - η ≤ mass P z (b a)) : GoodRow P z b η a := by
  have c2 : 1 < (P.filter (fun q => q ∣ a)).card := by
    have := hot_le_card P z a
    have : (1:ℝ) < ((P.filter (fun q => q ∣ a)).card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp c2
  obtain ⟨pP, pa⟩ := mem_filter.mp hp
  obtain ⟨qP, qa⟩ := mem_filter.mp hq
  have pp := pr p pP
  have qp := pr q qP
  have cop : Nat.Coprime p q := (Nat.coprime_primes pp qp).mpr ne
  obtain ⟨c, hc⟩ := cop.mul_dvd_of_dvd_of_dvd pa qa
  have cpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, Nat.mul_zero] at hc; omega
    · exact h
  have pqpos : 0 < p * q := Nat.mul_pos pp.pos qp.pos
  have opq : (p*q).primeFactorsList.length = 2 := by
    rw [omega_mul p q pp.pos qp.pos, Nat.primeFactorsList_prime pp,
      Nat.primeFactorsList_prime qp]
    rfl
  have oa : a.primeFactorsList.length = 2 + c.primeFactorsList.length := by
    rw [hc, omega_mul _ _ pqpos cpos, opq]
  have c1 : c = 1 := omega_zero c cpos (by omega)
  have apq : a = p * q := by rw [hc, c1, Nat.mul_one]
  obtain ⟨e, he⟩ := bd
  have bpos : 0 < b a := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at he; omega)
  have epos : 0 < e := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at he; omega)
  have ob : a.primeFactorsList.length =
      (b a).primeFactorsList.length + e.primeFactorsList.length := by
    conv_lhs => rw [he]
    exact omega_mul _ _ bpos epos
  have e1 : e = 1 := by
    apply omega_zero e epos
    by_contra hne
    have : (b a).primeFactorsList.length ≤ 1 := by omega
    have := mass_le_one P z hz (b a) bpos this
    linarith
  have ba : b a = a := by
    have h := he
    rw [e1, Nat.mul_one] at h
    exact h.symm
  have Wa : mass P z a = z p + z q := by
    rw [apq, mass_mul P z pp.ne_zero qp.ne_zero, prime_mass P z pp, prime_mass P z qp,
      if_pos pP, if_pos qP]
  rw [ba, Wa] at hW
  have zp := hz p pP
  have zq := hz q qP
  exact ⟨p, q, pP, qP, ne, apq, ba, by linarith, by linarith⟩

open Classical in
/-- **Section 8: almost every source is a product of two distinct priced primes.** -/
theorem sharp_semiprime (K : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ((A.filter (fun a => ¬ GoodRow T.primeFactors z b η a)).card : ℝ) ≤ ε * n := by
  filter_upwards [sharp_low_rows K (ε/3) (by linarith), sharp_triple_rows K (ε/3) (by linarith),
    sharp_shortfall K (ε * η / 3) (by positivity)] with n hlow htri hsh
  intro A M s T b z r hΔ d al pz
  classical
  have low := hlow A M s T b z r hΔ d al pz
  have tri := htri A M s T b z r hΔ d al pz
  have sh := hsh A M s T b z r hΔ d al pz
  have pr : ∀ p ∈ T.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hz1 : ∀ p ∈ T.primeFactors, z p ≤ 1 := fun p hp => (pz.unit p hp).2
  -- rows with small `W(b_a)`
  have small : η * ((A.filter (fun a => mass T.primeFactors z (b a) < 2 - η)).card : ℝ) ≤
      shortfall A T.primeFactors z b := by
    unfold shortfall
    calc η * ((A.filter (fun a => mass T.primeFactors z (b a) < 2 - η)).card : ℝ)
        = ∑ _a ∈ A.filter (fun a => mass T.primeFactors z (b a) < 2 - η), η := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ A.filter (fun a => mass T.primeFactors z (b a) < 2 - η),
            max (2 - mass T.primeFactors z (b a)) 0 :=
          sum_le_sum (fun a ha => le_max_of_le_left (by
            have := (mem_filter.mp ha).2; linarith))
      _ ≤ ∑ a ∈ A, max (2 - mass T.primeFactors z (b a)) 0 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)
  have smallN : ((A.filter (fun a => mass T.primeFactors z (b a) < 2 - η)).card : ℝ) ≤
      ε / 3 * n := by
    have h1 : η * ((A.filter (fun a => mass T.primeFactors z (b a) < 2 - η)).card : ℝ) ≤
        η * (ε / 3 * n) := by
      have e : η * (ε / 3 * n) = ε * η / 3 * n := by ring
      rw [e]; exact small.trans sh
    exact le_of_mul_le_mul_left h1 hη
  have cover : A.filter (fun a => ¬ GoodRow T.primeFactors z b η a) ⊆
      (A.filter (fun a => hotCapped T.primeFactors z a < 39/20) ∪
        A.filter (fun a => 39/20 ≤ hotCapped T.primeFactors z a ∧
          3 ≤ a.primeFactorsList.length)) ∪
        A.filter (fun a => mass T.primeFactors z (b a) < 2 - η) := by
    intro a ha
    obtain ⟨aA, bad⟩ := mem_filter.mp ha
    by_cases h1 : hotCapped T.primeFactors z a < 39/20
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨aA, h1⟩))
    by_cases h2 : 3 ≤ a.primeFactorsList.length
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨aA, not_lt.mp h1, h2⟩))
    by_cases h3 : mass T.primeFactors z (b a) < 2 - η
    · exact mem_union_right _ (mem_filter.mpr ⟨aA, h3⟩)
    exfalso
    apply bad
    have a2 := (r.bound a aA).1
    exact semiprime_row T.primeFactors z pr hz1 b η (by linarith) a (by omega)
      (al.divides a aA) (by linarith [not_lt.mp h1]) (by omega) (not_lt.mp h3)
  have c1 := (card_le_card cover).trans (card_union_le _ _)
  have c2 := card_union_le (A.filter (fun a => hotCapped T.primeFactors z a < 39/20))
    (A.filter (fun a => 39/20 ≤ hotCapped T.primeFactors z a ∧
      3 ≤ a.primeFactorsList.length))
  have cR : ((A.filter (fun a => ¬ GoodRow T.primeFactors z b η a)).card : ℝ) ≤
      ((A.filter (fun a => hotCapped T.primeFactors z a < 39/20)).card : ℝ) +
      ((A.filter (fun a => 39/20 ≤ hotCapped T.primeFactors z a ∧
          3 ≤ a.primeFactorsList.length)).card : ℝ) +
      ((A.filter (fun a => mass T.primeFactors z (b a) < 2 - η)).card : ℝ) := by
    exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
  linarith

end
end Sharp708

#print axioms Sharp708.semiprime_row
#print axioms Sharp708.sharp_semiprime

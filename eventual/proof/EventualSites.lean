import EventualUpper

/-!
# Eventual exact value: witnesses at a record (manuscript Section 12)

`sites_at`: at a record with least prime `t`, heavy primes `Q = {z ≥ 0.99}` and core rows
`C = {a = b_a = pq, z_p, z_q ≥ 0.99}`, there are a set `𝒫 ⊆ Q` of witnessed primes and a count
`Bad` of sites with non-heavy load above `L` such that
* (18) `Σ_{p∈𝒫} ⌊M/(t p L)⌋ ≤ E_t − 1 + 5/2 Σ_I (V−1)_+`;
* all but `1 + 2#(A\C) + 2Δ + 4 + 2 Bad` core rows have `minFac a ∈ 𝒫`;
* `(L+1)^Bad ≤ M^{#(A\C)}`, and `Bad ≤ Σ_{a∉C} Ω(b_a)` when `L ≥ 1`.
-/

namespace Eventual708
open Finset Filter Erdos708.IntegralBound Erdos708.IntegralBound.Root Sharp708

theorem qcount_mul (Q : Finset ℕ) {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    qcount Q (m * k) = qcount Q m + qcount Q k := by
  unfold qcount
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun p _ => by rw [Nat.factorization_mul hm hk, Finsupp.add_apply])

theorem qcount_prime (Q : Finset ℕ) {p : ℕ} (pp : p.Prime) (hp : p ∈ Q) : qcount Q p = 1 := by
  classical
  unfold qcount
  rw [pp.factorization]
  simp [Finsupp.single_apply, hp]

theorem qpart_pair_out {S : Finset ℕ} {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (hp : p ∉ S)
    (hq : q ∉ S) : qpart S (p * q) = 1 := by
  unfold qpart
  apply prod_eq_one
  intro r hr
  rw [Nat.factorization_mul pp.ne_zero qp.ne_zero, Finsupp.add_apply, pp.factorization,
    qp.factorization]
  have h1 : r ≠ p := fun e => hp (e ▸ hr)
  have h2 : r ≠ q := fun e => hq (e ▸ hr)
  simp [Finsupp.single_apply, Ne.symm h1, Ne.symm h2]

theorem omega_prod (S : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ S, f x ≠ 0) :
    ArithmeticFunction.cardFactors (∏ x ∈ S, f x) =
      ∑ x ∈ S, ArithmeticFunction.cardFactors (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha,
      card_omega_mul (h a (mem_insert_self _ _))
        (prod_ne_zero_iff.mpr (fun x hx => h x (mem_insert_of_mem hx))),
      ih (fun x hx => h x (mem_insert_of_mem hx))]

theorem count_gt_one (S : Finset ℕ) (h : ℕ → ℕ) (hpos : ∀ x ∈ S, 0 < h x) {N : ℕ} (hN : 0 < N)
    (dv : ∏ x ∈ S, h x ∣ N) :
    (S.filter (fun x => 1 < h x)).card ≤ ArithmeticFunction.cardFactors N := by
  classical
  have P0 : 0 < ∏ x ∈ S, h x := prod_pos hpos
  calc (S.filter (fun x => 1 < h x)).card
      = ∑ x ∈ S, (if 1 < h x then 1 else 0) := by rw [card_filter]
    _ ≤ ∑ x ∈ S, ArithmeticFunction.cardFactors (h x) := by
        apply sum_le_sum
        intro x _
        split_ifs with h1
        · exact ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr h1
        · exact Nat.zero_le _
    _ = ArithmeticFunction.cardFactors (∏ x ∈ S, h x) :=
        (omega_prod S h (fun x hx => (hpos x hx).ne')).symm
    _ ≤ ArithmeticFunction.cardFactors N := omega_dvd_le hN dv

theorem pow_count_le (S : Finset ℕ) (h : ℕ → ℕ) (hpos : ∀ x ∈ S, 0 < h x) (L : ℕ) :
    (L + 1)^((S.filter (fun x => L < h x)).card) ≤ ∏ x ∈ S, h x := by
  classical
  rw [← prod_const, ← prod_filter_mul_prod_filter_not S (fun x => L < h x)]
  calc ∏ _x ∈ S.filter (fun x => L < h x), (L + 1)
      ≤ ∏ x ∈ S.filter (fun x => L < h x), h x :=
        prod_le_prod' (fun x hx => (mem_filter.mp hx).2)
    _ = (∏ x ∈ S.filter (fun x => L < h x), h x) * 1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr
        (prod_ne_zero_iff.mpr (fun x hx => (hpos x (mem_filter.mp hx).1).ne')))

variable {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ}

open scoped Classical in
/-- Core rows. -/
noncomputable def core (A : Finset ℕ) (T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ) : Finset ℕ :=
  A.filter (fun a => GoodRow T.primeFactors z b (1/100) a)

theorem sites_at (r : SharpRecord n A M s) (d : Demand A M s (g n) T) (al : Allocation A T b)
    (pz : Prices T M s (g n) z)
    (Qbig : ∀ p ∈ T.primeFactors, 99/100 ≤ z p → M^26 < p^100)
    {t : ℕ} (tp : t.Prime) (tT : t ∣ T) (L : ℕ) (cap : (2 * n) * (L * L) ≤ M) :
    ∃ (W : Finset ℕ) (Bad : ℕ),
      (∀ p ∈ W, p.Prime ∧ p ∈ T.primeFactors ∧ 99/100 ≤ z p) ∧
      (∑ p ∈ W, ((M / (t * p * L) : ℕ) : ℝ)) ≤
        ((T.factorization t : ℕ) - 1 : ℝ) +
          5/2 * ∑ y ∈ Ioc s (s+M), max (hotCapped T.primeFactors z y - 1) 0 ∧
      ((core A T b z).filter (fun a => a.minFac ∉ W)).card ≤
        1 + (2 * (A \ core A T b z).card + 2 * deficit n + 4 + 2 * Bad) ∧
      (L + 1)^Bad ≤ M^((A \ core A T b z).card) ∧
      (1 ≤ L → Bad ≤ ∑ a ∈ A \ core A T b z, ArithmeticFunction.cardFactors (b a)) := by
  classical
  set P := T.primeFactors with hP
  set C := core A T b z with hC
  have prP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have Tpos := d.pos
  have hn := r.big
  have gle := g_le_two_mul_sub_one n (by omega)
  have ainfo : ∀ a ∈ A, 0 < a ∧ a ≤ M := fun a ha => ⟨by have := (r.bound a ha).1; omega,
    (r.bound a ha).2⟩
  have bpos : ∀ a ∈ A, b a ≠ 0 := fun a ha =>
    (Nat.pos_of_dvd_of_pos (al.divides a ha) (ainfo a ha).1).ne'
  have bM : ∀ a ∈ A, b a ≤ M := fun a ha =>
    (Nat.le_of_dvd (ainfo a ha).1 (al.divides a ha)).trans (ainfo a ha).2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P.filter (fun p => 99/100 ≤ z p) := ⟨_, rfl⟩
  have QP : Q ⊆ P := by rw [hQ]; exact filter_subset _ _
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => prP p (QP hp)
  have hQz : ∀ p ∈ Q, 99/100 ≤ z p := fun p hp => by rw [hQ] at hp; exact (mem_filter.mp hp).2
  have hQb : ∀ p ∈ Q, M^26 < p^100 := fun p hp => Qbig p (QP hp) (hQz p hp)
  have hSp : ∀ p ∈ P \ Q, p.Prime := fun p hp => prP p (mem_sdiff.mp hp).1
  -- core rows
  have coreInfo : ∀ a ∈ C, ∃ p q, p ∈ Q ∧ q ∈ Q ∧ p ≠ q ∧ a = p * q ∧ b a = a := by
    intro a ha
    rw [hC] at ha
    obtain ⟨_, p, q, hp, hq, ne, e, eb, zp, zq⟩ := mem_filter.mp ha
    refine ⟨p, q, ?_, ?_, ne, e, eb⟩
    · rw [hQ]; exact mem_filter.mpr ⟨hp, by linarith⟩
    · rw [hQ]; exact mem_filter.mpr ⟨hq, by linarith⟩
  have CA : C ⊆ A := by rw [hC]; exact filter_subset _ _
  have cardC : C.card + (A \ C).card = n := by
    rw [← r.size, card_sdiff_of_subset CA]; have := card_le_card CA; omega
  -- the cover of `T/t`
  obtain ⟨B, dd, hB, cB, hd, hp⟩ := tcover d tp tT
  have supply : T ∣ ∏ i ∈ Ioc s (s+M), i := d.divides.trans (full_supply_finset A M s r.bound)
  have cardB := tcover_card d tp tT le_rfl supply hB hd hp cB
  have Tt : 0 < T / t := Nat.div_pos (Nat.le_of_dvd Tpos tT) tp.pos
  have dpos : ∀ x ∈ B, dd x ≠ 0 := fun x hx h0 => by
    have : ∏ x ∈ B, dd x = 0 := prod_eq_zero hx h0
    omega
  have dsub : ∀ x ∈ B, (dd x).primeFactors ⊆ P := by
    intro x hx
    apply Nat.primeFactors_mono _ Tpos.ne'
    have : dd x ∣ T / t := by rw [← hp]; exact dvd_prod_of_mem dd hx
    exact this.trans (Nat.div_dvd_of_dvd tT)
  have Tsplit : T = t * (T / t) := (Nat.mul_div_cancel' tT).symm
  -- heavy occurrences
  have kapsum : ∑ x ∈ B, qcount Q (dd x) ≤ 2 * n + (A \ C).card := by
    rw [← qcount_prod Q B dd dpos, hp]
    have h1 : qcount Q (T / t) ≤ qcount Q T := by
      conv_rhs => rw [Tsplit]
      rw [qcount_mul Q tp.ne_zero Tt.ne']; omega
    have h2 : qcount Q T = ∑ a ∈ A, qcount Q (b a) := by
      rw [← al.total]; exact qcount_prod Q A b bpos
    have h3 : ∑ a ∈ A, qcount Q (b a) ≤ 2 * C.card + 3 * (A \ C).card := by
      rw [← sum_sdiff CA]
      have s1 : ∑ a ∈ C, qcount Q (b a) = 2 * C.card := by
        rw [card_eq_sum_ones, mul_sum]
        apply sum_congr rfl
        intro a ha
        obtain ⟨p, q, hp, hq, ne, e, eb⟩ := coreInfo a ha
        rw [eb, e, qcount_mul Q (hQp p hp).ne_zero (hQp q hq).ne_zero,
          qcount_prime Q (hQp p hp) hp, qcount_prime Q (hQp q hq) hq]
        norm_num
      have s2 : ∑ a ∈ A \ C, qcount Q (b a) ≤ 3 * (A \ C).card := by
        rw [card_eq_sum_ones, mul_sum]
        apply sum_le_sum
        intro a ha
        have haA := (mem_sdiff.mp ha).1
        rw [mul_one]
        exact mult_three hQp (Nat.pos_of_ne_zero (bpos a haA)) (bM a haA) hQb
      omega
    omega
  -- non-heavy loads
  obtain ⟨nq, hnq⟩ : ∃ nq : ℕ → ℕ, nq = qpart (P \ Q) := ⟨_, rfl⟩
  have nqpos : ∀ m, 0 < nq m := fun m => by rw [hnq]; exact qpart_pos _ hSp m
  have nqdiv : ∏ x ∈ B, nq (dd x) ∣ ∏ a ∈ A \ C, b a := by
    rw [hnq, ← qpart_prod _ B dd dpos, hp]
    have h1 : qpart (P \ Q) (T / t) ∣ qpart (P \ Q) T := by
      conv_rhs => rw [Tsplit]
      rw [qpart_mul _ tp.ne_zero Tt.ne']; exact dvd_mul_left _ _
    have h2 : qpart (P \ Q) T = ∏ a ∈ A \ C, qpart (P \ Q) (b a) := by
      rw [← al.total, qpart_prod _ A b bpos, ← prod_sdiff CA]
      have : ∏ a ∈ C, qpart (P \ Q) (b a) = 1 := by
        apply prod_eq_one
        intro a ha
        obtain ⟨p, q, hp, hq, _, e, eb⟩ := coreInfo a ha
        rw [eb, e]
        exact qpart_pair_out (hQp p hp) (hQp q hq) (fun h => (mem_sdiff.mp h).2 hp)
          (fun h => (mem_sdiff.mp h).2 hq)
      rw [this, mul_one]
    rw [h2] at h1
    exact h1.trans (prod_dvd_prod_of_dvd _ _ (fun a ha =>
      qpart_dvd _ (Nat.pos_of_ne_zero (bpos a (mem_sdiff.mp ha).1))))
  have prodAC : 0 < ∏ a ∈ A \ C, b a :=
    prod_pos (fun a ha => Nat.pos_of_ne_zero (bpos a (mem_sdiff.mp ha).1))
  obtain ⟨Bad, hBad⟩ : ∃ Bad, Bad = (B.filter (fun x => L < nq (dd x))).card := ⟨_, rfl⟩
  have W3a : (L + 1)^Bad ≤ M^((A \ C).card) := by
    rw [hBad]
    refine (pow_count_le B (fun x => nq (dd x)) (fun x _ => nqpos _) L).trans ?_
    refine (Nat.le_of_dvd prodAC nqdiv).trans ?_
    rw [← prod_const]
    exact prod_le_prod' (fun a ha => bM a (mem_sdiff.mp ha).1)
  have W3b : 1 ≤ L → Bad ≤ ∑ a ∈ A \ C, ArithmeticFunction.cardFactors (b a) := by
    intro L1
    rw [hBad, ← omega_prod _ _ (fun a ha => bpos a (mem_sdiff.mp ha).1)]
    refine le_trans (card_le_card ?_) (count_gt_one B (fun x => nq (dd x)) (fun x _ => nqpos _)
      prodAC nqdiv)
    intro x hx
    obtain ⟨hxB, hl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxB, by beta_reduce; omega⟩
  -- at most one small load
  have fs := few_small d tp tT supply le_rfl hB hd hp cB L (by
    have : B.card + 1 ≤ 2 * n := by omega
    exact (Nat.mul_le_mul_right _ this).trans cap)
  -- the counting of Section 12
  have sa := site_arith B (fun x => qcount Q (dd x)) (fun x => L < nq (dd x))
    (fun x => dd x ≤ L) n (A \ C).card (deficit n)
    (by
      intro x hx k0 nb
      have e := qpart_split (dpos x hx) QP (dsub x hx)
      have q1 : qpart Q (dd x) = 1 := by
        unfold qpart
        apply prod_eq_one
        intro p hp
        have : (dd x).factorization p = 0 := by
          have h := single_le_sum (f := fun p => (dd x).factorization p)
            (fun _ _ => Nat.zero_le _) hp
          simp only at h k0
          unfold qcount at k0
          omega
        rw [this, pow_zero]
      rw [q1, one_mul] at e
      rw [← e, ← hnq]
      simpa using nb)
    fs kapsum (by unfold deficit; omega)
  obtain ⟨G, hG⟩ : ∃ G, G = B.filter (fun x => qcount Q (dd x) = 1 ∧ ¬ L < nq (dd x)) :=
    ⟨_, rfl⟩
  have GB : G ⊆ B := by rw [hG]; exact filter_subset _ _
  have BG : B \ G = B.filter (fun x => ¬ (qcount Q (dd x) = 1 ∧ ¬ L < nq (dd x))) := by
    rw [hG, filter_not]
  have co := core_outside tp tT Tpos al.total hp GB Q hQp C CA Nat.minFac (by
    intro a ha
    obtain ⟨p, q, hp, hq, ne, e, eb⟩ := coreInfo a ha
    rw [eb, e]
    refine ⟨?_, Nat.minFac_dvd _⟩
    rcases pair_minFac (hQp p hp) (hQp q hq) ne with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact hp
    · rw [h1]; exact hq)
  rw [BG] at co
  beta_reduce at sa
  have fsum := forced_sum d tp tT hB hd hp cB GB P hP z (fun p hp => (pz.unit p hp).1) Q QP
    (fun p hp => by linarith [hQz p hp]) L (by
      intro x hx
      rw [hG] at hx
      obtain ⟨_, h1, h2⟩ := mem_filter.mp hx
      exact ⟨h1, by rw [← hnq]; omega⟩)
  refine ⟨Q.filter (fun p => ∃ x ∈ G, p ∣ dd x), Bad, ?_, fsum, ?_, W3a, W3b⟩
  · intro p hp
    have hpQ := (mem_filter.mp hp).1
    exact ⟨hQp p hpQ, QP hpQ, hQz p hpQ⟩
  · rw [hBad]; omega

end Eventual708

#print axioms Eventual708.sites_at

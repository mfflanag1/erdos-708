import EventualMarked
import SharpDivisor

/-!
# Eventual exact value: witnesses in the cover of `T/t` (manuscript Section 12, record-free)

For a cover `B` of `T/t` with loads `d`, and a set `Q` of heavy primes:

* `qcount Q m = Σ_{p∈Q} v_p(m)` and `qpart Q m = ∏_{p∈Q} p^{v_p(m)}`; `qpart_split`.
* `few_small` : two sites with loads `≤ L` could be merged onto a fresh multiple, so at most one
  site has load `≤ L` (needs `(|B|+1) L² ≤ M`).
* `site_arith` : the counting of Section 12 (`Σ` of `qcount` off the good sites is small).
* `core_outside` : rows whose designated prime is not witnessed are bounded by that sum.
* `forced_sum` : (18), `Σ_{p∈𝒫} ⌊M/(t p L)⌋ ≤ E_t − 1 + 5/2 Σ_I (V−1)_+`.
-/

namespace Eventual708
open Finset Erdos708.IntegralBound

def qcount (Q : Finset ℕ) (m : ℕ) : ℕ := ∑ p ∈ Q, m.factorization p
def qpart (Q : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ Q, p ^ m.factorization p

theorem qcount_prod (Q S : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ S, f x ≠ 0) :
    qcount Q (∏ x ∈ S, f x) = ∑ x ∈ S, qcount Q (f x) := by
  unfold qcount
  rw [sum_comm]
  exact sum_congr rfl (fun p _ => Nat.factorization_prod_apply h)

theorem qpart_prod (Q S : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ S, f x ≠ 0) :
    qpart Q (∏ x ∈ S, f x) = ∏ x ∈ S, qpart Q (f x) := by
  unfold qpart
  rw [prod_comm]
  apply prod_congr rfl
  intro p _
  rw [Nat.factorization_prod_apply h, prod_pow_eq_pow_sum]

theorem qpart_mul (Q : Finset ℕ) {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    qpart Q (m * k) = qpart Q m * qpart Q k := by
  unfold qpart
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [Nat.factorization_mul hm hk, Finsupp.add_apply, pow_add]

theorem qpart_pos (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (m : ℕ) : 0 < qpart Q m :=
  prod_pos (fun p hp => pow_pos (hQ p hp).pos _)

theorem qpart_dvd (Q : Finset ℕ) {m : ℕ} (hm : 0 < m) : qpart Q m ∣ m :=
  Sharp708.prod_factorization_dvd Q m hm

theorem prod_pow_superset {m : ℕ} (hm : m ≠ 0) {S : Finset ℕ} (h : m.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ m.factorization p = m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  symm
  apply prod_subset h
  intro p _ hp
  have : m.factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
  rw [this, pow_zero]

theorem qpart_split {m : ℕ} (hm : m ≠ 0) {P Q : Finset ℕ} (hQ : Q ⊆ P)
    (h : m.primeFactors ⊆ P) : qpart Q m * qpart (P \ Q) m = m := by
  unfold qpart
  rw [mul_comm, prod_sdiff hQ]
  exact prod_pow_superset hm h

theorem qcount_one {Q : Finset ℕ} {m p : ℕ} (hm : m ≠ 0) (hc : qcount Q m = 1) (hp : p ∈ Q)
    (pp : p.Prime) (pd : p ∣ m) : m.factorization p = 1 ∧ ∀ q ∈ Q, q ≠ p → m.factorization q = 0 := by
  classical
  have v1 : 1 ≤ m.factorization p := (pp.dvd_iff_one_le_factorization hm).mp pd
  unfold qcount at hc
  rw [← add_sum_erase Q _ hp] at hc
  have rest : ∑ q ∈ Q.erase p, m.factorization q = 0 := by omega
  refine ⟨by omega, fun q hq ne => ?_⟩
  exact (sum_eq_zero_iff.mp rest) q (mem_erase.mpr ⟨ne, hq⟩)

theorem qpart_of_one {Q : Finset ℕ} {m p : ℕ} (hm : m ≠ 0) (hc : qcount Q m = 1) (hp : p ∈ Q)
    (pp : p.Prime) (pd : p ∣ m) : qpart Q m = p := by
  obtain ⟨v1, v0⟩ := qcount_one hm hc hp pp pd
  unfold qpart
  rw [prod_eq_single p (fun q hq ne => by rw [v0 q hq ne, pow_zero])
    (fun h => absurd hp h), v1, pow_one]

theorem qcount_unique {Q : Finset ℕ} {m p p' : ℕ} (hm : m ≠ 0) (hc : qcount Q m = 1)
    (hp : p ∈ Q) (pp : p.Prime) (pd : p ∣ m) (hp' : p' ∈ Q) (pp' : p'.Prime) (pd' : p' ∣ m) :
    p' = p := by
  by_contra ne
  have := (qcount_one hm hc hp pp pd).2 p' hp' ne
  have := (pp'.dvd_iff_one_le_factorization hm).mp pd'
  omega

/-- At most one site of a cover of `T/t` carries a load at most `L`. -/
theorem few_small {A : Finset ℕ} {M s k T t : ℕ} (D : Root.Demand A M s k T) (tp : t.Prime)
    (tT : t ∣ T) (supply : T ∣ ∏ i ∈ Ioc s (s+M), i) {N : ℕ} (hkN : k ≤ N)
    {B : Finset ℕ} {d : ℕ → ℕ} (hB : B ⊆ Ioc s (s+M)) (hd : ∀ x ∈ B, d x ∣ x)
    (hp : ∏ x ∈ B, d x = T / t) (cB : B.card < k) (L : ℕ)
    (cap : (B.card + 1) * (L * L) ≤ M) :
    (B.filter (fun x => d x ≤ L)).card ≤ 1 := by
  classical
  by_contra! h
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h
  obtain ⟨hxB, dxL⟩ := mem_filter.mp hx
  obtain ⟨hyB, dyL⟩ := mem_filter.mp hy
  have Tt : 0 < T / t := Nat.div_pos (Nat.le_of_dvd D.pos tT) tp.pos
  have dpos : ∀ w ∈ B, 0 < d w := by
    intro w hw
    rcases Nat.eq_zero_or_pos (d w) with h0 | h0
    · have : ∏ x ∈ B, d x = 0 := prod_eq_zero hw h0
      omega
    · exact h0
  have dxy : d x * d y ≤ L * L := Nat.mul_le_mul dxL dyL
  obtain ⟨z, hzI, dz, hzB⟩ := fresh_multiple M s (B.card + 1) (d x * d y) B
    (Nat.mul_pos (dpos x hxB) (dpos y hyB)) ((Nat.mul_le_mul_left _ dxy).trans cap)
    (by omega)
  have hyx : y ∈ B.erase x := mem_erase.mpr ⟨fun e => hxy e.symm, hyB⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (B.erase x).erase y := ⟨_, rfl⟩
  have hzR : z ∉ R := fun h => hzB (by rw [hR] at h; exact mem_of_mem_erase (mem_of_mem_erase h))
  have RB : R ⊆ B := by rw [hR]; exact (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨d', hd'⟩ : ∃ d' : ℕ → ℕ, d' = Function.update d z (d x * d y) := ⟨_, rfl⟩
  have d'z : d' z = d x * d y := by rw [hd']; simp
  have d'o : ∀ w, w ≠ z → d' w = d w := fun w ne => by rw [hd']; simp [ne]
  have cR : R.card + 2 = B.card := by
    rw [hR, card_erase_of_mem hyx, card_erase_of_mem hxB]
    have := card_pos.mpr ⟨x, hxB⟩
    have : 1 < B.card := by
      have := card_le_card (filter_subset (fun x => d x ≤ L) B); omega
    omega
  have prodB : ∏ w ∈ B, d w = d x * d y * ∏ w ∈ R, d w := by
    rw [hR, mul_assoc, mul_prod_erase (B.erase x) d hyx, mul_prod_erase B d hxB]
  have prodR : ∏ w ∈ R, d' w = ∏ w ∈ R, d w :=
    prod_congr rfl (fun w hw => d'o w (fun e => hzR (e ▸ hw)))
  have cov := tcover_card D tp tT hkN supply (B := insert z R) (d := d')
    (insert_subset hzI (RB.trans hB))
    (by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · rw [d'z]; exact dz
      · rw [d'o w (fun e => hzR (e ▸ hw))]; exact hd w (RB hw))
    (by rw [prod_insert hzR, d'z, prodR, ← prodB, hp])
    (by rw [card_insert_of_notMem hzR]; omega)
  rw [card_insert_of_notMem hzR] at cov
  omega

/-- The counting of Section 12. -/
theorem site_arith (B : Finset ℕ) (kap : ℕ → ℕ) (bad small : ℕ → Prop) [DecidablePred bad]
    [DecidablePred small] (n c Δ : ℕ)
    (zero : ∀ x ∈ B, kap x = 0 → ¬ bad x → small x)
    (fs : (B.filter small).card ≤ 1)
    (sum : ∑ x ∈ B, kap x ≤ 2 * n + c) (card : 2 * n ≤ B.card + Δ + 1) :
    ∑ x ∈ B.filter (fun x => ¬ (kap x = 1 ∧ ¬ bad x)), kap x ≤
      2 * c + 2 * Δ + 4 + 2 * (B.filter bad).card := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = B.filter (fun x => kap x = 1 ∧ ¬ bad x) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B.filter (fun x => ¬ (kap x = 1 ∧ ¬ bad x)) := ⟨_, rfl⟩
  rw [← hY]
  have split : ∑ x ∈ G, kap x + ∑ x ∈ Y, kap x = ∑ x ∈ B, kap x := by
    rw [hG, hY]; exact sum_filter_add_sum_filter_not _ _ _
  have cardsplit : G.card + Y.card = B.card := by
    rw [hG, hY]; exact card_filter_add_card_filter_not _
  have sG : ∑ x ∈ G, kap x = G.card := by
    rw [card_eq_sum_ones]; apply sum_congr rfl
    intro x hx; rw [hG] at hx; exact (mem_filter.mp hx).2.1
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = Y.filter (fun x => kap x ≤ 1) := ⟨_, rfl⟩
  have lower : 2 * Y.card ≤ ∑ x ∈ Y, kap x + 2 * Y0.card := by
    have : ∑ x ∈ Y, 2 ≤ ∑ x ∈ Y, (kap x + 2 * (if kap x ≤ 1 then 1 else 0)) := by
      apply sum_le_sum; intro x _; split_ifs <;> omega
    rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, smul_eq_mul] at this
    rw [hY0]; simpa [mul_comm] using this
  have Y0sub : Y0 ⊆ B.filter bad ∪ B.filter small := by
    intro x hx
    rw [hY0, hY] at hx
    obtain ⟨⟨hxB, hn⟩, hk⟩ := mem_filter.mp hx |>.imp_left mem_filter.mp
    by_cases hb : bad x
    · exact mem_union_left _ (mem_filter.mpr ⟨hxB, hb⟩)
    · have k0 : kap x = 0 := by
        by_contra k0; exact hn ⟨by omega, hb⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hxB, zero x hxB k0 hb⟩)
  have cY0 : Y0.card ≤ (B.filter bad).card + 1 :=
    (card_le_card Y0sub).trans ((card_union_le _ _).trans (by omega))
  omega

/-- Rows whose designated prime is not witnessed at a good site. -/
theorem core_outside {T t : ℕ} (tp : t.Prime) (tT : t ∣ T) (Tpos : 0 < T)
    {A : Finset ℕ} {b : ℕ → ℕ} (hb : ∏ a ∈ A, b a = T)
    {B G : Finset ℕ} {d : ℕ → ℕ} (hd : ∏ x ∈ B, d x = T / t) (GB : G ⊆ B)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (C : Finset ℕ) (CA : C ⊆ A) (sp : ℕ → ℕ)
    (hsp : ∀ a ∈ C, sp a ∈ Q ∧ sp a ∣ b a) :
    (C.filter (fun a => sp a ∉ Q.filter (fun p => ∃ x ∈ G, p ∣ d x))).card ≤
      1 + ∑ x ∈ B \ G, qcount Q (d x) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W, W = Q.filter (fun p => ∃ x ∈ G, p ∣ d x) := ⟨_, rfl⟩
  rw [← hW]
  have bpos : ∀ a ∈ A, b a ≠ 0 := fun a ha h0 => by
    have : ∏ a ∈ A, b a = 0 := prod_eq_zero ha h0
    omega
  have Tt : 0 < T / t := Nat.div_pos (Nat.le_of_dvd Tpos tT) tp.pos
  have dpos : ∀ x ∈ B, d x ≠ 0 := fun x hx h0 => by
    have : ∏ x ∈ B, d x = 0 := prod_eq_zero hx h0
    omega
  have maps : ∀ a ∈ C.filter (fun a => sp a ∉ W), sp a ∈ Q \ W := by
    intro a ha
    obtain ⟨haC, hn⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨(hsp a haC).1, hn⟩
  rw [card_eq_sum_card_fiberwise maps]
  -- each fiber is bounded by the valuation of `T`
  have fiber : ∀ p ∈ Q \ W, ((C.filter (fun a => sp a ∉ W)).filter (fun a => sp a = p)).card ≤
      T.factorization p := by
    intro p hp
    have pp := hQ p (mem_sdiff.mp hp).1
    rw [← hb, Nat.factorization_prod_apply bpos]
    calc ((C.filter (fun a => sp a ∉ W)).filter (fun a => sp a = p)).card
        = ∑ a ∈ (C.filter (fun a => sp a ∉ W)).filter (fun a => sp a = p), 1 := card_eq_sum_ones _
      _ ≤ ∑ a ∈ (C.filter (fun a => sp a ∉ W)).filter (fun a => sp a = p), (b a).factorization p := by
          apply sum_le_sum
          intro a ha
          obtain ⟨ha1, e⟩ := mem_filter.mp ha
          have haC := (mem_filter.mp ha1).1
          have := (hsp a haC).2
          rw [e] at this
          exact (pp.dvd_iff_one_le_factorization (bpos a (CA haC))).mp this
      _ ≤ ∑ a ∈ A, (b a).factorization p :=
          sum_le_sum_of_subset_of_nonneg
            (fun a ha => CA (mem_filter.mp (mem_filter.mp ha).1).1) (fun _ _ _ => Nat.zero_le _)
  have Tsplit : ∀ p, T.factorization p = (T/t).factorization p + t.factorization p := by
    intro p
    rw [← Finsupp.add_apply, ← Nat.factorization_mul Tt.ne' tp.ne_zero, Nat.div_mul_cancel tT]
  have tsum : ∑ p ∈ Q \ W, t.factorization p ≤ 1 := by
    rw [tp.factorization]
    simp only [Finsupp.single_apply]
    rw [sum_ite_eq]
    split_ifs <;> omega
  have dsum : ∑ p ∈ Q \ W, (T/t).factorization p ≤ ∑ x ∈ B \ G, qcount Q (d x) := by
    rw [← hd]
    simp only [Nat.factorization_prod_apply dpos]
    rw [sum_comm]
    rw [← sum_sdiff GB]
    have zeroG : ∑ x ∈ G, ∑ p ∈ Q \ W, (d x).factorization p = 0 := by
      apply sum_eq_zero
      intro x hx
      apply sum_eq_zero
      intro p hp
      obtain ⟨hpQ, hpW⟩ := mem_sdiff.mp hp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro dv
      exact hpW (hW ▸ mem_filter.mpr ⟨hpQ, x, hx, dv⟩)
    rw [zeroG, add_zero]
    apply sum_le_sum
    intro x _
    unfold qcount
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  calc ∑ p ∈ Q \ W, ((C.filter (fun a => sp a ∉ W)).filter (fun a => sp a = p)).card
      ≤ ∑ p ∈ Q \ W, T.factorization p := sum_le_sum fiber
    _ = ∑ p ∈ Q \ W, (T/t).factorization p + ∑ p ∈ Q \ W, t.factorization p := by
        rw [← sum_add_distrib]; exact sum_congr rfl (fun p _ => Tsplit p)
    _ ≤ 1 + ∑ x ∈ B \ G, qcount Q (d x) := by omega

/-- (18) in the form used at the end: forced multiples over witnessed primes. -/
theorem forced_sum {A : Finset ℕ} {M s k T t : ℕ} (D : Root.Demand A M s k T) (tp : t.Prime)
    (tT : t ∣ T) {B G : Finset ℕ} {d : ℕ → ℕ} (hB : B ⊆ Ioc s (s+M)) (hd : ∀ x ∈ B, d x ∣ x)
    (hp : ∏ x ∈ B, d x = T / t) (cB : B.card < k) (GB : G ⊆ B)
    (P : Finset ℕ) (hP : P = T.primeFactors) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p)
    (Q : Finset ℕ) (QP : Q ⊆ P) (hQz : ∀ p ∈ Q, 9/10 ≤ z p) (L : ℕ)
    (hG : ∀ x ∈ G, qcount Q (d x) = 1 ∧ qpart (P \ Q) (d x) ≤ L) :
    (∑ p ∈ Q.filter (fun p => ∃ x ∈ G, p ∣ d x), ((M / (t * p * L) : ℕ) : ℝ)) ≤
      ((T.factorization t : ℕ) - 1 : ℝ) +
        5/2 * ∑ y ∈ Ioc s (s+M), max (hotCapped P z y - 1) 0 := by
  classical
  obtain ⟨W, hW⟩ : ∃ W, W = Q.filter (fun p => ∃ x ∈ G, p ∣ d x) := ⟨_, rfl⟩
  rw [← hW]
  have Tpos := D.pos
  have Tt : 0 < T / t := Nat.div_pos (Nat.le_of_dvd Tpos tT) tp.pos
  have dpos : ∀ x ∈ B, d x ≠ 0 := fun x hx h0 => by
    have : ∏ x ∈ B, d x = 0 := prod_eq_zero hx h0
    omega
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => by
    have := QP hp; rw [hP] at this; exact (Nat.mem_primeFactors.mp this).1
  have dsub : ∀ x ∈ B, (d x).primeFactors ⊆ P := by
    intro x hx
    rw [hP]
    apply Nat.primeFactors_mono _ Tpos.ne'
    have : d x ∣ T / t := by rw [← hp]; exact dvd_prod_of_mem d hx
    exact this.trans (Nat.div_dvd_of_dvd tT)
  have ex : ∀ p ∈ W, ∃ x, x ∈ G ∧ p ∣ d x := by
    intro p hp; rw [hW] at hp
    obtain ⟨x, hx, dv⟩ := (mem_filter.mp hp).2
    exact ⟨x, hx, dv⟩
  choose! wit hwit using ex
  have WQ : ∀ p ∈ W, p ∈ Q := fun p hp => by rw [hW] at hp; exact (mem_filter.mp hp).1
  have injW : Set.InjOn wit W := by
    intro p hp p' hp' e
    obtain ⟨hx, dv⟩ := hwit p hp
    obtain ⟨hx', dv'⟩ := hwit p' hp'
    rw [← e] at dv'
    exact (qcount_unique (dpos _ (GB hx)) (hG _ hx).1 (WQ p hp) (hQ p (WQ p hp)) dv
      (WQ p' hp') (hQ p' (WQ p' hp')) dv').symm
  have dle : ∀ p ∈ W, d (wit p) ≤ p * L := by
    intro p hp
    obtain ⟨hx, dv⟩ := hwit p hp
    have sp := qpart_split (dpos _ (GB hx)) QP (dsub _ (GB hx))
    rw [qpart_of_one (dpos _ (GB hx)) (hG _ hx).1 (WQ p hp) (hQ p (WQ p hp)) dv] at sp
    rw [← sp]
    exact Nat.mul_le_mul_left p (hG _ hx).2
  obtain ⟨X, hX⟩ : ∃ X, X = W.image wit := ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ pr : ℕ → ℕ, pr = Function.invFunOn wit (W : Set ℕ) := ⟨_, rfl⟩
  have prX : ∀ x ∈ X, pr x ∈ W ∧ wit (pr x) = x := by
    intro x hx
    rw [hX] at hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have mem : wit p ∈ wit '' (W : Set ℕ) := ⟨p, hp, rfl⟩
    rw [hpr]
    exact ⟨Function.invFunOn_mem mem, Function.invFunOn_eq mem⟩
  have rep : ∀ x ∈ B, ∀ y ∈ Ioc s (s+M), t * d x ∣ y → y ∈ B :=
    fun x hx y hy hdy => (tcover_replace D tT hB hd hp cB hx hy hdy).1
  have dB : T / t ∣ ∏ x ∈ B, x := by
    rw [← hp]; exact prod_dvd_prod_of_dvd _ _ hd
  have tsites := tcover_tsites D tp tT hB dB cB
  have wc := witness_count (s := s) (M := M) (t := t) (B := B) (d := d) P z hz rep tsites X
    (by intro x hx; rw [hX] at hx; obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        exact GB (hwit p hp).1)
    pr
    (by
      intro x hx x' hx' e
      rw [← (prX x hx).2, ← (prX x' hx').2, e])
    (by
      intro x hx
      obtain ⟨hpW, e⟩ := prX x hx
      have hpQ := WQ _ hpW
      refine ⟨QP hpQ, hQ _ hpQ, ?_, hQz _ hpQ⟩
      have := (hwit _ hpW).2
      rwa [e] at this)
  rw [hX, sum_image (fun p hp p' hp' e => injW hp hp' e)] at wc
  refine le_trans ?_ wc
  apply sum_le_sum
  intro p hp
  have tdpos : 0 < t * d (wit p) := Nat.mul_pos tp.pos (Nat.pos_of_ne_zero (dpos _ (GB (hwit p hp).1)))
  have m1 := multiples_ge M s (t * d (wit p)) tdpos
  have m2 : M / (t * p * L) ≤ M / (t * d (wit p)) :=
    Nat.div_le_div_left (by rw [mul_assoc]; exact Nat.mul_le_mul_left t (dle p hp)) tdpos
  exact_mod_cast m2.trans m1

end Eventual708

#print axioms Eventual708.few_small
#print axioms Eventual708.site_arith
#print axioms Eventual708.core_outside
#print axioms Eventual708.forced_sum

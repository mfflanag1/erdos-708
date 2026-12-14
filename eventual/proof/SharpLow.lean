import SharpLowA

/-!
# Section 8, first claim: few rows have `V(a) < 1.95`

`lowRows A P z` = rows with `V(a) < 1.95` and `W(a) ≥ 1.98`. Each has a unique capped
prime `p`, `j = v_p(a) ≥ 2`, `j z_p ≥ 1.03`, cofactor `a/p^j ≤ Y` by (9), and `H(a) ≥ 0.03`.

* `pure_rows`  : pure powers `a = p^j` — at most `(10/3)·remainder·log₂ M` (Paliy's
  `consecutive`).
* `SharpRecord.rest_rows` : the other rows are assigned to a prime `q ≤ Y` or unassigned;
  `0.03·#rows ≤ Y + E` by the full ledger.
* `SharpRecord.low_rows_count` : `#lowRows ≤ (10/3)·E·log₂ M + (100/3)(Y + E)`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

variable {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

/-- The rows with `V(a) < 1.95` and `W(a) ≥ 1.98`. -/
def lowRows (A : Finset ℕ) (P : Finset ℕ) (z : ℕ → ℝ) : Finset ℕ :=
  A.filter (fun a => hotCapped P z a < 39/20 ∧ 99/50 ≤ mass P z a)

theorem pure_rows (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) (pr : ∀ p ∈ P, p.Prime)
    (hi : ∀ p ∈ P, z p ≤ 1) (Rα : Finset ℕ) (cp : ℕ → ℕ)
    (h : ∀ a ∈ Rα, cp a ∈ P ∧ a = cp a ^ a.factorization (cp a) ∧ a ≤ M ∧
      99/50 ≤ mass P z a) :
    (Rα.card : ℝ) ≤ 10/3 * remainder P z M * (Nat.log 2 M) := by
  obtain ⟨Bases, hBases⟩ : ∃ Bases, Bases =
    P.filter (fun p => 3/10 ≤ pure p M (z p) - (1 - z p)) := ⟨_, rfl⟩
  have hB : (3/10 : ℝ) * Bases.card ≤ remainder P z M := by
    unfold remainder
    calc (3/10 : ℝ) * Bases.card = ∑ _p ∈ Bases, (3/10 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ Bases, max (pure p M (z p) - (1 - z p)) 0 :=
          sum_le_sum (fun p hp => by
            rw [hBases] at hp; exact le_max_of_le_left (mem_filter.mp hp).2)
      _ ≤ ∑ p ∈ P, max (pure p M (z p) - (1 - z p)) 0 :=
          sum_le_sum_of_subset_of_nonneg (by rw [hBases]; exact filter_subset _ _)
            (fun _ _ _ => le_max_right _ _)
  have inj : Set.InjOn (fun a => (cp a, a.factorization (cp a))) (Rα : Set ℕ) := by
    intro a ha a' ha' e
    have e1 : cp a = cp a' := congrArg Prod.fst e
    have e2 : a.factorization (cp a) = a'.factorization (cp a') := congrArg Prod.snd e
    calc a = cp a ^ a.factorization (cp a) := (h a (mem_coe.mp ha)).2.1
      _ = cp a' ^ a'.factorization (cp a') := by rw [e2, e1]
      _ = a' := (h a' (mem_coe.mp ha')).2.1.symm
  have maps : Rα.image (fun a => (cp a, a.factorization (cp a))) ⊆
      Bases ×ˢ Icc 1 (Nat.log 2 M) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨cP, eq, aM, hW⟩ := h a ha
    have pp := pr _ cP
    have mj : mass P z (cp a ^ a.factorization (cp a)) =
        z (cp a) * (a.factorization (cp a) : ℝ) := mass_prime_pow P z _ _ pp cP
    rw [← eq] at mj
    have zj : 33/20 < z (cp a) * (a.factorization (cp a) : ℝ) := by rw [← mj]; linarith
    have fit : cp a ^ a.factorization (cp a) ≤ M := by rw [← eq]; exact aM
    have con := consecutive (cp a) M (a.factorization (cp a)) (z (cp a)) pp (hi _ cP) fit zj
    have j1 : 1 ≤ a.factorization (cp a) := by
      by_contra hc
      have h0 : a.factorization (cp a) = 0 := by omega
      rw [h0] at zj; norm_num at zj
    have jl : a.factorization (cp a) ≤ Nat.log 2 M :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left pp.two_le _).trans fit)
    rw [hBases]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨cP, con⟩, mem_Icc.mpr ⟨j1, jl⟩⟩
  have card : Rα.card ≤ Bases.card * Nat.log 2 M := by
    calc Rα.card = (Rα.image (fun a => (cp a, a.factorization (cp a)))).card :=
          (card_image_of_injOn inj).symm
      _ ≤ (Bases ×ˢ Icc 1 (Nat.log 2 M)).card := card_le_card maps
      _ = Bases.card * Nat.log 2 M := by rw [card_product, Nat.card_Icc]; simp
  have cardR : (Rα.card : ℝ) ≤ Bases.card * (Nat.log 2 M : ℝ) := by exact_mod_cast card
  have l0 : (0:ℝ) ≤ (Nat.log 2 M : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hB l0]

theorem SharpRecord.rest_rows (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (big : 2401 ≤ M)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (Y : ℕ) (Rr : Finset ℕ) (cp : ℕ → ℕ)
    (h : ∀ a ∈ Rr, cp a ∈ T.primeFactors ∧ 2 ≤ a.factorization (cp a) ∧ 0 < a ∧ a ≤ M ∧
      a ≠ cp a ^ a.factorization (cp a) ∧ a / cp a ^ a.factorization (cp a) ≤ Y ∧
      3/100 ≤ loss T.primeFactors z a) :
    (3/100 : ℝ) * Rr.card ≤ Y + errorSize n M T := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast posD
  have pr : ∀ p ∈ T.primeFactors, p.Prime := fun _ hp => (Nat.mem_primeFactors.mp hp).1
  have up : ∀ p ∈ T.primeFactors, (u p:ℤ) ≤ D := by
    intro p hp
    have a : (u p:ℝ) ≤ D := by
      rw [← scaleD p hp]; exact mul_le_of_le_one_right dp.le (pz.unit p hp).2
    exact_mod_cast a
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun a => a / cp a ^ a.factorization (cp a) := ⟨_, rfl⟩
  have mdef : ∀ a, m a = a / cp a ^ a.factorization (cp a) := fun a => by rw [hm]
  -- structure of a row
  have shape : ∀ a ∈ Rr, a = cp a ^ a.factorization (cp a) * m a ∧ ¬ cp a ∣ m a := by
    intro a ha
    obtain ⟨cP, _, apos, _⟩ := h a ha
    rw [mdef]
    exact ⟨(Nat.mul_div_cancel' (Nat.ordProj_dvd a (cp a))).symm,
      Nat.not_dvd_ordCompl (pr _ cP) apos.ne'⟩
  -- unassigned rows
  have un : ∀ x ∈ Rr.filter (fun a => m a ∉ T.primeFactors), ∀ q ∈ T.primeFactors,
      ∀ p ∈ T.primeFactors, ∀ j : ℕ, 2 ≤ j → x ≠ stockIndex q p j := by
    intro x hx q' hq' p' hp' j' hj' e
    obtain ⟨xR, xn⟩ := mem_filter.mp hx
    obtain ⟨cP, v2, xpos, _, ne, _⟩ := h x xR
    rcases assigned_shape x (cp x) q' p' j' (pr _ hq') (pr _ hp') hj' v2 e with e1 | ⟨_, e2⟩
    · exact ne e1
    · apply xn
      rw [mdef, Nat.div_eq_of_eq_mul_right (pow_pos (pr _ cP).pos _) e2]
      exact hq'
  have sub : Rr.filter (fun a => m a ∉ T.primeFactors) ⊆ Ioc 0 M := fun x hx => by
    obtain ⟨_, _, xpos, xM, _⟩ := h x (mem_filter.mp hx).1
    exact mem_Ioc.mpr ⟨xpos, xM⟩
  have lg := r.ledger d al pz mg big posD scaleD _ sub un
  -- assigned rows
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = T.primeFactors.filter (fun q => q ≤ Y) := ⟨_, rfl⟩
  have idx : ∀ a ∈ Rr.filter (fun a => m a ∈ T.primeFactors),
      stockIndex (m a) (cp a) (a.factorization (cp a)) = a := by
    intro a ha
    obtain ⟨aR, _⟩ := mem_filter.mp ha
    obtain ⟨eq, nd⟩ := shape a aR
    unfold stockIndex
    rw [if_neg (fun e => nd (by rw [← e])), ← eq]
  have mQ : ∀ a ∈ Rr.filter (fun a => m a ∈ T.primeFactors), m a ∈ Q := by
    intro a ha
    obtain ⟨aR, mP⟩ := mem_filter.mp ha
    obtain ⟨_, _, _, _, _, mY, _⟩ := h a aR
    rw [hQ]
    exact mem_filter.mpr ⟨mP, by rw [mdef]; exact mY⟩
  have intB : ∑ a ∈ Rr.filter (fun a => m a ∈ T.primeFactors),
      priceGap D T.primeFactors.toList u a ≤
      ∑ q ∈ Q, stockSum M D T.primeFactors.toList u q := by
    rw [← sum_fiberwise_of_maps_to mQ]
    apply sum_le_sum
    intro q hq
    have qP : q ∈ T.primeFactors := by rw [hQ] at hq; exact (mem_filter.mp hq).1
    have fib : ∀ a ∈ (Rr.filter (fun a => m a ∈ T.primeFactors)).filter (fun a => m a = q),
        a ∈ Rr ∧ m a = q ∧ stockIndex q (cp a) (a.factorization (cp a)) = a := by
      intro a ha
      obtain ⟨aB, mq⟩ := mem_filter.mp ha
      have := idx a aB
      rw [mq] at this
      exact ⟨(mem_filter.mp aB).1, mq, this⟩
    have inj : Set.InjOn (fun a => (cp a, a.factorization (cp a)))
        (((Rr.filter (fun a => m a ∈ T.primeFactors)).filter (fun a => m a = q) :
          Finset ℕ) : Set ℕ) := by
      intro a ha a' ha' e
      have e1 : cp a = cp a' := congrArg Prod.fst e
      have e2 : a.factorization (cp a) = a'.factorization (cp a') := congrArg Prod.snd e
      calc a = stockIndex q (cp a) (a.factorization (cp a)) := (fib a (mem_coe.mp ha)).2.2.symm
        _ = stockIndex q (cp a') (a'.factorization (cp a')) := by rw [e2, e1]
        _ = a' := (fib a' (mem_coe.mp ha')).2.2
    calc ∑ a ∈ (Rr.filter (fun a => m a ∈ T.primeFactors)).filter (fun a => m a = q),
          priceGap D T.primeFactors.toList u a
        = ∑ a ∈ (Rr.filter (fun a => m a ∈ T.primeFactors)).filter (fun a => m a = q),
            priceGap D T.primeFactors.toList u
              (stockIndex q (cp a) (a.factorization (cp a))) :=
          sum_congr rfl (fun a ha => by rw [(fib a ha).2.2])
      _ = ∑ x ∈ ((Rr.filter (fun a => m a ∈ T.primeFactors)).filter
            (fun a => m a = q)).image (fun a => (cp a, a.factorization (cp a))),
            priceGap D T.primeFactors.toList u (stockIndex q x.1 x.2) :=
          (sum_image (f := fun x : ℕ × ℕ =>
            priceGap D T.primeFactors.toList u (stockIndex q x.1 x.2)) inj).symm
      _ ≤ stockSum M D T.primeFactors.toList u q := by
          apply stockSum_ge T.primeFactors M D u posD pr up q qP
          intro x hx
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
          obtain ⟨aR, _, ix⟩ := fib a ha
          obtain ⟨cP, v2, _, aM, _⟩ := h a aR
          exact ⟨cP, v2, by rw [ix]; exact aM⟩
  have realB : ∑ a ∈ Rr.filter (fun a => m a ∈ T.primeFactors), loss T.primeFactors z a ≤
      (Y:ℝ) + ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q := by
    have a1 := (Int.cast_le (R := ℝ)).mpr intB
    simp only [Int.cast_sum, priceGap_cast T.primeFactors z D u posD scaleD] at a1
    rw [← mul_sum] at a1
    have a2 : ∀ q ∈ Q, (stockSum M D T.primeFactors.toList u q : ℝ) ≤
        D * (1 + surplus T.primeFactors M D u q) := by
      intro q _
      unfold surplus
      rw [mul_add, mul_one, mul_div_cancel₀ _ dp.ne']
      have := le_max_left ((stockSum M D T.primeFactors.toList u q : ℝ) - ((D:ℝ) - u q)) 0
      have u0 : (0:ℝ) ≤ u q := Nat.cast_nonneg _
      linarith
    have a3 := sum_le_sum a2
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at a3
    have a4 : (Q.card : ℝ) ≤ Y := by
      have : Q.card ≤ (Ioc 0 Y).card := card_le_card (fun q hq => by
        rw [hQ] at hq
        obtain ⟨qP, qY⟩ := mem_filter.mp hq
        exact mem_Ioc.mpr ⟨(pr q qP).pos, qY⟩)
      rw [Nat.card_Ioc, Nat.sub_zero] at this
      exact_mod_cast this
    have a5 : ∑ q ∈ Q, surplus T.primeFactors M D u q ≤
        ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q :=
      sum_le_sum_of_subset_of_nonneg (by rw [hQ]; exact filter_subset _ _)
        (fun q _ _ => surplus_nonneg _ _ _ _ posD q)
    have a6 := a1.trans a3
    have a7 := le_of_mul_le_mul_left a6 dp
    linarith
  -- total
  have lower : (3/100 : ℝ) * Rr.card ≤ ∑ a ∈ Rr, loss T.primeFactors z a := by
    calc (3/100 : ℝ) * Rr.card = ∑ _a ∈ Rr, (3/100 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ Rr, loss T.primeFactors z a := sum_le_sum (fun a ha => (h a ha).2.2.2.2.2.2)
  have splitR := sum_filter_add_sum_filter_not Rr (fun a => m a ∈ T.primeFactors)
    (fun a => loss T.primeFactors z a)
  linarith

/-- **Count of the rows with `V(a) < 1.95`, `W(a) ≥ 1.98`.** -/
theorem SharpRecord.low_rows_count (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (big : 2401 ≤ M)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (Y : ℕ) (width : ∀ p ∈ T.primeFactors, ∀ j : ℕ, 51/50 < z p * j → M / p^j ≤ Y) :
    ((lowRows A T.primeFactors z).card : ℝ) ≤
      10/3 * errorSize n M T * (Nat.log 2 M) + 100/3 * (Y + errorSize n M T) := by
  have pr : ∀ p ∈ T.primeFactors, p.Prime := fun _ hp => (Nat.mem_primeFactors.mp hp).1
  have hi := fun q h => (pz.unit q h).2
  have key : ∀ a, a ∈ lowRows A T.primeFactors z → ∃ p, p ∈ T.primeFactors ∧
      103/100 ≤ z p * (a.factorization p : ℝ) ∧ 3/100 ≤ loss T.primeFactors z a :=
    fun a ha => capped_prime T.primeFactors z (fun p hp => (pz.unit p hp).1) a
      (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
  choose! cp hcp using key
  have rowA : ∀ a ∈ lowRows A T.primeFactors z, 2 ≤ a ∧ a ≤ M := fun a ha =>
    r.bound a (mem_filter.mp ha).1
  have v2 : ∀ a ∈ lowRows A T.primeFactors z, 2 ≤ a.factorization (cp a) := by
    intro a ha
    obtain ⟨cP, zj, _⟩ := hcp a ha
    by_contra hc
    have le1 : (a.factorization (cp a) : ℝ) ≤ 1 := by
      have : a.factorization (cp a) ≤ 1 := by omega
      exact_mod_cast this
    have z1 := hi _ cP
    have z0 := (pz.unit _ cP).1
    nlinarith
  have e := r.remainders d al pz mg big posD scaleD
  have hα := pure_rows T.primeFactors z M pr hi
    ((lowRows A T.primeFactors z).filter (fun a => a = cp a ^ a.factorization (cp a))) cp
    (fun a ha => by
      obtain ⟨aR, eq⟩ := mem_filter.mp ha
      exact ⟨(hcp a aR).1, eq, (rowA a aR).2, (mem_filter.mp aR).2.2⟩)
  have hr := r.rest_rows d al pz mg big posD scaleD Y
    ((lowRows A T.primeFactors z).filter (fun a => ¬ a = cp a ^ a.factorization (cp a))) cp
    (fun a ha => by
      obtain ⟨aR, ne⟩ := mem_filter.mp ha
      obtain ⟨cP, zj, ls⟩ := hcp a aR
      obtain ⟨a2, aM⟩ := rowA a aR
      refine ⟨cP, v2 a aR, by omega, aM, ne, ?_, ls⟩
      exact (Nat.div_le_div_right aM).trans (width _ cP _ (by linarith)))
  have cardS := card_filter_add_card_filter_not (s := lowRows A T.primeFactors z)
    (fun a => a = cp a ^ a.factorization (cp a))
  have cardR : ((lowRows A T.primeFactors z).card : ℝ) =
      (((lowRows A T.primeFactors z).filter
        (fun a => a = cp a ^ a.factorization (cp a))).card : ℝ) +
      (((lowRows A T.primeFactors z).filter
        (fun a => ¬ a = cp a ^ a.factorization (cp a))).card : ℝ) := by
    exact_mod_cast cardS.symm
  have l0 : (0:ℝ) ≤ (Nat.log 2 M : ℝ) := Nat.cast_nonneg _
  have rem0 : 0 ≤ remainder T.primeFactors z M := sum_nonneg fun _ _ => le_max_right _ _
  have h3 : 10/3 * remainder T.primeFactors z M * (Nat.log 2 M : ℝ) ≤
      10/3 * errorSize n M T * (Nat.log 2 M : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e.2.2.1 (by norm_num)) l0
  rw [cardR]
  linarith

/-- Real arithmetic for `sharp_low_rows`. -/
theorem low_arith (ε n t w E Y L c0 c2 H C3 : ℝ) (hε : 0 < ε)
    (hE : E ≤ c0 * t) (E0 : 0 ≤ E) (hY : Y ≤ H + 540000 * c2 * t) (hL : L ≤ 5 * w)
    (L0 : 0 ≤ L) (t1 : 1 ≤ t) (w1 : 1 ≤ w) (c00 : 0 ≤ c0) (c20 : 0 ≤ c2)
    (hC : C3 * w ≤ t) (tt : t * t ≤ n)
    (hC3 : 4 * (17 * c0 + 34 * (540000 * c2 + c0)) ≤ C3 * ε) (hN : 136 * H ≤ ε * n) :
    10/3 * E * L + 100/3 * (Y + E) ≤ ε / 2 * n := by
  have tw0 : 0 ≤ t * w := by nlinarith
  have p2 : C3 * (t * w) ≤ n := by nlinarith
  have p3 : 4 * (17 * c0 + 34 * (540000 * c2 + c0)) * (t * w) ≤ ε * n := by
    have a := mul_le_mul_of_nonneg_right hC3 tw0
    have b := mul_le_mul_of_nonneg_left p2 hε.le
    nlinarith
  have p4 : E * L ≤ (c0 * t) * (5 * w) :=
    mul_le_mul hE hL L0 (by nlinarith)
  have p5 : t ≤ t * w := by nlinarith
  have p6 : c0 * t ≤ c0 * (t * w) := mul_le_mul_of_nonneg_left p5 c00
  have p7 : c2 * t ≤ c2 * (t * w) := mul_le_mul_of_nonneg_left p5 c20
  nlinarith

/-- **Section 8, first claim**: only `o(n)` source rows have `V(a) < 1.95`. -/
theorem sharp_low_rows (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ((A.filter (fun a => hotCapped T.primeFactors z a < 39/20)).card : ℝ) ≤ ε * n := by
  obtain ⟨L1, _, hE⟩ := sharp_errorSize
  obtain ⟨H, L2, hW⟩ := sharp_width_delta
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ, c0 = 18 + 1203 * L1 * K := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℕ, c2 = 18 + 1203 * L2 * K := ⟨_, rfl⟩
  obtain ⟨C3, hC3⟩ := exists_nat_gt (4 * (17 * (c0:ℝ) + 34 * (540000 * c2 + c0)) / ε)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (136 * (H:ℝ) / ε)
  filter_upwards [hE K, hW K, margin19 K, eventually_ge_atTop 2401,
    sharp_shortfall K (ε/100) (by positivity), log_small C3, eventually_ge_atTop N2]
    with n hEn hWn hm hn hU hlog hnN2
  intro A M s T b z r hΔ d al pz
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  have g2 := g_lt_two_mul_unconditional n (by have := r.big; omega)
  have st := r.step
  obtain ⟨mg, _⟩ := hm M (deficit n) (g n - 1) r.narrow hΔ (by unfold deficit; omega)
  have lt := r.lt_top
  have big : 2401 ≤ M := by omega
  have Ele := hEn A M s T b r hΔ d al
  rw [← hc0] at Ele
  have width : ∀ p ∈ T.primeFactors, ∀ j : ℕ, 51/50 < z p * j →
      M / p^j ≤ H + 540000 * c2 * n.sqrt := by
    intro p hp j hj
    have w := hWn A M s T b z D u r hΔ d al pz posD scaleD (1/50) (by norm_num)
      (by norm_num) p hp j (by linarith)
    rw [← hc2] at w
    have e : (180000 + 7200 / (1/50 : ℝ)) = 540000 := by norm_num
    rw [e] at w
    have w' : ((M / p^j : ℕ) : ℝ) ≤ ((H + 540000 * c2 * n.sqrt : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast w'
  have cnt := r.low_rows_count d al pz mg big posD scaleD _ width
  have sh := hU A M s T b z r hΔ d al pz
  -- rows with `W(b_a) < 1.98`
  have nn : ∀ p ∈ T.primeFactors, 0 ≤ z p := fun p hp => (pz.unit p hp).1
  have small : (1/50 : ℝ) * (A.filter (fun a => mass T.primeFactors z (b a) < 99/50)).card ≤
      shortfall A T.primeFactors z b := by
    unfold shortfall
    calc (1/50 : ℝ) * (A.filter (fun a => mass T.primeFactors z (b a) < 99/50)).card
        = ∑ _a ∈ A.filter (fun a => mass T.primeFactors z (b a) < 99/50), (1/50 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ A.filter (fun a => mass T.primeFactors z (b a) < 99/50),
            max (2 - mass T.primeFactors z (b a)) 0 :=
          sum_le_sum (fun a ha => le_max_of_le_left (by
            have := (mem_filter.mp ha).2; linarith))
      _ ≤ ∑ a ∈ A, max (2 - mass T.primeFactors z (b a)) 0 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)
  have cover : A.filter (fun a => hotCapped T.primeFactors z a < 39/20) ⊆
      A.filter (fun a => mass T.primeFactors z (b a) < 99/50) ∪
        lowRows A T.primeFactors z := by
    intro a ha
    obtain ⟨aA, hV⟩ := mem_filter.mp ha
    by_cases hb : mass T.primeFactors z (b a) < 99/50
    · exact mem_union_left _ (mem_filter.mpr ⟨aA, hb⟩)
    · apply mem_union_right
      have a2 := (r.bound a aA).1
      have mono := mass_mono T.primeFactors z nn (show 0 < a by omega) (al.divides a aA)
      exact mem_filter.mpr ⟨aA, hV, by linarith [not_lt.mp hb]⟩
  have cardc := (card_le_card cover).trans (card_union_le _ _)
  have cardR : ((A.filter (fun a => hotCapped T.primeFactors z a < 39/20)).card : ℝ) ≤
      ((A.filter (fun a => mass T.primeFactors z (b a) < 99/50)).card : ℝ) +
      ((lowRows A T.primeFactors z).card : ℝ) := by exact_mod_cast cardc
  -- arithmetic
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  rw [← ht] at Ele cnt hlog
  have t1 : 1 ≤ t := by rw [ht]; exact Nat.le_sqrt.mpr (by omega)
  have tt : t * t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have Lle := log_narrow n M r.narrow
  have E0 : 0 ≤ errorSize n M T := by unfold errorSize; positivity
  have ar := low_arith ε n t ((Nat.log 2 (2*n) + 1 : ℕ) : ℝ) (errorSize n M T)
    ((H + 540000 * c2 * t : ℕ) : ℝ) (Nat.log 2 M : ℝ) c0 c2 H C3 hε Ele E0
    (by push_cast; exact le_rfl)
    (by
      have : Nat.log 2 M ≤ 5 * (Nat.log 2 (2*n) + 1) := by omega
      exact_mod_cast this)
    (Nat.cast_nonneg _) (by exact_mod_cast t1) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2*n))])
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hlog) (by exact_mod_cast tt)
    (by
      have := (div_lt_iff₀ hε).mp hC3
      linarith)
    (by
      have h1 := (div_lt_iff₀ hε).mp hN2
      have h2 : (N2:ℝ) ≤ n := by exact_mod_cast hnN2
      nlinarith)
  linarith

end
end Sharp708

#print axioms Sharp708.pure_rows
#print axioms Sharp708.SharpRecord.rest_rows
#print axioms Sharp708.SharpRecord.low_rows_count
#print axioms Sharp708.sharp_low_rows

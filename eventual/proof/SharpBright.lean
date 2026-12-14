import SharpTwelve

/-!
# Section 9, last paragraph: counting lemmas for bright primes (record-free)

`Φ = Σ_{x ∈ I} (V(x) − 1)₊` is the quantity bounded by (10).

* `site_sum`     : distinct primes of `P` dividing `x` contribute their prices to `V(x)`.
* `fiber_count`  : double counting along a placement map.
* `degree_bound` : a prime `p` with `z_p ≥ 1 − η` has at most `Φ/(1 − 2η)` neighbours `q`
  with `z_q ≥ 1 − η`, `pq ≤ M`.
* `tiny_price`   : `(z_t − β)·|B|·N ≤ Φ` if every `p ∈ B` has `z_p ≥ 1 − β` and `N`
  multiples of `pt` fit below `M`.
* `bright_count` : many rows `pq` with small slack force many small primes of price
  `≥ 1 − β`.
* `loss_prime_sq`, `square_stock` : `H(p²) = 2z_p − 1` and `h_p ≥ H(p²)`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem site_sum (P : Finset ℕ) (z : ℕ → ℝ) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (x : ℕ) (hx : 0 < x) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q ∈ P ∧ q ∣ x) : ∑ q ∈ S, z q ≤ hotCapped P z x := by
  unfold hotCapped
  calc ∑ q ∈ S, z q ≤ ∑ q ∈ S, min 1 (z q * (x.factorization q : ℝ)) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨qP, qx⟩ := hS q hq
        have v1 : 1 ≤ x.factorization q :=
          ((pr q qP).pow_dvd_iff_le_factorization hx.ne').mp (by simpa using qx)
        have v1R : (1:ℝ) ≤ (x.factorization q : ℝ) := by exact_mod_cast v1
        refine le_min (hz q qP).2 ?_
        have := mul_le_mul_of_nonneg_left v1R (hz q qP).1
        linarith
    _ ≤ ∑ q ∈ P, min 1 (z q * (x.factorization q : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg (fun q hq => (hS q hq).1)
        intro q hq _
        exact le_min zero_le_one (mul_nonneg (hz q hq).1 (Nat.cast_nonneg _))

theorem fiber_count {α : Type*} (Q : Finset α) (I : Finset ℕ) (f : α → ℕ)
    (w : ℕ → ℝ) (c : ℝ) (hf : ∀ q ∈ Q, f q ∈ I)
    (h : ∀ x ∈ I, c * ((Q.filter (fun q => f q = x)).card : ℝ) ≤ w x) :
    c * (Q.card : ℝ) ≤ ∑ x ∈ I, w x := by
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum, mul_sum]
  exact sum_le_sum h

/-- A bright prime has few bright neighbours. -/
theorem degree_bound (P : Finset ℕ) (z : ℕ → ℝ) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M s : ℕ) (η : ℝ) (hη : 0 ≤ η) (p : ℕ) (hp : p ∈ P)
    (zp : 1 - η ≤ z p) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ∈ P ∧ q ≠ p ∧ 1 - η ≤ z q ∧ p * q ≤ M) :
    (1 - 2 * η) * (Q.card : ℝ) ≤ ∑ x ∈ Ioc s (s+M), max (hotCapped P z x - 1) 0 := by
  apply fiber_count Q (Ioc s (s+M)) (fun q => (p*q) * (s/(p*q) + 1))
  · intro q hq
    obtain ⟨qP, _, _, le⟩ := hQ q hq
    have pos : 0 < p * q := Nat.mul_pos (pr p hp).pos (pr q qP).pos
    exact multiple_mem M s (p*q) 1 pos one_pos ((Nat.one_le_div_iff pos).mpr le)
  · intro x hx
    obtain ⟨F, hF⟩ : ∃ F, F = Q.filter (fun q => (p*q) * (s/(p*q) + 1) = x) := ⟨_, rfl⟩
    rw [← hF]
    rcases Nat.eq_zero_or_pos F.card with h0 | h1
    · rw [h0, Nat.cast_zero, mul_zero]; exact le_max_right _ _
    · have xpos : 0 < x := by have := (mem_Ioc.mp hx).1; omega
      have pF : p ∉ F := fun h => by
        rw [hF] at h; exact (hQ p (mem_filter.mp h).1).2.1 rfl
      have key := site_sum P z pr hz x xpos (insert p F) (by
        intro q hq
        rcases mem_insert.mp hq with e | hq
        · obtain ⟨q0, hq0⟩ := card_pos.mp h1
          rw [hF] at hq0
          have e0 := (mem_filter.mp hq0).2
          rw [e]
          exact ⟨hp, ⟨q0 * (s/(p*q0) + 1), by rw [← e0]; ring⟩⟩
        · rw [hF] at hq
          have e0 := (mem_filter.mp hq).2
          exact ⟨(hQ q (mem_filter.mp hq).1).1, ⟨p * (s/(p*q) + 1), by rw [← e0]; ring⟩⟩)
      rw [sum_insert pF] at key
      have low : ∑ q ∈ F, (1 - η) ≤ ∑ q ∈ F, z q := sum_le_sum (fun q hq => by
        rw [hF] at hq; exact (hQ q (mem_filter.mp hq).1).2.2.1)
      rw [sum_const, nsmul_eq_mul] at low
      have m1 : (1:ℝ) ≤ (F.card : ℝ) := by exact_mod_cast h1
      have h5 : 0 ≤ η * ((F.card : ℝ) - 1) := mul_nonneg hη (by linarith)
      refine le_trans ?_ (le_max_left _ _)
      linarith

/-- The key inequality of the small-prime price estimate. -/
theorem tiny_price (P : Finset ℕ) (z : ℕ → ℝ) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M s : ℕ) (β : ℝ) (t : ℕ) (ht : t ∈ P)
    (Bs : Finset ℕ) (hB : ∀ p ∈ Bs, p ∈ P ∧ p ≠ t ∧ 1 - β ≤ z p) (N : ℕ)
    (hN : ∀ p ∈ Bs, N ≤ M / (p * t)) :
    (z t - β) * ((Bs.card : ℝ) * N) ≤ ∑ x ∈ Ioc s (s+M), max (hotCapped P z x - 1) 0 := by
  have key := fiber_count (Bs ×ˢ range N) (Ioc s (s+M))
    (fun pi : ℕ × ℕ => (pi.1 * t) * (s/(pi.1 * t) + (pi.2 + 1)))
    (fun x => max (hotCapped P z x - 1) 0) (z t - β) ?_ ?_
  · rw [card_product, card_range] at key; push_cast at key; exact key
  · intro pi hpi
    obtain ⟨hp, hi⟩ := mem_product.mp hpi
    have pos : 0 < pi.1 * t := Nat.mul_pos (pr _ (hB _ hp).1).pos (pr t ht).pos
    exact multiple_mem M s (pi.1 * t) (pi.2 + 1) pos (Nat.succ_pos _)
      (by have := hN _ hp; have := mem_range.mp hi; omega)
  · intro x hx
    obtain ⟨F, hF⟩ : ∃ F, F = (Bs ×ˢ range N).filter
      (fun pi : ℕ × ℕ => (pi.1 * t) * (s/(pi.1 * t) + (pi.2 + 1)) = x) := ⟨_, rfl⟩
    rw [← hF]
    have memF : ∀ pi ∈ F, pi.1 ∈ Bs ∧ (pi.1 * t) * (s/(pi.1 * t) + (pi.2 + 1)) = x := by
      intro pi hpi
      rw [hF] at hpi
      exact ⟨(mem_product.mp (mem_filter.mp hpi).1).1, (mem_filter.mp hpi).2⟩
    rcases Nat.eq_zero_or_pos F.card with h0 | h1
    · rw [h0, Nat.cast_zero, mul_zero]; exact le_max_right _ _
    · have xpos : 0 < x := by have := (mem_Ioc.mp hx).1; omega
      have inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
        intro a ha c hc e
        obtain ⟨a1, a2⟩ := a
        obtain ⟨c1, c2⟩ := c
        have ea := (memF _ ha).2
        have ec := (memF _ hc).2
        have ha1 := (memF _ ha).1
        simp only at e ea ec ha1
        subst e
        have pos : 0 < a1 * t := Nat.mul_pos (pr _ (hB _ ha1).1).pos (pr t ht).pos
        have := Nat.eq_of_mul_eq_mul_left pos (ea.trans ec.symm)
        simp only [Prod.mk.injEq, true_and]
        omega
      obtain ⟨S, hS⟩ : ∃ S, S = F.image Prod.fst := ⟨_, rfl⟩
      have cardS : S.card = F.card := by rw [hS]; exact card_image_of_injOn inj
      have memS : ∀ q ∈ S, q ∈ Bs ∧ q * t ∣ x := by
        intro q hq
        rw [hS] at hq
        obtain ⟨pi, hpi, rfl⟩ := mem_image.mp hq
        exact ⟨(memF pi hpi).1, ⟨_, (memF pi hpi).2.symm⟩⟩
      have tS : t ∉ S := fun h => (hB t (memS t h).1).2.1 rfl
      have tx : t ∣ x := by
        obtain ⟨pi, hpi⟩ := card_pos.mp h1
        exact (Dvd.intro_left _ rfl).trans ⟨_, (memF pi hpi).2.symm⟩
      have key := site_sum P z pr hz x xpos (insert t S) (by
        intro q hq
        rcases mem_insert.mp hq with e | hq
        · rw [e]; exact ⟨ht, tx⟩
        · exact ⟨(hB q (memS q hq).1).1, (Dvd.intro _ rfl).trans (memS q hq).2⟩)
      rw [sum_insert tS] at key
      have low : ∑ q ∈ S, (1 - β) ≤ ∑ q ∈ S, z q :=
        sum_le_sum (fun q hq => (hB q (memS q hq).1).2.2)
      rw [sum_const, nsmul_eq_mul, cardS] at low
      have m1 : (1:ℝ) ≤ (F.card : ℝ) := by exact_mod_cast h1
      have zt1 := (hz t ht).2
      have h5 : 0 ≤ (1 - z t) * ((F.card:ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
      refine le_trans ?_ (le_max_left _ _)
      linarith

/-- Many semiprime rows with small total slack force many bright small primes. -/
theorem bright_count (P : Finset ℕ) (z : ℕ → ℝ) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M s : ℕ) (β : ℝ) (hβ : 0 < β)
    (G : Finset ℕ) (sm lg : ℕ → ℕ) (slack : ℕ → ℝ) (S0 : ℝ)
    (hG : ∀ a ∈ G, sm a ∈ P ∧ lg a ∈ P ∧ sm a < lg a ∧ a = sm a * lg a ∧ a ≤ M ∧
      3/4 ≤ z (sm a) ∧ 3/4 ≤ z (lg a) ∧ 1 - z (sm a) ≤ slack a)
    (hS : ∑ a ∈ G, slack a ≤ S0) :
    β * (G.card : ℝ) ≤ S0 + 2 * β *
      ((P.filter (fun p => p * p ≤ M ∧ 1 - β ≤ z p)).card : ℝ) *
      ∑ x ∈ Ioc s (s+M), max (hotCapped P z x - 1) 0 := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = ∑ x ∈ Ioc s (s+M), max (hotCapped P z x - 1) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = P.filter (fun p => p * p ≤ M ∧ 1 - β ≤ z p) := ⟨_, rfl⟩
  rw [← hΦ, ← hB]
  have Φ0 : 0 ≤ Φ := by rw [hΦ]; exact sum_nonneg fun _ _ => le_max_right _ _
  have slack0 : ∀ a ∈ G, 0 ≤ slack a := fun a ha => by
    obtain ⟨h1, _, _, _, _, _, _, h8⟩ := hG a ha
    have := (hz _ h1).2
    linarith
  have split := card_filter_add_card_filter_not (s := G)
    (fun a => 1 - β ≤ z (sm a))
  obtain ⟨G1, hG1⟩ : ∃ G1, G1 = G.filter (fun a => 1 - β ≤ z (sm a)) := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2, G2 = G.filter (fun a => ¬ (1 - β ≤ z (sm a))) := ⟨_, rfl⟩
  rw [← hG1, ← hG2] at split
  -- rows whose small endpoint is not bright
  have c2 : β * (G2.card : ℝ) ≤ S0 := by
    calc β * (G2.card : ℝ) = ∑ _a ∈ G2, β := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ G2, slack a := by
        apply sum_le_sum
        intro a ha
        rw [hG2] at ha
        obtain ⟨aG, hlt⟩ := mem_filter.mp ha
        have := (hG a aG).2.2.2.2.2.2.2
        push Not at hlt
        linarith
      _ ≤ ∑ a ∈ G, slack a := by
        apply sum_le_sum_of_subset_of_nonneg (by rw [hG2]; exact filter_subset _ _)
        intro a ha _
        exact slack0 a ha
      _ ≤ S0 := hS
  -- rows whose small endpoint is bright
  have smB : ∀ a ∈ G1, sm a ∈ B := by
    intro a ha
    rw [hG1] at ha
    obtain ⟨aG, hb⟩ := mem_filter.mp ha
    obtain ⟨h1, _, h3, h4, h5, _⟩ := hG a aG
    rw [hB]
    refine mem_filter.mpr ⟨h1, ?_, hb⟩
    calc sm a * sm a ≤ sm a * lg a := Nat.mul_le_mul_left _ h3.le
      _ = a := h4.symm
      _ ≤ M := h5
  have c1 : (1/2 : ℝ) * (G1.card : ℝ) ≤ (B.card : ℝ) * Φ := by
    rw [card_eq_sum_card_fiberwise smB, Nat.cast_sum, mul_sum]
    calc ∑ p ∈ B, (1/2 : ℝ) * ((G1.filter (fun a => sm a = p)).card : ℝ)
        ≤ ∑ _p ∈ B, Φ := by
          apply sum_le_sum
          intro p hp
          obtain ⟨Fp, hFp⟩ : ∃ Fp, Fp = G1.filter (fun a => sm a = p) := ⟨_, rfl⟩
          rw [← hFp]
          have memFp : ∀ a ∈ Fp, a ∈ G ∧ sm a = p := by
            intro a ha
            rw [hFp, hG1] at ha
            exact ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
          rcases Nat.eq_zero_or_pos Fp.card with h0 | h1
          · rw [h0, Nat.cast_zero, mul_zero]; exact Φ0
          · obtain ⟨a0, ha0⟩ := card_pos.mp h1
            obtain ⟨a0G, sm0⟩ := memFp a0 ha0
            have pP : p ∈ P := by rw [← sm0]; exact (hG a0 a0G).1
            have zp : 1 - 1/4 ≤ z p := by
              rw [← sm0]; have := (hG a0 a0G).2.2.2.2.2.1; linarith
            have inj : Set.InjOn lg (Fp : Set ℕ) := by
              intro a ha c hc e
              obtain ⟨aG, sa⟩ := memFp a ha
              obtain ⟨cG, sc⟩ := memFp c hc
              rw [(hG a aG).2.2.2.1, (hG c cG).2.2.2.1, sa, sc, e]
            have cardQ : (Fp.image lg).card = Fp.card := card_image_of_injOn inj
            have db := degree_bound P z pr hz M s (1/4) (by norm_num) p pP zp (Fp.image lg)
              (by
                intro q hq
                obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
                obtain ⟨aG, sa⟩ := memFp a ha
                obtain ⟨_, h2, h3, h4, h5, _, h7, _⟩ := hG a aG
                refine ⟨h2, ?_, by linarith, ?_⟩
                · rw [← sa]; exact h3.ne'
                · rw [← sa, ← h4]; exact h5)
            rw [cardQ, ← hΦ] at db
            linarith
      _ = (B.card : ℝ) * Φ := by rw [sum_const, nsmul_eq_mul]
  have splitR : (G.card : ℝ) = (G1.card : ℝ) + (G2.card : ℝ) := by exact_mod_cast split.symm
  have h1 : β * (G1.card : ℝ) ≤ 2 * β * ((B.card : ℝ) * Φ) := by
    have := mul_le_mul_of_nonneg_left c1 (by linarith : (0:ℝ) ≤ 2 * β)
    linarith
  rw [splitR, mul_add]
  linarith

theorem hot_prime_sq (P : Finset ℕ) (z : ℕ → ℝ) (p : ℕ) (pp : p.Prime) (hp : p ∈ P) :
    hotCapped P z (p^2) = min 1 (z p * 2) := by
  unfold hotCapped
  rw [sum_eq_single p]
  · rw [pp.factorization_pow]; simp
  · intro q _ hq
    rw [pp.factorization_pow, Finsupp.single_apply, if_neg (Ne.symm hq)]
    simp
  · intro h; exact absurd hp h

theorem loss_prime_sq (P : Finset ℕ) (z : ℕ → ℝ) (p : ℕ) (pp : p.Prime) (hp : p ∈ P)
    (h1 : 1/2 ≤ z p) (h2 : z p ≤ 1) : loss P z (p^2) = 2 * z p - 1 := by
  unfold loss
  rw [mass_prime_pow P z p 2 pp hp, hot_prime_sq P z p pp hp]
  unfold layer
  push_cast
  rw [min_eq_left (by linarith : (1:ℝ) ≤ z p * 2),
    max_eq_left (by linarith : (0:ℝ) ≤ z p * 2 - 1), min_eq_right (by linarith)]
  have e : min (1:ℝ) (max (1 - 1) 0) = 0 := by norm_num
  rw [e]; ring

/-- `h_p ≥ H(p²)` for a small prime. -/
theorem square_stock (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) (D : ℤ) (u : ℕ → ℕ) (posD : 0 < D)
    (scaleD : ∀ p ∈ P, (D:ℝ) * z p = u p) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (p : ℕ) (hp : p ∈ P) (sq : p * p ≤ M)
    (h1 : 1/2 ≤ z p) :
    (D:ℝ) * (2 * z p - 1) ≤ (stockSum M D P.toList u p : ℝ) := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast posD
  have up (q) (m : q ∈ P) : (u q:ℤ) ≤ D := by
    have a : (u q:ℝ) ≤ D := by
      rw [← scaleD q m]; exact mul_le_of_le_one_right dp.le (hz q m).2
    exact_mod_cast a
  have e : stockIndex p p 2 = p^2 := if_pos rfl
  have h := stockSum_ge P M D u posD pr up p hp {(p, 2)} (by
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨hp, le_rfl, by rw [e, pow_two]; exact sq⟩)
  rw [sum_singleton] at h
  simp only [e] at h
  have hR := (Int.cast_le (R := ℝ)).mpr h
  rw [priceGap_cast P z D u posD scaleD, loss_prime_sq P z p (pr p hp) hp h1 (hz p hp).2] at hR
  exact hR

end
end Sharp708

#print axioms Sharp708.degree_bound
#print axioms Sharp708.tiny_price
#print axioms Sharp708.bright_count
#print axioms Sharp708.square_stock

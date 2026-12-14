import EventualCutoff
import EventualPairs

/-!
# Eventual exact value: long intervals `(2n)^5 ≤ M`

Source: `../eventual-cutoff/Cutoff.md`, Sections 2 and 3, with the repeated-pair lemma replaced
by `pair_cover` (Tripodo's colored envelope) and with explicit constants (`n ≥ 100`).

Allocate the minimal divisor `T = ∏ b a`. Rows are classified by `b a`:
units (`u₀`), primes (`u₁`), composite with `2n·l² ≤ M` for `l = minFac (b a)` (`u₄`: block
`b a / l` plus `l` pooled in twos), and otherwise pairs of two primes both with `2n·p² > M`.
Saving `j = 2u₀ + u₁ + ⌊u₄/2⌋` plus the pair saving `σ` suffices except for `u₀ = u₁ = 0,
u₄ = 1`, which is the lcm/gcd case.
-/

namespace Eventual708
open Finset Erdos708.IntegralBound

theorem wide_arith (u0 u1 u4 k σ n : ℕ) (hn : n = u0+u1+u4+k) (big : 100 ≤ n)
    (env : 18 ≤ k → 6*k ≤ (σ+1)*(σ+2)) (nex : ¬(u0 = 0 ∧ u1 = 0 ∧ u4 = 1)) :
    w n ≤ σ + (2*u0+u1+u4/2) + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, j = 2*u0+u1+u4/2 := ⟨_, rfl⟩
  rw [← hj]
  apply w_le
  have h3 : u0+u1+u4 ≤ 3*j := by omega
  have e : (σ+j+1)*(σ+j+1+1) = (σ+1)*(σ+2) + j*(2*σ+3+j) := by ring
  rw [e]
  by_cases hk : 18 ≤ k
  · have h6 := env hk
    have s8 : 8 ≤ σ := by
      by_contra! lt
      have : (σ+1)*(σ+2) ≤ 9*10 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have : j*18 ≤ j*(2*σ+3+j) := Nat.mul_le_mul_left j (by omega)
    omega
  · have j28 : 28 ≤ j := by omega
    have h1 : 28*j ≤ j*j := Nat.mul_le_mul_right j j28
    have h2 : j*j ≤ j*(2*σ+3+j) := Nat.mul_le_mul_left j (by omega)
    omega

theorem single_arith (k σ n : ℕ) (hn : n = k+1) (big : 100 ≤ n)
    (env : 18 ≤ k → 6*k ≤ (σ+1)*(σ+2)) : w n ≤ σ + 2 := by
  apply w_le
  have h6 := env (by omega)
  have e : (σ+2)*(σ+2+1) = (σ+1)*(σ+2) + 2*σ+4 := by ring
  rw [e]
  rcases Nat.eq_zero_or_pos σ with h | h
  · subst h
    omega
  · omega

theorem three_large {M t l : ℕ} (h : M < t*(l*l)) (h3 : t*t*t ≤ M) (hl : l*l*l ≤ M) : False := by
  have a := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h h) h
  have b := Nat.mul_le_mul h3 (Nat.mul_le_mul hl hl)
  have e : (t*(l*l))*(t*(l*l))*(t*(l*l)) = t*t*t*(l*l*l*(l*l*l)) := by ring
  have e2 : M*(M*M) = M*M*M := by ring
  omega

theorem wide_contra {A : Finset ℕ} {M s n U T : ℕ} (D : Root.Demand A M s (U+1) T)
    (hA : A.card = n) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hn : 100 ≤ n)
    (hU : U + w n = 2*n+1) (hM : (2*n)^5 ≤ M) : False := by
  classical
  have wp := w_pos (show 0 < n by omega)
  have hs := target_slope n (w n) U (by omega) (w_pred (by omega)) hU
  obtain ⟨t, ht⟩ : ∃ t, t = 2*n := ⟨_, rfl⟩
  have hL : ∀ p, p.Prime → p ∣ T → t < p := fun p pp pT =>
    ht ▸ demand_primes_large D hA bound (by omega) (by omega) (by omega) hs hM pp pT
  have t3 : t*t*t ≤ M := by
    have : t^3 ≤ t^5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [ht] at this ⊢
    have e : (2*n)*(2*n)*(2*n) = (2*n)^3 := by ring
    omega
  obtain ⟨b, hb⟩ := Root.allocate A T D.divides
  have bT : ∀ a ∈ A, b a ∣ T := fun a ha => hb.total ▸ dvd_prod_of_mem b ha
  have bpos : ∀ a ∈ A, 0 < b a := fun a ha =>
    Nat.pos_of_dvd_of_pos (hb.divides a ha) (by have := bound a ha; omega)
  have bM : ∀ a ∈ A, b a ≤ M := fun a ha =>
    (Nat.le_of_dvd (by have := bound a ha; omega) (hb.divides a ha)).trans (bound a ha).2
  have proper : ∀ a ∈ A, ∀ e, e ∣ b a → e ≠ b a → t*e ≤ M := by
    intro a ha e ⟨f, hf⟩ ne
    have f1 : f ≠ 1 := by rintro rfl; rw [mul_one] at hf; exact ne hf.symm
    have f0 : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; have := bpos a ha; omega
    have r := hL _ (Nat.minFac_prime f1)
      ((Nat.minFac_dvd f).trans ((Dvd.intro_left e hf.symm).trans (bT a ha)))
    have rf : f.minFac ≤ f := Nat.minFac_le (Nat.pos_of_ne_zero f0)
    calc t*e ≤ f*e := Nat.mul_le_mul_right e (by omega)
      _ = b a := by rw [hf, mul_comm]
      _ ≤ M := bM a ha
  -- classification
  obtain ⟨kind, hkind⟩ : ∃ kind : ℕ → ℕ, kind = fun a => if b a = 1 then 0 else
      if (b a).Prime then 1 else if t * ((b a).minFac * (b a).minFac) ≤ M then 4 else 2 :=
    ⟨_, rfl⟩
  have maps : ∀ a ∈ A, kind a ∈ ({0, 1, 2, 4} : Finset ℕ) := by
    intro a _
    rw [hkind]
    dsimp only
    split_ifs <;> simp
  obtain ⟨R0, hR0⟩ : ∃ R, R = A.filter (fun a => kind a = 0) := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R, R = A.filter (fun a => kind a = 1) := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R, R = A.filter (fun a => kind a = 2) := ⟨_, rfl⟩
  obtain ⟨R4, hR4⟩ : ∃ R, R = A.filter (fun a => kind a = 4) := ⟨_, rfl⟩
  have k0 : ∀ a ∈ R0, b a = 1 := by
    intro a ha
    rw [hR0] at ha
    have h := (mem_filter.mp ha).2
    rw [hkind] at h
    dsimp only at h
    split_ifs at h with h1 <;> first | omega | exact h1
  have k1 : ∀ a ∈ R1, (b a).Prime := by
    intro a ha
    rw [hR1] at ha
    have h := (mem_filter.mp ha).2
    rw [hkind] at h
    dsimp only at h
    split_ifs at h with h1 h2 <;> first | omega | exact h2
  have k2 : ∀ a ∈ R2, b a ≠ 1 ∧ ¬ (b a).Prime ∧ M < t * ((b a).minFac * (b a).minFac) := by
    intro a ha
    rw [hR2] at ha
    have h := (mem_filter.mp ha).2
    rw [hkind] at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 <;> first | omega | exact ⟨h1, h2, lt_of_not_ge h3⟩
  have k4 : ∀ a ∈ R4, b a ≠ 1 ∧ t * ((b a).minFac * (b a).minFac) ≤ M := by
    intro a ha
    rw [hR4] at ha
    have h := (mem_filter.mp ha).2
    rw [hkind] at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 <;> first | omega | exact ⟨h1, h3⟩
  have sub4 : R4 ⊆ A := by rw [hR4]; exact filter_subset _ _
  have sub2 : R2 ⊆ A := by rw [hR2]; exact filter_subset _ _
  have hprod : T = (∏ a ∈ R0, b a) * (∏ a ∈ R1, b a) * (∏ a ∈ R2, b a) * ∏ a ∈ R4, b a := by
    rw [← hb.total, ← prod_fiberwise_of_maps_to maps]
    rw [prod_insert (by simp), prod_insert (by simp), prod_insert (by simp), prod_singleton,
      hR0, hR1, hR2, hR4]
    ring
  have hcard : n = R0.card + R1.card + R4.card + R2.card := by
    rw [← hA, card_eq_sum_card_fiberwise maps]
    rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_singleton,
      hR0, hR1, hR2, hR4]
    ring
  -- pair rows
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun a => (b a).minFac := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℕ, q = fun a => b a / (b a).minFac := ⟨_, rfl⟩
  have pq : ∀ a, p a * q a = b a := by
    intro a
    rw [hp, hq]
    exact Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hr : PairRows M R2 p q := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := k2 a ha
    have aA := sub2 ha
    have bp := bpos a aA
    have pp : (p a).Prime := by rw [hp]; exact Nat.minFac_prime h1
    refine ⟨by have := bound a aA; omega, (bound a aA).2, pp, ?_, (pq a).symm ▸ hb.divides a aA⟩
    have q1 : q a ≠ 1 := by
      intro e
      have := pq a
      rw [e, mul_one] at this
      exact h2 (this ▸ pp)
    have q0 : q a ≠ 0 := by
      intro e
      have := pq a
      rw [e, mul_zero] at this
      omega
    by_contra qn
    have rp0 := Nat.minFac_prime q1
    obtain ⟨r, hrdef⟩ : ∃ r, r = (q a).minFac := ⟨_, rfl⟩
    have rp : r.Prime := hrdef ▸ rp0
    obtain ⟨c, hc⟩ : r ∣ q a := hrdef ▸ Nat.minFac_dvd (q a)
    have c1 : c ≠ 1 := by
      rintro rfl
      rw [mul_one] at hc
      exact qn (by rw [hc]; exact rp)
    have c0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact q0 hc
    have eb : b a = p a * r * c := by rw [← pq a, hc, mul_assoc]
    have lmin : ∀ m, 2 ≤ m → m ∣ b a → (b a).minFac ≤ m := fun m hm hd =>
      Nat.minFac_le_of_dvd hm hd
    have l1 : (b a).minFac ≤ r :=
      lmin _ rp.two_le (by rw [eb]; exact Dvd.intro (p a * c) (by ring))
    have l2 : (b a).minFac ≤ c :=
      lmin _ (by omega) (by rw [eb]; exact Dvd.intro_left (p a * r) rfl)
    have lp : p a = (b a).minFac := by rw [hp]
    have hl : (b a).minFac * (b a).minFac * (b a).minFac ≤ M := by
      calc _ ≤ p a * r * c := Nat.mul_le_mul (Nat.mul_le_mul lp.ge l1) l2
        _ = b a := eb.symm
        _ ≤ M := bM a aA
    exact three_large h3 t3 hl
  have pairBig : ∀ v ∈ R2.image p ∪ R2.image q, M < t*(v*v) := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      have := (k2 a ha).2.2
      rwa [hp]
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      have h3 := (k2 a ha).2.2
      have qge : (b a).minFac ≤ q a := Nat.minFac_le_of_dvd (hr a ha).2.2.2.1.two_le
        (Dvd.intro_left _ (pq a))
      exact h3.trans_le (Nat.mul_le_mul_left t (Nat.mul_le_mul qge qge))
  have pairPrime : ∀ v ∈ R2.image p ∪ R2.image q, v.Prime := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact (hr a ha).2.2.1
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact (hr a ha).2.2.2.1
  obtain ⟨σ, F, load, L, hF, hl, hlp, hLm, heq, hcost, henv⟩ := pair_cover s hr
  have e2 : ∏ a ∈ R2, b a = (∏ x ∈ F, load x) * L.prod := by
    rw [← heq]
    exact prod_congr rfl (fun a _ => (pq a).symm)
  have ZL : Listed t M L.prod L.length := Listed.primes L (fun d hd => pairPrime d (hLm d hd))
  have Z1 : Listed t M (∏ a ∈ R1, b a) R1.card := by
    have := Listed.prod (t := t) (M := M) R1 b (fun _ => 1) (fun a ha => Listed.prime (k1 a ha))
    simpa using this
  have e0 : ∏ a ∈ R0, b a = 1 := prod_eq_one k0
  have supply : T ∣ ∏ i ∈ Ioc s (s+M), i := D.divides.trans (full_supply_finset A M s bound)
  have finish : ∀ (F' : Finset ℕ) (load' : ℕ → ℕ) (Z c : ℕ), F' ⊆ Ioc s (s+M) →
      (∀ x ∈ F', load' x ∣ x) → Listed t M Z c → T = (∏ x ∈ F', load' x) * Z →
      F'.card + c ≤ U → False := by
    intro F' load' Z c hF' hl' hZ eq cost
    obtain ⟨C, hC, sz, dv⟩ := place_listed M s t T Z c F' load' hF' hl' hZ (by omega) eq supply
    have := D.lower C hC dv
    omega
  by_cases ex : R0.card = 0 ∧ R1.card = 0 ∧ R4.card = 1
  · obtain ⟨c0, c1, c4⟩ := ex
    obtain ⟨a0, ha0⟩ := card_eq_one.mp c4
    have a0R : a0 ∈ R4 := by rw [ha0]; exact mem_singleton_self _
    have a0A := sub4 a0R
    obtain ⟨b1, hsm⟩ := k4 a0 a0R
    have hnd : ∀ x ∈ F, ¬ b a0 ∣ load x := by
      intro x hx hd
      have lp := Nat.minFac_prime b1
      have big := pairBig _ (hlp x _ lp ((Nat.minFac_dvd _).trans hd))
      omega
    obtain ⟨F', load', g, c, hF', hl', hg, heq', hc⟩ :=
      lcm_gcd_row (t := t) hF hl (bpos a0 a0A) (bM a0 a0A) (proper a0 a0A) hnd
    have e1 : ∏ a ∈ R1, b a = 1 := by rw [card_eq_zero.mp c1, prod_empty]
    have e4 : ∏ a ∈ R4, b a = b a0 := by rw [ha0, prod_singleton]
    refine finish F' load' (g * L.prod) (c + L.length) hF' hl' (hg.mul ZL) ?_ ?_
    · rw [hprod, e0, e1, e2, e4, ← mul_assoc]
      calc 1 * 1 * (∏ x ∈ F, load x) * L.prod * b a0 = ((∏ x ∈ F, load x) * b a0) * L.prod := by
            ring
        _ = _ := by rw [← heq']; ring
    · have := single_arith R2.card σ n (by omega) hn henv
      omega
  · have Z4 : Listed t M (∏ a ∈ R4, b a) (R4.card + (R4.card+1)/2) := by
      have split : ∏ a ∈ R4, b a = (∏ a ∈ R4, b a / (b a).minFac) *
          (R4.toList.map (fun a => (b a).minFac)).prod := by
        rw [prod_map_toList, ← prod_mul_distrib]
        exact prod_congr rfl (fun a _ => (Nat.div_mul_cancel (Nat.minFac_dvd _)).symm)
      rw [split]
      have blocks := Listed.prod (t := t) (M := M) R4 (fun a => b a / (b a).minFac) (fun _ => 1)
        (by
          intro a ha
          have aA := sub4 ha
          have lp := Nat.minFac_prime (k4 a ha).1
          have bp := bpos a aA
          refine Listed.block (Nat.div_pos (Nat.minFac_le bp) lp.pos)
            (proper a aA _ (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)) ?_)
          exact (Nat.div_lt_self bp lp.one_lt).ne)
      have pool := Listed.pool (t := t) (M := M) (R4.toList.map (fun a => (b a).minFac)) (by
        intro d hd
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
        have ha' := mem_toList.mp ha
        exact ⟨(Nat.minFac_prime (k4 a ha').1).pos, (k4 a ha').2⟩)
      rw [List.length_map, length_toList] at pool
      have := blocks.mul pool
      simpa using this
    refine finish F load ((∏ a ∈ R0, b a) * (∏ a ∈ R1, b a) * (∏ a ∈ R4, b a) * L.prod)
      (0 + R1.card + (R4.card + (R4.card+1)/2) + L.length) hF hl
      (((e0 ▸ Listed.one).mul Z1).mul Z4 |>.mul ZL) ?_ ?_
    · rw [hprod, e2]
      ring
    · have := wide_arith R0.card R1.card R4.card R2.card σ n (by omega) hn henv
        (by tauto)
      omega

/-- **Long intervals.** For `n ≥ 100` and `(2n)^5 ≤ M`, every instance has
`tau ≤ 2n + 1 - w n`. -/
theorem exactWide : ExactWide := by
  unfold ExactWide
  rw [Filter.eventually_atTop]
  refine ⟨100, fun n hn A M s hA bound hM => ?_⟩
  by_contra! h
  have hw := w_le_two_mul n
  obtain ⟨U, hU⟩ : ∃ U, U = 2*n+1-w n := ⟨_, rfl⟩
  rw [← hU] at h
  obtain ⟨T, D⟩ := demand_of_le A M s (U+1) bound h
  exact wide_contra D hA bound hn (by omega) hM

end Eventual708

#print axioms Eventual708.exactWide

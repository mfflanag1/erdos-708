import SharpLayers

/-!
# Section 8, second claim: the two counting arguments (record-free)

`markedSites` = sites of `I` with `V(x) ≥ 1.1`; `heavySites … B` = sites with `V(x) > B`.

* `marked_card` : `#marked ≤ 10·S`.
* `heavy_card`  : `#heavy·(B − 1) ≤ Σ_I φ(V(x))`.
* `few_count`   : rows with a proper divisor `d` made of at most `N` heavy primes,
  `V(d) ≥ 1.1`: at most `#marked·(20B+1)^N + #heavy·#marked`
  (the pair `x = d⌊s/d⌋ + a`, `x − d` determines `a`).
* `many_count`  : rows `a` with a divisor `d`, `V(d) ≥ 1.1`, `a/d ≥ κ`:
  `#rows·κ ≤ 2·τ·#marked²`, where `τ` bounds the number of divisors of integers below `M`
  (pairs of marked multiples of `d`, divisor bound on the difference).
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

def markedSites (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) : Finset ℕ :=
  (Ioc s (s+M)).filter (fun x => 11/10 ≤ hotCapped P z x)

def heavySites (P : Finset ℕ) (z : ℕ → ℝ) (M s B : ℕ) : Finset ℕ :=
  (Ioc s (s+M)).filter (fun x => (B:ℝ) < hotCapped P z x)

theorem marked_card (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :
    ((markedSites P z M s).card : ℝ) ≤ 10 * cost P z M s := by
  have h1 : ∑ _x ∈ markedSites P z M s, (1/10 : ℝ) ≤ cost P z M s := by
    unfold cost
    refine (sum_le_sum (fun x hx => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun x _ _ => le_min zero_le_one (le_max_right _ _)))
    have := (mem_filter.mp hx).2
    exact le_min (by norm_num) (le_max_of_le_left (by linarith))
  rw [sum_const, nsmul_eq_mul] at h1
  linarith

theorem heavy_card (P : Finset ℕ) (z : ℕ → ℝ) (M s B : ℕ) :
    ((heavySites P z M s B).card : ℝ) * ((B:ℝ) - 1) ≤
      ∑ x ∈ Ioc s (s+M), max (hotCapped P z x - 1) 0 := by
  have h1 : ∑ _x ∈ heavySites P z M s B, ((B:ℝ) - 1) ≤
      ∑ x ∈ Ioc s (s+M), max (hotCapped P z x - 1) 0 := by
    refine (sum_le_sum (fun x hx => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => le_max_right _ _))
    have := (mem_filter.mp hx).2
    exact le_max_of_le_left (by linarith)
  rw [sum_const, nsmul_eq_mul] at h1
  exact h1

theorem multiple_mem (M s d y : ℕ) (hd : 0 < d) (hy : 0 < y) (hyK : y ≤ M / d) :
    d * (s/d + y) ∈ Ioc s (s+M) := by
  have e1 := Nat.mul_div_le s d
  have e2 := Nat.lt_mul_div_succ s hd
  have e3 : d * (s/d + 1) ≤ d * (s/d + y) := Nat.mul_le_mul_left d (by omega)
  have e4 : d * (s/d + y) = d * (s/d) + d * y := Nat.mul_add _ _ _
  have e5 : d * y ≤ d * (M/d) := Nat.mul_le_mul_left d hyK
  have e6 := Nat.mul_div_le M d
  exact mem_Ioc.mpr ⟨by omega, by omega⟩

theorem site_facts (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (M s a d : ℕ)
    (aM : a ≤ M) (dpos : 0 < d) (dd : d ∣ a) (lt : d < a) (hV : 11/10 ≤ hotCapped P z d) :
    d * (s/d) + a ∈ markedSites P z M s ∧ d * (s/d) + a - d ∈ markedSites P z M s ∧
      d ≤ d * (s/d) + a ∧ d ∣ d * (s/d) + a := by
  obtain ⟨k, rfl⟩ := dd
  have k2 : 2 ≤ k := by
    by_contra hc
    have : k ≤ 1 := by omega
    have : d * k ≤ d * 1 := Nat.mul_le_mul_left d this
    omega
  have a2 : d * 2 ≤ d * k := Nat.mul_le_mul_left d k2
  have e1 := Nat.mul_div_le s d
  have e2 := Nat.lt_mul_div_succ s dpos
  have e3 : d * (s/d + 1) = d * (s/d) + d := by ring
  have dv1 : d ∣ d * (s/d) + d * k := dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  have dv2 : d ∣ d * (s/d) + d * k - d := Nat.dvd_sub dv1 dvd_rfl
  rw [e3] at e2
  obtain ⟨e, he⟩ : ∃ e, e = d * (s/d) := ⟨_, rfl⟩
  rw [← he] at e1 e2 dv1 dv2 ⊢
  refine ⟨?_, ?_, by omega, dv1⟩
  · refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact hV.trans (hotCapped_mono P z hz d _ dpos (by omega) dv1)
  · refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact hV.trans (hotCapped_mono P z hz d _ dpos (by omega) dv2)

/-- **Few small layers: the count.** -/
theorem few_count (P : Finset ℕ) (z : ℕ → ℝ) (M s N B : ℕ) (R : Finset ℕ) (dv : ℕ → ℕ)
    (hz : ∀ p ∈ P, 0 ≤ z p) (pr : ∀ p ∈ P, p.Prime)
    (h : ∀ a ∈ R, a ≤ M ∧ 0 < dv a ∧ dv a ∣ a ∧ dv a < a ∧ 11/10 ≤ hotCapped P z (dv a) ∧
      (dv a).primeFactorsList.length ≤ N ∧
      ∀ p ∈ (dv a).primeFactors, p ∈ P.filter (fun p => 1/20 ≤ z p)) :
    R.card ≤ (markedSites P z M s).card * (20*B+1)^N +
      (heavySites P z M s B).card * (markedSites P z M s).card := by
  classical
  obtain ⟨site, hsite⟩ : ∃ site : ℕ → ℕ, site = fun a => dv a * (s / dv a) + a := ⟨_, rfl⟩
  have sf : ∀ a ∈ R, site a ∈ markedSites P z M s ∧ site a - dv a ∈ markedSites P z M s ∧
      dv a ≤ site a ∧ dv a ∣ site a := by
    intro a ha
    obtain ⟨aM, dpos, dd, lt, hV, _⟩ := h a ha
    rw [hsite]
    exact site_facts P z hz M s a (dv a) aM dpos dd lt hV
  have inj : ∀ a a' : ℕ, site a = site a' → dv a = dv a' → a = a' := by
    intro a a' e1 e2
    rw [hsite] at e1
    simp only at e1
    rw [e2] at e1
    exact Nat.add_left_cancel e1
  have cardS := card_filter_add_card_filter_not (s := R)
    (fun a => site a ∈ heavySites P z M s B)
  have heavyB : (R.filter (fun a => site a ∈ heavySites P z M s B)).card ≤
      (heavySites P z M s B).card * (markedSites P z M s).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun a => (site a, site a - dv a))
    · intro a ha
      obtain ⟨aR, hh⟩ := mem_filter.mp (mem_coe.mp ha)
      exact mem_coe.mpr (mem_product.mpr ⟨hh, (sf a aR).2.1⟩)
    · intro a ha a' ha' e
      have aR := (mem_filter.mp (mem_coe.mp ha)).1
      have aR' := (mem_filter.mp (mem_coe.mp ha')).1
      have e1 : site a = site a' := congrArg Prod.fst e
      have e2 : site a - dv a = site a' - dv a' := congrArg Prod.snd e
      have l1 := (sf a aR).2.2.1
      have l2 := (sf a' aR').2.2.1
      exact inj a a' e1 (by omega)
  have lightB : (R.filter (fun a => ¬ site a ∈ heavySites P z M s B)).card ≤
      (markedSites P z M s).card * (20*B+1)^N := by
    have maps : ∀ a ∈ R.filter (fun a => ¬ site a ∈ heavySites P z M s B),
        site a ∈ markedSites P z M s := fun a ha => (sf a (mem_filter.mp ha).1).1
    rw [card_eq_sum_card_fiberwise maps, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    have xI := (mem_filter.mp hx).1
    have xpos : 0 < x := by have := (mem_Ioc.mp xI).1; omega
    by_cases xh : x ∈ heavySites P z M s B
    · have emp : (R.filter (fun a => ¬ site a ∈ heavySites P z M s B)).filter
          (fun a => site a = x) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro a ha e
        exact (mem_filter.mp ha).2 (by rw [e]; exact xh)
      rw [emp, card_empty]
      exact Nat.zero_le _
    · have Vx : hotCapped P z x ≤ B := by
        by_contra hc
        push Not at hc
        exact xh (mem_filter.mpr ⟨xI, hc⟩)
      have lab := heavy_labels P z hz pr x xpos
      have labN : ((P.filter (fun p => 1/20 ≤ z p)).filter (fun p => p ∣ x)).card ≤ 20*B := by
        have : (((P.filter (fun p => 1/20 ≤ z p)).filter (fun p => p ∣ x)).card : ℝ) ≤
            ((20*B : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have fibR : ∀ a ∈ (R.filter (fun a => ¬ site a ∈ heavySites P z M s B)).filter
          (fun a => site a = x), a ∈ R ∧ site a = x := fun a ha =>
        ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
      have injOn : Set.InjOn dv (((R.filter (fun a => ¬ site a ∈ heavySites P z M s B)).filter
          (fun a => site a = x) : Finset ℕ) : Set ℕ) := by
        intro a ha a' ha' e
        exact inj a a' ((fibR a (mem_coe.mp ha)).2.trans (fibR a' (mem_coe.mp ha')).2.symm) e
      calc ((R.filter (fun a => ¬ site a ∈ heavySites P z M s B)).filter
            (fun a => site a = x)).card
          = (((R.filter (fun a => ¬ site a ∈ heavySites P z M s B)).filter
              (fun a => site a = x)).image dv).card := (card_image_of_injOn injOn).symm
        _ ≤ (((P.filter (fun p => 1/20 ≤ z p)).filter (fun p => p ∣ x)).card + 1)^N := by
            apply count_products
            intro d hd
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
            obtain ⟨aR, sx⟩ := fibR a ha
            obtain ⟨_, dpos, _, _, _, len, pf⟩ := h a aR
            refine ⟨dpos, len, fun p hp => mem_filter.mpr ⟨pf p hp, ?_⟩⟩
            rw [← sx]
            exact (Nat.dvd_of_mem_primeFactors hp).trans (sf a aR).2.2.2
        _ ≤ (20*B+1)^N := Nat.pow_le_pow_left (by omega) N
  omega

/-- **Many small layers: the count.** -/
theorem many_count (P : Finset ℕ) (z : ℕ → ℝ) (M s κ τ : ℕ) (R : Finset ℕ) (dv : ℕ → ℕ)
    (hz : ∀ p ∈ P, 0 ≤ z p) (hκ : 2 ≤ κ)
    (hτ : ∀ m, 0 < m → m < M → m.divisors.card ≤ τ)
    (h : ∀ a ∈ R, a ≤ M ∧ 0 < dv a ∧ dv a ∣ a ∧ 11/10 ≤ hotCapped P z (dv a) ∧
      κ * dv a ≤ a) :
    R.card * κ ≤
      2 * (τ * ((markedSites P z M s).card * (markedSites P z M s).card)) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = markedSites P z M s := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨Ds, hDs⟩ : ∃ Ds, Ds = R.image dv := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Finset (ℕ × ℕ), T = fun d =>
    X.offDiag.filter (fun xy => d ∣ xy.1 ∧ d ∣ xy.2) := ⟨_, rfl⟩
  have dfacts : ∀ d ∈ Ds, 0 < d ∧ κ ≤ M / d ∧ 11/10 ≤ hotCapped P z d := by
    intro d hd
    rw [hDs] at hd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    obtain ⟨aM, dpos, _, hV, big⟩ := h a ha
    exact ⟨dpos, (Nat.le_div_iff_mul_le dpos).mpr (big.trans aM), hV⟩
  -- rows per divisor
  have fiber : ∀ d ∈ Ds, (R.filter (fun a => dv a = d)).card ≤ M / d := by
    intro d hd
    obtain ⟨dpos, _, _⟩ := dfacts d hd
    have : (R.filter (fun a => dv a = d)).card ≤ (Ioc 0 (M/d)).card := by
      apply card_le_card_of_injOn (fun a => a / d)
      · intro a ha
        obtain ⟨aR, e⟩ := mem_filter.mp (mem_coe.mp ha)
        obtain ⟨aM, _, dd, _, big⟩ := h a aR
        rw [e] at dd big
        have : 0 < a / d := Nat.div_pos (by nlinarith) dpos
        exact mem_coe.mpr (mem_Ioc.mpr ⟨this, Nat.div_le_div_right aM⟩)
      · intro a ha a' ha' e
        obtain ⟨aR, e1⟩ := mem_filter.mp (mem_coe.mp ha)
        obtain ⟨aR', e2⟩ := mem_filter.mp (mem_coe.mp ha')
        have dd := (h a aR).2.2.1
        have dd' := (h a' aR').2.2.1
        rw [e1] at dd
        rw [e2] at dd'
        have e' : a / d = a' / d := e
        calc a = d * (a / d) := (Nat.mul_div_cancel' dd).symm
          _ = d * (a' / d) := by rw [e']
          _ = a' := Nat.mul_div_cancel' dd'
    rwa [Nat.card_Ioc, Nat.sub_zero] at this
  have rows : R.card ≤ ∑ d ∈ Ds, M / d := by
    have maps : ∀ a ∈ R, dv a ∈ Ds := fun a ha => by
      rw [hDs]; exact mem_image_of_mem _ ha
    rw [card_eq_sum_card_fiberwise maps]
    exact sum_le_sum fiber
  -- pairs of marked multiples
  have pairs : ∀ d ∈ Ds, (M/d) * (M/d) ≤ (T d).card + M / d := by
    intro d hd
    obtain ⟨dpos, _, hV⟩ := dfacts d hd
    have mk : ∀ y ∈ Ioc 0 (M/d), d * (s/d + y) ∈ X := by
      intro y hy
      obtain ⟨y0, yK⟩ := mem_Ioc.mp hy
      have m := multiple_mem M s d y dpos y0 yK
      rw [hX]
      refine mem_filter.mpr ⟨m, hV.trans (hotCapped_mono P z hz d _ dpos ?_ (dvd_mul_right _ _))⟩
      have := (mem_Ioc.mp m).1
      omega
    have le : (Ioc 0 (M/d)).offDiag.card ≤ (T d).card := by
      apply card_le_card_of_injOn (fun yy => (d * (s/d + yy.1), d * (s/d + yy.2)))
      · intro yy hyy
        obtain ⟨y1, y2, ne⟩ := mem_offDiag.mp (mem_coe.mp hyy)
        rw [hT]
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_offDiag.mpr ⟨mk _ y1, mk _ y2, ?_⟩,
          dvd_mul_right _ _, dvd_mul_right _ _⟩)
        intro e
        exact ne (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left dpos e))
      · intro yy _ yy' _ e
        have e1 : d * (s/d + yy.1) = d * (s/d + yy'.1) := congrArg Prod.fst e
        have e2 : d * (s/d + yy.2) = d * (s/d + yy'.2) := congrArg Prod.snd e
        exact Prod.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left dpos e1))
          (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left dpos e2))
    rw [offDiag_card, Nat.card_Ioc, Nat.sub_zero] at le
    have := Nat.le_mul_self (M/d)
    omega
  -- double counting with the divisor bound
  have swap : ∑ d ∈ Ds, (T d).card =
      ∑ xy ∈ X.offDiag, (Ds.filter (fun d => d ∣ xy.1 ∧ d ∣ xy.2)).card := by
    simp only [hT, card_filter]
    exact sum_comm
  have each : ∀ xy ∈ X.offDiag, (Ds.filter (fun d => d ∣ xy.1 ∧ d ∣ xy.2)).card ≤ τ := by
    intro xy hxy
    obtain ⟨x1, x2, ne⟩ := mem_offDiag.mp hxy
    rw [hX] at x1 x2
    obtain ⟨l1, u1⟩ := mem_Ioc.mp (mem_filter.mp x1).1
    obtain ⟨l2, u2⟩ := mem_Ioc.mp (mem_filter.mp x2).1
    have m0 : 0 < xy.1 - xy.2 + (xy.2 - xy.1) := by omega
    have mM : xy.1 - xy.2 + (xy.2 - xy.1) < M := by omega
    refine (card_le_card ?_).trans (hτ _ m0 mM)
    intro d hd
    obtain ⟨_, d1, d2⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨dvd_add (Nat.dvd_sub d1 d2) (Nat.dvd_sub d2 d1), m0.ne'⟩
  have total : ∑ d ∈ Ds, (T d).card ≤ τ * (X.card * X.card) := by
    rw [swap]
    calc ∑ xy ∈ X.offDiag, (Ds.filter (fun d => d ∣ xy.1 ∧ d ∣ xy.2)).card
        ≤ ∑ _xy ∈ X.offDiag, τ := sum_le_sum each
      _ = X.offDiag.card * τ := by rw [sum_const, smul_eq_mul]
      _ ≤ (X.card * X.card) * τ := Nat.mul_le_mul_right τ (by
          rw [offDiag_card]; exact Nat.sub_le _ _)
      _ = τ * (X.card * X.card) := Nat.mul_comm _ _
  have step : ∀ d ∈ Ds, (M/d) * κ ≤ 2 * (T d).card := by
    intro d hd
    obtain ⟨_, kK, _⟩ := dfacts d hd
    have p := pairs d hd
    have a1 : (M/d) * κ ≤ (M/d) * (M/d) := Nat.mul_le_mul_left _ kK
    have a2 : 2 * (M/d) ≤ (M/d) * (M/d) := Nat.mul_le_mul_right _ (hκ.trans kK)
    omega
  calc R.card * κ ≤ (∑ d ∈ Ds, M / d) * κ := Nat.mul_le_mul_right κ rows
    _ = ∑ d ∈ Ds, (M / d) * κ := sum_mul _ _ _
    _ ≤ ∑ d ∈ Ds, 2 * (T d).card := sum_le_sum step
    _ = 2 * ∑ d ∈ Ds, (T d).card := (mul_sum _ _ _).symm
    _ ≤ 2 * (τ * (X.card * X.card)) := Nat.mul_le_mul_left 2 total

end
end Sharp708

#print axioms Sharp708.few_count
#print axioms Sharp708.many_count

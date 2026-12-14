import SharpOverlap

/-!
# The full rounding ledger `D_H = O(√n)` (manuscript Sections 5–6, equation (8))

The manuscript's `D_H = Σ_{i ≤ M} H(i) - Σ_q u_q` contains every surplus `h_q - u_q` and
**every** unassigned loss term. Paliy's `split_budget` keeps only the pure-power surplus
(`remainder`) and the terms with two repeated primes (`extraLoss`). Section 8 needs all
unassigned terms, so the ledger is redone here in full:

* `general_budget` : Paliy's `double_budget` for an arbitrary set `X` of unassigned
  integers (not of the form `q^j` or `p^j q`, `j ≥ 2`, with `p, q ∈ P`).
* `priceGap_cast`  : the scaled integer loss equals `D · H(i)`.
* `surplus`        : `h_q - u_q = (h_q - (1 - z_q))_+`.
* `SharpRecord.ledger` : `Σ_q (h_q - u_q) + Σ_{i ∈ X} H(i) ≤ Δ + 2 + 3 f₀` for sharp records.
* `stockSum_ge`    : `h_q` dominates any family of its assigned terms.

`general_budget` refers to two private definitions of Paliy's `StockBudget.lean`
(`triples`, `indexOfTerm`) through Batteries' `open private`; his file is unchanged and the
proof is checked by the kernel as usual.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

open private triples indexOfTerm parts index_subset from StockBudget

/-- Paliy's `double_budget` for an arbitrary set of unassigned integers. -/
theorem general_budget (M : ℕ) (D : ℤ) (ps : List ℕ) (z : ℕ → ℕ)
    (pos : 0 < D) (nd : ps.Nodup) (pr : ∀ q ∈ ps, Nat.Prime q)
    (zp : ∀ q ∈ ps, (z q : ℤ) ≤ D) (X : Finset ℕ) (hX : X ⊆ Ioc 0 M)
    (un : ∀ x ∈ X, ∀ q ∈ ps, ∀ p ∈ ps, ∀ j : ℕ, 2 ≤ j → x ≠ stockIndex q p j) :
    (ps.map (stockSum M D ps z)).sum + (∑ i ∈ X, priceGap D ps z i) ≤
      ((List.range' 1 M).map (priceGap D ps z)).sum := by
  classical
  let S := (triples M ps).image indexOfTerm
  have dis : Disjoint S X := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨q, b, j⟩, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨hq, hb, hj, _⟩ := parts ht
    exact un _ hy q hq b hb j hj rfl
  have inc : S ∪ X ⊆ (List.range' 1 M).toFinset := by
    apply union_subset (index_subset M ps pr)
    intro x h
    obtain ⟨l, r⟩ := mem_Ioc.mp (hX h)
    rw [List.mem_toFinset, List.mem_range'_1]
    omega
  rw [stock_as_sum M D ps z pos nd pr zp, ← sum_union dis,
    ← List.sum_toFinset _ (List.nodup_range' 1)]
  exact sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => gap_nonneg D ps z i)

theorem priceGap_cast (P : Finset ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ) (hd : 0 < D)
    (e : ∀ p ∈ P, (D:ℝ)*z p = u p) (x : ℕ) :
    (priceGap D P.toList u x : ℝ) = D * loss P z x := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have cap : (siteCap D P.toList u x : ℝ) = D * hotCapped P z x := by
    unfold siteCap hotCapped
    rw [← List.sum_toFinset _ P.nodup_toList, toList_toFinset, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [Int.cast_min, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      mul_min_of_nonneg _ _ dp.le, mul_one, ← mul_assoc, e p hp, mul_comm]
  unfold priceGap loss siteWeight
  rw [Int.cast_sub, scale_layer' _ hd _ _ (cast_price P z D u e x),
    scale_layer' _ hd _ _ cap, mul_sub]

/-- The surplus `h_q - u_q = (h_q - (1 - z_q))_+` of the stock assigned to `q`. -/
def surplus (P : Finset ℕ) (M : ℕ) (D : ℤ) (u : ℕ → ℕ) (q : ℕ) : ℝ :=
  max ((stockSum M D P.toList u q : ℝ) - ((D:ℝ) - u q)) 0 / D

theorem surplus_nonneg (P : Finset ℕ) (M : ℕ) (D : ℤ) (u : ℕ → ℕ) (hd : 0 < D) (q : ℕ) :
    0 ≤ surplus P M D u q :=
  div_nonneg (le_max_right _ _) (by exact_mod_cast hd.le)

variable {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

/-- **The full ledger**: all surpluses and all unassigned losses are at most
`E = Δ + 2 + 3 f₀`. -/
theorem SharpRecord.ledger (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (big : 2401 ≤ M)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (X : Finset ℕ) (hX : X ⊆ Ioc 0 M)
    (un : ∀ x ∈ X, ∀ q ∈ T.primeFactors, ∀ p ∈ T.primeFactors, ∀ j : ℕ, 2 ≤ j →
      x ≠ stockIndex q p j) :
    ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q +
      ∑ i ∈ X, loss T.primeFactors z i ≤ errorSize n M T := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast posD
  have nd := T.primeFactors.nodup_toList
  have pl : ∀ p ∈ T.primeFactors.toList, p.Prime := fun p hp =>
    (Nat.mem_primeFactors.mp (mem_toList.mp hp)).1
  have up (p) (m : p ∈ T.primeFactors.toList) : (u p:ℤ) ≤ D := by
    have h := mem_toList.mp m
    have a : (u p:ℝ) ≤ D := by
      rw [← scaleD p h]; exact mul_le_of_le_one_right dp.le (pz.unit p h).2
    exact_mod_cast a
  -- all assigned and unassigned losses fit below the stock
  have gb := general_budget M D T.primeFactors.toList u posD nd pl up X hX
    (fun x hx q hq p hp j hj => un x hx q (mem_toList.mp hq) p (mem_toList.mp hp) j hj)
  rw [show List.range' 1 M = intervalList M 0 from rfl, CapShift.cap_interval_sum, zero_add,
    ← List.sum_toFinset _ nd, toList_toFinset] at gb
  have gbR : (∑ p ∈ T.primeFactors, (stockSum M D T.primeFactors.toList u p:ℝ)) +
      D * ∑ i ∈ X, loss T.primeFactors z i ≤ D * stock T.primeFactors z M := by
    have a := (Int.cast_le (R := ℝ)).mpr gb
    simp only [Int.cast_add, Int.cast_sum, priceGap_cast T.primeFactors z D u posD scaleD] at a
    simpa only [stock, mul_sum] using a
  -- the fee decomposition
  have sp := fee_split D (entries M D T.primeFactors.toList u) (actual_good up)
  have spR := congrArg (fun x : ℤ => (x:ℝ)) sp
  simp only [Int.cast_add] at spR
  have feeR : (((entries M D T.primeFactors.toList u).map (fee D)).sum : ℝ) =
      D * fees T.primeFactors z := by
    unfold fees entries
    rw [List.map_map, ← List.sum_toFinset _ nd, toList_toFinset, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    simp only [Function.comp_apply, fee, ledgerEntry, Int.cast_sub, Int.cast_natCast,
      mul_sub, mul_one, scaleD p hp]
  have firstR : (((entries M D T.primeFactors.toList u).map (first D)).sum : ℝ) =
      ∑ p ∈ T.primeFactors,
        min ((D:ℝ) - u p) (stockSum M D T.primeFactors.toList u p : ℝ) := by
    unfold entries
    rw [List.map_map, ← List.sum_toFinset _ nd, toList_toFinset, Int.cast_sum]
    apply sum_congr rfl
    intro p _
    simp only [Function.comp_apply, first, fee, ledgerEntry, Int.cast_min, Int.cast_sub,
      Int.cast_natCast]
  have surR : (D:ℝ) * ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q =
      (∑ p ∈ T.primeFactors, (stockSum M D T.primeFactors.toList u p:ℝ)) -
      ∑ p ∈ T.primeFactors,
        min ((D:ℝ) - u p) (stockSum M D T.primeFactors.toList u p : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold surplus
    rw [mul_div_cancel₀ _ dp.ne']
    rcases le_total ((D:ℝ) - u p) (stockSum M D T.primeFactors.toList u p : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  -- witnesses, residuals, balance
  have wit : 3 * ((((entries M D T.primeFactors.toList u).map (witness D)).sum:ℤ):ℝ) ≤
      D * cost T.primeFactors z M s + 6*(D:ℝ) := by
    have w := witness_thirds M s D T.primeFactors.toList u posD nd pl up
    rw [CapShift.cap_interval_sum] at w
    have cap (x : ℕ) : (siteCap D T.primeFactors.toList u x : ℝ) =
        D * hotCapped T.primeFactors z x := by
      unfold siteCap hotCapped
      rw [← List.sum_toFinset _ nd, toList_toFinset, Int.cast_sum, mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [Int.cast_min, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        mul_min_of_nonneg _ _ dp.le, mul_one, ← mul_assoc, scaleD p hp, mul_comm]
    have site (x : ℕ) : (siteWeight D T.primeFactors.toList u x:ℝ) =
        D * layer (hotCapped T.primeFactors z x) := scale_layer' _ posD _ _ (cap x)
    have a := (Int.cast_le (R := ℝ)).mpr w
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sum, site,
      layer, cost, mul_sum] using a
  have res := r.residual_bound d al pz mg big posD scaleD
  have res' : (remaining T.primeFactors M D u : ℝ) ≤
      D * (shortfall A T.primeFactors z b + 3 * ((fringe T M).card:ℝ)) := by
    have := (div_le_iff₀ dp).mp res
    linarith
  have remR : (remaining T.primeFactors M D u : ℝ) =
      (((entries M D T.primeFactors.toList u).map
        (Erdos708.IntegralBound.residual D)).sum : ℝ) := rfl
  obtain ⟨bal, cp⟩ := r.balance big d al pz
  have c0 : 0 ≤ cost T.primeFactors z M s :=
    sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  -- assemble
  apply le_of_mul_le_mul_left _ dp
  rw [mul_add, surR]
  unfold errorSize
  have e1 : (D:ℝ) * (gap T.primeFactors z M s + stock T.primeFactors z M +
      shortfall A T.primeFactors z b) ≤ D * ((deficit n:ℝ) + fees T.primeFactors z) :=
    mul_le_mul_of_nonneg_left bal dp.le
  have e2 : (D:ℝ) * cost T.primeFactors z M s ≤ D * (2 * gap T.primeFactors z M s) :=
    mul_le_mul_of_nonneg_left cp dp.le
  have e3 : 0 ≤ (D:ℝ) * cost T.primeFactors z M s := mul_nonneg dp.le c0
  rw [firstR] at spR
  nlinarith

/-- `h_q` dominates any family of its assigned terms. -/
theorem stockSum_ge (P : Finset ℕ) (M : ℕ) (D : ℤ) (u : ℕ → ℕ) (posD : 0 < D)
    (pr : ∀ p ∈ P, p.Prime) (up : ∀ p ∈ P, (u p:ℤ) ≤ D) (q : ℕ) (hq : q ∈ P)
    (J : Finset (ℕ × ℕ))
    (hJ : ∀ x ∈ J, x.1 ∈ P ∧ 2 ≤ x.2 ∧ stockIndex q x.1 x.2 ≤ M) :
    ∑ x ∈ J, priceGap D P.toList u (stockIndex q x.1 x.2) ≤ stockSum M D P.toList u q := by
  have nd := P.nodup_toList
  have pl : ∀ p ∈ P.toList, p.Prime := fun p hp => pr p (mem_toList.mp hp)
  have upl : ∀ p ∈ P.toList, (u p:ℤ) ≤ D := fun p hp => up p (mem_toList.mp hp)
  have val (p j : ℕ) (hp : p ∈ P) (hj : 2 ≤ j) : stockTerm M D u q p j =
      if stockIndex q p j ≤ M then priceGap D P.toList u (stockIndex q p j) else 0 :=
    stock_value M D P.toList u q p j posD nd pl upl (mem_toList.mpr hq) (mem_toList.mpr hp) hj
  have e : stockSum M D P.toList u q =
      ∑ x ∈ P ×ˢ (List.range' 2 (M-1)).toFinset, stockTerm M D u q x.1 x.2 := by
    unfold stockSum stockBase
    rw [← List.sum_toFinset _ nd, toList_toFinset, Finset.sum_product]
    apply sum_congr rfl
    intro p _
    rw [← List.sum_toFinset _ (List.nodup_range' 1)]
  rw [e]
  have sub : J ⊆ P ×ˢ (List.range' 2 (M-1)).toFinset := by
    intro x hx
    obtain ⟨xP, x2, xM⟩ := hJ x hx
    refine mem_product.mpr ⟨xP, ?_⟩
    rw [List.mem_toFinset, List.mem_range'_1]
    refine ⟨x2, ?_⟩
    have pp := pr x.1 xP
    have h1 : x.1 ^ x.2 ≤ stockIndex q x.1 x.2 := by
      unfold stockIndex
      split
      · exact le_rfl
      · exact Nat.le_mul_of_pos_right _ (pr q hq).pos
    have h2 : x.2 < 2 ^ x.2 := Nat.lt_two_pow_self
    have h3 : 2 ^ x.2 ≤ x.1 ^ x.2 := Nat.pow_le_pow_left pp.two_le _
    omega
  calc ∑ x ∈ J, priceGap D P.toList u (stockIndex q x.1 x.2)
      = ∑ x ∈ J, stockTerm M D u q x.1 x.2 := by
        apply sum_congr rfl
        intro x hx
        obtain ⟨xP, x2, xM⟩ := hJ x hx
        rw [val x.1 x.2 xP x2, if_pos xM]
    _ ≤ ∑ x ∈ P ×ˢ (List.range' 2 (M-1)).toFinset, stockTerm M D u q x.1 x.2 := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro x hx _
        obtain ⟨xP, xj⟩ := mem_product.mp hx
        rw [List.mem_toFinset, List.mem_range'_1] at xj
        rw [val x.1 x.2 xP xj.1]
        split
        · exact gap_nonneg _ _ _ _
        · exact le_rfl

end
end Sharp708

#print axioms Sharp708.general_budget
#print axioms Sharp708.SharpRecord.ledger
#print axioms Sharp708.stockSum_ge

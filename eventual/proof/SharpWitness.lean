import SharpResidual

/-!
# Short intervals: `Σ w_q ≤ S/k + C_k/k` for every `k` (manuscript Section 5)

The manuscript bounds the witness terms by `Σ w_q ≤ εS + O_ε(1)` for each fixed `ε`
("by integration and π(y) = o(y)"). Paliy's `split_budget` is the case `ε = 1/3`
(from `π(N) ≤ N/3 + 2`). Here:

* `layer_kths`      : the layer-cake summation for a general constant `k`.
* `prime_kths`      : `k·#{distinct primes ≤ n} ≤ n + C_k` (from Paliy's `cheb`).
* `witness_kths`    : `k·Σ witness ≤ Σ siteWeight + C_k·D`.
* `split_budget_k`  : `fees + remainder + extraLoss ≤ stock + S/k + C_k/k + remaining/D`.
* `SharpRecord.remainders_k` : for sharp records,
  `F + remainder + extraLoss ≤ Δ + S/k + C_k/k + 3 f₀`.

`witness_kths` and `split_budget_k` follow Paliy's `witness_thirds` and `split_budget`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

def cutL (xs : List ℤ) (u : ℤ) : ℤ := (xs.map (fun x => min u x)).sum

theorem cutL_cons (a : ℤ) (xs : List ℤ) (u : ℤ) : cutL (a :: xs) u = min u a + cutL xs u := by
  simp [cutL]

theorem layerCount_cons (a : ℤ) (xs : List ℤ) (t : ℤ) :
    layerCount (a :: xs) t = (if t ≤ a then 1 else 0) + layerCount xs t := by
  unfold layerCount
  by_cases h : t ≤ a
  · simp [h]; ring
  · simp [h]

theorem cutL_step (xs : List ℤ) (u : ℤ) : cutL xs (u+1) = cutL xs u + layerCount xs (u+1) := by
  induction xs with
  | nil => simp [cutL, layerCount]
  | cons a xs ih =>
    rw [cutL_cons, cutL_cons, layerCount_cons, ih]
    by_cases h : u+1 ≤ a
    · rw [if_pos h, min_eq_left h, min_eq_left (by omega : u ≤ a)]; ring
    · rw [if_neg h, min_eq_right (by omega : a ≤ u+1), min_eq_right (by omega : a ≤ u)]; ring

theorem cutL_zero (xs : List ℤ) (h : ∀ x ∈ xs, 0 ≤ x) : cutL xs 0 = 0 := by
  induction xs with
  | nil => simp [cutL]
  | cons a xs ih =>
    rw [cutL_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      min_eq_left (h a List.mem_cons_self)]
    rfl

theorem cutL_le (xs : List ℤ) (u : ℤ) : cutL xs u ≤ xs.sum := by
  induction xs with
  | nil => simp [cutL]
  | cons a xs ih =>
    rw [cutL_cons, List.sum_cons]
    exact add_le_add (min_le_right _ _) ih

theorem cutL_top (xs : List ℤ) (u : ℤ) (h : ∀ x ∈ xs, x ≤ u) : cutL xs u = xs.sum := by
  induction xs with
  | nil => simp [cutL]
  | cons a xs ih =>
    rw [cutL_cons, List.sum_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      min_eq_right (h a List.mem_cons_self)]

theorem layer_kths (k C : ℕ) (fees sites : List ℤ) (D : ℤ) (pos : 0 ≤ D)
    (hf : ∀ x ∈ fees, 0 ≤ x ∧ x ≤ D) (hs : ∀ x ∈ sites, 0 ≤ x)
    (hc : ∀ t : ℤ, 0 < t → (k:ℤ) * layerCount fees t ≤ layerCount sites t + C) :
    (k:ℤ) * fees.sum ≤ sites.sum + C*D := by
  have ht : ∀ m : ℕ, (k:ℤ) * cutL fees m ≤ cutL sites m + C*(m:ℤ) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, cutL_zero fees (fun x h => (hf x h).1), cutL_zero sites hs]
      simp
    | succ m ih =>
      have c := hc ((m:ℤ)+1) (by positivity)
      rw [Nat.cast_succ, cutL_step fees, cutL_step sites, mul_add]
      linarith
  have h := ht D.toNat
  rw [Int.toNat_of_nonneg pos, cutL_top fees D (fun x hx => (hf x hx).2)] at h
  have := cutL_le sites D
  linarith

theorem prime_density (k : ℕ) : ∀ᶠ m : ℕ in atTop, k * (Nat.primesLE m).card ≤ m := by
  have tl : Tendsto (fun m : ℕ => Real.log ((m:ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [cheb, tl.eventually (eventually_ge_atTop (1.41 * (k:ℝ) + 1))] with m hm hl
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have lp : 0 < Real.log ((m:ℝ)+1) := by linarith
  have key : (k:ℝ) * (Nat.primesLE m).card ≤ m := by
    calc (k:ℝ) * (Nat.primesLE m).card
        ≤ k * (1.41 * m / Real.log ((m:ℝ)+1)) := mul_le_mul_of_nonneg_left hm k0
      _ = (1.41 * k) * m / Real.log ((m:ℝ)+1) := by ring
      _ ≤ m := by
        rw [div_le_iff₀ lp]
        nlinarith
  exact_mod_cast key

theorem prime_kths (k : ℕ) : ∃ C : ℕ, ∀ (ps : List ℕ) (n : ℕ), ps.Nodup →
    (∀ p ∈ ps, p.Prime ∧ p ≤ n) → k * ps.length ≤ n + C := by
  obtain ⟨N0, h0⟩ := eventually_atTop.mp (prime_density k)
  refine ⟨k * (N0 + 1), ?_⟩
  intro ps n nd h
  have sub : ps.toFinset ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨pr, le⟩ := h p (List.mem_toFinset.mp hp)
    exact Nat.mem_primesLE.mpr ⟨le, pr⟩
  have len : ps.length ≤ (Nat.primesLE n).card := by
    rw [← List.toFinset_card_of_nodup nd]; exact card_le_card sub
  rcases le_total N0 n with big | small
  · have := h0 n big
    nlinarith [Nat.mul_le_mul_left k len]
  · have c : (Nat.primesLE n).card ≤ N0 + 1 := by
      have : Nat.primesLE n ⊆ Finset.range (N0+1) := by
        intro p hp
        have := (Nat.mem_primesLE.mp hp).1
        exact Finset.mem_range.mpr (by omega)
      simpa using card_le_card this
    nlinarith [Nat.mul_le_mul_left k (len.trans c)]

theorem witness_kths (k C : ℕ)
    (hC : ∀ (ps : List ℕ) (n : ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime ∧ p ≤ n) →
      k * ps.length ≤ n + C)
    (M s : ℕ) (D : ℤ) (ps : List ℕ) (u : ℕ → ℕ)
    (hd : 0 < D) (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) (hi : ∀ p ∈ ps, (u p : ℤ) ≤ D) :
    (k:ℤ) * ((entries M D ps u).map (witness D)).sum ≤
      ((intervalList M s).map (siteWeight D ps u)).sum + C*D := by
  let es := entries M D ps u
  let ws := (intervalList M s).map (siteWeight D ps u)
  have bound (e) (he : e ∈ es) : 0 ≤ witness D e ∧ witness D e ≤ D := by
    have g : good D e := actual_good hi e he
    unfold good at g
    unfold witness fee
    omega
  have w := actual_witnesses (M := M) (D := D) (z := u) s D D nd pr
    (fun e he _ => (bound e he).2) (fun e he _ => (bound e he).2)
  apply layer_kths _ _ _ _ _ hd.le
  · intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    exact bound e he
  · intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    unfold siteWeight capped hinge
    omega
  · intro t ht
    let active := es.filter (fun e => decide (t ≤ witness D e))
    let n := (ws.filter (fun v => decide (t ≤ v))).length
    have ad : (active.map Entry.p).Nodup := (List.filter_sublist.map Entry.p).nodup w.distinct
    have cnt := hC _ n ad (by
      intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      obtain ⟨m, l⟩ := List.mem_filter.mp he
      have many : (e.p:ℤ) ≤ n := w.many e m t ht (of_decide_eq_true l)
      exact ⟨pr _ (by rw [← entry_labels M D ps u]; exact List.mem_map_of_mem m), by omega⟩)
    rw [List.length_map] at cnt
    change (k:ℤ) * layerCount (es.map (witness D)) t ≤ layerCount ws t + C
    unfold layerCount
    rw [List.filter_map, List.length_map]
    exact_mod_cast cnt

theorem scale_layer' (D : ℤ) (hd : 0 < D) (v : ℤ) (w : ℝ)
    (e : (v:ℝ) = D*w) : (capped D v : ℝ) = D * layer w := by
  have dp : 0 ≤ (D:ℝ) := by exact_mod_cast hd.le
  simp only [capped, hinge, layer, Int.cast_min, Int.cast_max, Int.cast_sub, Int.cast_zero, e,
    mul_min_of_nonneg _ _ dp, mul_max_of_nonneg _ _ dp, mul_sub, mul_one, mul_zero]

/-- Paliy's `split_budget` with `1/3` replaced by `1/k`. -/
theorem split_budget_k (k C : ℕ) (kpos : 0 < k)
    (hC : ∀ (ps : List ℕ) (n : ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime ∧ p ≤ n) →
      k * ps.length ≤ n + C)
    (P : Finset ℕ) (M s : ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ)
    (hd : 0 < D) (e : ∀ p ∈ P, (D:ℝ)*z p = u p)
    (pr : ∀ p ∈ P, p.Prime) (hi : ∀ p ∈ P, z p ≤ 1) :
    fees P z + remainder P z M + extraLoss P z M ≤
      stock P z M + cost P z M s / k + (C:ℝ) / k + (remaining P M D u : ℝ) / D := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have kp : 0 < (k:ℝ) := by exact_mod_cast kpos
  have nd := P.nodup_toList
  have pl := fun p hp => pr p (mem_toList.mp hp)
  have up (p) (m : p ∈ P.toList) : (u p:ℤ) ≤ D := by
    have h := mem_toList.mp m
    have a : (u p:ℝ) ≤ D := by rw [← e p h]; exact mul_le_of_le_one_right dp.le (hi p h)
    exact_mod_cast a
  have cap (x : ℕ) : (siteCap D P.toList u x : ℝ) = D * hotCapped P z x := by
    unfold siteCap hotCapped
    rw [← List.sum_toFinset _ nd, toList_toFinset, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [Int.cast_min, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      mul_min_of_nonneg _ _ dp.le, mul_one, ← mul_assoc, e p hp, mul_comm]
  have site (x : ℕ) : (siteWeight D P.toList u x:ℝ) = D * layer (hotCapped P z x) :=
    scale_layer' _ hd _ _ (cap x)
  have st := double_budget M D P.toList u hd nd pl up
  rw [show List.range' 1 M = intervalList M 0 from rfl, CapShift.cap_interval_sum, zero_add,
    ← List.sum_toFinset _ nd, toList_toFinset] at st
  have stockLe : (∑ p ∈ P, (stockSum M D P.toList u p:ℝ)) + D * extraLoss P z M ≤
      D * stock P z M := by
    have a := (Int.cast_le (R := ℝ)).mpr st
    simp only [Int.cast_add, Int.cast_sum, priceGap, Int.cast_sub, site,
      fun x => scale_layer' _ hd _ _ (cast_price P z D u e x)] at a
    simpa only [stock, extraLoss, loss, mul_sum, mul_sub] using a
  let es := entries M D P.toList u
  have wit : (k:ℝ) * (((es.map (witness D)).sum:ℤ):ℝ) ≤ D * cost P z M s + C*(D:ℝ) := by
    have w := witness_kths k C hC M s D P.toList u hd nd pl up
    rw [CapShift.cap_interval_sum] at w
    have a := (Int.cast_le (R := ℝ)).mpr w
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_sum, site, es,
      layer, cost, mul_sum] using a
  have wit' : (((es.map (witness D)).sum:ℤ):ℝ) ≤
      D * (cost P z M s / k) + D * ((C:ℝ) / k) := by
    have e1 : D * (cost P z M s / k) + D * ((C:ℝ) / k) =
        (D * cost P z M s + C*(D:ℝ)) / k := by ring
    rw [e1, le_div_iff₀ kp]
    linarith
  have sp := fee_split D es (actual_good up)
  have left : (D:ℝ) * (fees P z + remainder P z M) ≤
      ((es.map (fee D)).sum:ℝ) + (∑ p ∈ P, (stockSum M D P.toList u p:ℝ)) -
      ((es.map (first D)).sum:ℝ) := by
    unfold fees remainder es entries
    rw [List.map_map, List.map_map, ← List.sum_toFinset _ nd, ← List.sum_toFinset _ nd,
      toList_toFinset, Int.cast_sum, Int.cast_sum, ← sum_add_distrib, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have m := mem_toList.mpr hp
    have l := pure_le_stock M D P.toList u p _ hd m (pr p hp) (up p m) (e p hp)
    simp only [Function.comp_apply, first, fee, ledgerEntry, Int.cast_min, Int.cast_sub,
      Int.cast_natCast, mul_add, mul_max_of_nonneg _ _ dp.le, mul_sub, mul_one, mul_zero,
      e p hp]
    rcases le_total ((D:ℝ) - u p) (stockSum M D P.toList u p:ℝ) with h|h
    · rw [min_eq_left h]
      exact add_le_of_le_sub_left (max_le (by linarith) (by linarith))
    · rw [min_eq_right h, max_eq_right (by linarith)]
      linarith
  have a := congrArg (fun x : ℤ => (x:ℝ)) sp
  simp only [Int.cast_add] at a
  apply le_of_mul_le_mul_left _ dp
  rw [mul_add _ _ (_ / _), mul_div_cancel₀ _ dp.ne']
  change _ ≤ _ + ((es.map (Erdos708.IntegralBound.residual D)).sum:ℝ)
  linarith

variable {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

/-- For sharp records: `F + (retained rounding terms) ≤ Δ + S/k + C_k/k + 3 f₀`. -/
theorem SharpRecord.remainders_k (k C : ℕ) (kpos : 0 < k)
    (hC : ∀ (ps : List ℕ) (n : ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime ∧ p ≤ n) →
      k * ps.length ≤ n + C)
    (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (big : 2401 ≤ M)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p) :
    gap T.primeFactors z M s + remainder T.primeFactors z M + extraLoss T.primeFactors z M ≤
      (deficit n:ℝ) + cost T.primeFactors z M s / k + (C:ℝ) / k +
        3 * ((fringe T M).card:ℝ) := by
  have v := r.residual_bound d al pz mg big posD scaleD
  have p : ∀ q ∈ T.primeFactors, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hi := fun q h => (pz.unit q h).2
  have x := split_budget_k k C kpos hC T.primeFactors M s z D u posD scaleD p hi
  have y := pz.budget al r.size r.sub
  linarith

end
end Sharp708

#print axioms Sharp708.layer_kths
#print axioms Sharp708.prime_kths
#print axioms Sharp708.split_budget_k
#print axioms Sharp708.SharpRecord.remainders_k

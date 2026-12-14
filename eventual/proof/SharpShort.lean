import SharpShortA

/-!
# Short intervals: `U = o(n)` (end of manuscript Section 6, start of Section 7)

`U = Σ_a (2 - W(b_a))_+` is Paliy's `shortfall`. For sharp records with `Δ ≤ K√n` and every
`ε > 0`, eventually `U ≤ ε n` (`sharp_shortfall`).

Proof as in the manuscript. Write `ρ_q = residual_q / D` (the manuscript's `c_q`).

* private primes (`E_q = 1`) are at most `2n`, so there are `o(n)` of them;
* at most `4n/B` primes have `E_q ≥ B`;
* a row `b_a ≤ M` contains at most two prime occurrences with `2 ≤ E_q < B`; one such
  occurrence has share `≤ u(b_a)/2` by the cofactor test (7), two leave a cofactor `≤ B³`,
  whose price is `o(1)` (`sharp_small_mass`), so the shares are `≤ u(b_a)/2 + o(1)`.

Hence `Σ ρ_q ≤ U/2 + o(n) + 4n/B`, and (5) with the witness bound gives
`U ≤ Δ + 2 + Σ ρ_q`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

variable {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

/-- The residual cost of the prime `q`, in integer units of `D` (manuscript: `D·c_q`). -/
def resid (T M : ℕ) (D : ℤ) (u : ℕ → ℕ) (q : ℕ) : ℤ :=
  Erdos708.IntegralBound.residual D (ledgerEntry M D (primesOf T) u q)

theorem resid_bounds (up : ∀ p ∈ T.primeFactors, (u p:ℤ) ≤ D)
    (q : ℕ) (hq : q ∈ T.primeFactors) :
    0 ≤ resid T M D u q ∧ resid T M D u q ≤ D - u q := by
  have he : ledgerEntry M D (primesOf T) u q ∈ entries M D (primesOf T) u :=
    List.mem_map_of_mem (mem_toList.mpr hq)
  have g := actual_good (fun p hp => up p (mem_toList.mp hp)) _ he
  unfold good at g
  have ez : (ledgerEntry M D (primesOf T) u q).z = (u q : ℤ) := rfl
  unfold resid Erdos708.IntegralBound.residual fee
  omega

/-- The cofactor test (7): `c_q ≤ (2 - z_q - W(d))_+` for `q d ≤ M`. -/
theorem resid_test (up : ∀ p ∈ T.primeFactors, (u p:ℤ) ≤ D)
    (q : ℕ) (hq : q ∈ T.primeFactors) (ys : List ℕ) (sub : ys ⊆ primesOf T)
    (hm : q * product ys ≤ M) :
    resid T M D u q ≤ max (2*D - (u q:ℤ) - ((ys.map u).sum:ℤ)) 0 := by
  let es := entries M D (primesOf T) u
  have pr : ∀ p ∈ primesOf T, Nat.Prime p := fun _ hp =>
    (Nat.mem_primeFactors.mp (mem_toList.mp hp)).1
  have zp := fun p hp => up p (mem_toList.mp hp)
  have hg : ∀ e ∈ es, good D e := actual_good zp
  let c := fun p => (resid T M D u p).toNat
  have h : LedgerBounds M D es u c (fun _ => 1) :=
    actual_ledger c (fun _ => 1) T.primeFactors.nodup_toList pr zp
      (fun p _ => by
        change ((1 * c p : ℕ) : ℤ) = _
        rw [one_mul]
        exact Int.toNat_of_nonneg (le_max_right _ _))
  let e := ledgerEntry M D (primesOf T) u q
  have he : e ∈ es := List.mem_map_of_mem (mem_toList.mpr hq)
  have sb : ys ⊆ es.map Entry.p := by
    rw [show es.map Entry.p = primesOf T from entry_labels _ _ _ _]
    exact sub
  obtain ⟨V, hs, hd⟩ := h.cofactor e he ys sb hm
  exact residual_test D _ V e (hg e he) hs hd

/-- In a row `x ≤ M`, every prime occurrence has `c_q ≤ u(x)`. -/
theorem resid_row (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (up : ∀ p ∈ T.primeFactors, (u p:ℤ) ≤ D)
    (x : ℕ) (xpos : 0 < x) (xM : x ≤ M) (sub : x.primeFactorsList ⊆ primesOf T)
    (q : ℕ) (hq : q ∈ x.primeFactorsList) :
    (resid T M D u q : ℝ) ≤ D * max (2 - mass T.primeFactors z x) 0 := by
  have perm := List.perm_cons_erase hq
  have hm : q * product (x.primeFactorsList.erase q) ≤ M := by
    have e := product_perm perm
    rw [factor_prod x xpos, product] at e
    rw [← e]; exact xM
  have t := resid_test (M := M) up q (mem_toList.mp (sub hq)) _
    (fun _ h => sub (List.mem_of_mem_erase h)) hm
  have e0 : (x.primeFactorsList.map u).sum =
      u q + ((x.primeFactorsList.erase q).map u).sum := by
    rw [(perm.map u).sum_eq]; simp
  have t1 : resid T M D u q ≤ max (2*D - ((x.primeFactorsList.map u).sum:ℤ)) 0 := by
    rw [e0, Nat.cast_add]; omega
  have t2 := (Int.cast_le (R := ℝ)).mpr t1
  simp only [Int.cast_natCast, Int.cast_max, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_zero, factor_price T.primeFactors x sub u z D scaleD] at t2
  have dp : (0:ℝ) < D := by exact_mod_cast posD
  rw [mul_max_of_nonneg _ _ dp.le, mul_zero, mul_sub, mul_comm (D:ℝ) 2]
  exact t2

/-- The share of `q` per occurrence, for primes of multiplicity in `[2, B)`. -/
def midShare (T M : ℕ) (D : ℤ) (u : ℕ → ℕ) (B : ℕ) (q : ℕ) : ℝ :=
  if 2 ≤ T.factorization q ∧ T.factorization q < B then
    (resid T M D u q : ℝ) / D / T.factorization q else 0

/-- The per-row estimate for primes of multiplicity in `[2, B)`. -/
theorem middle_row (B : ℕ) (hB : 2 ≤ B) (η : ℝ) (hη : 0 ≤ η)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (unit : ∀ p ∈ T.primeFactors, 0 ≤ z p ∧ z p ≤ 1) (Tpos : 0 < T)
    (expo : ∀ p ∈ T.primeFactors, 2 ≤ T.factorization p →
      M^19 < T.factorization p ^ 40 * p ^ 38)
    (hM : B^120 ≤ M^19)
    (small : ∀ y : ℕ, 0 < y → y ≤ B^3 → mass T.primeFactors z y ≤ η)
    (x : ℕ) (xpos : 0 < x) (xM : x ≤ M) (xT : x ∣ T) :
    mass T.primeFactors (midShare T M D u B) x ≤
      max (2 - mass T.primeFactors z x) 0 / 2 + η / 2 := by
  have dp : (0:ℝ) < D := by exact_mod_cast posD
  have up : ∀ p ∈ T.primeFactors, (u p:ℤ) ≤ D := by
    intro p hp
    have a : (u p:ℝ) ≤ D := by
      rw [← scaleD p hp]; exact mul_le_of_le_one_right dp.le (unit p hp).2
    exact_mod_cast a
  have subF : x.primeFactors ⊆ T.primeFactors := Nat.primeFactors_mono xT Tpos.ne'
  have sub : x.primeFactorsList ⊆ primesOf T := by
    intro p hp
    obtain ⟨pr, dv⟩ := (Nat.mem_primeFactorsList xpos.ne').mp hp
    exact mem_toList.mpr ((Nat.mem_primeFactors_of_ne_zero Tpos.ne').mpr ⟨pr, dv.trans xT⟩)
  have prl : ∀ p ∈ x.primeFactorsList, p.Prime := fun p hp =>
    ((Nat.mem_primeFactorsList xpos.ne').mp hp).1
  have key : (x.primeFactorsList.map (midShare T M D u B)).sum =
      ((x.primeFactorsList.filter
        (fun q => decide (2 ≤ T.factorization q ∧ T.factorization q < B))).map
        (fun q => (resid T M D u q : ℝ) / D / T.factorization q)).sum :=
    sum_map_ite' x.primeFactorsList
      (fun q => 2 ≤ T.factorization q ∧ T.factorization q < B)
      (fun q => (resid T M D u q : ℝ) / D / T.factorization q)
  rw [mass_list _ _ x subF]
  refine le_trans (le_of_eq key) ?_
  obtain ⟨ms, hms⟩ : ∃ ms, ms = x.primeFactorsList.filter
    (fun q => decide (2 ≤ T.factorization q ∧ T.factorization q < B)) := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = x.primeFactorsList.filter
    (fun q => !decide (2 ≤ T.factorization q ∧ T.factorization q < B)) := ⟨_, rfl⟩
  rw [← hms]
  have perm : (ms ++ rs).Perm x.primeFactorsList := by
    rw [hms, hrs]; exact List.filter_append_perm _ _
  have prod : product ms * product rs = x := by
    rw [← product_append', product_perm perm, factor_prod x xpos]
  have rpos : 0 < product rs := product_pos' rs (fun y hy => by
    rw [hrs] at hy; exact (prl y (List.mem_filter.mp hy).1).pos)
  have u0 : 0 ≤ max (2 - mass T.primeFactors z x) 0 := le_max_right _ _
  have fact (q) (hq : q ∈ ms) : q ∈ T.primeFactors ∧ (2:ℝ) ≤ T.factorization q ∧
      M^19 < B^40 * q^38 ∧ 0 ≤ (resid T M D u q : ℝ) / D ∧
      (resid T M D u q : ℝ) / D ≤ 1 - z q ∧
      (resid T M D u q : ℝ) / D ≤ max (2 - mass T.primeFactors z x) 0 := by
    rw [hms] at hq
    obtain ⟨ql, hd⟩ := List.mem_filter.mp hq
    obtain ⟨m2, mB⟩ := of_decide_eq_true hd
    have qP : q ∈ T.primeFactors := mem_toList.mp (sub ql)
    have ex' : M^19 < B^40 * q^38 := lt_of_lt_of_le (expo q qP m2)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left mB.le 40))
    obtain ⟨r0, r1⟩ := resid_bounds (M := M) up q qP
    have r0' : (0:ℝ) ≤ resid T M D u q := by exact_mod_cast r0
    have r1' : (resid T M D u q : ℝ) ≤ D - u q := by exact_mod_cast r1
    have row := resid_row posD scaleD up x xpos xM sub q ql
    have sc := scaleD q qP
    refine ⟨qP, by exact_mod_cast m2, ex', div_nonneg r0' dp.le, ?_, ?_⟩
    · rw [div_le_iff₀ dp]; linarith
    · rw [div_le_iff₀ dp]; linarith
  have half (q) (hq : q ∈ ms) : (resid T M D u q : ℝ) / D / T.factorization q ≤
      (resid T M D u q : ℝ) / D / 2 := by
    obtain ⟨_, m2, _, r0, _, _⟩ := fact q hq
    exact div_le_div_of_nonneg_left r0 (by norm_num) m2
  clear hms key
  rcases ms with _ | ⟨p, _ | ⟨q, _ | ⟨t, rest⟩⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    linarith
  · obtain ⟨_, _, _, r0, _, r2⟩ := fact p (by simp)
    have h1 := half p (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith
  · obtain ⟨pP, _, exp, _, p1, _⟩ := fact p (by simp)
    obtain ⟨qP, _, exq, _, q1, _⟩ := fact q (by simp)
    have h1 := half p (by simp)
    have h2 := half q (by simp)
    have pp := (Nat.mem_primeFactors.mp pP).1
    have qp := (Nat.mem_primeFactors.mp qP).1
    have e : product [p, q] = p * q := by simp [product]
    rw [e] at prod
    have le3 : product rs ≤ B^3 :=
      two_big M B p q _ exp exq (by rw [prod]; exact xM) (by omega)
    have sm := small _ rpos le3
    have ms1 : mass T.primeFactors z x =
        z p + z q + mass T.primeFactors z (product rs) := by
      rw [← prod, mass_mul _ _ (Nat.mul_pos pp.pos qp.pos).ne' rpos.ne',
        mass_mul _ _ pp.ne_zero qp.ne_zero, prime_mass _ _ pp, prime_mass _ _ qp,
        if_pos pP, if_pos qP]
    have m0 := le_max_left (2 - mass T.primeFactors z x) 0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith
  · exfalso
    obtain ⟨_, _, exp, _⟩ := fact p (by simp)
    obtain ⟨_, _, exq, _⟩ := fact q (by simp)
    obtain ⟨_, _, ext, _⟩ := fact t (by simp)
    have dv : p * q * t ∣ x := ⟨product rest * product rs, by
      rw [← prod]; simp only [product]; ring⟩
    exact three_big M B p q t exp exq ext ((Nat.le_of_dvd xpos dv).trans xM) hM

/-- Summing the row estimate: the primes of multiplicity in `[2, B)` cost `≤ U/2 + ηn/2`. -/
theorem SharpRecord.middle_sum (B : ℕ) (hB : 2 ≤ B) (η : ℝ) (hη : 0 ≤ η)
    (r : SharpRecord n A M s) (d : Demand A M s (g n) T) (al : Allocation A T b)
    (pz : Prices T M s (g n) z) (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1))
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (hM : B^120 ≤ M^19)
    (small : ∀ y : ℕ, 0 < y → y ≤ B^3 → mass T.primeFactors z y ≤ η) :
    ∑ q ∈ T.primeFactors.filter
        (fun q => 2 ≤ T.factorization q ∧ T.factorization q < B),
        (resid T M D u q : ℝ) / D ≤
      shortfall A T.primeFactors z b / 2 + η / 2 * n := by
  have bp (x) (m : x ∈ A) := Nat.pos_of_dvd_of_pos (al.divides x m)
    ((show 0 < 2 by decide).trans_le (r.bound x m).1)
  have total : ∑ x ∈ A, mass T.primeFactors (midShare T M D u B) (b x) =
      mass T.primeFactors (midShare T M D u B) T :=
    (mass_product A _ _ b bp).symm.trans (congrArg _ al.total)
  have lhs : ∑ q ∈ T.primeFactors.filter
        (fun q => 2 ≤ T.factorization q ∧ T.factorization q < B),
        (resid T M D u q : ℝ) / D = mass T.primeFactors (midShare T M D u B) T := by
    unfold mass
    rw [sum_filter]
    apply sum_congr rfl
    intro q _
    unfold midShare
    split
    · rename_i h
      have ne : (T.factorization q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_mul_cancel₀ _ ne]
    · simp
  rw [lhs, ← total]
  have row (x) (m : x ∈ A) := middle_row (D := D) (u := u) B hB η hη posD scaleD pz.unit d.pos
    (fun p hp h2 => r.exponent d mg p hp (Or.inl h2)) hM small (b x) (bp x m)
    ((Nat.le_of_dvd ((show 0 < 2 by decide).trans_le (r.bound x m).1)
      (al.divides x m)).trans (r.bound x m).2)
    (by rw [← al.total]; exact dvd_prod_of_mem b m)
  refine (sum_le_sum row).trans (le_of_eq ?_)
  unfold shortfall
  rw [sum_add_distrib, ← sum_div, sum_const, r.size, nsmul_eq_mul]
  ring

theorem remaining_eq (T M : ℕ) (D : ℤ) (u : ℕ → ℕ) :
    remaining T.primeFactors M D u = ∑ q ∈ T.primeFactors, resid T M D u q := by
  unfold remaining entries resid
  rw [List.map_map, ← List.sum_toFinset _ T.primeFactors.nodup_toList, toList_toFinset]
  rfl

/-- `Σ_q c_q ≤ U/2 + ηn/2 + #{E_q = 1} + #{E_q ≥ B}`. -/
theorem SharpRecord.remaining_split (B : ℕ) (hB : 2 ≤ B) (η : ℝ) (hη : 0 ≤ η)
    (r : SharpRecord n A M s) (d : Demand A M s (g n) T) (al : Allocation A T b)
    (pz : Prices T M s (g n) z) (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1))
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (hM : B^120 ≤ M^19)
    (small : ∀ y : ℕ, 0 < y → y ≤ B^3 → mass T.primeFactors z y ≤ η) :
    (remaining T.primeFactors M D u : ℝ) / D ≤
      shortfall A T.primeFactors z b / 2 + η / 2 * n +
        ((T.primeFactors.filter (fun q => T.factorization q = 1)).card : ℝ) +
        ((T.primeFactors.filter (fun q => B ≤ T.factorization q)).card : ℝ) := by
  have dp : (0:ℝ) < D := by exact_mod_cast posD
  have up : ∀ p ∈ T.primeFactors, (u p:ℤ) ≤ D := by
    intro p hp
    have a : (u p:ℝ) ≤ D := by
      rw [← scaleD p hp]; exact mul_le_of_le_one_right dp.le (pz.unit p hp).2
    exact_mod_cast a
  have mid := r.middle_sum B hB η hη d al pz mg posD scaleD hM small
  rw [remaining_eq, Int.cast_sum, sum_div,
    ← sum_filter_add_sum_filter_not T.primeFactors
      (fun q => 2 ≤ T.factorization q ∧ T.factorization q < B)]
  have one (q) (hq : q ∈ T.primeFactors) : (resid T M D u q : ℝ) / D ≤ 1 := by
    obtain ⟨_, r1⟩ := resid_bounds (M := M) up q hq
    have r1' : (resid T M D u q : ℝ) ≤ D - u q := by exact_mod_cast r1
    rw [div_le_one dp]
    have : (0:ℝ) ≤ u q := Nat.cast_nonneg _
    linarith
  have c1 : ∑ q ∈ T.primeFactors.filter
      (fun q => ¬ (2 ≤ T.factorization q ∧ T.factorization q < B)),
      (resid T M D u q : ℝ) / D ≤ ((T.primeFactors.filter
      (fun q => ¬ (2 ≤ T.factorization q ∧ T.factorization q < B))).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    apply sum_le_sum
    intro q hq
    simpa using one q (mem_filter.mp hq).1
  have c2 : (T.primeFactors.filter
      (fun q => ¬ (2 ≤ T.factorization q ∧ T.factorization q < B))).card ≤
      (T.primeFactors.filter (fun q => T.factorization q = 1)).card +
      (T.primeFactors.filter (fun q => B ≤ T.factorization q)).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro q hq
    obtain ⟨qP, hn⟩ := mem_filter.mp hq
    obtain ⟨qpr, qdv, _⟩ := Nat.mem_primeFactors.mp qP
    have e1 : 0 < T.factorization q := qpr.factorization_pos_of_dvd d.pos.ne' qdv
    rw [mem_union, mem_filter, mem_filter]
    by_cases h1 : T.factorization q = 1
    · exact Or.inl ⟨qP, h1⟩
    · exact Or.inr ⟨qP, by omega⟩
  have c2' : ((T.primeFactors.filter
      (fun q => ¬ (2 ≤ T.factorization q ∧ T.factorization q < B))).card : ℝ) ≤
      ((T.primeFactors.filter (fun q => T.factorization q = 1)).card : ℝ) +
      ((T.primeFactors.filter (fun q => B ≤ T.factorization q)).card : ℝ) := by
    exact_mod_cast c2
  linarith

/-- Private primes are at most `2n`, hence few. -/
theorem SharpRecord.private_card (k C : ℕ)
    (hC : ∀ (ps : List ℕ) (n : ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime ∧ p ≤ n) →
      k * ps.length ≤ n + C)
    (r : SharpRecord n A M s) (d : Demand A M s (g n) T) (al : Allocation A T b) :
    k * (T.primeFactors.filter (fun q => T.factorization q = 1)).card ≤ 2*n + C := by
  have h := hC (T.primeFactors.filter (fun q => T.factorization q = 1)).toList (2*n)
    (nodup_toList _) (fun p hp => by
      obtain ⟨pP, e⟩ := mem_filter.mp (mem_toList.mp hp)
      exact ⟨(Nat.mem_primeFactors.mp pP).1, r.private_le d al p pP e⟩)
  rwa [length_toList] at h

/-- At most `4n/B` primes have multiplicity at least `B`. -/
theorem SharpRecord.big_card (B N : ℕ) (hB : 2 ≤ B)
    (hN : ∀ (M p E : ℕ), N ≤ M → 2 ≤ p → B ≤ E → M^19 < E^40 * p^38 → M^B ≤ p^(4*E))
    (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (hM : N ≤ M) :
    B * (T.primeFactors.filter (fun q => B ≤ T.factorization q)).card ≤ 4*n := by
  have M2 : 2 ≤ M := by have := r.lt_top; have := r.big; omega
  have le : T ≤ M^n := by
    have pos : 0 < ∏ a ∈ A, a :=
      Finset.prod_pos (fun a ha => by have := (r.bound a ha).1; omega)
    have h1 := Nat.le_of_dvd pos d.divides
    have h2 : ∏ a ∈ A, a ≤ M^A.card :=
      Finset.prod_le_pow_card _ _ _ (fun a ha => (r.bound a ha).2)
    rw [r.size] at h2
    exact h1.trans h2
  apply big_count M n B T _ M2 d.pos le (filter_subset _ _)
  intro p hp
  obtain ⟨pP, hE⟩ := mem_filter.mp hp
  exact hN M p _ hM (Nat.mem_primeFactors.mp pP).1.two_le hE
    (r.exponent d mg p pP (Or.inl (hB.trans hE)))

/-- `k a ≤ m n` and `k ε > 16 m` give `a ≤ εn/16`. -/
theorem count_le (k a ε n m : ℝ) (kpos : 0 < k) (npos : 0 < n) (h1 : 16 * m < k * ε)
    (h : k * a ≤ m * n) : a ≤ ε / 16 * n := by
  have h3 : 0 < (k * ε - 16 * m) * n := mul_pos (by linarith) npos
  by_contra hcon
  push Not at hcon
  have h4 : k * (ε / 16 * n) < k * a := mul_lt_mul_of_pos_left hcon kpos
  nlinarith

theorem deficit_small (K N1 n : ℕ) (ε : ℝ) (Δ : ℕ) (hε : 0 < ε)
    (hN1 : (4 * (K:ℝ) + 8) / ε < N1) (hn : N1^2 ≤ n) (n1 : 1 ≤ n) (hΔ : Δ ≤ K * n.sqrt) :
    2 * (Δ : ℝ) + 4 ≤ ε / 2 * n := by
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  rw [← ht] at hΔ
  have d1 : (Δ : ℝ) ≤ K * (t:ℝ) := by exact_mod_cast hΔ
  have t1 : N1 ≤ t := by rw [ht]; exact Nat.le_sqrt'.mpr hn
  have t2 : t * t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have t3 : 1 ≤ t := by rw [ht]; exact Nat.le_sqrt.mpr (by omega)
  have t1' : (N1:ℝ) ≤ t := by exact_mod_cast t1
  have t2' : (t:ℝ) * t ≤ n := by exact_mod_cast t2
  have t3' : (1:ℝ) ≤ t := by exact_mod_cast t3
  have h0 : 4 * (K:ℝ) + 8 < (N1:ℝ) * ε := (div_lt_iff₀ hε).mp hN1
  have h1 : 4 * (K:ℝ) + 8 < (t:ℝ) * ε := lt_of_lt_of_le h0
    (mul_le_mul_of_nonneg_right t1' hε.le)
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have h2 : (4 * (K:ℝ) + 8) * t ≤ (t:ℝ) * ε * t :=
    mul_le_mul_of_nonneg_right h1.le (by linarith)
  have h3 : (t:ℝ) * ε * t ≤ ε * n := by
    have : (t:ℝ) * ε * t = ε * ((t:ℝ) * t) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left t2' hε.le
  nlinarith

/-- **`U = o(n)`** for sharp records with `Δ ≤ K√n`. -/
theorem sharp_shortfall (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      shortfall A T.primeFactors z b ≤ ε * n := by
  obtain ⟨B0, hB0⟩ := exists_nat_gt (64 / ε)
  obtain ⟨B, hB, hBle⟩ : ∃ B : ℕ, 2 ≤ B ∧ 64 / ε < B :=
    ⟨B0 + 2, by omega, by push_cast; linarith⟩
  obtain ⟨k0, hk0⟩ := exists_nat_gt (48 / ε)
  have kpos : (0:ℝ) < k0 := lt_trans (by positivity) hk0
  obtain ⟨C, hC⟩ := prime_kths k0
  obtain ⟨N, hN⟩ := big_power B
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((4 * (K:ℝ) + 8) / ε)
  filter_upwards [margin19 K, eventually_ge_atTop 2401,
    sharp_small_mass K (B^3) (ε/4) (by positivity),
    eventually_ge_atTop (B^120), eventually_ge_atTop N, eventually_ge_atTop C,
    eventually_ge_atTop (N1^2)] with n hm hn hsmall hnB hnN hnC hnN1
  intro A M s T b z r hΔ d al pz
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  have g2 := g_lt_two_mul_unconditional n (by have := r.big; omega)
  have st := r.step
  obtain ⟨mg, _⟩ := hm M (deficit n) (g n - 1) r.narrow hΔ (by unfold deficit; omega)
  have lt := r.lt_top
  have big : 2401 ≤ M := by omega
  have hM : B^120 ≤ M^19 := by
    calc B^120 ≤ n := hnB
      _ ≤ M := lt.le
      _ = M^1 := (pow_one M).symm
      _ ≤ M^19 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have small := hsmall A M s T b z D u r hΔ d al pz posD scaleD
  have split := r.remaining_split B hB (ε/4) (by positivity) d al pz mg posD scaleD hM small
  have pc := r.private_card k0 C hC d al
  have bc := r.big_card B N hB hN d mg (by omega)
  obtain ⟨bal, cp⟩ := r.balance big d al pz
  have pr : ∀ q ∈ T.primeFactors, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hi := fun q h => (pz.unit q h).2
  have sb := split_budget T.primeFactors M s z D u posD scaleD pr hi
  have c0 : 0 ≤ cost T.primeFactors z M s :=
    sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have rem0 : 0 ≤ remainder T.primeFactors z M := sum_nonneg fun _ _ => le_max_right _ _
  have e0 := extra_nonneg T.primeFactors z M
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a =
    ((T.primeFactors.filter (fun q => T.factorization q = 1)).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c =
    ((T.primeFactors.filter (fun q => B ≤ T.factorization q)).card : ℝ) := ⟨_, rfl⟩
  rw [← ha, ← hc] at split
  have pc' : (k0:ℝ) * a ≤ 2 * n + C := by rw [ha]; exact_mod_cast pc
  have bc' : (B:ℝ) * c ≤ 4 * n := by rw [hc]; exact_mod_cast bc
  have nC : (C:ℝ) ≤ n := by exact_mod_cast hnC
  have npos : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h1 : 48 < (k0:ℝ) * ε := (div_lt_iff₀ hε).mp hk0
  have h2 : 64 < (B:ℝ) * ε := (div_lt_iff₀ hε).mp hBle
  have Bpos : (0:ℝ) < B := lt_trans (by positivity) hBle
  have a_le : a ≤ ε / 16 * n :=
    count_le k0 a ε n 3 kpos npos (by linarith only [h1]) (by linarith only [pc', nC])
  have c_le : c ≤ ε / 16 * n :=
    count_le B c ε n 4 Bpos npos (by linarith only [h2]) bc'
  have Δ_le : 2 * (deficit n : ℝ) + 4 ≤ ε / 2 * n :=
    deficit_small K N1 n ε (deficit n) hε hN1 hnN1 (by omega) hΔ
  linarith only [split, bal, cp, sb, c0, rem0, e0, a_le, c_le, Δ_le]

end
end Sharp708

#print axioms Sharp708.middle_row
#print axioms Sharp708.SharpRecord.remaining_split
#print axioms Sharp708.sharp_shortfall

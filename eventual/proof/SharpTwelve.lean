import SharpShare

/-!
# Section 9: the sharpened restoration estimate, part 2 (equation (12))

* `share_total`              : `mass P share T = remaining / D`.
* `SharpRecord.share_row`    : Paliy's row bound `σ(b_a) ≤ u(b_a)` on rows without a
  private prime below `√M`.
* `SharpRecord.fringe_share` : `σ(b_a) ≤ u(b_a) + 2δ + 1/k` on the other rows.
* `SharpRecord.ledger_core`  : the accounting identity keeping `F`:
  `F + Σ_q (h_q − u_q) + Σ_X H + U ≤ Δ + S/k + C_k/k + remaining/D`.
* `SharpRecord.twelve_core`, **`sharp_twelve`** : equation (12) in one inequality,
  `F + Σ_q (h_q − u_q) + Σ_X H + Σ_a (u(b_a) − σ(b_a))₊ ≤ Δ + ε√n`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

variable {n M s T : ℕ} {A : Finset ℕ} {D : ℤ} {u : ℕ → ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ}

theorem share_total (posD : 0 < D) (Tpos : 0 < T) :
    mass T.primeFactors (share T M D u) T = (remaining T.primeFactors M D u : ℝ) / D := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast posD
  unfold mass remaining entries
  rw [List.map_map, ← List.sum_toFinset _ T.primeFactors.nodup_toList, toList_toFinset,
    Int.cast_sum, sum_div]
  apply sum_congr rfl
  intro p hp
  obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hp
  have e1 : 0 < T.factorization p :=
    (pr.pow_dvd_iff_le_factorization Tpos.ne').mp (by simpa using dv : p^1 ∣ T)
  have e0 : (0:ℝ) < T.factorization p := by exact_mod_cast e1
  unfold share
  simp only [Function.comp_apply]
  field_simp

/-- Paliy's row bound, for rows containing no private prime below `√M`. -/
theorem SharpRecord.share_row (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (big : 2401 ≤ M)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (x : ℕ) (m : x ∈ A) (reg : ∀ p ∈ fringe T M, ¬ p ∣ b x) :
    mass T.primeFactors (share T M D u) (b x) ≤ max (2 - mass T.primeFactors z (b x)) 0 := by
  let P := T.primeFactors
  have dp : 0 < (D:ℝ) := by exact_mod_cast posD
  have ep (p) (hp : p ∈ primesOf T) : 0 < T.factorization p := by
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp (mem_toList.mp hp)
    exact (pr.pow_dvd_iff_le_factorization d.pos.ne').mp (by simpa using dv : p^1 ∣ T)
  obtain ⟨L, lp, clear⟩ := clear_residuals M T D (primesOf T) u ep
  let H := (L:ℤ)*D
  let v := fun p => L*u p
  have pos : 0 < H := Int.mul_pos (by exact_mod_cast lp) posD
  have HR : (0:ℝ) < (H:ℝ) := by exact_mod_cast pos
  have scale (p) (m : p ∈ P) : (H:ℝ)*z p = v p := by
    simp only [H, v, Int.cast_mul, Int.cast_natCast, mul_assoc, scaleD p m, Nat.cast_mul]
  have hi (p) (m : p ∈ P) : (v p:ℤ) ≤ H := by
    have t : (v p:ℝ) ≤ H := by
      rw [← scale p m]
      exact mul_le_of_le_one_right (by exact_mod_cast pos.le) (pz.unit p m).2
    exact_mod_cast t
  let c := fun p => (Erdos708.IntegralBound.residual H
    (ledgerEntry M H (primesOf T) v p)).toNat / T.factorization p
  have shr (p) (m : p ∈ P) : (↑(T.factorization p * c p):ℤ) =
      Erdos708.IntegralBound.residual H (ledgerEntry M H (primesOf T) v p) := by
    unfold c
    rw [Nat.mul_div_cancel' (clear p (mem_toList.mpr m))]
    exact Int.toNat_of_nonneg (le_max_right _ _)
  have bp : 0 < b x := Nat.pos_of_dvd_of_pos (al.divides x m)
    ((show 0 < 2 by decide).trans_le (r.bound x m).1)
  have sub : (b x).primeFactorsList ⊆ primesOf T := by
    intro p hp
    obtain ⟨pr, dv⟩ := (Nat.mem_primeFactorsList bp.ne').mp hp
    have div : b x ∣ T := by rw [← al.total]; exact dvd_prod_of_mem b m
    exact mem_toList.mpr ((Nat.mem_primeFactors_of_ne_zero d.pos.ne').mpr ⟨pr, dv.trans div⟩)
  have fit := (Nat.le_of_dvd ((show 0 < 2 by decide).trans_le (r.bound x m).1)
    (al.divides x m)).trans (r.bound x m).2
  have t := r.row d mg big pos hi shr _ sub (by rwa [factor_prod _ bp])
  have w := (Int.cast_le (R := ℝ)).mpr t
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_max, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_zero, factor_price P _ sub v z H scale, factor_cost' P _ sub c,
    factor_cost' P _ sub (penalty T M H)] at w
  have pen0 : mass P (fun p => (penalty T M H p:ℝ)) (b x) = 0 := by
    unfold mass
    apply sum_eq_zero
    intro p _
    by_cases hf : p ∈ fringe T M
    · rw [Nat.factorization_eq_zero_of_not_dvd (reg p hf)]; simp
    · simp [penalty, hf]
  have cs : mass P (fun p => (c p:ℝ)) (b x) = (H:ℝ) * mass P (share T M D u) (b x) := by
    unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    have t := shr p hp
    unfold H v at t
    rw [scale_residual] at t
    have h := congrArg (fun x : ℤ => (x:ℝ)) t
    simp only [Int.cast_natCast, Int.cast_mul, Nat.cast_mul] at h
    have e0 : (0:ℝ) < T.factorization p := by exact_mod_cast ep p (mem_toList.mpr hp)
    have cp : (c p:ℝ) = (L:ℝ) * ((Erdos708.IntegralBound.residual D
        (ledgerEntry M D (primesOf T) u p) : ℤ) : ℝ) / T.factorization p := by
      rw [eq_div_iff e0.ne']; linarith
    show (c p:ℝ) * ((b x).factorization p : ℝ) =
      (H:ℝ) * (share T M D u p * ((b x).factorization p : ℝ))
    rw [cp]
    unfold share
    simp only [H, Int.cast_mul, Int.cast_natCast]
    field_simp
  rw [pen0, add_zero, cs] at w
  have e : max (2 * (H:ℝ) - (H:ℝ) * mass P z (b x)) 0 =
      (H:ℝ) * max (2 - mass P z (b x)) 0 := by
    rw [mul_max_of_nonneg _ _ HR.le, mul_sub, mul_zero, mul_comm (H:ℝ) 2]
  rw [e] at w
  exact le_of_mul_le_mul_left w HR

/-- The sharpened bound on rows containing a private prime below `√M`. -/
theorem SharpRecord.fringe_share (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (big : 2401 ≤ M)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (k Y : ℕ) (δ : ℝ) (hδ : 0 < δ) (k2 : 2 ≤ k)
    (hY : (Nat.log 2 M : ℝ) ≤ δ * Y) (hpoly : 4^k * Y^(4*k) ≤ M)
    (h11 : ∀ d : ℕ, 0 < d → d * d ≤ 4^k * M → mass T.primeFactors z d ≤ 2)
    (h11' : ∀ d : ℕ, 0 < d → d * d ≤ 2 * M → mass T.primeFactors z d ≤ 1 + δ)
    (x : ℕ) (m : x ∈ A) (p : ℕ) (hp : p ∈ fringe T M) (px : p ∣ b x) :
    mass T.primeFactors (share T M D u) (b x) ≤
      max (2 - mass T.primeFactors z (b x)) 0 + (2 * δ + 1 / k) := by
  have mg' : M^(deficit n+1) ≤ 2^(g n-1) :=
    (Nat.le_self_pow (by norm_num) _).trans mg
  have pr : ∀ q ∈ T.primeFactors, q.Prime := fun q hq => (Nat.mem_primeFactors.mp hq).1
  have hz1 : ∀ q ∈ T.primeFactors, z q ≤ 1 := fun q hq => (pz.unit q hq).2
  have ep (q) (hq : q ∈ T.primeFactors) : 1 ≤ T.factorization q := by
    obtain ⟨pq, dv, _⟩ := Nat.mem_primeFactors.mp hq
    exact (pq.pow_dvd_iff_le_factorization d.pos.ne').mp (by simpa using dv : q^1 ∣ T)
  have sE (q) (hq : q ∈ T.primeFactors) := share_le (M := M) posD scaleD hz1 q hq (ep q hq)
  have s0 (q) := share_nonneg T M D u posD q
  have bp : 0 < b x := Nat.pos_of_dvd_of_pos (al.divides x m)
    ((show 0 < 2 by decide).trans_le (r.bound x m).1)
  have bT : b x ∣ T := by rw [← al.total]; exact dvd_prod_of_mem b m
  have fit := (Nat.le_of_dvd ((show 0 < 2 by decide).trans_le (r.bound x m).1)
    (al.divides x m)).trans (r.bound x m).2
  have hpP : p ∈ T.primeFactors := (mem_filter.mp hp).1
  have pbig : M < 2 * (p * p) := by
    have h := r.root_power d mg' p hpP
    rwa [(mem_filter.mp hp).2.1, mul_one, sq] at h
  apply fringe_row T.primeFactors z (share T M D u) M k δ hδ.le pr _ _ h11 h11' k2
    (by omega) p (b x) hpP bp fit (Nat.primeFactors_mono bT d.pos.ne') px pbig
  · intro q hq
    have e1 : (1:ℝ) ≤ T.factorization q := by exact_mod_cast ep q hq
    have := sE q hq
    nlinarith [s0 q]
  · intro q hq qs
    -- small primes have multiplicity at least `Y`
    have EY : Y ≤ T.factorization q := by
      by_contra hcon
      push Not at hcon
      obtain ⟨E, hE⟩ : ∃ E, E = T.factorization q := ⟨_, rfl⟩
      rw [← hE] at hcon
      have rp := r.root_power d mg' q hq
      rw [← hE] at rp
      have h1 : M^(2*k) < (2 * (q*E)^2)^(2*k) := Nat.pow_lt_pow_left rp (by omega)
      have two : (2:ℕ)^(2*k) = 4^k := by rw [pow_mul]; norm_num
      have h2 : (2 * (q*E)^2)^(2*k) = 4^k * (q^(4*k) * E^(4*k)) := by
        rw [← two]; ring
      have hM : M^(2*k) = M^(2*k-1) * M := by rw [← pow_succ]; congr 1; omega
      have h3 : 4^k * (q^(4*k) * E^(4*k)) ≤ 4^k * (M^(2*k-1) * E^(4*k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ qs)
      have h4 : M^(2*k-1) * M < M^(2*k-1) * (4^k * E^(4*k)) := by
        calc M^(2*k-1) * M = M^(2*k) := hM.symm
          _ < (2 * (q*E)^2)^(2*k) := h1
          _ = 4^k * (q^(4*k) * E^(4*k)) := h2
          _ ≤ 4^k * (M^(2*k-1) * E^(4*k)) := h3
          _ = M^(2*k-1) * (4^k * E^(4*k)) := by ring
      have h5 : M < 4^k * E^(4*k) := Nat.lt_of_mul_lt_mul_left h4
      have h6 : 4^k * E^(4*k) ≤ 4^k * Y^(4*k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcon.le _)
      omega
    have EYR : (Y:ℝ) ≤ T.factorization q := by exact_mod_cast EY
    have h1 := sE q hq
    have h2 : share T M D u q * (Y:ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left EYR (s0 q)
      have := (pz.unit q hq).1
      linarith
    have h3 : share T M D u q * (Nat.log 2 M : ℝ) ≤ share T M D u q * (δ * Y) :=
      mul_le_mul_of_nonneg_left hY (s0 q)
    have h4 : share T M D u q * (δ * Y) = δ * (share T M D u q * (Y:ℝ)) := by ring
    have h5 : δ * (share T M D u q * (Y:ℝ)) ≤ δ * 1 := mul_le_mul_of_nonneg_left h2 hδ.le
    linarith

/-- The accounting identity of Sections 4–5, keeping `F` and the shortfall `U`. -/
theorem SharpRecord.ledger_core (k C : ℕ) (kpos : 0 < k)
    (hC : ∀ (ps : List ℕ) (n : ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime ∧ p ≤ n) →
      k * ps.length ≤ n + C)
    (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z) (big : 2401 ≤ M)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (X : Finset ℕ) (hX : X ⊆ Ioc 0 M)
    (un : ∀ x ∈ X, ∀ q ∈ T.primeFactors, ∀ p ∈ T.primeFactors, ∀ j : ℕ, 2 ≤ j →
      x ≠ stockIndex q p j) :
    gap T.primeFactors z M s + ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q +
      ∑ i ∈ X, loss T.primeFactors z i + shortfall A T.primeFactors z b ≤
      (deficit n:ℝ) + cost T.primeFactors z M s / k + (C:ℝ) / k +
        (remaining T.primeFactors M D u : ℝ) / D := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast posD
  have kp : 0 < (k:ℝ) := by exact_mod_cast kpos
  have nd := T.primeFactors.nodup_toList
  have pl : ∀ p ∈ T.primeFactors.toList, p.Prime := fun p hp =>
    (Nat.mem_primeFactors.mp (mem_toList.mp hp)).1
  have up (p) (m : p ∈ T.primeFactors.toList) : (u p:ℤ) ≤ D := by
    have h := mem_toList.mp m
    have a : (u p:ℝ) ≤ D := by
      rw [← scaleD p h]; exact mul_le_of_le_one_right dp.le (pz.unit p h).2
    exact_mod_cast a
  have gb := general_budget M D T.primeFactors.toList u posD nd pl up X hX
    (fun x hx q hq p hp j hj => un x hx q (mem_toList.mp hq) p (mem_toList.mp hp) j hj)
  rw [show List.range' 1 M = intervalList M 0 from rfl, CapShift.cap_interval_sum, zero_add,
    ← List.sum_toFinset _ nd, toList_toFinset] at gb
  have gbR : (∑ p ∈ T.primeFactors, (stockSum M D T.primeFactors.toList u p:ℝ)) +
      D * ∑ i ∈ X, loss T.primeFactors z i ≤ D * stock T.primeFactors z M := by
    have a := (Int.cast_le (R := ℝ)).mpr gb
    simp only [Int.cast_add, Int.cast_sum, priceGap_cast T.primeFactors z D u posD scaleD] at a
    simpa only [stock, mul_sum] using a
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
  have wit : (k:ℝ) * ((((entries M D T.primeFactors.toList u).map (witness D)).sum:ℤ):ℝ) ≤
      D * cost T.primeFactors z M s + C*(D:ℝ) := by
    have w := witness_kths k C hC M s D T.primeFactors.toList u posD nd pl up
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
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_sum, site,
      layer, cost, mul_sum] using a
  have wit' : ((((entries M D T.primeFactors.toList u).map (witness D)).sum:ℤ):ℝ) ≤
      D * (cost T.primeFactors z M s / k) + D * ((C:ℝ) / k) := by
    have e1 : (D:ℝ) * (cost T.primeFactors z M s / k) + D * ((C:ℝ) / k) =
        (D * cost T.primeFactors z M s + C*(D:ℝ)) / k := by ring
    rw [e1, le_div_iff₀ kp]
    linarith
  have remR : (remaining T.primeFactors M D u : ℝ) =
      (((entries M D T.primeFactors.toList u).map
        (Erdos708.IntegralBound.residual D)).sum : ℝ) := rfl
  obtain ⟨bal, _⟩ := r.balance big d al pz
  apply le_of_mul_le_mul_left _ dp
  have e1 : (D:ℝ) * (gap T.primeFactors z M s + stock T.primeFactors z M +
      shortfall A T.primeFactors z b) ≤ D * ((deficit n:ℝ) + fees T.primeFactors z) :=
    mul_le_mul_of_nonneg_left bal dp.le
  have e4 : (D:ℝ) * ((remaining T.primeFactors M D u : ℝ) / D) =
      (remaining T.primeFactors M D u : ℝ) := mul_div_cancel₀ _ dp.ne'
  rw [firstR] at spR
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, e4, surR]
  rw [mul_add, mul_add, mul_add] at e1
  linarith

/-- Equation (12) before the choice of parameters. -/
theorem SharpRecord.twelve_core (k C : ℕ) (kpos : 0 < k)
    (hC : ∀ (ps : List ℕ) (n : ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime ∧ p ≤ n) →
      k * ps.length ≤ n + C)
    (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (big : 2401 ≤ M)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (k' Y : ℕ) (δ : ℝ) (hδ : 0 < δ) (k2 : 2 ≤ k')
    (hY : (Nat.log 2 M : ℝ) ≤ δ * Y) (hpoly : 4^k' * Y^(4*k') ≤ M)
    (h11 : ∀ d : ℕ, 0 < d → d * d ≤ 4^k' * M → mass T.primeFactors z d ≤ 2)
    (h11' : ∀ d : ℕ, 0 < d → d * d ≤ 2 * M → mass T.primeFactors z d ≤ 1 + δ)
    (X : Finset ℕ) (hX : X ⊆ Ioc 0 M)
    (un : ∀ x ∈ X, ∀ q ∈ T.primeFactors, ∀ p ∈ T.primeFactors, ∀ j : ℕ, 2 ≤ j →
      x ≠ stockIndex q p j) :
    gap T.primeFactors z M s + ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q +
      ∑ i ∈ X, loss T.primeFactors z i +
      ∑ a ∈ A, max (max (2 - mass T.primeFactors z (b a)) 0 -
        mass T.primeFactors (share T M D u) (b a)) 0 ≤
      (deficit n:ℝ) + cost T.primeFactors z M s / k + (C:ℝ) / k +
        (2 * δ + 1 / k') * ((fringe T M).card : ℝ) := by
  have core := r.ledger_core k C kpos hC d al pz big posD scaleD X hX un
  obtain ⟨ind, hind⟩ : ∃ ind : ℕ → ℝ, ind = fun p => if p ∈ fringe T M then 1 else 0 :=
    ⟨_, rfl⟩
  have indn (p : ℕ) : 0 ≤ ind p := by rw [hind]; dsimp only; split <;> norm_num
  have c0 : 0 ≤ 2 * δ + 1 / (k':ℝ) := by positivity
  have bp (x) (m : x ∈ A) : 0 < b x := Nat.pos_of_dvd_of_pos (al.divides x m)
    ((show 0 < 2 by decide).trans_le (r.bound x m).1)
  have total (w : ℕ → ℝ) : ∑ x ∈ A, mass T.primeFactors w (b x) = mass T.primeFactors w T :=
    (mass_product A T.primeFactors w b bp).symm.trans (congrArg _ al.total)
  have indT : mass T.primeFactors ind T = ((fringe T M).card : ℝ) := by
    unfold mass
    rw [← sum_subset (show fringe T M ⊆ T.primeFactors from filter_subset _ _) (by
      intro p _ hp
      simp [hind, hp])]
    rw [card_eq_sum_ones, Nat.cast_sum]
    apply sum_congr rfl
    intro p hp
    simp [hind, hp, (mem_filter.mp hp).2.1]
  have ind0 (x : ℕ) : 0 ≤ mass T.primeFactors ind x :=
    sum_nonneg fun p _ => mul_nonneg (indn p) (Nat.cast_nonneg _)
  have rows : ∀ a ∈ A, max (max (2 - mass T.primeFactors z (b a)) 0 -
      mass T.primeFactors (share T M D u) (b a)) 0 ≤
      max (2 - mass T.primeFactors z (b a)) 0 - mass T.primeFactors (share T M D u) (b a) +
      (2 * δ + 1 / k') * mass T.primeFactors ind (b a) := by
    intro a ha
    by_cases hf : ∃ p ∈ fringe T M, p ∣ b a
    · obtain ⟨p, hp, pa⟩ := hf
      have fs := r.fringe_share d al pz mg big posD scaleD k' Y δ hδ k2 hY hpoly h11 h11'
        a ha p hp pa
      have hpP : p ∈ T.primeFactors := (mem_filter.mp hp).1
      have ppr := (Nat.mem_primeFactors.mp hpP).1
      have v1 : 1 ≤ (b a).factorization p :=
        (ppr.pow_dvd_iff_le_factorization (bp a ha).ne').mp (by simpa using pa)
      have i1 : 1 ≤ mass T.primeFactors ind (b a) := by
        have h := single_le_sum (f := fun q => ind q * ((b a).factorization q : ℝ))
          (fun q _ => mul_nonneg (indn q) (Nat.cast_nonneg _)) hpP
        have e : ind p = 1 := by rw [hind]; exact if_pos hp
        have v1R : (1:ℝ) ≤ ((b a).factorization p : ℝ) := by exact_mod_cast v1
        dsimp only at h
        rw [e, one_mul] at h
        exact v1R.trans h
      have := mul_le_mul_of_nonneg_left i1 c0
      apply max_le <;> linarith
    · push Not at hf
      have sr := r.share_row d al pz mg big posD scaleD a ha hf
      have := mul_nonneg c0 (ind0 (b a))
      apply max_le <;> linarith
  have sum := sum_le_sum rows
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, total, total, indT,
    share_total posD d.pos] at sum
  unfold shortfall at core
  linarith

/-- **Equation (12)** for sharp records, in a single inequality: for every `ε > 0`,
eventually `F + Σ_q (h_q − u_q) + Σ_X H + Σ_a (u(b_a) − σ(b_a))₊ ≤ Δ + ε√n`
for every set `X` of unassigned integers. -/
theorem sharp_twelve (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      0 < D → (∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p) →
      ∀ X : Finset ℕ, X ⊆ Ioc 0 M →
      (∀ x ∈ X, ∀ q ∈ T.primeFactors, ∀ p ∈ T.primeFactors, ∀ j : ℕ, 2 ≤ j →
        x ≠ stockIndex q p j) →
      gap T.primeFactors z M s + ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q +
        ∑ i ∈ X, loss T.primeFactors z i +
        ∑ a ∈ A, max (max (2 - mass T.primeFactors z (b a)) 0 -
          mass T.primeFactors (share T M D u) (b a)) 0 ≤
        (deficit n:ℝ) + ε * (n.sqrt:ℝ) := by
  obtain ⟨L, _, hE⟩ := sharp_errorSize
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ, c1 = 18 + 1203 * L * K := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (c1:ℝ) + 1 := ⟨_, rfl⟩
  have wpos : 0 < w := by rw [hw]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (18 * (c1:ℝ) / ε)
  have kpos : 0 < k := by
    have h0 : (0:ℝ) ≤ 18 * (c1:ℝ) / ε := by positivity
    exact_mod_cast h0.trans_lt hk
  obtain ⟨C, hC⟩ := prime_kths k
  obtain ⟨N0, hN0⟩ := exists_nat_gt (3 * (C:ℝ) / ε)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (ε / (12 * w)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min one_pos (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_left _ _
  have hδ2 : δ ≤ ε / (12 * w) := by rw [hδdef]; exact min_le_right _ _
  obtain ⟨k'', hk''⟩ := exists_nat_gt (6 * w / ε)
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = k'' + 2 := ⟨_, rfl⟩
  obtain ⟨cY, hcY⟩ := exists_nat_gt (5 / δ)
  obtain ⟨pc, hpc⟩ : ∃ pc : ℕ, pc = 4^k' * cY^(4*k') := ⟨_, rfl⟩
  filter_upwards [hE K, margin19 K, eventually_ge_atTop 2401,
    sharp_eleven' K (4^k') 1 one_pos le_rfl, sharp_eleven' K 2 δ hδ hδ1,
    polylog_small (4*k') pc, eventually_ge_atTop (N0*N0)] with n hEn hm hn h11 h11' hpoly hN
  intro A M s T b z D u r hΔ d al pz posD scaleD X hX un
  have g2 := g_lt_two_mul_unconditional n (by have := r.big; omega)
  have st := r.step
  obtain ⟨mg, _⟩ := hm M (deficit n) (g n - 1) r.narrow hΔ (by unfold deficit; omega)
  have big : 2401 ≤ M := by have := r.lt_top; omega
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 (2*n) + 1 := ⟨_, rfl⟩
  have E := hEn A M s T b r hΔ d al
  rw [← hc1, ← ht] at E
  obtain ⟨cost_le, _⟩ := r.remainders d al pz mg big posD scaleD
  have fr : 3 * ((fringe T M).card : ℝ) ≤ errorSize n M T := by
    unfold errorSize
    have : (0:ℝ) ≤ (deficit n:ℝ) := Nat.cast_nonneg _
    linarith
  have tN : (N0:ℝ) ≤ t := by
    have : N0 ≤ t := by rw [ht]; exact Nat.le_sqrt.mpr hN
    exact_mod_cast this
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have c10 : (0:ℝ) ≤ c1 := Nat.cast_nonneg _
  have kp : (0:ℝ) < k := by exact_mod_cast kpos
  -- the logarithmic parameters
  have ln := log_narrow n M r.narrow
  rw [← hℓ] at ln hpoly
  have hYlog : (Nat.log 2 M : ℝ) ≤ δ * ((cY * ℓ : ℕ) : ℝ) := by
    have h1 : (Nat.log 2 M : ℝ) ≤ 5 * (ℓ:ℝ) := by
      have : Nat.log 2 M ≤ 5 * ℓ := by omega
      exact_mod_cast this
    have h2 : 5 < (cY:ℝ) * δ := (div_lt_iff₀ hδ).mp hcY
    have h3 : (0:ℝ) ≤ ℓ := Nat.cast_nonneg _
    have h4 : 5 * (ℓ:ℝ) ≤ ((cY:ℝ) * δ) * ℓ := mul_le_mul_of_nonneg_right h2.le h3
    push_cast
    linarith
  have hpolyM : 4^k' * (cY*ℓ)^(4*k') ≤ M := by
    calc 4^k' * (cY*ℓ)^(4*k') = pc * ℓ^(4*k') := by rw [hpc, Nat.mul_pow]; ring
      _ ≤ n := hpoly
      _ ≤ M := r.lt_top.le
  have core := r.twelve_core k C kpos hC d al pz mg big posD scaleD k' (cY*ℓ) δ hδ
    (by omega) hYlog hpolyM
    (fun d' hd' hs => by have := h11 A M s T b z r hΔ d al pz d' hd' hs; linarith)
    (h11' A M s T b z r hΔ d al pz) X hX un
  -- the three error terms are each at most `ε t / 3`
  have b1 : cost T.primeFactors z M s / k ≤ ε / 3 * t := by
    rw [div_le_iff₀ kp]
    have h1 := (div_lt_iff₀ hε).mp hk
    have h2 : (18 * (c1:ℝ)) * t ≤ ((k:ℝ) * ε) * t := mul_le_mul_of_nonneg_right h1.le t0
    linarith
  have b2 : (C:ℝ) / k ≤ ε / 3 * t := by
    have h1 : (C:ℝ) / k ≤ C := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast kpos)
    have h2 := (div_lt_iff₀ hε).mp hN0
    have h3 : (N0:ℝ) * ε ≤ t * ε := mul_le_mul_of_nonneg_right tN hε.le
    linarith
  have b3 : (2 * δ + 1 / k') * ((fringe T M).card : ℝ) ≤ ε / 3 * t := by
    have k'R : (k':ℝ) = k'' + 2 := by rw [hk']; push_cast; ring
    have k'p : (0:ℝ) < k' := by rw [k'R]; positivity
    have h1 := (div_lt_iff₀ hε).mp hk''
    have a1 : 1 / (k':ℝ) ≤ ε / (6 * w) := by
      rw [div_le_div_iff₀ k'p (by positivity)]
      have : (k'':ℝ) * ε ≤ (k':ℝ) * ε := mul_le_mul_of_nonneg_right (by rw [k'R]; linarith) hε.le
      linarith
    have a2 : 2 * δ + 1 / (k':ℝ) ≤ ε / (3 * w) := by
      have e : ε / (3 * w) = 2 * (ε / (12 * w)) + ε / (6 * w) := by field_simp; ring
      rw [e]; linarith
    have f1 : ((fringe T M).card : ℝ) ≤ w * t := by
      have : (c1:ℝ) * t ≤ w * t := mul_le_mul_of_nonneg_right (by rw [hw]; linarith) t0
      linarith
    have f0 : (0:ℝ) ≤ ((fringe T M).card : ℝ) := Nat.cast_nonneg _
    calc (2 * δ + 1 / k') * ((fringe T M).card : ℝ)
        ≤ ε / (3 * w) * ((fringe T M).card : ℝ) := mul_le_mul_of_nonneg_right a2 f0
      _ ≤ ε / (3 * w) * (w * t) := mul_le_mul_of_nonneg_left f1 (by positivity)
      _ = ε / 3 * t := by field_simp
  rw [← ht]
  linarith

end
end Sharp708

#print axioms Sharp708.share_total
#print axioms Sharp708.SharpRecord.share_row
#print axioms Sharp708.SharpRecord.fringe_share
#print axioms Sharp708.SharpRecord.ledger_core
#print axioms Sharp708.SharpRecord.twelve_core
#print axioms Sharp708.sharp_twelve

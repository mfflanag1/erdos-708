import SharpPrivate
import RootWidth

/-!
# Short intervals: the residual bound and the `O(√n)` half of (8)

For sharp records with `Δ ≤ K √n` and `n` large, in Paliy's notation
(`gap = F`, `cost = S`, `remainder`/`extraLoss` = retained parts of `D_H`,
`shortfall = U`, `remaining/D` = the residual costs `Σ c_q`):

* `margin19`, `SharpRecord.exponent` : `M^19 < E_p^40 p^38` for non-private or large `p`.
* `SharpRecord.row`            : the row estimate `σ(b) ≤ u(b) + 3·#{private p ≤ √M, p ∣ b}`
  (manuscript "First estimate" and the first paragraph of Section 6, in ledger form).
* `SharpRecord.residual_bound` : `Σ c_q ≤ U + 3 f₀`.
* `SharpRecord.remainders`     : `S ≤ 6E`, `F ≤ 3E`, retained rounding terms `≤ E`,
  `E = Δ + 2 + 3 f₀`.
* `sharp_remainders`           : with (3), all of these are `O(√n)`.

`exponent`, `row`, `residual_bound`, `remainders` follow Paliy's `Demand.exponent`,
`Demand.row`, `Data.residual_bound`, `Data.balance`, `Data.remainders`, whose `Record`
hypothesis (`Δ ≤ √n/600`) is replaced by the margin for sharp records.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem margin19 (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ M Δ m0 : ℕ, M < (2*n)^5 → Δ ≤ K * n.sqrt →
    m0 + Δ + 1 = 2*n → (M^(Δ+1))^19 ≤ 2^m0 ∧ n ≤ m0 := by
  filter_upwards [log_small (190*(K+1)), eventually_ge_atTop ((K+2)^2)] with n hl hn M Δ m0 hM hΔ hm
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 (2*n) + 1 := ⟨_, rfl⟩
  rw [← ht] at hl hΔ
  rw [← hℓ] at hl
  have tt : t*t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have tK : K + 2 ≤ t := by rw [ht]; exact Nat.le_sqrt.mpr (by rw [← sq]; exact hn)
  have two : 2*n < 2^ℓ := by rw [hℓ]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have Mle : M ≤ 2^(5*ℓ) := by
    calc M ≤ (2*n)^5 := hM.le
      _ ≤ (2^ℓ)^5 := Nat.pow_le_pow_left two.le 5
      _ = 2^(5*ℓ) := by rw [← pow_mul, mul_comm]
  have d1 : Δ + 1 ≤ (K+1)*t := by nlinarith
  have h1 : 95*ℓ*(Δ+1) ≤ 95*ℓ*((K+1)*t) := Nat.mul_le_mul_left _ d1
  have h2 : 2*(95*ℓ*((K+1)*t)) ≤ t*t := by
    calc 2*(95*ℓ*((K+1)*t)) = (190*(K+1)*ℓ)*t := by ring
      _ ≤ t*t := Nat.mul_le_mul_right t hl
  have h3 : Δ + 1 ≤ t*t := by nlinarith
  have key : 95*ℓ*(Δ+1) ≤ m0 := by omega
  constructor
  · calc (M^(Δ+1))^19 ≤ ((2^(5*ℓ))^(Δ+1))^19 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left Mle _) _
      _ = 2^(95*ℓ*(Δ+1)) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ 2^m0 := Nat.pow_le_pow_right (by norm_num) key
  · omega

variable {n M s T : ℕ} {A : Finset ℕ} {D : ℤ} {u c : ℕ → ℕ}

theorem SharpRecord.exponent (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (p : ℕ) (hp : p ∈ T.primeFactors)
    (good : 2 ≤ T.factorization p ∨ M < p*p) :
    M^19 < T.factorization p ^ 40 * p ^ 38 := by
  have ep : 0 < T.factorization p :=
    ((Nat.mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization d.pos.ne').mp
      (by simpa using (Nat.mem_primeFactors.mp hp).2.1 : p^1 ∣ T)
  rcases good with h|h
  · have v := Nat.pow_lt_pow_left (r.window d p hp) (show 19 ≠ 0 by decide)
    rw [mul_pow] at v
    have sm := mg.trans (Nat.pow_le_pow_left h (g n-1))
    have a := v.trans_le (Nat.mul_le_mul_left _ sm)
    by_contra! no
    apply a.not_ge
    rw [pow_right_comm M, pow_right_comm ((p*T.factorization p)^2), ← mul_pow]
    apply Nat.pow_le_pow_left
    apply le_trans _ no
    have b := Nat.pow_le_pow_right ep (show 39 ≤ 40 by decide)
    convert Nat.mul_le_mul_right (p^38) b using 1
    ring
  · apply lt_of_lt_of_le (Nat.pow_lt_pow_left h (show 19 ≠ 0 by decide))
    rw [← sq, ← pow_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos ep _)

theorem SharpRecord.row (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (big : 2401 ≤ M) (pos : 0 < D)
    (up : ∀ p ∈ T.primeFactors, (u p:ℤ) ≤ D)
    (share : ∀ p ∈ T.primeFactors, (↑(T.factorization p * c p) : ℤ) =
      residual D (ledgerEntry M D (primesOf T) u p))
    (xs : List ℕ) (sub : xs ⊆ primesOf T) (size : product xs ≤ M) :
    ((xs.map c).sum:ℤ) ≤ max (2*D - ((xs.map u).sum:ℤ)) 0 +
      ((xs.map (penalty T M D)).sum:ℤ) := by
  let es := entries M D (primesOf T) u
  have pr : ∀ p ∈ primesOf T, Nat.Prime p := fun _ hp =>
    (Nat.mem_primeFactors.mp (mem_toList.mp hp)).1
  have zp := fun p hp => up p (mem_toList.mp hp)
  have hg : ∀ e ∈ es, good D e := actual_good zp
  have h : LedgerBounds M D es u c T.factorization :=
    actual_ledger c T.factorization T.primeFactors.nodup_toList pr zp
      (fun p hp => share p (mem_toList.mp hp))
  have goodRow (ys : List ℕ) (i : ys ⊆ primesOf T) (fit : product ys ≤ M)
      (regular : ∀ p ∈ ys, p ∉ fringe T M) :
      ((ys.map c).sum:ℤ) ≤ max (2*D - ((ys.map u).sum:ℤ)) 0 := by
    have ok : ∀ p ∈ ys, FactorOK M D.toNat u c T.factorization p := by
      intro p hp
      have m := mem_toList.mp (i hp)
      have prime := pr p (i hp)
      have ep : 1 ≤ T.factorization p := (prime.pow_dvd_iff_le_factorization d.pos.ne').mp
        (by simpa using (Nat.mem_primeFactors.mp m).2.1 : p^1 ∣ T)
      have ex := r.exponent d mg p m (by
        by_contra! bad
        exact regular p hp (mem_filter.mpr ⟨m, by omega, bad.2⟩))
      have mem : ledgerEntry M D (primesOf T) u p ∈ es := List.mem_map_of_mem (i hp)
      exact ledger_factor big h _ mem (hg _ mem) ⟨prime.two_le, prime.eq_two_or_odd⟩ ex
    have test : Tests M D.toNat u c T.factorization ys := by
      intro p hp zs iz hm
      let e := ledgerEntry M D (primesOf T) u p
      have he : e ∈ es := List.mem_map_of_mem (i hp)
      have sb : zs ⊆ es.map Entry.p := by
        rw [show es.map Entry.p = primesOf T from entry_labels _ _ _ _]
        exact fun _ m => i (iz m)
      obtain ⟨V, hs, hd⟩ := h.cofactor e he zs sb hm
      have ht := residual_test D _ V e (hg e he) hs hd
      have eq := share p (mem_toList.mp (i hp))
      change residual D e ≤ max (2*D - (u p:ℤ) - _) 0 at ht
      change _ = residual D e at eq
      omega
    have := row_cost M D.toNat u c T.factorization ys big ok fit test
    omega
  induction l : xs.length using Nat.strongRecOn generalizing xs with
  | ind k ih =>
    by_cases reg : ∀ p ∈ xs, p ∉ fringe T M
    · exact (goodRow xs sub size reg).trans (le_add_of_nonneg_right (by positivity))
    push Not at reg
    obtain ⟨p, hp, m⟩ := reg
    have perm := List.perm_cons_erase hp
    have sm : product (xs.erase p) ≤ M := by
      rw [product_perm perm, product] at size
      exact (Nat.le_mul_of_pos_left _ (pr p (sub hp)).pos).trans size
    have prev := ih (xs.erase p).length
      (by rw [List.length_erase_of_mem hp]; have := List.length_pos_of_mem hp; omega)
      (xs.erase p) (fun _ hq => sub (List.mem_of_mem_erase hq)) sm rfl
    have cp := share p (mem_filter.mp m).1
    rw [(mem_filter.mp m).2.1, one_mul] at cp
    have he : ledgerEntry M D (primesOf T) u p ∈ es := List.mem_map_of_mem (sub hp)
    have g := hg _ he
    unfold good at g
    unfold Erdos708.IntegralBound.residual fee at cp
    have pp : penalty T M D p = 3*D.toNat := if_pos m
    rw [(perm.map c).sum_eq, (perm.map (penalty T M D)).sum_eq]
    simp only [List.map_cons, List.sum_cons, pp, Int.natCast_add]
    omega

theorem factor_cost' (P : Finset ℕ) (x : ℕ) (sub : x.primeFactorsList ⊆ P.toList)
    (u : ℕ → ℕ) :
    ((x.primeFactorsList.map u).sum:ℝ) = mass P (fun p => (u p:ℝ)) x := by
  simpa using factor_price P x sub u (fun p => (u p:ℝ)) 1 (by simp)

variable {b : ℕ → ℕ} {z : ℕ → ℝ}

/-- The residual costs are at most `U + 3 f₀`. -/
theorem SharpRecord.residual_bound (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (big : 2401 ≤ M)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p) :
    (remaining T.primeFactors M D u : ℝ) / D ≤
      shortfall A T.primeFactors z b + 3 * ((fringe T M).card:ℝ) := by
  let P := T.primeFactors
  have dp : 0 < (D:ℝ) := by exact_mod_cast posD
  have ep (p) (hp : p ∈ primesOf T) : 0 < T.factorization p := by
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp (mem_toList.mp hp)
    exact (pr.pow_dvd_iff_le_factorization d.pos.ne').mp (by simpa using dv : p^1 ∣ T)
  obtain ⟨L, lp, clear⟩ := clear_residuals M T D (primesOf T) u ep
  let H := (L:ℤ)*D
  let v := fun p => L*u p
  have pos : 0 < H := Int.mul_pos (by exact_mod_cast lp) posD
  have scale (p) (m : p ∈ P) : (H:ℝ)*z p = v p := by
    simp only [H, v, Int.cast_mul, Int.cast_natCast, mul_assoc, scaleD p m, Nat.cast_mul]
  have hi (p) (m : p ∈ P) : (v p:ℤ) ≤ H := by
    have t : (v p:ℝ) ≤ H := by
      rw [← scale p m]
      exact mul_le_of_le_one_right (by exact_mod_cast pos.le) (pz.unit p m).2
    exact_mod_cast t
  let c := fun p => (residual H (ledgerEntry M H (primesOf T) v p)).toNat / T.factorization p
  have share (p) (m : p ∈ P) : (↑(T.factorization p * c p):ℤ) =
      residual H (ledgerEntry M H (primesOf T) v p) := by
    unfold c
    rw [Nat.mul_div_cancel' (clear p (mem_toList.mpr m))]
    exact Int.toNat_of_nonneg (le_max_right _ _)
  have pay : mass P (fun p => (c p:ℝ)) T = (L:ℝ) * (remaining P M D u:ℝ) := by
    unfold mass remaining entries
    rw [List.map_map, ← List.sum_toFinset _ P.nodup_toList, toList_toFinset, Int.cast_sum,
      mul_sum]
    apply sum_congr rfl
    intro p m
    have t := share p m
    unfold H v at t
    rw [scale_residual] at t
    rw [mul_comm]
    have h := congrArg (fun x : ℤ => (x:ℝ)) t
    simp only [Int.cast_natCast, Int.cast_mul, Nat.cast_mul] at h
    exact h
  have bp (x) (m : x ∈ A) := Nat.pos_of_dvd_of_pos (al.divides x m)
    ((show 0 < 2 by decide).trans_le (r.bound x m).1)
  have row (x) (m : x ∈ A) :
      mass P (fun p => (c p:ℝ)) (b x) ≤
      (H:ℝ)*max (2-mass P z (b x)) 0 + mass P (fun p => (penalty T M H p:ℝ)) (b x) := by
    have sub : (b x).primeFactorsList ⊆ primesOf T := by
      intro p hp
      obtain ⟨pr, dv⟩ := (Nat.mem_primeFactorsList (bp x m).ne').mp hp
      have div : b x ∣ T := by rw [← al.total]; exact dvd_prod_of_mem b m
      exact mem_toList.mpr ((Nat.mem_primeFactors_of_ne_zero d.pos.ne').mpr ⟨pr, dv.trans div⟩)
    have fit := (Nat.le_of_dvd ((show 0 < 2 by decide).trans_le (r.bound x m).1)
      (al.divides x m)).trans (r.bound x m).2
    have t := r.row d mg big pos hi share _ sub (by rwa [factor_prod _ (bp x m)])
    have w := (Int.cast_le (R := ℝ)).mpr t
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_max, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_zero, factor_price P _ sub v z H scale, factor_cost' P _ sub c,
      factor_cost' P _ sub (penalty T M H)] at w
    rw [mul_max_of_nonneg _ _ (by exact_mod_cast pos.le : 0 ≤ (H:ℝ)), mul_sub, mul_zero,
      mul_comm (H:ℝ) 2]
    exact w
  have total (w : ℕ → ℝ) : ∑ x ∈ A, mass P w (b x) = mass P w T :=
    (mass_product A P w b bp).symm.trans (congrArg _ al.total)
  have h := sum_le_sum row
  rw [total, sum_add_distrib, ← mul_sum, total, pay, penalty_mass M T H pos] at h
  apply (div_le_iff₀ dp).mpr
  apply le_of_mul_le_mul_left _ (by exact_mod_cast lp : 0 < (L:ℝ))
  unfold H at h
  rw [Int.cast_mul, Int.cast_natCast] at h
  unfold shortfall
  exact h.trans (by apply le_of_eq; ring)

/-- `S ≤ 6E`, `F ≤ 3E` and the retained rounding terms are at most `E = Δ + 2 + 3 f₀`. -/
theorem SharpRecord.remainders (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z)
    (mg : (M^(deficit n+1))^19 ≤ 2^(g n-1)) (big : 2401 ≤ M)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p) :
    cost T.primeFactors z M s ≤ 6 * errorSize n M T ∧
    gap T.primeFactors z M s ≤ 3 * errorSize n M T ∧
    remainder T.primeFactors z M ≤ errorSize n M T ∧
    extraLoss T.primeFactors z M ≤ errorSize n M T := by
  have v := r.residual_bound d al pz mg big posD scaleD
  have p : ∀ q ∈ T.primeFactors, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hi := fun q h => (pz.unit q h).2
  have x := split_budget T.primeFactors M s z D u posD scaleD p hi
  have y := pz.budget al r.size r.sub
  have cp := comparison _ z M s big p (d.bound r.bound) hi pz.scaled
  have c : 0 ≤ cost T.primeFactors z M s :=
    sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have rem0 : 0 ≤ remainder T.primeFactors z M := sum_nonneg fun _ _ => le_max_right _ _
  have e := extra_nonneg T.primeFactors z M
  unfold errorSize
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The `O(√n)` half of (8)** for sharp records with `Δ ≤ K√n`. -/
theorem sharp_remainders : ∃ L : ℕ, 1 ≤ L ∧ ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      0 < D → (∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p) →
      cost T.primeFactors z M s ≤ 6 * ((18 + 1203 * L * K : ℕ) * (n.sqrt:ℝ)) ∧
      gap T.primeFactors z M s ≤ 3 * ((18 + 1203 * L * K : ℕ) * (n.sqrt:ℝ)) ∧
      remainder T.primeFactors z M ≤ (18 + 1203 * L * K : ℕ) * (n.sqrt:ℝ) ∧
      extraLoss T.primeFactors z M ≤ (18 + 1203 * L * K : ℕ) * (n.sqrt:ℝ) := by
  obtain ⟨L, lp, hL⟩ := private_count
  refine ⟨L, lp, fun K => ?_⟩
  filter_upwards [hL K, margin19 K, eventually_ge_atTop 2401] with n hcount hm hn
  intro A M s T b z D u r hΔ d al pz posD scaleD
  have g2 := g_lt_two_mul_unconditional n (by have := r.big; omega)
  have st := r.step
  obtain ⟨mg, _⟩ := hm M (deficit n) (g n - 1) r.narrow hΔ (by unfold deficit; omega)
  have big : 2401 ≤ M := by have := r.lt_top; omega
  have fr := hcount A M s T b r hΔ d al
  obtain ⟨h1, h2, h3, h4⟩ := r.remainders d al pz mg big posD scaleD
  have t1 : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have E : errorSize n M T ≤ ((18 + 1203 * L * K : ℕ) : ℝ) * (n.sqrt:ℝ) := by
    unfold errorSize
    have a1 : ((fringe T M).card:ℝ) ≤ 5 * (n.sqrt:ℝ) + 400 * L * (deficit n:ℝ) := by
      exact_mod_cast fr
    have a2 : (deficit n:ℝ) ≤ K * (n.sqrt:ℝ) := by exact_mod_cast hΔ
    have a3 : (1:ℝ) ≤ (n.sqrt:ℝ) := by exact_mod_cast t1
    have a4 : (1:ℝ) ≤ L := by exact_mod_cast lp
    have a5 : (0:ℝ) ≤ K := Nat.cast_nonneg K
    have a6 : (0:ℝ) ≤ (K:ℝ) * (n.sqrt:ℝ) := by positivity
    have a7 : (K:ℝ) * (n.sqrt:ℝ) ≤ L * (K * (n.sqrt:ℝ)) := by nlinarith
    have a8 : 400 * (L:ℝ) * (deficit n:ℝ) ≤ 400 * (L * (K * (n.sqrt:ℝ))) := by nlinarith
    push_cast
    nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Width (9) at the fixed threshold `δ = 1/1000`** for sharp records: a prime power
with `j z_p > 1.001` has `M/p^j = O(√n)`. The manuscript needs every fixed `δ > 0`. -/
theorem sharp_width : ∃ H L : ℕ, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      0 < D → (∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p) →
      ∀ p ∈ T.primeFactors, ∀ j : ℕ, 1001/1000 < z p * j →
        ((M/p^j : ℕ) : ℝ) ≤ H + 7380000 * ((18 + 1203 * L * K : ℕ) * (n.sqrt:ℝ)) := by
  obtain ⟨H, hH⟩ := uniform_width
  obtain ⟨L, _, hL⟩ := sharp_remainders
  refine ⟨H, L, fun K => ?_⟩
  filter_upwards [hL K] with n hn
  intro A M s T b z D u r hΔ d al pz posD scaleD p hp j high
  obtain ⟨h1, _, _, h4⟩ := hn A M s T b z D u r hΔ d al pz posD scaleD
  have w := hH T.primeFactors z M s p j (fun _ h => (Nat.mem_primeFactors.mp h).1)
    pz.unit hp high
  linarith

end
end Sharp708

#print axioms Sharp708.SharpRecord.residual_bound
#print axioms Sharp708.SharpRecord.remainders
#print axioms Sharp708.sharp_remainders
#print axioms Sharp708.sharp_width

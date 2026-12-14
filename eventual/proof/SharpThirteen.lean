import SharpTiny
import RootSmooth

/-!
# Section 10, equation (13)

A prime is *bright* if `z_q ≥ 9/10`. For a bright `q ≤ √M` put `N_q = ⌊M/q²⌋`.

* `two_squares_unassigned` : an integer with two distinct repeated primes is not an
  assigned index.
* `loss_bright_sq`         : `H(q²·y) ≥ 7/10` when `W(y) ≤ 1/10`.
* `SharpRecord.thirteen_core` : `(7/10)·Σ_q |smooth(t_q)| ≤ S₀`, `t_q = ⌊√(N_q/4)⌋`.
* **`sharp_thirteen`**     : `Σ_{q ≤ √M bright} ⌊M/q²⌋ ≤ C₁₃·√n` — equation (13).

The smooth-number count is Paliy's `Root.smooth_size`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem two_squares_unassigned (x q q' p' j : ℕ) (qp : q.Prime) (q2 : q ≠ 2)
    (hq' : q'.Prime) (hp' : p'.Prime) (hj : 2 ≤ j)
    (h2 : 2 ≤ x.factorization q) (h4 : 2 ≤ x.factorization 2) : x ≠ stockIndex q' p' j := by
  intro e
  obtain ⟨v, hv⟩ : ∃ v, v = x.factorization q := ⟨_, rfl⟩
  have sh := assigned_shape x q q' p' j hq' hp' hj h2 e
  rw [← hv] at sh
  rcases sh with h | ⟨ne, h⟩
  · rw [h, qp.factorization_pow, Finsupp.single_apply, if_neg q2] at h4
    omega
  · rw [h, Nat.factorization_mul (pow_ne_zero _ qp.ne_zero) hq'.ne_zero,
      qp.factorization_pow, hq'.factorization, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply, if_neg q2] at h4
    split_ifs at h4 <;> omega

theorem loss_bright_sq (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (q y : ℕ) (qp : q.Prime) (hq : q ∈ P) (zq : 9/10 ≤ z q) (ypos : 0 < y)
    (hy : mass P z y ≤ 1/10) : 7/10 ≤ loss P z (q^2 * y) := by
  have hW : mass P z (q^2 * y) = z q * 2 + mass P z y := by
    rw [mass_mul P z (pow_ne_zero 2 qp.ne_zero) ypos.ne', mass_prime_pow P z q 2 qp hq]
    norm_num
  have hV : hotCapped P z (q^2 * y) ≤ 1 + 1/10 := by
    have h := hot_le_add_mass P z (fun p hp => (hz p hp).1) (q^2) y (pow_pos qp.pos 2) ypos
    rw [hot_prime_sq P z q qp hq] at h
    have := min_le_left (1:ℝ) (z q * 2)
    linarith
  have y0 : 0 ≤ mass P z y :=
    sum_nonneg fun p hp => mul_nonneg (hz p hp).1 (Nat.cast_nonneg _)
  unfold loss layer
  have a1 : 8/10 ≤ min 1 (max (mass P z (q^2*y) - 1) 0) :=
    le_min (by norm_num) (le_trans (by rw [hW]; linarith) (le_max_left _ _))
  have a2 : min 1 (max (hotCapped P z (q^2*y) - 1) 0) ≤ 1/10 :=
    (min_le_right _ _).trans (max_le (by linarith) (by norm_num))
  linarith

variable {n M s T : ℕ} {A : Finset ℕ} {D : ℤ} {u : ℕ → ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ}

/-- The unassigned terms `q²·4v` for bright `q ≤ √M` and smooth `v`. -/
theorem thirteen_core (pz : Prices T M s (g n) z) (S0 : ℝ)
    (htiny : ∀ y : ℕ, 0 < y → y ≤ M → (∀ t ∈ y.primeFactors, t^100 ≤ M^26) →
      mass T.primeFactors z y ≤ 1/10)
    (hwid : ∀ q ∈ T.primeFactors, 9/10 ≤ z q → (M/(q*q))^50 ≤ M^26)
    (M2 : 2^100 ≤ M^26)
    (hX : ∀ X : Finset ℕ, X ⊆ Ioc 0 M →
      (∀ x ∈ X, ∀ q ∈ T.primeFactors, ∀ p ∈ T.primeFactors, ∀ j : ℕ, 2 ≤ j →
        x ≠ stockIndex q p j) → ∑ i ∈ X, loss T.primeFactors z i ≤ S0) :
    (7/10 : ℝ) * ∑ q ∈ T.primeFactors.filter (fun q => q * q ≤ M ∧ 9/10 ≤ z q),
      ((Root.smooth (Nat.sqrt ((M/(q*q))/4))).card : ℝ) ≤ S0 := by
  classical
  obtain ⟨Br, hBr⟩ : ∃ Br, Br = T.primeFactors.filter (fun q => q * q ≤ M ∧ 9/10 ≤ z q) :=
    ⟨_, rfl⟩
  rw [← hBr]
  have pr : ∀ q ∈ T.primeFactors, q.Prime := fun q hq => (Nat.mem_primeFactors.mp hq).1
  have hz := pz.unit
  have nn : ∀ p ∈ T.primeFactors, 0 ≤ z p := fun p hp => (hz p hp).1
  obtain ⟨tq, htq⟩ : ∃ tq : ℕ → ℕ, tq = fun q => Nat.sqrt ((M/(q*q))/4) := ⟨_, rfl⟩
  have tqe (q : ℕ) : Nat.sqrt ((M/(q*q))/4) = tq q := by rw [htq]
  simp only [tqe]
  have memBr : ∀ q ∈ Br, q ∈ T.primeFactors ∧ q * q ≤ M ∧ 9/10 ≤ z q := fun q hq => by
    rw [hBr] at hq; exact ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  -- facts about one term
  have fact : ∀ q ∈ Br, ∀ v ∈ Root.smooth (tq q),
      0 < v ∧ q^2 * (4*v) ≤ M ∧ mass T.primeFactors z (4*v) ≤ 1/10 ∧ q ≠ 2 := by
    intro q hq v hv
    obtain ⟨qP, qsq, zq⟩ := memBr q hq
    have qp := pr q qP
    obtain ⟨vI, vs⟩ := mem_filter.mp hv
    obtain ⟨vpos, vle⟩ := mem_Ioc.mp vI
    have t2 : tq q * tq q ≤ (M/(q*q))/4 := by rw [← tqe]; exact Nat.sqrt_le _
    have le : q^2 * (4*v) ≤ M := by
      calc q^2 * (4*v) ≤ q^2 * (4 * ((M/(q*q))/4)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (vle.trans t2))
        _ ≤ q^2 * (M/(q*q)) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ = (q*q) * (M/(q*q)) := by rw [sq]
        _ ≤ M := Nat.mul_div_le _ _
    have pos4 : 0 < 4 * v := by omega
    have le4 : 4 * v ≤ M := (Nat.le_mul_of_pos_left _ (pow_pos qp.pos 2)).trans le
    have light : mass T.primeFactors z (4*v) ≤ 1/10 := by
      apply htiny (4*v) pos4 le4
      intro p hp
      obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
      rcases (Nat.Prime.dvd_mul pp).mp pd with h | h
      · have p2 : p = 2 := by
          have : p ∣ 2^2 := by norm_num; exact h
          exact (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow this)
        rw [p2]; exact M2
      · have pt : p ≤ tq q := vs p (Nat.mem_primeFactors.mpr ⟨pp, h, vpos.ne'⟩)
        calc p^100 ≤ (tq q)^100 := Nat.pow_le_pow_left pt _
          _ = (tq q * tq q)^50 := by rw [← sq, ← pow_mul]
          _ ≤ (M/(q*q))^50 := Nat.pow_le_pow_left (t2.trans (Nat.div_le_self _ _)) _
          _ ≤ M^26 := hwid q qP zq
    refine ⟨vpos, le, light, ?_⟩
    intro q2
    have m2 : mass T.primeFactors z 2 ≤ mass T.primeFactors z (4*v) :=
      mass_mono T.primeFactors z nn pos4 ⟨2 * v, by ring⟩
    rw [prime_mass T.primeFactors z Nat.prime_two, if_pos (q2 ▸ qP)] at m2
    rw [q2] at zq
    linarith
  -- the set of unassigned terms
  obtain ⟨Xq, hXq⟩ : ∃ Xq : ℕ → Finset ℕ,
      Xq = fun q => (Root.smooth (tq q)).image (fun v => q^2 * (4*v)) := ⟨_, rfl⟩
  have memX : ∀ q, ∀ x ∈ Xq q, ∃ v ∈ Root.smooth (tq q), x = q^2 * (4*v) := by
    intro q x hx
    rw [hXq] at hx
    obtain ⟨v, hv, e⟩ := mem_image.mp hx
    exact ⟨v, hv, e.symm⟩
  have dis : Set.PairwiseDisjoint (↑Br : Set ℕ) Xq := by
    intro q hq q' hq' ne
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨v, hv, e⟩ := memX q x hx
    obtain ⟨v', hv', e'⟩ := memX q' x hx'
    obtain ⟨qP, _, zq⟩ := memBr q hq
    obtain ⟨q'P, _, _⟩ := memBr q' hq'
    obtain ⟨vpos', _, light', _⟩ := fact q' hq' v' hv'
    have qp := pr q qP
    have q'p := pr q' q'P
    have dv : q ∣ q'^2 * (4*v') := by rw [← e', e]; exact Dvd.intro _ (by ring : q * (q * (4*v)) = _)
    rcases (Nat.Prime.dvd_mul qp).mp dv with h | h
    · exact ne ((Nat.prime_dvd_prime_iff_eq qp q'p).mp (qp.dvd_of_dvd_pow h))
    · have m2 : mass T.primeFactors z q ≤ mass T.primeFactors z (4*v') :=
        mass_mono T.primeFactors z nn (by omega) h
      rw [prime_mass T.primeFactors z qp, if_pos qP] at m2
      linarith
  have sub : Br.biUnion Xq ⊆ Ioc 0 M := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hx
    obtain ⟨v, hv, e⟩ := memX q x hxq
    obtain ⟨vpos, le, _, _⟩ := fact q hq v hv
    have qp := pr q (memBr q hq).1
    rw [e]
    exact mem_Ioc.mpr ⟨Nat.mul_pos (pow_pos qp.pos 2) (by omega), le⟩
  have un : ∀ x ∈ Br.biUnion Xq, ∀ q' ∈ T.primeFactors, ∀ p' ∈ T.primeFactors, ∀ j : ℕ,
      2 ≤ j → x ≠ stockIndex q' p' j := by
    intro x hx q' hq' p' hp' j hj
    obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hx
    obtain ⟨v, hv, e⟩ := memX q x hxq
    obtain ⟨vpos, le, _, q2⟩ := fact q hq v hv
    have qp := pr q (memBr q hq).1
    have xpos : 0 < x := by rw [e]; exact Nat.mul_pos (pow_pos qp.pos 2) (by omega)
    apply two_squares_unassigned x q q' p' j qp q2 (pr q' hq') (pr p' hp') hj
    · exact (qp.pow_dvd_iff_le_factorization xpos.ne').mp (by rw [e]; exact Dvd.intro _ rfl)
    · exact (Nat.prime_two.pow_dvd_iff_le_factorization xpos.ne').mp
        (by rw [e]; exact ⟨q^2 * v, by ring⟩)
  have tot := hX (Br.biUnion Xq) sub un
  have low : ∑ _x ∈ Br.biUnion Xq, (7/10 : ℝ) ≤ ∑ x ∈ Br.biUnion Xq, loss T.primeFactors z x := by
    apply sum_le_sum
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hx
    obtain ⟨v, hv, e⟩ := memX q x hxq
    obtain ⟨vpos, le, light, _⟩ := fact q hq v hv
    obtain ⟨qP, _, zq⟩ := memBr q hq
    rw [e]
    exact loss_bright_sq T.primeFactors z hz q (4*v) (pr q qP) qP zq (by omega) light
  rw [sum_const, nsmul_eq_mul, card_biUnion dis, Nat.cast_sum] at low
  have cardX : ∀ q ∈ Br, ((Xq q).card : ℝ) = ((Root.smooth (tq q)).card : ℝ) := by
    intro q hq
    have qp := pr q (memBr q hq).1
    have inj : Function.Injective (fun v : ℕ => q^2 * (4*v)) := fun _ _ h =>
      Nat.eq_of_mul_eq_mul_left (by decide) (Nat.eq_of_mul_eq_mul_left (pow_pos qp.pos 2) h)
    rw [hXq]
    simp only [card_image_of_injective _ inj]
  rw [sum_congr rfl cardX] at low
  linarith

/-- Equation (12) without the slack terms, together with `F ≥ 0`. -/
theorem sharp_ledger (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ) (D : ℤ) (u : ℕ → ℕ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      0 < D → (∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p) →
      ∀ X : Finset ℕ, X ⊆ Ioc 0 M →
      (∀ x ∈ X, ∀ q ∈ T.primeFactors, ∀ p ∈ T.primeFactors, ∀ j : ℕ, 2 ≤ j →
        x ≠ stockIndex q p j) →
      0 ≤ gap T.primeFactors z M s ∧
      gap T.primeFactors z M s + ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q +
        ∑ i ∈ X, loss T.primeFactors z i ≤ (deficit n:ℝ) + ε * (n.sqrt:ℝ) := by
  filter_upwards [sharp_twelve K ε hε, eventually_ge_atTop 2401] with n htw hn
  intro A M s T b z D u r hΔ d al pz posD scaleD X hX un
  have big : 2401 ≤ M := by have := r.lt_top; omega
  have tw := htw A M s T b z D u r hΔ d al pz posD scaleD X hX un
  obtain ⟨_, cp⟩ := r.balance big d al pz
  have c0 : 0 ≤ cost T.primeFactors z M s :=
    sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have sl0 : 0 ≤ ∑ a ∈ A, max (max (2 - mass T.primeFactors z (b a)) 0 -
      mass T.primeFactors (share T M D u) (b a)) 0 := sum_nonneg fun _ _ => le_max_right _ _
  exact ⟨by linarith, by linarith⟩

/-- **Equation (13)**: `Σ_{q ≤ √M, z_q ≥ 9/10} ⌊M/q²⌋ = O(√n)`. -/
theorem sharp_thirteen (K : ℕ) : ∃ C13 : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ∑ q ∈ T.primeFactors.filter (fun q => q * q ≤ M ∧ 9/10 ≤ z q),
        ((M / (q*q) : ℕ) : ℝ) ≤ C13 * (n.sqrt : ℝ) := by
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp smooth_size
  obtain ⟨H, L2, hW⟩ := sharp_width_delta
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ, c0 = 4 * ((t0 + 1) * (t0 + 1)) + 4 := ⟨_, rfl⟩
  refine ⟨2 * (1600 + c0) * (K + 1), ?_⟩
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ, w0 = H + 194400 * (18 + 1203 * L2 * K) := ⟨_, rfl⟩
  filter_upwards [sharp_ledger K 1 one_pos, sharp_tiny_mass K (1/10) (by norm_num), hW K,
    eventually_ge_atTop 2401, eventually_ge_atTop (w0^50)] with n htw htiny hWn hn hnw
  intro A M s T b z r hΔ d al pz
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  have big : 2401 ≤ M := by have := r.lt_top; omega
  have pr : ∀ q ∈ T.primeFactors, q.Prime := fun q hq => (Nat.mem_primeFactors.mp hq).1
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  rw [← ht]
  have t1 : 1 ≤ t := by rw [ht]; exact Nat.le_sqrt.mpr (by omega)
  have tt : t * t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have t1R : (1:ℝ) ≤ t := by exact_mod_cast t1
  have hΔR : (deficit n : ℝ) ≤ K * t := by rw [ht]; exact_mod_cast hΔ
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℝ, S0 = ((K + 1 : ℕ) : ℝ) * t := ⟨_, rfl⟩
  have S0e : S0 = (K:ℝ) * t + t := by rw [hS0]; push_cast; ring
  have sur0 : ∀ q, 0 ≤ surplus T.primeFactors M D u q := fun q => surplus_nonneg _ _ _ _ posD q
  have hX : ∀ X : Finset ℕ, X ⊆ Ioc 0 M →
      (∀ x ∈ X, ∀ q ∈ T.primeFactors, ∀ p ∈ T.primeFactors, ∀ j : ℕ, 2 ≤ j →
        x ≠ stockIndex q p j) → ∑ i ∈ X, loss T.primeFactors z i ≤ S0 := by
    intro X hXs un
    obtain ⟨g0, tw⟩ := htw A M s T b z D u r hΔ d al pz posD scaleD X hXs un
    rw [← ht, one_mul] at tw
    have := sum_nonneg (fun q (_ : q ∈ T.primeFactors) => sur0 q)
    linarith
  have hwid : ∀ q ∈ T.primeFactors, 9/10 ≤ z q → (M/(q*q))^50 ≤ M^26 := by
    intro q hq zq
    have w := hWn A M s T b z D u r hΔ d al pz posD scaleD (1/2) (by norm_num) le_rfl q hq 2
      (by push_cast; linarith)
    rw [← ht] at w
    have wN : M/(q*q) ≤ w0 * t := by
      have h : ((M/(q*q) : ℕ) : ℝ) ≤ ((w0 * t : ℕ) : ℝ) := by
        rw [← sq, hw0]
        push_cast
        have hH : (0:ℝ) ≤ H := Nat.cast_nonneg _
        have e : (180000 + 7200 / (1/2 : ℝ)) = 194400 := by norm_num
        rw [e] at w
        push_cast at w
        nlinarith
      exact_mod_cast h
    calc (M/(q*q))^50 ≤ (w0*t)^50 := Nat.pow_le_pow_left wN _
      _ = w0^50 * (t*t)^25 := by ring
      _ ≤ n * n^25 := Nat.mul_le_mul hnw (Nat.pow_le_pow_left tt _)
      _ = n^26 := by ring
      _ ≤ M^26 := Nat.pow_le_pow_left r.lt_top.le _
  have M2 : 2^100 ≤ M^26 := by
    calc 2^100 ≤ 2401^26 := by norm_num
      _ ≤ M^26 := Nat.pow_le_pow_left big _
  have core := thirteen_core pz S0 (htiny A M s T b z r hΔ d al pz) hwid M2 hX
  obtain ⟨Br, hBr⟩ : ∃ Br, Br = T.primeFactors.filter (fun q => q * q ≤ M ∧ 9/10 ≤ z q) :=
    ⟨_, rfl⟩
  rw [← hBr] at core ⊢
  have memBr : ∀ q ∈ Br, q ∈ T.primeFactors ∧ q * q ≤ M ∧ 9/10 ≤ z q := fun q hq => by
    rw [hBr] at hq; exact ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  -- the number of bright small primes
  have brc : (7/10 : ℝ) * (Br.card : ℝ) ≤ S0 := by
    obtain ⟨g0, tw⟩ := htw A M s T b z D u r hΔ d al pz posD scaleD ∅ (empty_subset _)
      (by simp)
    rw [← ht, one_mul, sum_empty, add_zero] at tw
    calc (7/10 : ℝ) * (Br.card : ℝ) = ∑ _q ∈ Br, (7/10 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Br, surplus T.primeFactors M D u q := by
          apply sum_le_sum
          intro q hq
          obtain ⟨qP, qsq, zq⟩ := memBr q hq
          have := surplus_sq T.primeFactors z M D u posD scaleD pr pz.unit q qP qsq
            (by linarith)
          linarith
      _ ≤ ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q :=
          sum_le_sum_of_subset_of_nonneg (fun q hq => (memBr q hq).1) (fun q _ _ => sur0 q)
      _ ≤ S0 := by linarith
  -- each `N_q` against the smooth count
  have c0R : (8:ℝ) ≤ c0 := by
    have : 8 ≤ c0 := by
      rw [hc0]
      have : 1 ≤ (t0 + 1) * (t0 + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    exact_mod_cast this
  have term : ∀ q ∈ Br, ((M/(q*q) : ℕ):ℝ) ≤
      1600 * ((Root.smooth (Nat.sqrt ((M/(q*q))/4))).card : ℝ) + c0 := by
    intro q _
    obtain ⟨Nq, hNq⟩ : ∃ Nq, Nq = M/(q*q) := ⟨_, rfl⟩
    rw [← hNq]
    obtain ⟨tq, htq⟩ : ∃ tq, tq = Nat.sqrt (Nq/4) := ⟨_, rfl⟩
    rw [← htq]
    have up : Nq/4 < (tq+1)*(tq+1) := by rw [htq]; exact Nat.lt_succ_sqrt _
    have NqLe : Nq ≤ 4*((tq+1)*(tq+1)) + 3 := by omega
    have card0 : (0:ℝ) ≤ ((Root.smooth tq).card : ℝ) := Nat.cast_nonneg _
    rcases le_or_gt t0 tq with h | h
    · have sm := ht0 tq h
      rcases Nat.eq_zero_or_pos tq with z0 | z1
      · have : Nq ≤ 7 := by rw [z0] at NqLe; omega
        have : (Nq:ℝ) ≤ 7 := by exact_mod_cast this
        linarith
      · have h2 : (tq+1)*(tq+1) ≤ 4*(tq*tq) := by
          have : tq + 1 ≤ 2 * tq := by omega
          calc (tq+1)*(tq+1) ≤ (2*tq)*(2*tq) := Nat.mul_le_mul this this
            _ = 4*(tq*tq) := by ring
        have h3 : Nq ≤ 16*(tq*tq) + 3 := by omega
        have h3R : (Nq:ℝ) ≤ 16*((tq:ℝ)*tq) + 3 := by exact_mod_cast h3
        linarith
    · have h2 : (tq+1)*(tq+1) ≤ (t0+1)*(t0+1) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : Nq ≤ c0 := by rw [hc0]; omega
      have h3R : (Nq:ℝ) ≤ c0 := by exact_mod_cast h3
      linarith
  have sum := sum_le_sum term
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at sum
  have S00 : 0 ≤ S0 := by rw [hS0]; positivity
  have c00 : (0:ℝ) ≤ c0 := by linarith
  have h1 : (c0:ℝ) * ((7/10) * (Br.card : ℝ)) ≤ c0 * S0 := mul_le_mul_of_nonneg_left brc c00
  have fin : ((2 * (1600 + c0) * (K + 1) : ℕ) : ℝ) * t = 2 * (1600 + (c0:ℝ)) * S0 := by
    rw [hS0]; push_cast; ring
  rw [fin]
  have h2 : (0:ℝ) ≤ c0 * S0 := mul_nonneg c00 S00
  linarith

end
end Sharp708

#print axioms Sharp708.two_squares_unassigned
#print axioms Sharp708.loss_bright_sq
#print axioms Sharp708.thirteen_core
#print axioms Sharp708.sharp_ledger
#print axioms Sharp708.sharp_thirteen

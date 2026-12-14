import SharpPairs
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Section 8, second claim: rows with at least three prime factors

* `multiples_cost`  : if `V(d) ≥ 1 + c` then `c·⌊M/d⌋ ≤ S`.
* `sharp_big_light` : for sharp records, `W(y) ≥ 0.1` forces `y^40 > M`
  (otherwise `y^16 ≤ M^{0.4}` has `W ≥ 1.6`; by (9) no prime power in it is capped by more
  than `1.01`, so `V(y^16) ≥ 1.5` and its `≥ M^{0.6}` multiples contradict (8)).
* `sharp_triple_rows` : for every `K`, `ε > 0`, eventually every sharp record with
  `Δ ≤ K√n` has at most `ε n` rows with `V(a) ≥ 1.95` and `Ω(a) ≥ 3`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem multiples_cost (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (M s d : ℕ)
    (dpos : 0 < d) (c : ℝ) (c1 : c ≤ 1) (hV : 1 + c ≤ hotCapped P z d) :
    c * ((M/d : ℕ) : ℝ) ≤ cost P z M s := by
  classical
  have inj : Set.InjOn (fun y => d * (s/d + y)) ((Ioc 0 (M/d) : Finset ℕ) : Set ℕ) := by
    intro y _ y' _ e
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left dpos e)
  have sub : (Ioc 0 (M/d)).image (fun y => d * (s/d + y)) ⊆ Ioc s (s+M) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨y0, yK⟩ := mem_Ioc.mp hy
    exact multiple_mem M s d y dpos y0 yK
  unfold cost
  calc c * ((M/d : ℕ) : ℝ)
      = ∑ _x ∈ (Ioc 0 (M/d)).image (fun y => d * (s/d + y)), c := by
        rw [sum_const, card_image_of_injOn inj, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
        ring
    _ ≤ ∑ x ∈ (Ioc 0 (M/d)).image (fun y => d * (s/d + y)),
          min 1 (max (hotCapped P z x - 1) 0) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        have m := multiple_mem M s d y dpos (mem_Ioc.mp hy).1 (mem_Ioc.mp hy).2
        have xpos : 0 < d * (s/d + y) := by have := (mem_Ioc.mp m).1; omega
        have mono := hotCapped_mono P z hz d _ dpos xpos (dvd_mul_right _ _)
        exact le_min c1 (le_max_of_le_left (by linarith))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub
        (fun x _ _ => le_min zero_le_one (le_max_right _ _))

theorem hot_ge_mass (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (m : ℕ)
    (h : ∀ p ∈ P, z p * (m.factorization p : ℝ) ≤ 101/100) :
    100/101 * mass P z m ≤ hotCapped P z m := by
  unfold mass hotCapped
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have t0 : 0 ≤ z p * (m.factorization p : ℝ) := mul_nonneg (hz p hp) (Nat.cast_nonneg _)
  have := h p hp
  exact le_min (by linarith) (by linarith)

theorem big_arith (M m Y n t C : ℕ) (h1 : M ≤ m * Y) (h2 : m^5 ≤ M^2) (h3 : Y ≤ C * t)
    (h4 : t*t ≤ n) (h5 : n < M) (h6 : C^5 ≤ t) : False := by
  have a1 : M^5 ≤ (m*Y)^5 := Nat.pow_le_pow_left h1 5
  have a2 : (m*Y)^5 = m^5 * Y^5 := mul_pow _ _ _
  have a3 : Y^5 ≤ (C*t)^5 := Nat.pow_le_pow_left h3 5
  have a4 : (C*t)^5 = C^5 * t^5 := mul_pow _ _ _
  have a5 : C^5 * t^5 ≤ t * t^5 := Nat.mul_le_mul_right _ h6
  have a6 : t * t^5 = (t*t)^3 := by ring
  have a7 : (t*t)^3 ≤ n^3 := Nat.pow_le_pow_left h4 3
  have a8 : n^3 < M^3 := Nat.pow_lt_pow_left h5 (by norm_num)
  have a9 : M^5 = M^2 * M^3 := by ring
  have a10 : M^2 * M^3 ≤ M^2 * Y^5 := by
    rw [← a9]
    exact (a1.trans a2.le).trans (Nat.mul_le_mul_right _ h2)
  have Mpos : 0 < M^2 := pow_pos (by omega) 2
  have a11 : M^3 ≤ Y^5 := Nat.le_of_mul_le_mul_left a10 Mpos
  exact absurd (a11.trans (a3.trans (a4.le.trans (a5.trans (a6.le.trans a7))))) (not_le.mpr a8)

/-- **A divisor of weight at least `0.1` is large**: `y^40 > M`. -/
theorem sharp_big_light (K : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ∀ y : ℕ, 0 < y → 1/10 ≤ mass T.primeFactors z y → M < y^40 := by
  obtain ⟨L1, _, hR⟩ := sharp_remainders
  obtain ⟨H, L2, hW⟩ := sharp_width_delta
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ, c1 = 18 + 1203 * L1 * K := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℕ, c2 = 18 + 1203 * L2 * K := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 900000 * c2 + 12 * c1 + 2 := ⟨_, rfl⟩
  filter_upwards [hR K, hW K, eventually_ge_atTop ((C^5 + H + 1) * (C^5 + H + 1))]
    with n hRn hWn hn
  intro A M s T b z r hΔ d al pz y ypos hy
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  have tbig : C^5 + H + 1 ≤ t := by rw [ht]; exact Nat.le_sqrt.mpr hn
  have tt : t * t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have nn : ∀ p ∈ T.primeFactors, 0 ≤ z p := fun p hp => (pz.unit p hp).1
  obtain ⟨cost_le, _⟩ := hRn A M s T b z D u r hΔ d al pz posD scaleD
  rw [← hc1, ← ht] at cost_le
  obtain ⟨m, hm⟩ : ∃ m, m = y^16 := ⟨_, rfl⟩
  have mpos : 0 < m := by rw [hm]; exact pow_pos ypos 16
  have m5 : m^5 ≤ M^2 := by
    rw [hm]
    calc (y^16)^5 = (y^40)^2 := by ring
      _ ≤ M^2 := Nat.pow_le_pow_left hcon 2
  have Wm : 8/5 ≤ mass T.primeFactors z m := by
    rw [hm, mass_power T.primeFactors z y 16 ypos]; push_cast; linarith
  have mR : (0:ℝ) < (m:ℝ) := by exact_mod_cast mpos
  have tR : (0:ℝ) ≤ (t:ℝ) := Nat.cast_nonneg _
  have real : (M:ℝ) ≤ (m:ℝ) * ((H:ℝ) + 1 + (900000 * c2 + 12 * c1) * t) := by
    by_cases hp : ∃ p ∈ T.primeFactors, 101/100 < z p * (m.factorization p : ℝ)
    · obtain ⟨p, pP, high⟩ := hp
      have w := hWn A M s T b z D u r hΔ d al pz posD scaleD (1/100) (by norm_num)
        (by norm_num) p pP (m.factorization p) (by linarith)
      rw [← hc2, ← ht] at w
      have e : (180000 + 7200 / (1/100 : ℝ)) = 900000 := by norm_num
      rw [e] at w
      have dv : p ^ m.factorization p ∣ m := Nat.ordProj_dvd _ _
      have le : p ^ m.factorization p ≤ m := Nat.le_of_dvd mpos dv
      have ppos : 0 < p ^ m.factorization p := pow_pos (Nat.mem_primeFactors.mp pP).1.pos _
      have lt := Nat.lt_mul_div_succ M ppos
      have ltR : (M:ℝ) < ((p ^ m.factorization p : ℕ) : ℝ) *
          (((M / p ^ m.factorization p : ℕ) : ℝ) + 1) := by exact_mod_cast lt
      have leR : ((p ^ m.factorization p : ℕ) : ℝ) ≤ (m:ℝ) := by exact_mod_cast le
      have q0 : (0:ℝ) ≤ ((M / p ^ m.factorization p : ℕ) : ℝ) := Nat.cast_nonneg _
      have s1 : ((p ^ m.factorization p : ℕ) : ℝ) *
          (((M / p ^ m.factorization p : ℕ) : ℝ) + 1) ≤
          (m:ℝ) * ((H:ℝ) + 900000 * ((c2:ℝ) * t) + 1) :=
        mul_le_mul leR (by linarith) (by linarith) mR.le
      have s2 : (m:ℝ) * ((H:ℝ) + 900000 * ((c2:ℝ) * t) + 1) ≤
          (m:ℝ) * ((H:ℝ) + 1 + (900000 * c2 + 12 * c1) * t) := by
        apply mul_le_mul_of_nonneg_left _ mR.le
        have : (0:ℝ) ≤ 12 * (c1:ℝ) * t := by positivity
        linarith
      linarith
    · push Not at hp
      have hg := hot_ge_mass T.primeFactors z nn m hp
      have mc := multiples_cost T.primeFactors z nn M s m mpos (1/2) (by norm_num)
        (by linarith)
      have lt := Nat.lt_mul_div_succ M mpos
      have ltR : (M:ℝ) < (m:ℝ) * (((M / m : ℕ) : ℝ) + 1) := by exact_mod_cast lt
      have s1 : (m:ℝ) * (((M / m : ℕ) : ℝ) + 1) ≤
          (m:ℝ) * ((H:ℝ) + 1 + (900000 * c2 + 12 * c1) * t) := by
        apply mul_le_mul_of_nonneg_left _ mR.le
        have : (0:ℝ) ≤ 900000 * (c2:ℝ) * t := by positivity
        have h0 : (0:ℝ) ≤ (H:ℝ) := Nat.cast_nonneg _
        linarith
      linarith
  have key : M ≤ m * (C * t) := by
    have nat : M ≤ m * (H + 1 + (900000 * c2 + 12 * c1) * t) := by
      have : (M:ℝ) ≤ ((m * (H + 1 + (900000 * c2 + 12 * c1) * t) : ℕ) : ℝ) := by
        push_cast; exact real
      exact_mod_cast this
    refine nat.trans (Nat.mul_le_mul_left m ?_)
    have e : (900000 * c2 + 12 * c1 + 2) * t = (900000 * c2 + 12 * c1) * t + 2 * t := by ring
    rw [hC, e]
    omega
  exact big_arith M m (C*t) n t C key m5 le_rfl tt r.lt_top (by omega)

theorem tau_bound (k : ℕ) (hk : 0 < k) : ∃ C : ℕ, ∀ M : ℕ, ∃ τ : ℕ,
    τ^k ≤ C * M ∧ ∀ m, 0 < m → m < M → m.divisors.card ≤ τ := by
  refine ⟨k^(k*2^k), fun M => ⟨(Ioo 0 M).sup (fun m => m.divisors.card), ?_,
    fun m m0 mM => Finset.le_sup (f := fun m => m.divisors.card) (mem_Ioo.mpr ⟨m0, mM⟩)⟩⟩
  rcases (Ioo 0 M).eq_empty_or_nonempty with emp | ne
  · rw [emp, sup_empty, bot_eq_zero, zero_pow hk.ne']; exact Nat.zero_le _
  · obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ ne (fun m => m.divisors.card)
    rw [e]
    obtain ⟨m0, mM⟩ := mem_Ioo.mp hm
    exact (divisor_bound k hk m m0).trans (Nat.mul_le_mul_left _ mM.le)

theorem many_arith (η : ℝ) (hη : 0 < η) (τ κ M n C : ℕ) (h1 : τ^80 ≤ C * M)
    (h2 : M < κ^40) (h3 : n < M) (h4 : (C:ℝ) < η^80 * n) : (τ:ℝ) ≤ η * κ := by
  by_contra hcon
  push Not at hcon
  have k0 : (0:ℝ) ≤ κ := Nat.cast_nonneg _
  have a1 : (η * κ)^80 < (τ:ℝ)^80 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  have a2 : (τ:ℝ)^80 ≤ C * M := by exact_mod_cast h1
  have a3 : (M:ℝ) < (κ:ℝ)^40 := by exact_mod_cast h2
  have a4 : (n:ℝ) < M := by exact_mod_cast h3
  have M0 : (0:ℝ) < M := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have a5 : (M:ℝ) * M < (κ:ℝ)^80 := by
    have : (κ:ℝ)^80 = (κ:ℝ)^40 * (κ:ℝ)^40 := by ring
    rw [this]
    exact mul_lt_mul a3 a3.le M0 (by positivity)
  have e80 : (η * κ)^80 = η^80 * (κ:ℝ)^80 := mul_pow _ _ _
  have η80 : 0 < η^80 := by positivity
  have a6 : η^80 * ((M:ℝ) * M) < C * M := by
    calc η^80 * ((M:ℝ) * M) < η^80 * (κ:ℝ)^80 := mul_lt_mul_of_pos_left a5 η80
      _ = (η * κ)^80 := e80.symm
      _ < (τ:ℝ)^80 := a1
      _ ≤ C * M := a2
  have a7 : η^80 * (M:ℝ) < C := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_right hc M0.le
    linarith [show η^80 * ((M:ℝ) * M) = η^80 * M * M by ring]
  have a8 : η^80 * (n:ℝ) < η^80 * M := mul_lt_mul_of_pos_left a4 η80
  linarith

theorem few_arith (c : ℝ) (hc : 0 < c) (Φ : ℝ) (n B N : ℕ) (N0 : 0 < N)
    (h1 : Φ^(2*(104*N)) ≤ (n:ℝ)^(104*N+26)) (h2 : n < (B+1)^(4*N))
    (h3 : 2 ≤ c^2 * ((B:ℝ)-1)) (h4 : 3 ≤ B) (n0 : 0 < n) :
    Φ^2 ≤ c^2 * ((B:ℝ)-1)^2 * n := by
  by_contra hcon
  push Not at hcon
  have nR : (0:ℝ) < n := by exact_mod_cast n0
  have B3 : (3:ℝ) ≤ B := by exact_mod_cast h4
  have a1 : (c^2 * ((B:ℝ)-1)^2 * n)^(104*N) < (Φ^2)^(104*N) :=
    pow_lt_pow_left₀ hcon (by positivity) (by omega)
  have a2 : (Φ^2)^(104*N) = Φ^(2*(104*N)) := (pow_mul _ _ _).symm
  have a3 : (c^2 * ((B:ℝ)-1)^2 * n)^(104*N) =
      (c^2 * ((B:ℝ)-1)^2)^(104*N) * (n:ℝ)^(104*N) := mul_pow _ _ _
  have a4 : (n:ℝ)^(104*N+26) = (n:ℝ)^(104*N) * (n:ℝ)^26 := pow_add _ _ _
  have nk : 0 < (n:ℝ)^(104*N) := by positivity
  have a5 : (c^2 * ((B:ℝ)-1)^2)^(104*N) < (n:ℝ)^26 := by
    have : (c^2 * ((B:ℝ)-1)^2)^(104*N) * (n:ℝ)^(104*N) < (n:ℝ)^26 * (n:ℝ)^(104*N) := by
      rw [← a3]
      calc (c^2 * ((B:ℝ)-1)^2 * n)^(104*N) < (Φ^2)^(104*N) := a1
        _ = Φ^(2*(104*N)) := a2
        _ ≤ (n:ℝ)^(104*N+26) := h1
        _ = (n:ℝ)^26 * (n:ℝ)^(104*N) := by rw [a4]; ring
    exact lt_of_mul_lt_mul_right this nk.le
  have a6 : (n:ℝ)^26 < (((B:ℝ)+1)^(4*N))^26 :=
    pow_lt_pow_left₀ (by exact_mod_cast h2) nR.le (by norm_num)
  have a7 : (((B:ℝ)+1)^(4*N))^26 = ((B:ℝ)+1)^(104*N) := by
    rw [← pow_mul]; congr 1; ring
  have a8 : (c^2 * ((B:ℝ)-1)^2)^(104*N) < ((B:ℝ)+1)^(104*N) := by
    rw [← a7]; exact a5.trans a6
  have a9 : c^2 * ((B:ℝ)-1)^2 < (B:ℝ)+1 := lt_of_pow_lt_pow_left₀ _ (by positivity) a8
  nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : (0:ℝ) ≤ (B:ℝ) - 1)]

theorem few_arith1 (ε C G x p t w n : ℝ) (hx : x ≤ C * t) (p0 : 0 ≤ p)
    (hp : p ≤ G * w) (ww : w * w ≤ t) (tt : t * t ≤ n) (hw : 4 * (C * G) ≤ ε * w)
    (w0 : 0 < w) (C0 : 0 ≤ C) (G0 : 0 ≤ G) (t0 : 0 ≤ t) : x * p ≤ ε / 4 * n := by
  have a1 : x * p ≤ (C * t) * (G * w) := mul_le_mul hx hp p0 (by positivity)
  have a2 : (C * t) * (G * w) * w ≤ C * G * n := by
    have e : (C * t) * (G * w) * w = C * G * (t * (w * w)) := by ring
    rw [e]
    have : t * (w * w) ≤ t * t := mul_le_mul_of_nonneg_left ww t0
    exact mul_le_mul_of_nonneg_left (this.trans tt) (by positivity)
  have n0 : 0 ≤ n := (mul_nonneg t0 t0).trans tt
  have a3 : C * G * n ≤ ε / 4 * n * w := by
    have := mul_le_mul_of_nonneg_right hw n0
    linarith
  have a4 : (C * t) * (G * w) * w ≤ ε / 4 * n * w := a2.trans a3
  have a5 : (C * t) * (G * w) ≤ ε / 4 * n := le_of_mul_le_mul_right a4 w0
  linarith

theorem label_pow (B N : ℕ) (hB : 1 ≤ B) :
    (((20*B+1)^N : ℕ) : ℝ) ≤ (21:ℝ)^N * ((B^N : ℕ) : ℝ) := by
  have h : (20*B+1)^N ≤ 21^N * B^N := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) N
  exact_mod_cast h

/-- Marked sites number at most `60·c·√n`, and `#marked² ≤ (60c)²·n`. -/
theorem marked_square (P : Finset ℕ) (z : ℕ → ℝ) (M s n : ℕ) (c : ℝ) (c0 : 0 ≤ c)
    (h : cost P z M s ≤ 6 * (c * (n.sqrt:ℝ))) :
    ((markedSites P z M s).card : ℝ) ≤ 60 * c * (n.sqrt:ℝ) ∧
      ((markedSites P z M s).card : ℝ) * (markedSites P z M s).card ≤ (60 * c)^2 * n := by
  have tR : (0:ℝ) ≤ (n.sqrt:ℝ) := Nat.cast_nonneg _
  have ttR : (n.sqrt:ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have Xle : ((markedSites P z M s).card : ℝ) ≤ 60 * c * (n.sqrt:ℝ) := by
    have := marked_card P z M s
    linarith
  refine ⟨Xle, ?_⟩
  have h1 : ((markedSites P z M s).card : ℝ) * (markedSites P z M s).card ≤
      (60 * c * (n.sqrt:ℝ)) * (60 * c * (n.sqrt:ℝ)) :=
    mul_le_mul Xle Xle (Nat.cast_nonneg _) (by positivity)
  have h2 : (60 * c * (n.sqrt:ℝ)) * (60 * c * (n.sqrt:ℝ)) =
      (60 * c)^2 * ((n.sqrt:ℝ) * n.sqrt) := by ring
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left ttR (by positivity))

/-- **Few small layers**: the rows whose heavy primes carry weight `≥ 1.75`. -/
theorem sharp_few_rows (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ((A.filter (fun a => (39/20 ≤ hotCapped T.primeFactors z a ∧
        3 ≤ a.primeFactorsList.length) ∧
        7/4 ≤ hotCapped (T.primeFactors.filter (fun p => 1/20 ≤ z p)) z a)).card : ℝ) ≤
        ε * n := by
  obtain ⟨L1, _, hR⟩ := sharp_remainders
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ, c1 = 18 + 1203 * L1 * K := ⟨_, rfl⟩
  have c1pos : (18:ℝ) ≤ c1 := by
    have : 18 ≤ c1 := by rw [hc1]; omega
    exact_mod_cast this
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = 60 * c1 := ⟨_, rfl⟩
  have C1pos : 0 < C1 := by rw [hC1]; linarith
  have C1ne : C1 ≠ 0 := C1pos.ne'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 840 := ⟨_, rfl⟩
  have Npos : 0 < N := by omega
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 21^N := ⟨_, rfl⟩
  have Gpos : 0 < G := by rw [hG]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ε / (2 * C1) := ⟨_, rfl⟩
  have cpos : 0 < c := by rw [hc]; exact div_pos hε (mul_pos (by norm_num) C1pos)
  have cC : c * C1 = ε / 2 := by
    rw [hc, div_mul_eq_mul_div, mul_div_mul_right _ _ C1ne]
  obtain ⟨B0, hB0⟩ := exists_nat_gt (2 * (C1 * G) / ε + 2 / c^2 + 3)
  filter_upwards [hR K, sharp_overlap K (104*N) (by omega),
    eventually_ge_atTop (B0^(4*N)), eventually_ge_atTop 2401] with n hRn hov hnB hn
  intro A M s T b z r hΔ d al pz
  classical
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  obtain ⟨P, hP⟩ : ∃ P, P = T.primeFactors := ⟨_, rfl⟩
  rw [← hP]
  have mem : ∀ p ∈ P, p ∈ T.primeFactors := fun p hp => by rw [← hP]; exact hp
  have nn : ∀ p ∈ P, 0 ≤ z p := fun p hp => (pz.unit p (mem p hp)).1
  have pr : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (mem p hp)).1
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  have tt : t * t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have ttR : (t:ℝ) * t ≤ n := by exact_mod_cast tt
  have tR : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have nR : (0:ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨cost_le, _⟩ := hRn A M s T b z D u r hΔ d al pz posD scaleD
  rw [← hc1, ← hP] at cost_le
  obtain ⟨Xle, X2⟩ := marked_square P z M s n c1 (by linarith) cost_le
  obtain ⟨X, hX⟩ : ∃ X, X = markedSites P z M s := ⟨_, rfl⟩
  rw [← hX, ← ht, ← hC1] at Xle
  rw [← hX, ← hC1] at X2
  obtain ⟨Rf, hRf⟩ : ∃ Rf, Rf = A.filter (fun a => (39/20 ≤ hotCapped P z a ∧
    3 ≤ a.primeFactorsList.length) ∧
    7/4 ≤ hotCapped (P.filter (fun p => 1/20 ≤ z p)) z a) := ⟨_, rfl⟩
  rw [← hRf]
  have keyF : ∀ a, a ∈ Rf → ∃ d, 0 < d ∧ d ∣ a ∧ d < a ∧ 11/10 ≤ hotCapped P z d ∧
      d.primeFactorsList.length ≤ N ∧
      ∀ p ∈ d.primeFactors, p ∈ P.filter (fun p => 1/20 ≤ z p) := by
    intro a ha
    rw [hRf] at ha
    obtain ⟨aA, ⟨hV, h3⟩, few⟩ := mem_filter.mp ha
    have a2 := (r.bound a aA).1
    rw [hN]
    exact few_divisor P z nn a (by omega) h3 hV few
  choose! dvF hF using keyF
  obtain ⟨B, hB⟩ : ∃ B, B = Nat.nthRoot (4*N) n := ⟨_, rfl⟩
  have Bpow : B^(4*N) ≤ n := by
    rw [hB]; exact Nat.pow_nthRoot_le_iff.mpr (Or.inl (by omega))
  have Blt : n < (B+1)^(4*N) := by
    rw [hB]; exact Nat.lt_pow_nthRoot_add_one (by omega) n
  have BB0 : B0 ≤ B := by
    by_contra hcon
    push Not at hcon
    have : (B+1)^(4*N) ≤ B0^(4*N) := Nat.pow_le_pow_left (by omega) _
    exact absurd (Blt.trans_le this) (not_lt.mpr hnB)
  have BR : 2 * (C1 * G) / ε + 2 / c^2 + 3 < (B:ℝ) := by
    have : (B0:ℝ) ≤ B := by exact_mod_cast BB0
    linarith
  have g0 : 0 ≤ 2 * (C1 * G) / ε :=
    div_nonneg (mul_nonneg (by norm_num) (mul_nonneg C1pos.le Gpos.le)) hε.le
  have g1 : 0 ≤ 2 / c^2 := div_nonneg (by norm_num) (sq_nonneg c)
  have B3R : (3:ℝ) ≤ (B:ℝ) := by linarith
  have B3 : 3 ≤ B := by exact_mod_cast B3R
  have h3c : 2 ≤ c^2 * ((B:ℝ)-1) := by
    have h1 : 2 / c^2 < (B:ℝ) - 1 := by linarith
    have h2 := (div_lt_iff₀ (pow_pos cpos 2)).mp h1
    linarith
  have cntF := few_count P z M s N B Rf dvF nn pr (fun a ha => by
    have aA : a ∈ A := by rw [hRf] at ha; exact (mem_filter.mp ha).1
    exact ⟨(r.bound a aA).2, hF a ha⟩)
  rw [← hX] at cntF
  obtain ⟨XB, hXB⟩ : ∃ XB, XB = heavySites P z M s B := ⟨_, rfl⟩
  rw [← hXB] at cntF
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = ∑ x ∈ Ioc s (s+M), max (hotCapped P z x - 1) 0 := ⟨_, rfl⟩
  have ov := hov A M s T b z r hΔ d al pz
  rw [← hP, ← hΦ] at ov
  have fa := few_arith c cpos Φ n B N Npos ov Blt h3c B3 (by omega)
  have hcard := heavy_card P z M s B
  rw [← hΦ, ← hXB] at hcard
  have Bm : (0:ℝ) < (B:ℝ) - 1 := by linarith
  have part2 : (XB.card : ℝ) * X.card ≤ ε / 2 * n := by
    have s1 : ((XB.card:ℝ) * ((B:ℝ) - 1))^2 ≤ Φ^2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) Bm.le) hcard 2
    have s2 : (XB.card:ℝ)^2 ≤ c^2 * n := by
      have : (XB.card:ℝ)^2 * ((B:ℝ)-1)^2 ≤ c^2 * n * ((B:ℝ)-1)^2 := by
        have e : ((XB.card:ℝ) * ((B:ℝ) - 1))^2 = (XB.card:ℝ)^2 * ((B:ℝ)-1)^2 :=
          mul_pow _ _ _
        rw [← e]
        linarith
      exact le_of_mul_le_mul_right this (pow_pos Bm 2)
    have s3 : (X.card:ℝ)^2 ≤ C1^2 * n := by rw [sq]; exact X2
    have s4 : ((XB.card:ℝ) * X.card)^2 ≤ (c * C1 * n)^2 := by
      have e1 : ((XB.card:ℝ) * X.card)^2 = (XB.card:ℝ)^2 * (X.card:ℝ)^2 := mul_pow _ _ _
      have e2 : (c * C1 * n)^2 = (c^2 * n) * (C1^2 * n) := by ring
      rw [e1, e2]
      exact mul_le_mul s2 s3 (by positivity) (by positivity)
    have s5 := (pow_le_pow_iff_left₀ (by positivity)
      (mul_nonneg (mul_nonneg cpos.le C1pos.le) nR) (by norm_num : (2:ℕ) ≠ 0)).mp s4
    have e : c * C1 * n = ε / 2 * n := by rw [cC]
    linarith
  have part1 : (X.card : ℝ) * (((20*B+1)^N : ℕ) : ℝ) ≤ (2*ε) / 4 * n := by
    have ww : B^N * B^N ≤ t := by
      rw [ht]
      apply Nat.le_sqrt.mpr
      calc B^N * B^N * (B^N * B^N) = B^(4*N) := by ring
        _ ≤ n := Bpow
    have wB : B ≤ B^N := by
      calc B = B^1 := (pow_one B).symm
        _ ≤ B^N := Nat.pow_le_pow_right (by omega) Npos
    have wBR : (B:ℝ) ≤ ((B^N : ℕ) : ℝ) := by exact_mod_cast wB
    have wwR : ((B^N : ℕ) : ℝ) * ((B^N : ℕ) : ℝ) ≤ t := by exact_mod_cast ww
    have lp := label_pow B N (by omega)
    rw [← hG] at lp
    have hw : 4 * (C1 * G) ≤ (2*ε) * ((B^N : ℕ) : ℝ) := by
      have h1 : 2 * (C1 * G) / ε < (B:ℝ) := by linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      have h3 := mul_le_mul_of_nonneg_left wBR hε.le
      linarith
    exact few_arith1 (2*ε) C1 G _ _ t _ n Xle (Nat.cast_nonneg _) lp wwR ttR hw
      (by linarith) C1pos.le Gpos.le tR
  have cntR : (Rf.card : ℝ) ≤ (X.card : ℝ) * (((20*B+1)^N : ℕ) : ℝ) +
      (XB.card : ℝ) * X.card := by exact_mod_cast cntF
  linarith

/-- **Many small layers**: the rows whose heavy primes carry weight below `1.75`. -/
theorem sharp_many_rows (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ((A.filter (fun a => (39/20 ≤ hotCapped T.primeFactors z a ∧
        3 ≤ a.primeFactorsList.length) ∧
        ¬ 7/4 ≤ hotCapped (T.primeFactors.filter (fun p => 1/20 ≤ z p)) z a)).card : ℝ) ≤
        ε * n := by
  obtain ⟨L1, _, hR⟩ := sharp_remainders
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ, c1 = 18 + 1203 * L1 * K := ⟨_, rfl⟩
  have c1pos : (18:ℝ) ≤ c1 := by
    have : 18 ≤ c1 := by rw [hc1]; omega
    exact_mod_cast this
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = 60 * c1 := ⟨_, rfl⟩
  have C1pos : 0 < C1 := by rw [hC1]; linarith
  have C1ne : C1 ≠ 0 := C1pos.ne'
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (2 * C1^2) := ⟨_, rfl⟩
  have ηpos : 0 < η := by
    rw [hη]; exact div_pos hε (mul_pos (by norm_num) (pow_pos C1pos 2))
  have ηC : η * C1^2 = ε / 2 := by
    rw [hη, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero 2 C1ne)]
  obtain ⟨C80, hC80⟩ := tau_bound 80 (by norm_num)
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((C80 : ℝ) / η^80)
  filter_upwards [hR K, sharp_big_light K, eventually_ge_atTop N1,
    eventually_ge_atTop 2401] with n hRn hbig hn1 hn
  intro A M s T b z r hΔ d al pz
  classical
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  obtain ⟨P, hP⟩ : ∃ P, P = T.primeFactors := ⟨_, rfl⟩
  rw [← hP]
  have mem : ∀ p ∈ P, p ∈ T.primeFactors := fun p hp => by rw [← hP]; exact hp
  have nn : ∀ p ∈ P, 0 ≤ z p := fun p hp => (pz.unit p (mem p hp)).1
  have nR : (0:ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨cost_le, _⟩ := hRn A M s T b z D u r hΔ d al pz posD scaleD
  rw [← hc1, ← hP] at cost_le
  obtain ⟨_, X2⟩ := marked_square P z M s n c1 (by linarith) cost_le
  obtain ⟨X, hX⟩ : ∃ X, X = markedSites P z M s := ⟨_, rfl⟩
  rw [← hX, ← hC1] at X2
  have lt := r.lt_top
  obtain ⟨Rm, hRm⟩ : ∃ Rm, Rm = A.filter (fun a => (39/20 ≤ hotCapped P z a ∧
    3 ≤ a.primeFactorsList.length) ∧
    ¬ 7/4 ≤ hotCapped (P.filter (fun p => 1/20 ≤ z p)) z a) := ⟨_, rfl⟩
  rw [← hRm]
  have keyM : ∀ a, a ∈ Rm → ∃ y, 0 < y ∧ y ∣ a ∧ 1/10 ≤ mass P z y ∧
      9/5 ≤ hotCapped P z (a/y) := by
    intro a ha
    rw [hRm] at ha
    obtain ⟨aA, ⟨hV, _⟩, many⟩ := mem_filter.mp ha
    have a2 := (r.bound a aA).1
    exact many_divisor P z nn a (by omega) hV (not_le.mp many)
  choose! bv hMv using keyM
  rcases Rm.eq_empty_or_nonempty with emp | ne
  · rw [emp, card_empty, Nat.cast_zero]
    exact mul_nonneg hε.le nR
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image Rm bv ne
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = bv a0 := ⟨_, rfl⟩
  have κbig : M < κ^40 := by
    rw [hκ]
    exact hbig A M s T b z r hΔ d al pz (bv a0) (hMv a0 ha0).1
      (by rw [← hP]; exact (hMv a0 ha0).2.2.1)
  have κ2 : 2 ≤ κ := by
    by_contra hcon
    push Not at hcon
    have : κ^40 ≤ 1^40 := Nat.pow_le_pow_left (by omega) 40
    rw [one_pow] at this
    omega
  obtain ⟨τ, τpow, τdiv⟩ := hC80 M
  have cnt := many_count P z M s κ τ Rm (fun a => a / bv a) nn κ2 τdiv (fun a ha => by
    have aA : a ∈ A := by rw [hRm] at ha; exact (mem_filter.mp ha).1
    obtain ⟨a2, aM⟩ := r.bound a aA
    obtain ⟨ypos, yd, _, hV⟩ := hMv a ha
    refine ⟨aM, Nat.div_pos (Nat.le_of_dvd (by omega) yd) ypos, Nat.div_dvd_of_dvd yd,
      by linarith, ?_⟩
    have le : κ ≤ bv a := by rw [hκ]; exact hmin a ha
    calc κ * (a / bv a) ≤ bv a * (a / bv a) := Nat.mul_le_mul_right _ le
      _ = a := Nat.mul_div_cancel' yd)
  rw [← hX] at cnt
  have h4 : (C80:ℝ) < η^80 * n := by
    have h1 := (div_lt_iff₀ (pow_pos ηpos 80)).mp hN1
    have h2 : (N1:ℝ) ≤ n := by exact_mod_cast hn1
    have h3 : (N1:ℝ) * η^80 ≤ n * η^80 :=
      mul_le_mul_of_nonneg_right h2 (pow_pos ηpos 80).le
    linarith
  have τle := many_arith η ηpos τ κ M n C80 τpow κbig lt h4
  have cntR : (Rm.card : ℝ) * κ ≤ 2 * ((τ:ℝ) * ((X.card:ℝ) * X.card)) := by
    exact_mod_cast cnt
  have κR : (0:ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have step : (Rm.card:ℝ) * κ ≤ (2 * η * (C1^2 * n)) * κ := by
    calc (Rm.card:ℝ) * κ ≤ 2 * ((τ:ℝ) * ((X.card:ℝ) * X.card)) := cntR
      _ ≤ 2 * ((η * κ) * (C1^2 * n)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul τle X2 (by positivity) (mul_nonneg ηpos.le κR.le)) (by norm_num)
      _ = (2 * η * (C1^2 * n)) * κ := by ring
  have fin := le_of_mul_le_mul_right step κR
  have e : 2 * η * (C1^2 * n) = ε * n := by linear_combination (2 * (n:ℝ)) * ηC
  linarith

/-- **Section 8, second claim**: only `o(n)` rows have `V(a) ≥ 1.95` and at least three
prime factors counted with multiplicity. -/
theorem sharp_triple_rows (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ((A.filter (fun a => 39/20 ≤ hotCapped T.primeFactors z a ∧
        3 ≤ a.primeFactorsList.length)).card : ℝ) ≤ ε * n := by
  filter_upwards [sharp_few_rows K (ε/2) (by linarith), sharp_many_rows K (ε/2) (by linarith)]
    with n hf hm
  intro A M s T b z r hΔ d al pz
  have f := hf A M s T b z r hΔ d al pz
  have m := hm A M s T b z r hΔ d al pz
  have cardS := card_filter_add_card_filter_not
    (s := A.filter (fun a => 39/20 ≤ hotCapped T.primeFactors z a ∧
      3 ≤ a.primeFactorsList.length))
    (fun a => 7/4 ≤ hotCapped (T.primeFactors.filter (fun p => 1/20 ≤ z p)) z a)
  rw [filter_filter, filter_filter] at cardS
  have cardR : ((A.filter (fun a => 39/20 ≤ hotCapped T.primeFactors z a ∧
      3 ≤ a.primeFactorsList.length)).card : ℝ) =
      ((A.filter (fun a => (39/20 ≤ hotCapped T.primeFactors z a ∧
        3 ≤ a.primeFactorsList.length) ∧
        7/4 ≤ hotCapped (T.primeFactors.filter (fun p => 1/20 ≤ z p)) z a)).card : ℝ) +
      ((A.filter (fun a => (39/20 ≤ hotCapped T.primeFactors z a ∧
        3 ≤ a.primeFactorsList.length) ∧
        ¬ 7/4 ≤ hotCapped (T.primeFactors.filter (fun p => 1/20 ≤ z p)) z a)).card : ℝ) := by
    exact_mod_cast cardS.symm
  linarith

end
end Sharp708

#print axioms Sharp708.sharp_big_light
#print axioms Sharp708.tau_bound
#print axioms Sharp708.many_arith
#print axioms Sharp708.few_arith
#print axioms Sharp708.few_arith1
#print axioms Sharp708.sharp_few_rows
#print axioms Sharp708.sharp_many_rows
#print axioms Sharp708.sharp_triple_rows

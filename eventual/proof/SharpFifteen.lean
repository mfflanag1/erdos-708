import SharpFourteen

/-!
# Section 10, equations (14) and (15)

`removed P z M c` is the set `L` of bright primes with `M < c·p²`, and
`J = Σ_{x ∈ I} gainAt P L z x`.

* `gap_split`      : `F(P) = F(P \ L) + J − T⋆`.
* `fifteen_core`   : if the count of `fourteen_count` is at most `θ`, then `(1 − θ)·J ≤ F`.
* **`sharp_fifteen`** : for every `c ≥ 1` and `θ > 0`, eventually `(1 − θ)·J ≤ F`
  for sharp records — equations (14) and (15).
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

/-- The removed primes: bright with `M < c p²`. -/
def removed (P : Finset ℕ) (z : ℕ → ℝ) (M c : ℕ) : Finset ℕ :=
  P.filter (fun p => 9/10 ≤ z p ∧ M < c * (p * p))

theorem mem_removed (P : Finset ℕ) (z : ℕ → ℝ) (M c p : ℕ) :
    p ∈ removed P z M c ↔ p ∈ P ∧ 9/10 ≤ z p ∧ M < c * (p * p) := by
  unfold removed; exact mem_filter

theorem removed_subset (P : Finset ℕ) (z : ℕ → ℝ) (M c : ℕ) : removed P z M c ⊆ P :=
  filter_subset _ _

theorem gap_split (P L : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) :
    gap P z M s = gap (P \ L) z M s + ∑ x ∈ Ioc s (s+M), gainAt P L z x -
      ∑ i ∈ Ioc 0 M, (max (hotCapped P z i - 2) 0 - max (hotCapped (P \ L) z i - 2) 0) := by
  unfold gap excess gainAt
  rw [sum_sub_distrib, sum_sub_distrib]
  ring

theorem fifteen_core (P : Finset ℕ) (z : ℕ → ℝ) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M s c : ℕ) (pm : ∀ p ∈ P, p ≤ M) (sc : Scaled P z)
    (hm : 2401 ≤ M) (hMc : c^50 ≤ M^2)
    (htiny : ∀ y : ℕ, 0 < y → y ≤ M → (∀ t ∈ y.primeFactors, t^100 ≤ M^26) →
      mass P z y ≤ 1/10)
    (θ : ℝ)
    (hQB : (2 * (Nat.sqrt (c*M) : ℝ) / M) *
          ∑ q ∈ P.filter (fun q => q * q ≤ M ∧ 9/10 ≤ z q), ((M/(q*q) : ℕ) : ℝ) +
        (Nat.sqrt (c*M) : ℝ) / M * ((Nat.primesLE (Nat.sqrt (c*M))).card : ℝ) ≤ θ) :
    (1 - θ) * ∑ x ∈ Ioc s (s+M), gainAt P (removed P z M c) z x ≤ gap P z M s := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = removed P z M c := ⟨_, rfl⟩
  rw [← hL]
  have LP : L ⊆ P := by rw [hL]; exact removed_subset P z M c
  have hLdef : ∀ p, p ∈ L ↔ p ∈ P ∧ 9/10 ≤ z p ∧ M < c * (p * p) := by
    intro p; rw [hL]; exact mem_removed P z M c p
  have Mpos : 0 < M := by omega
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun i =>
      max (hotCapped P z i - 2) 0 - max (hotCapped (P \ L) z i - 2) 0 := ⟨_, rfl⟩
  have fe (i : ℕ) : max (hotCapped P z i - 2) 0 - max (hotCapped (P \ L) z i - 2) 0 = f i := by
    rw [hf]
  obtain ⟨Pos, hPos⟩ : ∃ Pos, Pos = (Ioc 0 M).filter (fun i => 0 < f i) := ⟨_, rfl⟩
  have ex : ∀ i ∈ Pos, ∃ p q b, p ∈ L ∧ q ∈ P ∧ 9/10 ≤ z q ∧ 0 < b ∧ i = p * q * b ∧
      i ≤ M ∧ (q * b) * (q * b) ≤ c * M ∧ (∀ p' ∈ L, ¬ p' ∣ b) ∧ hotCapped P z b ≤ 1 ∧
      f i ≤ max (z p + hotCapped P z b - 1) 0 := by
    intro i hi
    rw [hPos] at hi
    obtain ⟨iI, fpos⟩ := mem_filter.mp hi
    obtain ⟨ipos, iM⟩ := mem_Ioc.mp iI
    rw [← fe] at fpos
    obtain ⟨p, q, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      positive_summand P z pr hz M c hMc Mpos L hLdef htiny i ipos iM fpos
    rw [fe] at h9
    exact ⟨p, q, b, h1, h2, h3, h4, h5, iM, h6, h7, h8, h9⟩
  choose! pc qc bc hs using ex
  have sumle := fourteen_sum P L z LP pr hz M s c f Pos pc qc bc hs
  have cnt := fourteen_count P z pr M c Mpos
  obtain ⟨J, hJ⟩ : ∃ J, J = ∑ x ∈ Ioc s (s+M), gainAt P L z x := ⟨_, rfl⟩
  rw [← hJ] at sumle ⊢
  have J0 : 0 ≤ J := by
    rw [hJ]; exact sum_nonneg fun x _ => gainAt_nonneg P L z LP (fun p hp => (hz p hp).1) x
  have Tstar : ∑ i ∈ Ioc 0 M, f i ≤ J * θ := by
    calc ∑ i ∈ Ioc 0 M, f i ≤ ∑ i ∈ Ioc 0 M, (if 0 < f i then f i else 0) := by
          apply sum_le_sum
          intro i _
          split_ifs with h
          · exact le_rfl
          · exact not_lt.mp h
      _ = ∑ i ∈ Pos, f i := by rw [hPos, sum_filter]
      _ ≤ J * _ := sumle
      _ ≤ J * θ := mul_le_mul_of_nonneg_left (cnt.trans hQB) J0
  have g0 : 0 ≤ gap (P \ L) z M s := by
    obtain ⟨D, u, posD, h⟩ := sc
    have cmp := comparison (P \ L) z M s hm (fun p hp => pr p (mem_sdiff.mp hp).1)
      (fun p hp => pm p (mem_sdiff.mp hp).1) (fun p hp => (hz p (mem_sdiff.mp hp).1).2)
      ⟨D, u, posD, fun p hp => h p (mem_sdiff.mp hp).1⟩
    have c0 : 0 ≤ cost (P \ L) z M s :=
      sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
    linarith
  have split := gap_split P L z M s
  simp only [fe] at split
  rw [← hJ] at split
  linarith

/-- **Equations (14) and (15)**: `F ≥ (1 − θ)·J` for sharp records. -/
theorem sharp_fifteen (K c : ℕ) (hc : 1 ≤ c) (θ : ℝ) (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      (1 - θ) * ∑ x ∈ Ioc s (s+M), gainAt T.primeFactors (removed T.primeFactors z M c) z x ≤
        gap T.primeFactors z M s := by
  obtain ⟨C13, h13⟩ := sharp_thirteen K
  obtain ⟨m, hm4, mpos⟩ : ∃ m : ℕ, 4 * (C13:ℝ) ≤ θ * m ∧ 0 < m := by
    refine ⟨⌈4 * (C13:ℝ) / θ⌉₊ + 1, ?_, Nat.succ_pos _⟩
    have := Nat.le_ceil (4 * (C13:ℝ) / θ)
    rw [div_le_iff₀ hθ] at this
    push_cast
    nlinarith
  obtain ⟨k2, hk2, k2pos⟩ : ∃ k2 : ℕ, 2 * (c:ℝ) ≤ θ * k2 ∧ 0 < k2 := by
    refine ⟨⌈2 * (c:ℝ) / θ⌉₊ + 1, ?_, Nat.succ_pos _⟩
    have := Nat.le_ceil (2 * (c:ℝ) / θ)
    rw [div_le_iff₀ hθ] at this
    push_cast
    nlinarith
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp (prime_density k2)
  filter_upwards [h13, sharp_tiny_mass K (1/10) (by norm_num), sharp_ratio K (m*m*c),
    eventually_ge_atTop 2401, eventually_ge_atTop (c^25),
    eventually_ge_atTop (m0*m0)] with n h13n htiny hratio hn hnc hnm
  intro A M s T b z r hΔ d al pz
  have big : 2401 ≤ M := by have := r.lt_top; omega
  have nM : n ≤ M := r.lt_top.le
  have pr : ∀ q ∈ T.primeFactors, q.Prime := fun q hq => (Nat.mem_primeFactors.mp hq).1
  have hMc : c^50 ≤ M^2 := by
    calc c^50 = (c^25)^2 := by rw [← pow_mul]
      _ ≤ M^2 := Nat.pow_le_pow_left (hnc.trans nM) 2
  apply fifteen_core T.primeFactors z pr pz.unit M s c (d.bound r.bound) pz.scaled big hMc
    (htiny A M s T b z r hΔ d al pz) θ
  have s13 := h13n A M s T b z r hΔ d al pz
  have rat := hratio A M s T b z r hΔ d al pz
  obtain ⟨S13, hS13⟩ : ∃ S13 : ℝ, S13 = ∑ q ∈ T.primeFactors.filter
      (fun q => q * q ≤ M ∧ 9/10 ≤ z q), ((M/(q*q) : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hS13] at s13 ⊢
  obtain ⟨Rc, hRc⟩ : ∃ Rc, Rc = Nat.sqrt (c*M) := ⟨_, rfl⟩
  rw [← hRc]
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  rw [← ht] at s13
  have tt : t * t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have RR : Rc * Rc ≤ c * M := by rw [hRc]; exact Nat.sqrt_le _
  have Rm0 : m0 ≤ Rc := by
    rw [hRc]
    exact Nat.le_sqrt.mpr ((hnm.trans nM).trans (Nat.le_mul_of_pos_left M hc))
  have dens := hm0 Rc Rm0
  have mRt : m * Rc * t ≤ M := by
    have h1 : (m*Rc*t)*(m*Rc*t) ≤ M*M := by
      calc (m*Rc*t)*(m*Rc*t) = (m*m)*(Rc*Rc)*(t*t) := by ring
        _ ≤ (m*m)*(c*M)*n := Nat.mul_le_mul (Nat.mul_le_mul_left _ RR) tt
        _ = (m*m*c*n)*M := by ring
        _ ≤ M*M := Nat.mul_le_mul_right _ rat
    by_contra h
    have := Nat.mul_lt_mul'' (not_le.mp h) (not_le.mp h)
    omega
  have MR : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have R0 : (0:ℝ) ≤ Rc := Nat.cast_nonneg _
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have mR : (0:ℝ) < m := by exact_mod_cast mpos
  have k2R : (0:ℝ) < k2 := by exact_mod_cast k2pos
  have mRtR : (m:ℝ) * (Rc * t) ≤ M := by
    have : ((m * Rc * t : ℕ) : ℝ) ≤ M := by exact_mod_cast mRt
    push_cast at this; linarith
  have RRR : (Rc:ℝ) * Rc ≤ c * M := by exact_mod_cast RR
  have densR : (k2:ℝ) * ((Nat.primesLE Rc).card : ℝ) ≤ Rc := by exact_mod_cast dens
  obtain ⟨π, hπ⟩ : ∃ π : ℝ, π = ((Nat.primesLE Rc).card : ℝ) := ⟨_, rfl⟩
  rw [← hπ] at densR ⊢
  have π0 : 0 ≤ π := by rw [hπ]; exact Nat.cast_nonneg _
  have part1 : (2 * (Rc:ℝ) / M) * S13 ≤ θ / 2 := by
    have a1 : (2 * (Rc:ℝ) / M) * S13 ≤ (2 * (Rc:ℝ) / M) * (C13 * t) :=
      mul_le_mul_of_nonneg_left s13 (by positivity)
    have a2 : (2 * (Rc:ℝ) / M) * (C13 * t) = 2 * C13 * ((Rc:ℝ) * t) / M := by ring
    have a3 : 2 * (C13:ℝ) * ((Rc:ℝ) * t) / M ≤ θ / 2 := by
      rw [div_le_iff₀ MR]
      have f1 := mul_le_mul_of_nonneg_right hm4 (mul_nonneg R0 t0)
      have f2 := mul_le_mul_of_nonneg_left mRtR (by positivity : (0:ℝ) ≤ θ / 2)
      linarith
    linarith
  have part2 : (Rc:ℝ) / M * π ≤ θ / 2 := by
    have a2 : (Rc:ℝ) / M * π = (Rc:ℝ) * π / M := by ring
    rw [a2, div_le_iff₀ MR]
    have f1 : (k2:ℝ) * ((Rc:ℝ) * π) ≤ c * M := by
      have := mul_le_mul_of_nonneg_left densR R0
      linarith
    have f2 : (c:ℝ) * M ≤ (k2:ℝ) * (θ / 2 * M) := by
      have := mul_le_mul_of_nonneg_right hk2 MR.le
      linarith
    exact le_of_mul_le_mul_left (f1.trans f2) k2R
  linarith

end
end Sharp708

#print axioms Sharp708.gap_split
#print axioms Sharp708.fifteen_core
#print axioms Sharp708.sharp_fifteen

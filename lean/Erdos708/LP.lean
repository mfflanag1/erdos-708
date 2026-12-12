import Mathlib
import Erdos708.Farkas

/-!
# Rounding the covering LP (manuscript §1.2, equations (3)–(4))

For a nonnegative integer matrix `V` (rows `κ`, columns `ι`) and integer demands `r` with
`r p ≤ ∑ b, V p b`, there are prices `z ∈ [0,1]^κ` and a set `Y` of columns covering every
demand, with

  |Y| ≤ ∑ p, z p r p − ∑ b, (L b − 1)₊ + ∑ p, (1 − z p),   L b = ∑ p, z p V p b.

This is the only LP fact used in §1. The proof takes an extreme point of the optimal face
(Krein–Milman), KKT multipliers at it (Farkas–Bartl), caps the multipliers at one, and rounds
the fractional entries up. Fractional entries number at most the tight rows that meet them.
-/

namespace Erdos708

open Finset Filter Topology

section LP

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Feasible region of the covering LP. -/
def LPX (V : κ → ι → ℕ) (r : κ → ℤ) : Set (ι → ℝ) :=
  {x | (∀ b, 0 ≤ x b ∧ x b ≤ 1) ∧ ∀ p, (r p : ℝ) ≤ ∑ b, (V p b : ℝ) * x b}

lemma ev_lt_affine {a β c : ℝ} (h : β < a) : ∀ᶠ ε in 𝓝[>] (0:ℝ), β < a + ε * c := by
  have hc : Continuous (fun ε : ℝ => a + ε * c) := by fun_prop
  have := hc.tendsto 0
  simp only [zero_mul, add_zero] at this
  exact (this.eventually_const_lt h).filter_mono nhdsWithin_le_nhds

lemma ev_affine_lt {a β c : ℝ} (h : a < β) : ∀ᶠ ε in 𝓝[>] (0:ℝ), a + ε * c < β := by
  have hc : Continuous (fun ε : ℝ => a + ε * c) := by fun_prop
  have := hc.tendsto 0
  simp only [zero_mul, add_zero] at this
  exact (this.eventually_lt_const h).filter_mono nhdsWithin_le_nhds

lemma row_lin (w x d : ι → ℝ) (ε : ℝ) :
    ∑ b, w b * (x + ε • d) b = ∑ b, w b * x b + ε * ∑ b, w b * d b := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun b _ => by ring

/-- A direction that respects every active constraint stays feasible for small steps. -/
lemma ev_feasible {V : κ → ι → ℕ} {r : κ → ℤ} {x d : ι → ℝ} (hx : x ∈ LPX V r)
    (h0 : ∀ b, x b = 0 → 0 ≤ d b) (h1 : ∀ b, x b = 1 → d b ≤ 0)
    (hrow : ∀ p, ∑ b, (V p b : ℝ) * x b = r p → 0 ≤ ∑ b, (V p b : ℝ) * d b) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), x + ε • d ∈ LPX V r := by
  have hpos : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
  have hc : ∀ b, ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ x b + ε * d b ∧ x b + ε * d b ≤ 1 := by
    intro b
    refine Eventually.and ?_ ?_
    · rcases eq_or_lt_of_le (hx.1 b).1 with h | h
      · filter_upwards [hpos] with ε hε
        rw [← h]
        nlinarith [mul_nonneg (le_of_lt (Set.mem_Ioi.mp hε)) (h0 b h.symm)]
      · exact (ev_lt_affine h).mono fun ε hε => hε.le
    · rcases eq_or_lt_of_le (hx.1 b).2 with h | h
      · filter_upwards [hpos] with ε hε
        rw [h]
        nlinarith [mul_le_mul_of_nonneg_left (h1 b h) (le_of_lt (Set.mem_Ioi.mp hε))]
      · exact (ev_affine_lt h).mono fun ε hε => hε.le
  have hr : ∀ p, ∀ᶠ ε in 𝓝[>] (0:ℝ), (r p : ℝ) ≤ ∑ b, (V p b : ℝ) * (x + ε • d) b := by
    intro p
    simp only [row_lin]
    rcases eq_or_lt_of_le (hx.2 p) with h | h
    · filter_upwards [hpos] with ε hε
      have := hrow p h.symm
      rw [← h]
      nlinarith [mul_nonneg (le_of_lt (Set.mem_Ioi.mp hε)) this]
    · exact (ev_lt_affine h).mono fun ε hε => hε.le
  filter_upwards [eventually_all.2 hc, eventually_all.2 hr] with ε h1 h2
  refine ⟨fun b => ?_, h2⟩
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1 b

/-- Capping prices at one keeps every value that was at least one at least one. -/
lemma cap_ge_one (z : κ → ℝ) (v : κ → ℕ) (hz : ∀ p, 0 ≤ z p) (h : 1 ≤ ∑ p, z p * v p) :
    1 ≤ ∑ p, min (z p) 1 * v p := by
  classical
  by_cases hex : ∃ p, 1 ≤ z p ∧ 1 ≤ v p
  · obtain ⟨p, hzp, hvp⟩ := hex
    have hterm : 1 ≤ min (z p) 1 * v p := by
      rw [min_eq_right hzp, one_mul]; exact_mod_cast hvp
    refine hterm.trans (single_le_sum (f := fun p => min (z p) 1 * (v p : ℝ))
      (fun q _ => mul_nonneg (le_min (hz q) zero_le_one) (Nat.cast_nonneg _)) (mem_univ p))
  · push Not at hex
    have : ∑ p, min (z p) 1 * (v p : ℝ) = ∑ p, z p * v p := by
      refine sum_congr rfl fun p _ => ?_
      rcases Nat.eq_zero_or_pos (v p) with hv | hv
      · simp [hv]
      · have hzlt : z p < 1 := by
          by_contra hc
          push Not at hc
          have := hex p hc
          omega
        rw [min_eq_left hzlt.le]
    rw [this]; exact h

theorem lp_round (V : κ → ι → ℕ) (r : κ → ℤ) (hfeas : ∀ p, r p ≤ ∑ b, (V p b : ℤ)) :
    ∃ (z : κ → ℝ) (Y : Finset ι),
      (∀ p, 0 ≤ z p ∧ z p ≤ 1) ∧
      (∀ p, r p ≤ ∑ b ∈ Y, (V p b : ℤ)) ∧
      (Y.card : ℝ) ≤ ∑ p, z p * r p - ∑ b, max (∑ p, z p * V p b - 1) 0
        + ∑ p, (1 - z p) := by
  classical
  set X := LPX V r with hXdef
  have h1X : (fun _ => (1:ℝ)) ∈ X := ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun p => by
    simp only [mul_one]; exact_mod_cast hfeas p⟩
  have hXcl : IsClosed X := by
    have : X = (⋂ b, ({x : ι → ℝ | 0 ≤ x b} ∩ {x | x b ≤ 1})) ∩
        ⋂ p, {x : ι → ℝ | (r p : ℝ) ≤ ∑ b, (V p b : ℝ) * x b} := by
      ext x; simp [hXdef, LPX, Set.mem_iInter, forall_and]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun b => ?_) (isClosed_iInter fun p => ?_)
    · exact (isClosed_le continuous_const (continuous_apply b)).inter
        (isClosed_le (continuous_apply b) continuous_const)
    · exact isClosed_le continuous_const (by fun_prop)
  have hXcpt : IsCompact X := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset
      hXcl ?_
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    exact hx.1
  obtain ⟨x0, hx0X, hx0min⟩ := hXcpt.exists_isMinOn ⟨_, h1X⟩
    (f := fun x : ι → ℝ => ∑ b, x b) (by fun_prop)
  rw [isMinOn_iff] at hx0min
  set S := {x ∈ X | ∑ b, x b ≤ ∑ b, x0 b} with hSdef
  have hScl : IsClosed S := hXcl.inter (isClosed_le (continuous_finsetSum _ fun b _ => continuous_apply b) continuous_const)
  have hScpt : IsCompact S := hXcpt.of_isClosed_subset hScl (fun x hx => hx.1)
  obtain ⟨x, hxext⟩ := hScpt.extremePoints_nonempty ⟨x0, hx0X, le_rfl⟩
  have hxS : x ∈ S := hxext.1
  have hxX : x ∈ X := hxS.1
  have hmin : ∀ y ∈ X, ∑ b, x b ≤ ∑ b, y b := fun y hy => hxS.2.trans (hx0min y hy)
  -- KKT multipliers via Farkas–Bartl
  let tight : κ → Prop := fun p => ∑ b, (V p b : ℝ) * x b = r p
  let act : κ ⊕ (ι ⊕ ι) → Prop := fun i => match i with
    | Sum.inl p => tight p
    | Sum.inr (Sum.inl b) => x b = 0
    | Sum.inr (Sum.inr b) => x b = 1
  let Af : κ ⊕ (ι ⊕ ι) → (ι → ℝ) →ₗ[ℝ] ℝ := fun i => match i with
    | Sum.inl p => ∑ b, (V p b : ℝ) • LinearMap.proj b
    | Sum.inr (Sum.inl b) => LinearMap.proj b
    | Sum.inr (Sum.inr b) => -LinearMap.proj b
  let cf : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ b, LinearMap.proj b
  have hAf_row : ∀ p w, Af (Sum.inl p) w = ∑ b, (V p b : ℝ) * w b := by
    intro p w; simp [Af]
  have hAf_lo : ∀ b w, Af (Sum.inr (Sum.inl b)) w = w b := by intro b w; simp [Af]
  have hAf_hi : ∀ b w, Af (Sum.inr (Sum.inr b)) w = -w b := by intro b w; simp [Af]
  have hcf : ∀ w, cf w = ∑ b, w b := by intro w; simp [cf]
  obtain ⟨y, hy0, hy⟩ := farkas_bartl (univ.filter act) Af cf (by
    intro d hd
    rw [hcf]
    by_contra hneg
    push Not at hneg
    have hev := ev_feasible (V := V) (r := r) hxX (d := d)
      (fun b hb => by
        have := hd (Sum.inr (Sum.inl b)) (by simp [act, hb]); rwa [hAf_lo] at this)
      (fun b hb => by
        have := hd (Sum.inr (Sum.inr b)) (by simp [act, hb]); rw [hAf_hi] at this; linarith)
      (fun p hp => by
        have := hd (Sum.inl p) (by simp [act, tight, hp]); rwa [hAf_row] at this)
    obtain ⟨ε, hεX, hε⟩ := (hev.and (self_mem_nhdsWithin :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioi (0:ℝ))).exists
    have := hmin _ hεX
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum] at this
    have hε0 : 0 < ε := hε
    nlinarith)
  let y' : κ ⊕ (ι ⊕ ι) → ℝ := fun i => if act i then y i else 0
  have hy' : ∀ w, ∑ b, w b = ∑ i, y' i * Af i w := by
    intro w
    rw [← hcf, hy, sum_filter]
    exact sum_congr rfl fun i _ => by
      show _ = (if act i then y i else 0) * _
      rw [ite_mul, zero_mul]
  have hy'0 : ∀ i, 0 ≤ y' i := fun i => by
    simp only [y']; split_ifs; exacts [hy0 i, le_rfl]
  let z : κ → ℝ := fun p => y' (Sum.inl p)
  let μ : ι → ℝ := fun b => y' (Sum.inr (Sum.inl b))
  let ν : ι → ℝ := fun b => y' (Sum.inr (Sum.inr b))
  have hz0 : ∀ p, 0 ≤ z p := fun p => hy'0 (Sum.inl p)
  have hzt : ∀ p, z p ≠ 0 → tight p := by
    intro p hp; by_contra h; exact hp (by simp [z, y', act, h])
  have hμ : ∀ b, μ b ≠ 0 → x b = 0 := by
    intro b hb; by_contra h; exact hb (by simp [μ, y', act, h])
  have hν : ∀ b, ν b ≠ 0 → x b = 1 := by
    intro b hb; by_contra h; exact hb (by simp [ν, y', act, h])
  have hkey : ∀ b, (1:ℝ) = ∑ p, z p * V p b + μ b - ν b := by
    intro b
    have := hy' (Pi.single b 1)
    simp only [Fintype.sum_sum_type, hAf_row, hAf_lo, hAf_hi] at this
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true,
      mul_neg] at this
    rw [this]
    simp only [z, μ, ν, sum_neg_distrib]
    simp [Finset.sum_ite_eq']
    ring
  -- consequences of complementary slackness
  set L : ι → ℝ := fun b => ∑ p, z p * V p b with hLdef
  have hLlt : ∀ b, x b < 1 → L b ≤ 1 := by
    intro b hb
    have hνb : ν b = 0 := by by_contra h; exact hb.ne (hν b h)
    have := hkey b
    have := hy'0 (Sum.inr (Sum.inl b))
    simp only [hLdef]
    linarith
  have hLgt : ∀ b, 0 < x b → 1 ≤ L b := by
    intro b hb
    have hμb : μ b = 0 := by by_contra h; exact hb.ne' (hμ b h)
    have := hkey b
    have := hy'0 (Sum.inr (Sum.inr b))
    simp only [hLdef]
    linarith
  -- capped prices
  let z' : κ → ℝ := fun p => min (z p) 1
  set L' : ι → ℝ := fun b => ∑ p, z' p * V p b with hL'def
  have hz'0 : ∀ p, 0 ≤ z' p := fun p => le_min (hz0 p) zero_le_one
  have hz'1 : ∀ p, z' p ≤ 1 := fun p => min_le_right _ _
  have hz't : ∀ p, z' p ≠ 0 → tight p := by
    intro p hp; apply hzt; intro h; apply hp; simp [z', h]
  have hL'le : ∀ b, L' b ≤ L b := fun b =>
    sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have hL'ge : ∀ b, 1 ≤ L b → 1 ≤ L' b := fun b h => cap_ge_one z (fun p => V p b) hz0 h
  have hpoint : ∀ b, x b = x b * L' b - max (L' b - 1) 0 := by
    intro b
    have h0 := (hxX.1 b).1
    have h1 := (hxX.1 b).2
    rcases eq_or_lt_of_le h0 with h | h
    · have := (hL'le b).trans (hLlt b (by rw [← h]; norm_num))
      rw [← h, max_eq_right (by linarith)]; ring
    · rcases eq_or_lt_of_le h1 with h' | h'
      · have := hL'ge b (hLgt b h)
        rw [h', max_eq_left (by linarith)]; ring
      · have hA := hL'ge b (hLgt b h)
        have hB := (hL'le b).trans (hLlt b h')
        have : L' b = 1 := le_antisymm hB hA
        rw [this]; simp
  have hsumx : ∑ b, x b = ∑ p, z' p * r p - ∑ b, max (L' b - 1) 0 := by
    have e1 : ∑ b, x b = ∑ b, x b * L' b - ∑ b, max (L' b - 1) 0 := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun b _ => hpoint b
    have e2 : ∑ b, x b * L' b = ∑ p, z' p * ∑ b, (V p b : ℝ) * x b := by
      simp only [hL'def, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun b _ => by ring
    have e3 : ∑ p, z' p * ∑ b, (V p b : ℝ) * x b = ∑ p, z' p * r p := by
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : z' p = 0
      · simp [hp]
      · rw [hz't p hp]
    rw [e1, e2, e3]
  -- fractional sites and the tight rows meeting them
  set T : Finset ι := univ.filter (fun b => 0 < x b ∧ x b < 1) with hTdef
  set R' : Finset κ := univ.filter (fun p => tight p ∧ ∃ b ∈ T, V p b ≠ 0) with hR'def
  have hL'T : ∀ b ∈ T, L' b = 1 := by
    intro b hb
    simp only [hTdef, mem_filter, mem_univ, true_and] at hb
    exact le_antisymm ((hL'le b).trans (hLlt b hb.2)) (hL'ge b (hLgt b hb.1))
  -- vertex property: |T| ≤ |R'|
  have hTR : T.card ≤ R'.card := by
    by_contra hlt
    push Not at hlt
    let Φ : ({b // b ∈ T} → ℝ) →ₗ[ℝ] ({p // p ∈ R'} → ℝ) :=
      LinearMap.pi fun p => ∑ b : {b // b ∈ T}, (V p.1 b.1 : ℝ) • LinearMap.proj b
    have hΦ : ∀ d p, Φ d p = ∑ b : {b // b ∈ T}, (V p.1 b.1 : ℝ) * d b := by
      intro d p; simp [Φ]
    have hrank : Module.finrank ℝ ({p // p ∈ R'} → ℝ) < Module.finrank ℝ ({b // b ∈ T} → ℝ) := by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact hlt
    obtain ⟨d, hdker, hd0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hrank)
    rw [LinearMap.mem_ker] at hdker
    let D : ι → ℝ := fun b => if h : b ∈ T then d ⟨b, h⟩ else 0
    have hDoff : ∀ b, b ∉ T → D b = 0 := fun b hb => by simp [D, hb]
    have hDrow : ∀ p, tight p → ∑ b, (V p b : ℝ) * D b = 0 := by
      intro p hp
      have e : ∑ b, (V p b : ℝ) * D b = ∑ b : {b // b ∈ T}, (V p b.1 : ℝ) * d b := by
        rw [← sum_subset (subset_univ T) (fun b _ hb => by rw [hDoff b hb, mul_zero]),
          ← sum_coe_sort T]
        exact sum_congr rfl fun b _ => by simp [D, b.2]
      rw [e]
      by_cases hpR : p ∈ R'
      · have := congrFun hdker ⟨p, hpR⟩
        rw [hΦ] at this
        simpa using this
      · have hzero : ∀ b ∈ T, V p b = 0 := by
          intro b hb; by_contra hv; exact hpR (by simp [hR'def, hp, tight]; exact ⟨b, hb, hv⟩)
        exact sum_eq_zero fun b _ => by rw [hzero b.1 b.2]; simp
    have hTmem : ∀ b, x b = 0 ∨ x b = 1 → b ∉ T := by
      intro b hb hT
      simp only [hTdef, mem_filter, mem_univ, true_and] at hT
      rcases hb with h | h <;> linarith [hT.1, hT.2]
    have evP := ev_feasible (V := V) (r := r) hxX (d := D)
      (fun b hb => by rw [hDoff b (hTmem b (Or.inl hb))])
      (fun b hb => by rw [hDoff b (hTmem b (Or.inr hb))])
      (fun p hp => by rw [hDrow p hp])
    have evN := ev_feasible (V := V) (r := r) hxX (d := -D)
      (fun b hb => by simp [hDoff b (hTmem b (Or.inl hb))])
      (fun b hb => by simp [hDoff b (hTmem b (Or.inr hb))])
      (fun p hp => by
        have := hDrow p hp
        simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, this, neg_zero, le_refl])
    obtain ⟨ε, ⟨hP, hN⟩, hε⟩ := ((evP.and evN).and (self_mem_nhdsWithin :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioi (0:ℝ))).exists
    have hε0 : 0 < ε := hε
    have hsP := hmin _ hP
    have hsN := hmin _ hN
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, mul_neg, sum_neg_distrib] at hsP hsN
    have hSD : ∑ b, D b = 0 := by nlinarith
    have hPS : x + ε • D ∈ S := ⟨hP, by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hSD,
        mul_zero, add_zero]; exact hxS.2⟩
    have hNS : x + ε • (-D) ∈ S := ⟨hN, by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sum_add_distrib,
        mul_neg, sum_neg_distrib, ← mul_sum, hSD, mul_zero, neg_zero, add_zero]; exact hxS.2⟩
    have hseg : x ∈ openSegment ℝ (x + ε • (-D)) (x + ε • D) := by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext b; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hext := ((mem_extremePoints.1 hxext).2 _ hNS _ hPS hseg).2
    have hD0 : D = 0 := by
      have : ε • D = 0 := by
        have := congrArg (fun w => w - x) hext; simpa using this
      exact (smul_eq_zero.1 this).resolve_left hε0.ne'
    apply hd0
    funext b
    have := congrFun hD0 b.1
    simpa [D, b.2] using this
  -- integrality: every row of R' receives at least one from the fractional columns
  have hRT : ∀ p ∈ R', 1 ≤ ∑ b ∈ T, (V p b : ℝ) * x b := by
    intro p hp
    simp only [hR'def, mem_filter, mem_univ, true_and] at hp
    obtain ⟨htight, b0, hb0T, hb0⟩ := hp
    set O : Finset ι := univ.filter (fun b => x b = 1) with hOdef
    have hsplit : ∑ b, (V p b : ℝ) * x b = ∑ b ∈ T, (V p b : ℝ) * x b + ∑ b ∈ O, (V p b : ℝ) := by
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      have h0 := (hxX.1 b).1
      have h1 := (hxX.1 b).2
      rcases eq_or_lt_of_le h0 with h | h
      · have : ¬ x b = 1 := by rw [← h]; norm_num
        simp [← h, this]
      · rcases eq_or_lt_of_le h1 with h' | h'
        · simp [h']
        · simp [h, h', h'.ne]
    have hint : ∑ b ∈ T, (V p b : ℝ) * x b = ((r p - ∑ b ∈ O, (V p b : ℤ) : ℤ) : ℝ) := by
      push_cast
      have := htight
      simp only [tight] at this
      linarith
    have hpos : 0 < ∑ b ∈ T, (V p b : ℝ) * x b := by
      have hb0T' := hb0T
      simp only [hTdef, mem_filter, mem_univ, true_and] at hb0T'
      refine sum_pos' (fun b hb => ?_) ⟨b0, hb0T, ?_⟩
      · simp only [hTdef, mem_filter, mem_univ, true_and] at hb
        exact mul_nonneg (Nat.cast_nonneg _) hb.1.le
      · exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hb0) hb0T'.1
    rw [hint] at hpos ⊢
    have : 0 < r p - ∑ b ∈ O, (V p b : ℤ) := by exact_mod_cast hpos
    exact_mod_cast this
  -- the fractional mass pays for the rows in R'
  have hTsum : ∑ p ∈ R', z' p ≤ ∑ b ∈ T, x b := by
    have e : ∑ b ∈ T, x b = ∑ p, z' p * ∑ b ∈ T, (V p b : ℝ) * x b := by
      have : ∑ b ∈ T, x b = ∑ b ∈ T, x b * L' b :=
        sum_congr rfl fun b hb => by rw [hL'T b hb, mul_one]
      rw [this]
      simp only [hL'def, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun b _ => by ring
    rw [e]
    calc ∑ p ∈ R', z' p ≤ ∑ p ∈ R', z' p * ∑ b ∈ T, (V p b : ℝ) * x b :=
          sum_le_sum fun p hp => le_mul_of_one_le_right (hz'0 p) (hRT p hp)
      _ ≤ ∑ p, z' p * ∑ b ∈ T, (V p b : ℝ) * x b :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
            mul_nonneg (hz'0 p) (sum_nonneg fun b hb => mul_nonneg (Nat.cast_nonneg _)
              (by simp only [hTdef, mem_filter, mem_univ, true_and] at hb; exact hb.1.le))
  -- round up
  refine ⟨z', univ.filter (fun b => 0 < x b), fun p => ⟨hz'0 p, hz'1 p⟩, fun p => ?_, ?_⟩
  · have h1 : (r p : ℝ) ≤ ∑ b ∈ univ.filter (fun b => 0 < x b), (V p b : ℝ) := by
      refine (hxX.2 p).trans ?_
      rw [sum_filter]
      refine sum_le_sum fun b _ => ?_
      split_ifs with h
      · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hxX.1 b).2
      · have : x b = 0 := le_antisymm (not_lt.1 h) (hxX.1 b).1
        simp [this]
    exact_mod_cast h1
  · set Y := univ.filter (fun b => 0 < x b) with hYdef
    have hTY : T ⊆ Y := fun b hb => by
      simp only [hTdef, hYdef, mem_filter, mem_univ, true_and] at hb ⊢; exact hb.1
    have hcard : (Y.card : ℝ) = ∑ b, x b + ∑ b ∈ T, (1 - x b) := by
      have e1 : (Y.card : ℝ) = ∑ b ∈ Y, x b + ∑ b ∈ Y, (1 - x b) := by
        rw [← sum_add_distrib]; simp
      have e2 : ∑ b ∈ Y, x b = ∑ b, x b :=
        sum_subset (subset_univ Y) fun b _ hb => by
          simp only [hYdef, mem_filter, mem_univ, true_and, not_lt] at hb
          exact le_antisymm hb (hxX.1 b).1
      have e3 : ∑ b ∈ T, (1 - x b) = ∑ b ∈ Y, (1 - x b) :=
        sum_subset hTY fun b hbY hbT => by
          simp only [hTdef, hYdef, mem_filter, mem_univ, true_and, not_and, not_lt] at hbY hbT
          linarith [hbT hbY, (hxX.1 b).2]
      rw [e1, e2, e3]
    have hT1 : ∑ b ∈ T, (1 - x b) ≤ ∑ p, (1 - z' p) := by
      rw [sum_sub_distrib]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      have hR1 : ∑ p ∈ R', (1 - z' p) ≤ ∑ p, (1 - z' p) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => by linarith [hz'1 p]
      rw [sum_sub_distrib] at hR1
      simp only [sum_const, nsmul_eq_mul, mul_one] at hR1
      have : (T.card : ℝ) ≤ R'.card := by exact_mod_cast hTR
      linarith
    rw [hcard, hsumx]
    linarith

end LP

end Erdos708

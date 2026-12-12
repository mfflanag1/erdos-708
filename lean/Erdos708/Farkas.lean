import Mathlib

/-!
# Farkas–Bartl lemma over ℝ (finite constraint set)

If every vector on which the finitely many linear functionals `A i` (`i ∈ s`) are nonnegative
also has `c ≥ 0`, then `c` is a nonnegative combination of the `A i`.
Proof by induction on `s`, eliminating one constraint at a time (Bartl's argument).
-/

namespace Erdos708

open Finset

theorem farkas_bartl {W ι : Type*} [AddCommGroup W] [Module ℝ W] [DecidableEq ι]
    (s : Finset ι) :
    ∀ (A : ι → W →ₗ[ℝ] ℝ) (c : W →ₗ[ℝ] ℝ),
      (∀ w, (∀ i ∈ s, 0 ≤ A i w) → 0 ≤ c w) →
      ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ w, c w = ∑ i ∈ s, y i * A i w := by
  induction s using Finset.induction_on with
  | empty =>
    intro A c h
    refine ⟨0, fun _ => le_rfl, fun w => ?_⟩
    have h1 := h w (by simp)
    have h2 := h (-w) (by simp)
    simp only [map_neg, Left.nonneg_neg_iff] at h2
    simp [le_antisymm h2 h1]
  | @insert m s hm ih =>
    intro A c h
    by_cases hcase : ∀ w, (∀ i ∈ s, 0 ≤ A i w) → 0 ≤ c w
    · obtain ⟨y, hy0, hy⟩ := ih A c hcase
      refine ⟨Function.update y m 0, fun i => ?_, fun w => ?_⟩
      · by_cases him : i = m
        · subst him; simp
        · simp [Function.update_of_ne him, hy0 i]
      · rw [sum_insert hm, hy w]
        simp only [Function.update_self, zero_mul, zero_add]
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (by rintro rfl; exact hm hi)]
    · push Not at hcase
      obtain ⟨w0, hw0s, hcw0⟩ := hcase
      have hα : A m w0 < 0 := by
        by_contra hge
        push Not at hge
        have := h w0 (by
          intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · exact hge
          · exact hw0s i hi)
        linarith
      set α := A m w0 with hαdef
      -- eliminated functionals
      let A' : ι → W →ₗ[ℝ] ℝ := fun i => A i - (A i w0 / α) • A m
      let c' : W →ₗ[ℝ] ℝ := c - (c w0 / α) • A m
      have hproj : ∀ w, A m (w - (A m w / α) • w0) = 0 := by
        intro w
        rw [map_sub, map_smul, smul_eq_mul, ← hαdef, div_mul_cancel₀ _ hα.ne, sub_self]
      have hA' : ∀ i w, A' i w = A i (w - (A m w / α) • w0) := by
        intro i w
        simp only [A', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub,
          map_smul]
        ring
      have hc' : ∀ w, c' w = c (w - (A m w / α) • w0) := by
        intro w
        simp only [c', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub,
          map_smul]
        ring
      obtain ⟨y, hy0, hy⟩ := ih A' c' (by
        intro w hw
        rw [hc']
        apply h
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · rw [hproj]
        · rw [← hA']; exact hw i hi)
      let ym : ℝ := (c w0 - ∑ i ∈ s, y i * A i w0) / α
      have hsum0 : 0 ≤ ∑ i ∈ s, y i * A i w0 :=
        sum_nonneg fun i hi => mul_nonneg (hy0 i) (hw0s i hi)
      have hym : 0 ≤ ym := by
        apply div_nonneg_of_nonpos
        · linarith
        · exact hα.le
      refine ⟨Function.update y m ym, fun i => ?_, fun w => ?_⟩
      · by_cases him : i = m
        · subst him; simpa using hym
        · simp [Function.update_of_ne him, hy0 i]
      · rw [sum_insert hm]
        simp only [Function.update_self]
        have hrest : ∑ i ∈ s, Function.update y m ym i * A i w = ∑ i ∈ s, y i * A i w :=
          sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (by rintro rfl; exact hm hi)]
        rw [hrest]
        have key := hy w
        simp only [c', A', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at key
        have hexp : ∑ i ∈ s, y i * (A i w - A i w0 / α * A m w)
            = ∑ i ∈ s, y i * A i w - (∑ i ∈ s, y i * A i w0) / α * A m w := by
          rw [sum_div, sum_mul, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => by ring
        rw [hexp] at key
        simp only [ym]
        have hαne : α ≠ 0 := hα.ne
        field_simp
        field_simp at key
        linarith

end Erdos708

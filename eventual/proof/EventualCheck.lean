import EventualFinal
import SharpFinal

/-!
# Independent restatement check of the eventual exact formula

Everything here is stated from scratch against Paliy's `Erdos708.IntegralBound.g`
(`StrictBound.lean`: the maximum over `n`-element `A ⊆ [2, max A]` of `tau A (max A) start`,
where `tau` is the least size of a set of consecutive-integer window elements whose product
is divisible by `∏ A`). It does not use the project's `w`, `ExactLaw`, `Good` or any other
definition from the `Eventual*` modules in the *statements*.
-/

open Filter

/-- The defining data of `g` are unchanged (definitional check). -/
example : Erdos708.IntegralBound.g = fun n => sSup (Erdos708.IntegralBound.gValues n) := rfl

/-- Version 1: `w(n)` written out with `Nat.find`. -/
theorem check_eventual_exact_find :
    ∀ᶠ n : ℕ in atTop, Erdos708.IntegralBound.g n =
      2*n + 1 - Nat.find (⟨6*n, by nlinarith⟩ : ∃ v : ℕ, 6*n ≤ v*(v+1)) :=
  Eventual708.eventual_exact

/-- Version 2: no `Nat.find` at all; any `v` that is the least natural with `6n ≤ v(v+1)`. -/
theorem check_eventual_exact_least :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℕ, 6*n ≤ v*(v+1) → (∀ u : ℕ, u < v → u*(u+1) < 6*n) →
      Erdos708.IntegralBound.g n = 2*n + 1 - v := by
  filter_upwards [Eventual708.eventual_exact] with n hn v hv hmin
  have e : Eventual708.w n = v := by
    apply le_antisymm (Eventual708.w_le hv)
    by_contra h
    push Not at h
    have := hmin _ h
    have := Eventual708.w_spec n
    omega
  rw [hn, e]

/-- Both bounds, separately and explicitly. -/
theorem check_eventual_bounds :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℕ, 6*n ≤ v*(v+1) → (∀ u : ℕ, u < v → u*(u+1) < 6*n) →
      2*n + 1 - v ≤ Erdos708.IntegralBound.g n ∧ Erdos708.IntegralBound.g n ≤ 2*n + 1 - v := by
  filter_upwards [check_eventual_exact_least] with n hn v hv hmin
  rw [hn v hv hmin]
  exact ⟨le_rfl, le_rfl⟩

/-- Track 1 (unchanged), against the same `g`. -/
theorem check_sharp :
    Tendsto (fun n : ℕ => (2*(n:ℝ) - (Erdos708.IntegralBound.g n:ℝ)) / √(n:ℝ)) atTop
      (nhds (√6)) :=
  Sharp708.erdos708_sharp

#print axioms check_eventual_exact_find
#print axioms check_eventual_exact_least
#print axioms check_eventual_bounds
#print axioms check_sharp
#print axioms Eventual708.eventual_exact
#print axioms Sharp708.erdos708_sharp

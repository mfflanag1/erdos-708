import SharpWide
import SharpResidual
import SharpGraph

/-!
# Current state of the sharp asymptotic (PARTIAL RESULT)

The limit `Sharp708.SharpLaw` is **not** proved here. What is proved:

* `sharpLaw_of_narrow`  : `NarrowSharp → SharpLaw` (the long-interval case is discharged).
* `sharpLaw_of_records` : it suffices to bound sharp records.
* `sharpLaw_of_core`    : it suffices to bound sharp records with `Δ ≤ 4√n` (`SharpCore`).

`SharpCore` is the single remaining open statement. For its instances the inputs of
manuscript Sections 3–6 are available as theorems (`SharpRecord.power`,
`SharpRecord.private_le`, `SharpRecord.balance`, `private_count`, `sharp_remainders`,
`sharp_width`), and Section 1 is `graph_inequality`.
-/

namespace Sharp708
open Filter Erdos708.IntegralBound

/-- PARTIAL RESULT: the long-interval case is proved, so only short intervals remain. -/
theorem sharpLaw_of_narrow (nr : NarrowSharp) : SharpLaw := sharpLaw_of_cases wideSharp nr

/-- PARTIAL RESULT: the sharp law follows from the bound on sharp records. -/
theorem sharpLaw_of_records
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ),
      SharpRecord n A M s → (√6 - ε) * √(n:ℝ) ≤ (deficit n : ℝ)) : SharpLaw :=
  sharpLaw_of_narrow (narrowSharp_of_records h)

/-- The remaining open statement: sharp records whose deficit is at most `4√n`. -/
def SharpCore : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ),
    SharpRecord n A M s → deficit n ≤ 4 * n.sqrt → (√6 - ε) * √(n:ℝ) ≤ (deficit n : ℝ)

/-- PARTIAL RESULT: `SharpCore → SharpLaw`. Records with `Δ > 4√n` need no argument. -/
theorem sharpLaw_of_core (h : SharpCore) : SharpLaw := by
  apply sharpLaw_of_records
  intro ε hε
  filter_upwards [h ε hε, eventually_ge_atTop 4] with n hn n4 A M s r
  by_cases hΔ : deficit n ≤ 4 * n.sqrt
  · exact hn A M s r hΔ
  have big : 4 * n.sqrt + 1 ≤ deficit n := by omega
  have t2 : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have s6lt : √6 < (3:ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have x0 : 0 ≤ √(n:ℝ) := Real.sqrt_nonneg _
  have xlt : √(n:ℝ) < (n.sqrt:ℝ) + 1 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    have := Nat.lt_succ_sqrt' n
    exact_mod_cast this
  have bigR : 4 * (n.sqrt:ℝ) + 1 ≤ (deficit n:ℝ) := by exact_mod_cast big
  have t2R : (2:ℝ) ≤ (n.sqrt:ℝ) := by exact_mod_cast t2
  nlinarith

end Sharp708

#print axioms Sharp708.sharpLaw_of_narrow
#print axioms Sharp708.sharpLaw_of_core

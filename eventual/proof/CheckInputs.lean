import RootGap
import SquareRootLimit

/-!
Bridge from Denis Paliy's development at 9726e364d0d1a15eb68c1f048c9fec614e08848c
to the comparison (4) and the two bounds on g used in the preprint.
-/
open Finset Erdos708.IntegralBound

namespace Sharp708

noncomputable def V (P : Finset ℕ) (z : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ P, min 1 (z p * (x.factorization p : ℝ))

/-- Prices in [0,1] with a positive common denominator on the finite support. -/
theorem comparison_four (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) (hm : 2401 ≤ M)
    (pr : ∀ p ∈ P, p.Prime) (pm : ∀ p ∈ P, p ≤ M)
    (hi : ∀ p ∈ P, z p ≤ 1)
    (sc : ∃ (D : ℤ) (u : ℕ → ℕ), 0 < D ∧ ∀ p ∈ P, (D : ℝ) * z p = u p) :
    (∑ x ∈ Ioc s (s+M), min 1 (max (V P z x - 1) 0)) / 2 ≤
      (∑ x ∈ Ioc s (s+M), max (V P z x - 1) 0) -
        ∑ a ∈ Ioc 0 M, max (V P z a - 2) 0 := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  exact Erdos708.IntegralBound.Root.comparison P z M s hm pr pm hi sc

theorem input_bounds (n : ℕ) (hn : 0 < n) :
    2*(n:ℝ) - Real.sqrt (6*(n:ℝ)) + 1/2 < (g n:ℝ) ∧ g n ≤ 2*n :=
  ⟨g_sqrt_lower n hn, (g_lt_two_mul_unconditional n hn).le⟩

end Sharp708

#print axioms Erdos708.IntegralBound.Root.comparison
#print axioms Erdos708.IntegralBound.g_sqrt_lower
#print axioms Erdos708.IntegralBound.g_lt_two_mul_unconditional
#print axioms Sharp708.comparison_four
#print axioms Sharp708.input_bounds

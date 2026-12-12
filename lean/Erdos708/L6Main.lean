import Mathlib
import Erdos708.L6Small
import Erdos708.L6Mid
import Erdos708.L6Large
import Erdos708.L6Tail

/-!
# The interval lemma (6), and the theorem, from the Rosser–Schoenfeld estimates

Strong induction on the length `N`:
* `N ≤ 2500`: the certified bounds of §3.1 (`small_N`);
* `3r ≤ N`: the recurrence and the induction hypothesis (`mid_case`, §3.2);
* `N/3 < r ≤ N`, `N > 2500`: the counting argument of §3.3 (`large_r`), with the finite check
  up to `2·10^6` and the Rosser–Schoenfeld estimates beyond (`tail_bound`, §4.1);
* `r > N`: both sides trivial.
-/

namespace Erdos708

open Finset

theorem lemma6_of_RS (h : RSHyp) : Lemma6 := by
  rw [lemma6_iff]
  have key : ∀ N, ∀ r, r.Prime → ∀ s, Rr r N ≤ Sm r s (s + N) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N IH =>
      intro r hr s
      by_cases hN : N ≤ 2500
      · exact small_N hr hN s
      by_cases h3 : 3 * r ≤ N
      · exact mid_case IH hr h3 s
      by_cases hrN : r ≤ N
      · exact large_r (by omega) (fun h2 => tail_bound h h2) hr (by omega) hrN s
      · rw [Rr_eq_zero (by omega)]; exact Sm_nonneg _ _ _
  intro r hr s N
  exact key N r hr s

/-- **Erdős problem 708**, assuming the Rosser–Schoenfeld estimates `RSHyp`: for every width
`M`, shift `K` and `A ⊆ [1, M]`, some `B ⊆ [K+1, K+M]` with `|B| ≤ 2|A|` has `∏A ∣ ∏B`. -/
theorem erdos708 (h : RSHyp) (M K : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    ∃ B ⊆ Icc (K + 1) (K + M), B.card ≤ 2 * A.card ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b :=
  erdos708_of_lemma6 (lemma6_of_RS h) M K A hA

end Erdos708

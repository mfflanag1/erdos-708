import SharpEleven
import SharpSparsePairs

/-!
# `M/n → ∞` for sharp records (first paragraph of Section 9)

`SharpSparsePairs.lean` (not written by track 1; imported unmodified) proves that integers
with a bounded number of prime factors have density zero, and
`semiprime_width k : ∀ᶠ n, ∀ M X, n ≤ M → n ≤ 2·|X| → (X ⊆ semiprimes ≤ M) → k·n ≤ M`.

* `sharp_ratio`   : for every `K`, `k`, eventually every sharp record with `Δ ≤ K√n` has
  `k·n ≤ M` (by `sharp_semiprime`, at least half of the rows are products of two primes).
* `sharp_eleven'` : equation (11) with no side hypothesis.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

/-- **`M/n → ∞`** along sharp records. -/
theorem sharp_ratio (K k : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z → k * n ≤ M := by
  filter_upwards [sharp_semiprime K (1/2) (1/2) (by norm_num) (by norm_num) le_rfl,
    semiprime_width k] with n hsemi hwidth
  intro A M s T b z r hΔ d al pz
  classical
  have bad := hsemi A M s T b z r hΔ d al pz
  have split := card_filter_add_card_filter_not (s := A)
    (fun a => GoodRow T.primeFactors z b (1/2) a)
  have badN : 2 * (A.filter (fun a => ¬ GoodRow T.primeFactors z b (1/2) a)).card ≤ n := by
    have h : (2:ℝ) * ((A.filter (fun a => ¬ GoodRow T.primeFactors z b (1/2) a)).card : ℝ) ≤
        n := by
      have e : ((A.filter (fun a => ¬ GoodRow T.primeFactors z b (1/2) a)).card : ℝ) ≤
          1/2 * n := by convert bad using 4
      linarith
    exact_mod_cast h
  have size := r.size
  apply hwidth M (A.filter (fun a => GoodRow T.primeFactors z b (1/2) a)) r.lt_top.le
    (by omega)
  intro x hx
  obtain ⟨xA, p, q, pP, qP, _, e, _⟩ := mem_filter.mp hx
  exact ⟨(r.bound x xA).2, p, q, (Nat.mem_primeFactors.mp pP).1,
    (Nat.mem_primeFactors.mp qP).1, e⟩

/-- **Equation (11)**, unconditionally along sharp records. -/
theorem sharp_eleven' (K C : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ∀ d : ℕ, 0 < d → d * d ≤ C * M → mass T.primeFactors z d ≤ 1 + δ := by
  obtain ⟨lam, h⟩ := sharp_eleven K C δ hδ hδ1
  filter_upwards [h, sharp_ratio K lam] with n hn hr
  intro A M s T b z r hΔ d al pz
  exact hn A M s T b z r hΔ d al pz (hr A M s T b z r hΔ d al pz)

end
end Sharp708

#print axioms Sharp708.sharp_ratio
#print axioms Sharp708.sharp_eleven'

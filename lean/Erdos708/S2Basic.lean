import Mathlib
import Erdos708.Expect
import Erdos708.Section1
import Erdos708.Gap

/-!
# §2 basics: price lists of integers

`plist z n` lists the price `z q` once for every prime factor `q` of `n`, with multiplicity.
`Hn z n = E f(S)` is half of the manuscript's `H(n)`. `Ln z n` is the total price `L(n)`.
-/

namespace Erdos708

open Finset

noncomputable section

lemma Ex_perm {l l' : List ℝ} (h : l.Perm l') (g : ℝ → ℝ) : Ex l g = Ex l' g := by
  induction h generalizing g with
  | nil => rfl
  | cons a _ ih => simp only [Ex_cons]; rw [ih, ih]
  | swap a b l =>
    simp only [Ex_cons]
    have e : (fun x => g (x + a + b)) = (fun x => g (x + b + a)) := by
      funext x; congr 1; ring
    rw [e]; ring
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

lemma Ex_lin4 (l : List ℝ) (g₁ g₂ g₃ g₄ : ℝ → ℝ) :
    Ex l g₁ - Ex l g₂ - Ex l g₃ + Ex l g₄ = Ex l (fun s => g₁ s - g₂ s - g₃ s + g₄ s) := by
  rw [Ex_add, Ex_sub, Ex_sub]

lemma Ex_single (c : ℝ) (g : ℝ → ℝ) : Ex [c] g = (g 0 + g c) / 2 := by
  simp

lemma Ex_finset_sum {α : Type*} (s : Finset α) (l : List ℝ) (g : α → ℝ → ℝ) :
    Ex l (fun x => ∑ a ∈ s, g a x) = ∑ a ∈ s, Ex l (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ex_const]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [Ex_add, ih]

/-- Prices of the prime factors of `n`, with multiplicity. -/
def plist (z : ℕ → ℝ) (n : ℕ) : List ℝ := n.primeFactorsList.map z

/-- `Hn z n = E f(S_n)`; the manuscript's `H(n)` is `2 * Hn z n`. -/
def Hn (z : ℕ → ℝ) (n : ℕ) : ℝ := Ex (plist z n) fp

/-- `Ln z n = L(n)`. -/
def Ln (z : ℕ → ℝ) (n : ℕ) : ℝ := (plist z n).sum

lemma plist_one (z : ℕ → ℝ) : plist z 1 = [] := by simp [plist]

lemma plist_prime (z : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : plist z p = [z p] := by
  simp [plist, Nat.primeFactorsList_prime hp]

lemma plist_pow (z : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    plist z (p ^ k) = List.replicate k (z p) := by
  simp [plist, hp.primeFactorsList_pow, List.map_replicate]

lemma plist_mul_perm (z : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (plist z (a * b)).Perm (plist z a ++ plist z b) := by
  rw [plist, plist, plist, ← List.map_append]
  exact (Nat.perm_primeFactorsList_mul ha hb).map z

lemma Ex_plist_mul (z : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (g : ℝ → ℝ) :
    Ex (plist z (a * b)) g = Ex (plist z a) (fun s => Ex (plist z b) (fun u => g (s + u))) := by
  rw [Ex_perm (plist_mul_perm z ha hb), Ex_append]

lemma Ln_mul (z : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Ln z (a * b) = Ln z a + Ln z b := by
  rw [Ln, (plist_mul_perm z ha hb).sum_eq, List.sum_append, Ln, Ln]

lemma Ln_prime (z : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : Ln z p = z p := by
  simp [Ln, plist_prime z hp]

lemma plist_nonneg {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) (n : ℕ) :
    ∀ a ∈ plist z n, 0 ≤ a := by
  intro a ha
  simp only [plist, List.mem_map] at ha
  obtain ⟨q, _, rfl⟩ := ha
  exact (hz q).1

lemma plist_unit {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) (n : ℕ) :
    ∀ a ∈ plist z n, 0 ≤ a ∧ a ≤ 1 := by
  intro a ha
  simp only [plist, List.mem_map] at ha
  obtain ⟨q, _, rfl⟩ := ha
  exact hz q

lemma Hn_one (z : ℕ → ℝ) : Hn z 1 = 0 := by
  simp [Hn, plist_one, fp]

/-- One half of the second difference of `f`. -/
def D2 (c d s : ℝ) : ℝ := (fp (s + c + d) - fp (s + c) - fp (s + d) + fp s) / 4

lemma D2_nonneg {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (s : ℝ) : 0 ≤ D2 c d s := by
  unfold D2 fp
  simp only [max_def]
  split_ifs <;> linarith

/-- The mixed difference of `Hn` at two primes. -/
lemma Hn_mixed (z : ℕ → ℝ) {y p r : ℕ} (hy : y ≠ 0) (hp : p.Prime) (hr : r.Prime) :
    Hn z (y * p * r) - Hn z (y * p) - Hn z (y * r) + Hn z y =
      Ex (plist z y) (D2 (z p) (z r)) := by
  have hp0 := hp.ne_zero
  have hr0 := hr.ne_zero
  unfold Hn
  rw [mul_assoc, Ex_plist_mul z hy (mul_ne_zero hp0 hr0), Ex_plist_mul z hy hp0,
    Ex_plist_mul z hy hr0]
  have hy' : Ex (plist z y) fp = Ex (plist z y) (fun s => Ex (plist z 1) (fun u => fp (s + u))) := by
    simp [plist_one]
  rw [hy', Ex_lin4]
  congr 1
  funext s
  rw [Ex_plist_mul z hp0 hr0, plist_prime z hp, plist_prime z hr, plist_one]
  simp only [Ex_single, Ex_nil, D2]
  ring_nf

/-- `Hn` from below: `E f(S) ≥ max(0, L/2 − 1)`. -/
lemma Hn_ge {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) (n : ℕ) :
    max (Ln z n - 2) 0 / 2 ≤ Hn z n := by
  have hl := plist_nonneg hz n
  have h0 : 0 ≤ Hn z n := Ex_nonneg _ hl _ fun x _ _ => fp_nonneg x
  have h1 : Ex (plist z n) (fun x => x + -1) ≤ Hn z n :=
    Ex_mono _ hl _ _ fun x _ _ => by unfold fp; exact (by linarith : x + -1 ≤ x - 1).trans (le_max_left _ _)
  have h2 : Ex (plist z n) (fun x => x + -1) = Ln z n / 2 + -1 := Ex_affine _ _
  rw [h2] at h1
  rcases le_total (Ln z n - 2) 0 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

end

end Erdos708

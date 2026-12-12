import Mathlib

/-!
# Half-sample expectations

`Ex l g` is the expectation of `g S`, where `S` is the sum of a random sublist of `l` that keeps
each entry independently with probability 1/2. It is defined by recursion on the head.
-/

namespace Erdos708

/-- Expectation of `g` at a uniformly random subsum of `l`. -/
noncomputable def Ex : List ℝ → (ℝ → ℝ) → ℝ
  | [], g => g 0
  | a :: l, g => (Ex l g + Ex l (fun x => g (x + a))) / 2

@[simp] lemma Ex_nil (g : ℝ → ℝ) : Ex [] g = g 0 := rfl

@[simp] lemma Ex_cons (a : ℝ) (l : List ℝ) (g : ℝ → ℝ) :
    Ex (a :: l) g = (Ex l g + Ex l (fun x => g (x + a))) / 2 := rfl

lemma Ex_add (l : List ℝ) (g₁ g₂ : ℝ → ℝ) :
    Ex l (fun x => g₁ x + g₂ x) = Ex l g₁ + Ex l g₂ := by
  induction l generalizing g₁ g₂ with
  | nil => simp
  | cons a l ih =>
    simp only [Ex_cons]
    rw [ih, ih (fun x => g₁ (x + a)) (fun x => g₂ (x + a))]
    ring

lemma Ex_const (l : List ℝ) (c : ℝ) : Ex l (fun _ => c) = c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [Ex_cons, ih]; ring

lemma Ex_mul_left (l : List ℝ) (c : ℝ) (g : ℝ → ℝ) :
    Ex l (fun x => c * g x) = c * Ex l g := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih =>
    simp only [Ex_cons]
    rw [ih, ih (fun x => g (x + a))]
    ring

lemma Ex_sub (l : List ℝ) (g₁ g₂ : ℝ → ℝ) :
    Ex l (fun x => g₁ x - g₂ x) = Ex l g₁ - Ex l g₂ := by
  have h := Ex_add l g₁ (fun x => (-1) * g₂ x)
  rw [Ex_mul_left] at h
  simpa [sub_eq_add_neg] using h

/-- Monotonicity, using only the values on `[0, sum]` when the entries are nonnegative. -/
lemma Ex_mono (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a) (g₁ g₂ : ℝ → ℝ)
    (h : ∀ x, 0 ≤ x → x ≤ l.sum → g₁ x ≤ g₂ x) : Ex l g₁ ≤ Ex l g₂ := by
  induction l generalizing g₁ g₂ with
  | nil => simpa using h 0 le_rfl (by simp)
  | cons a l ih =>
    have ha : 0 ≤ a := hl a (by simp)
    have hl' : ∀ b ∈ l, 0 ≤ b := fun b hb => hl b (by simp [hb])
    have hsum : 0 ≤ l.sum := List.sum_nonneg hl'
    simp only [Ex_cons, List.sum_cons] at h ⊢
    have h1 := ih hl' g₁ g₂ (fun x hx hxs => h x hx (by linarith))
    have h2 := ih hl' (fun x => g₁ (x + a)) (fun x => g₂ (x + a))
      (fun x hx hxs => h (x + a) (by linarith) (by linarith))
    linarith

lemma Ex_congr (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a) (g₁ g₂ : ℝ → ℝ)
    (h : ∀ x, 0 ≤ x → x ≤ l.sum → g₁ x = g₂ x) : Ex l g₁ = Ex l g₂ :=
  le_antisymm (Ex_mono l hl _ _ fun x h0 h1 => (h x h0 h1).le)
    (Ex_mono l hl _ _ fun x h0 h1 => (h x h0 h1).ge)

lemma Ex_nonneg (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a) (g : ℝ → ℝ)
    (h : ∀ x, 0 ≤ x → x ≤ l.sum → 0 ≤ g x) : 0 ≤ Ex l g := by
  have := Ex_mono l hl (fun _ => 0) g h
  rwa [Ex_const] at this

/-- The complement of a random sublist is again a random sublist. -/
lemma Ex_symm (l : List ℝ) (g : ℝ → ℝ) : Ex l g = Ex l (fun x => g (l.sum - x)) := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih =>
    simp only [Ex_cons, List.sum_cons]
    rw [ih g, ih (fun x => g (x + a))]
    have e1 : (fun x => g (l.sum - x)) = (fun x => g (a + l.sum - (x + a))) := by
      funext x; congr 1; ring
    have e2 : (fun x => g (l.sum - x + a)) = (fun x => g (a + l.sum - x)) := by
      funext x; congr 1; ring
    rw [e1, e2]
    ring

/-- Splitting a list: first sample the head part, then the tail part. -/
lemma Ex_append (l₁ l₂ : List ℝ) (g : ℝ → ℝ) :
    Ex (l₁ ++ l₂) g = Ex l₁ (fun x => Ex l₂ (fun y => g (x + y))) := by
  induction l₁ generalizing g with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, Ex_cons]
    rw [ih g, ih (fun x => g (x + a))]
    have e : (fun x => Ex l₂ (fun y => g (x + a + y))) = (fun x => Ex l₂ (fun y => g (x + y + a))) := by
      funext x; congr 1; funext y; congr 1; ring
    rw [e]

/-- Expectations over independent lists commute. -/
lemma Ex_comm (l₁ l₂ : List ℝ) (g : ℝ → ℝ → ℝ) :
    Ex l₁ (fun x => Ex l₂ (fun y => g x y)) = Ex l₂ (fun y => Ex l₁ (fun x => g x y)) := by
  induction l₁ generalizing g with
  | nil => simp
  | cons a l ih =>
    simp only [Ex_cons]
    rw [ih g, ih (fun x y => g (x + a) y)]
    have h1 := Ex_add l₂ (fun y => Ex l (fun x => g x y)) (fun y => Ex l (fun x => g (x + a) y))
    have h2 := Ex_mul_left l₂ (1 / 2)
      (fun y => Ex l (fun x => g x y) + Ex l (fun x => g (x + a) y))
    have e : (fun y => (Ex l (fun x => g x y) + Ex l (fun x => g (x + a) y)) / 2) =
        (fun y => 1 / 2 * (Ex l (fun x => g x y) + Ex l (fun x => g (x + a) y))) := by
      funext y; ring
    rw [e, h2, h1]
    ring

end Erdos708

import Mathlib
import Erdos708.Expect
import Erdos708.Section1

/-!
# The pointwise gap (2)

For a list `l` of prices in `[0,1]` with total `t`, and `H(l) = 2 E f(S_l)`,

  2 (f(t) − H(l)) ≥ min(1, f(t)).

Proof. Pointwise `f(x) = x − 1 + (1 − x)₊` and `E S = t/2`, so `E f(S) = t/2 − 1 + E(1 − S)₊`.
The last expectation is bounded by induction on the list. For every threshold `c ∈ [0,1]`,

  E (c − S)₊ ≤ Φ(c, t) = max(c − t/2, min(c/2, (2c + 1 − t)/4), c/4),

because `Φ` dominates the average of its two children (`phi_step`).
At `c = 1` this is `max(1 − t/2, min(1/2, (3 − t)/4), 1/4)`, which gives (2).
-/

namespace Erdos708

noncomputable section

/-- The majorant `Φ(c, t)`. -/
def phi (c t : ℝ) : ℝ := max (c - t / 2) (max (min (c / 2) ((2 * c + 1 - t) / 4)) (c / 4))

lemma avg_max_le {u v w R : ℝ} (h1 : (u + w) / 2 ≤ R) (h2 : (v + w) / 2 ≤ R) :
    (max u v + w) / 2 ≤ R := by
  rcases le_total u v with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1

lemma avg_max_le' {u v w R : ℝ} (h1 : (w + u) / 2 ≤ R) (h2 : (w + v) / 2 ≤ R) :
    (w + max u v) / 2 ≤ R := by
  rw [add_comm]; exact avg_max_le (by rwa [add_comm]) (by rwa [add_comm])

set_option maxHeartbeats 1000000 in
lemma phi_step_le (a c t : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) (ht : 0 ≤ t) :
    (phi c t + phi (c - a) t) / 2 ≤ phi c (t + a) := by
  unfold phi
  refine avg_max_le (avg_max_le' ?_ (avg_max_le' ?_ ?_))
    (avg_max_le (avg_max_le' ?_ (avg_max_le' ?_ ?_)) (avg_max_le' ?_ (avg_max_le' ?_ ?_))) <;>
  · simp only [max_def, min_def]
    split_ifs <;> linarith

lemma phi_step_gt (a c t : ℝ) (ha1 : a ≤ 1) (hca : c < a) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    phi c t / 2 ≤ phi c (t + a) := by
  unfold phi
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma Ex_affine (l : List ℝ) (d : ℝ) : Ex l (fun x => x + d) = l.sum / 2 + d := by
  induction l generalizing d with
  | nil => simp
  | cons a l ih =>
    simp only [Ex_cons, List.sum_cons]
    have e : (fun x => x + a + d) = (fun x => x + (a + d)) := by funext x; ring
    rw [ih d, e, ih (a + d)]
    ring

lemma Ex_hinge (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Ex l (fun x => max (c - x) 0) ≤ phi c l.sum := by
  induction l generalizing c with
  | nil =>
    simp only [Ex_nil, List.sum_nil, phi, max_def, min_def]
    split_ifs <;> linarith
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ b ∈ l, 0 ≤ b ∧ b ≤ 1 := fun b hb => hl b (by simp [hb])
    have hl0 : ∀ b ∈ l, 0 ≤ b := fun b hb => (hl' b hb).1
    have hs : 0 ≤ l.sum := List.sum_nonneg hl0
    simp only [Ex_cons, List.sum_cons]
    have e : (fun x => max (c - (x + a)) 0) = (fun x => max (c - a - x) 0) := by
      funext x; congr 1; ring
    rw [e, add_comm a l.sum]
    have h1 := ih hl' c hc0 hc1
    by_cases hac : a ≤ c
    · have h2 := ih hl' (c - a) (by linarith) (by linarith [ha.1])
      have := phi_step_le a c l.sum ha.1 hac hc1 hs
      linarith
    · push Not at hac
      have h2 : Ex l (fun x => max (c - a - x) 0) = 0 := by
        rw [Ex_congr l hl0 _ (fun _ => 0) (fun x hx _ => max_eq_right (by linarith : c - a - x ≤ 0)), Ex_const]
      have := phi_step_gt a c l.sum ha.2 hac hc0 hs
      linarith

/-- (2): `2 g ≥ min(1, f(t))` for a price list with entries in `[0,1]`. -/
theorem gap (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) :
    min 1 (fp l.sum) ≤ 2 * (fp l.sum - 2 * Ex l fp) := by
  have hl0 : ∀ b ∈ l, 0 ≤ b := fun b hb => (hl b hb).1
  have hsplit : Ex l fp = Ex l (fun x => x + -1) + Ex l (fun x => max (1 - x) 0) := by
    rw [← Ex_add]
    congr 1
    funext x
    unfold fp
    simp only [max_def]
    split_ifs <;> linarith
  have hG := Ex_hinge l hl 1 zero_le_one le_rfl
  rw [hsplit, Ex_affine]
  revert hG
  generalize Ex l (fun x => max (1 - x) 0) = G
  generalize l.sum = t
  intro hG
  unfold phi at hG
  unfold fp
  simp only [max_def, min_def] at hG ⊢
  split_ifs at hG ⊢ <;> linarith

end

end Erdos708

import SharpTop

/-!
# Eventual exact value: target and record reduction

Everything is stated for Paliy's `Erdos708.IntegralBound.g`.

* `w n` is the least natural `w` with `6 n ≤ w (w+1)`.
* `ExactLaw` : `g n = 2 n + 1 - w n` for all sufficiently large `n`.
* `lower` : `2 n + 1 - w n ≤ g n` for every `n ≥ 1`, from Paliy's two-band construction
  (`deficit_product`).
* `Good n` : `6 n ≤ (Δ+1)(Δ+2)` with `Δ = 2 n - g n`; equivalent to the upper bound.
* `good_of_step` : the record walk. `Good` at the indices where the deficit does not increase
  gives `Good` everywhere beyond.
* `exactLaw_of_cases` : the reduction to long and short intervals, with the fifth-power cutoff.

`ExactWide` and `ExactNarrow` are `Prop`s appearing only as explicit hypotheses here.
-/

namespace Eventual708
open Filter Erdos708.IntegralBound

theorem w_exists (n : ℕ) : ∃ w : ℕ, 6*n ≤ w*(w+1) := ⟨6*n, by nlinarith⟩

/-- The least natural `w` with `6 n ≤ w (w+1)`. -/
def w (n : ℕ) : ℕ := Nat.find (w_exists n)

theorem w_spec (n : ℕ) : 6*n ≤ w n * (w n + 1) := Nat.find_spec (w_exists n)

theorem w_le {n v : ℕ} (h : 6*n ≤ v*(v+1)) : w n ≤ v := Nat.find_min' (w_exists n) h

theorem lt_w {n v : ℕ} (h : v*(v+1) < 6*n) : v < w n := by
  by_contra! le
  have h1 := w_spec n
  have h2 : w n * (w n + 1) ≤ v*(v+1) := Nat.mul_le_mul le (by omega)
  omega

theorem w_le_iff {n v : ℕ} : w n ≤ v ↔ 6*n ≤ v*(v+1) := by
  refine ⟨fun h => ?_, w_le⟩
  by_contra! lt
  have := lt_w lt
  omega

theorem w_le_two_mul (n : ℕ) : w n ≤ 2*n + 1 := w_le (by nlinarith)

/-- The eventual exact formula. -/
def ExactLaw : Prop := ∀ᶠ n : ℕ in atTop, g n = 2*n + 1 - w n

/-- The lower bound, for every `n ≥ 1`. -/
theorem lower (n : ℕ) (hn : 0 < n) : 2*n + 1 - w n ≤ g n := by
  have h := lt_w (deficit_product n hn)
  unfold deficit at h
  omega

/-- The upper bound in terms of the deficit. -/
def Good (n : ℕ) : Prop := 6*n ≤ (deficit n + 1)*(deficit n + 2)

theorem exact_of_good {n : ℕ} (hn : 0 < n) (h : Good n) : g n = 2*n + 1 - w n := by
  have lo := lower n hn
  have up : w n ≤ deficit n + 1 := w_le h
  have le := g_le_two_mul_sub_one n hn
  unfold deficit at up
  omega

theorem good_of_le {n : ℕ} (h : g n ≤ 2*n + 1 - w n) : Good n := by
  have h1 := w_le_two_mul n
  have h2 : w n ≤ deficit n + 1 := by
    unfold deficit
    omega
  have h3 := w_spec n
  have h4 : w n * (w n + 1) ≤ (deficit n + 1)*(deficit n + 2) := Nat.mul_le_mul h2 (by omega)
  exact h3.trans h4

/-- The record walk: it suffices to treat the indices where the deficit does not increase. -/
theorem good_of_step (N : ℕ)
    (H : ∀ n : ℕ, N ≤ n → 2 ≤ n → deficit n ≤ deficit (n-1) → Good n) :
    ∀ n0 : ℕ, 2*N + 24 ≤ n0 → Good n0 := by
  intro n0 big
  have hn0 : 0 < n0 := by omega
  have half : 2 * deficit n0 ≤ n0 := by
    have sq := deficit_product n0 hn0
    by_contra! lt
    have : 13 ≤ deficit n0 := by omega
    nlinarith
  obtain ⟨k, hk, hsum, hstep⟩ :=
    Sharp708.walk_back deficit (fun n hn => deficit_pos n hn) n0 (by omega)
  have h1 : Good (n0-k) := H (n0-k) (by omega) (by omega) hstep
  have dpos := deficit_pos (n0-k) (by omega)
  unfold Good at h1 ⊢
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 = deficit (n0-k) := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = deficit n0 := ⟨_, rfl⟩
  rw [← hd1] at h1 hsum dpos
  rw [← hd0] at hsum hk ⊢
  have e : 6*n0 = 6*(n0-k) + 6*k := by omega
  have step : (d1+1)*(d1+2) + 6*k ≤ (d1+k+1)*(d1+k+2) := by
    have a1 : 1 * k ≤ d1 * k := Nat.mul_le_mul_right k dpos
    have a2 : k ≤ k * k := Nat.le_mul_self k
    nlinarith
  have mono : (d1+k+1)*(d1+k+2) ≤ (d0+1)*(d0+2) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Long intervals: every instance, not only extremal ones. -/
def ExactWide : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ),
    A.card = n → (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → (2*n)^5 ≤ M → tau A M s ≤ 2*n + 1 - w n

/-- Short intervals: an attaining instance at an index where the deficit does not increase. -/
def ExactNarrow : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ),
    A.card = n → M ∈ A → (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → tau A M s = g n →
    M < (2*n)^5 → deficit n ≤ deficit (n-1) → Good n

theorem exactLaw_of_cases (wd : ExactWide) (nr : ExactNarrow) : ExactLaw := by
  obtain ⟨N1, h1⟩ := eventually_atTop.mp wd
  obtain ⟨N2, h2⟩ := eventually_atTop.mp nr
  unfold ExactLaw
  rw [eventually_atTop]
  refine ⟨2*(max N1 N2)+24, fun n0 big => exact_of_good (by omega) ?_⟩
  refine good_of_step (max N1 N2) ?_ n0 big
  intro n hN hn step
  have np : 0 < n := by omega
  obtain ⟨A, M, s, c, m, b, e⟩ := (g_isGreatest n np).1
  by_cases wide : (2*n)^5 ≤ M
  · have t := h1 n (le_of_max_le_left hN) A M s c b wide
    rw [e] at t
    exact good_of_le t
  · exact h2 n (le_of_max_le_right hN) A M s c m b e (lt_of_not_ge wide) step

end Eventual708

#print axioms Eventual708.lower
#print axioms Eventual708.good_of_step
#print axioms Eventual708.exactLaw_of_cases

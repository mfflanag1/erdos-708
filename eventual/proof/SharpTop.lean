import SquareRootLimit
import StrictResult

/-!
# Sharp second-order term for Erdős 708: top-level reductions

Everything here is stated for Paliy's `Erdos708.IntegralBound.g`.

* `SharpLaw` is the normalized limit `(2n - g n)/√n → √6`.
* `EventualLower` is the only missing direction, `(√6 - ε)√n ≤ 2n - g n` eventually.
* `sharpLaw_of_lower`, `littleO_of_lower` : the limit and the `o(√n)` form follow from it,
  using Paliy's unconditional `deficit_sqrt`.
* `lower_of_cases` : the record reduction of Section 3 of the manuscript. It suffices to treat
  attaining instances at which the deficit does not increase, split into long and short intervals.

No hypothesis of this file is an axiom: `WideSharp` and `NarrowSharp` are `Prop`s that appear
only as explicit assumptions of `lower_of_cases` and `sharpLaw_of_cases`.
-/

namespace Sharp708
open Filter Real Erdos708.IntegralBound

/-- The normalized limit. -/
def SharpLaw : Prop :=
  Tendsto (fun n : ℕ => (2*(n:ℝ) - (g n:ℝ)) / √(n:ℝ)) atTop (nhds (√6))

/-- The direction not supplied by the two-band construction. -/
def EventualLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (√6 - ε) * √(n:ℝ) ≤ (deficit n : ℝ)

theorem sharpLaw_of_lower (h : EventualLower) : SharpLaw := by
  unfold SharpLaw
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h (ε/2) (by positivity), eventually_ge_atTop 1] with n hn h1
  have np : 0 < (n:ℝ) := by exact_mod_cast h1
  have sp : 0 < √(n:ℝ) := Real.sqrt_pos.mpr np
  rw [← cast_deficit n h1, Real.dist_eq, abs_lt]
  have up := deficit_sqrt n h1
  rw [Real.sqrt_mul (by norm_num)] at up
  constructor
  · have : (√6 - ε/2) ≤ (deficit n:ℝ)/√(n:ℝ) := (le_div_iff₀ sp).mpr hn
    linarith
  · have : (deficit n:ℝ)/√(n:ℝ) < √6 := (div_lt_iff₀ sp).mpr (by linarith)
    linarith

/-- The same statement as `g(n) = 2n - √(6n) + o(√n)`. -/
theorem littleO_of_lower (h : EventualLower) :
    (fun n : ℕ => (g n:ℝ) - (2*(n:ℝ) - √(6*(n:ℝ)))) =o[atTop] (fun n : ℕ => √(n:ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h c hc, eventually_ge_atTop 1] with n hn h1
  have up := deficit_sqrt n h1
  have e := cast_deficit n h1
  rw [Real.sqrt_mul (by norm_num)] at up ⊢
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by linarith)]
  linarith

/-- Conversely the limit gives the eventual lower bound, so nothing is lost. -/
theorem lower_of_sharpLaw (h : SharpLaw) : EventualLower := by
  intro ε he
  have ev := (Metric.tendsto_nhds.mp h) ε he
  filter_upwards [ev, eventually_ge_atTop 1] with n hn h1
  have np : 0 < (n:ℝ) := by exact_mod_cast h1
  have sp : 0 < √(n:ℝ) := Real.sqrt_pos.mpr np
  rw [← cast_deficit n h1, Real.dist_eq, abs_lt] at hn
  have : √6 - ε ≤ (deficit n:ℝ)/√(n:ℝ) := by linarith [hn.1]
  exact (le_div_iff₀ sp).mp this

/-- Stepping backwards while the deficit strictly increases forwards. -/
theorem walk_back (d : ℕ → ℕ) (hpos : ∀ n, 0 < n → 0 < d n) (n0 : ℕ) (h : d n0 < n0) :
    ∃ k, k < d n0 ∧ d (n0-k) + k ≤ d n0 ∧ d (n0-k) ≤ d (n0-k-1) := by
  by_contra! no
  have all : ∀ k, k ≤ d n0 → d (n0-k) + k ≤ d n0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have a := ih (by omega)
      have b := no k (by omega) a
      rw [show n0 - (k+1) = n0 - k - 1 by omega]
      omega
  have z := all (d n0) le_rfl
  have p := hpos (n0 - d n0) (by omega)
  omega

/-- The elementary inequality behind the walk: no constant is lost. -/
theorem sqrt_step {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : √6 * (√b - √a) ≤ b - a := by
  have xy : √a ≤ √b := Real.sqrt_le_sqrt hab
  have xs : √a ^ 2 = a := Real.sq_sqrt (by linarith)
  have ys : √b ^ 2 = b := Real.sq_sqrt (by linarith)
  have s6 : √6 ≤ 2 * √a := by
    have e : (2:ℝ) * √a = √(4*a) := by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [e]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr s6),
    mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr xy)]

/-- It suffices to bound the deficit at the indices where it does not increase. -/
theorem lower_of_step (c : ℝ) (hc : c ≤ √6) (N : ℕ)
    (H : ∀ n : ℕ, N ≤ n → 2 ≤ n → deficit n ≤ deficit (n-1) →
      c * √(n:ℝ) ≤ (deficit n : ℝ)) :
    ∀ n0 : ℕ, 2*N + 24 ≤ n0 → c * √(n0:ℝ) ≤ (deficit n0 : ℝ) := by
  intro n0 big
  have hn0 : 0 < n0 := by omega
  have half : 2 * deficit n0 ≤ n0 := by
    have sq := deficit_product n0 hn0
    by_contra! lt
    have : 13 ≤ deficit n0 := by omega
    nlinarith
  obtain ⟨k, hk, hsum, hstep⟩ :=
    walk_back deficit (fun n hn => deficit_pos n hn) n0 (by omega)
  have n1N : N ≤ n0 - k := by omega
  have n12 : 2 ≤ n0 - k := by omega
  have h1 := H (n0-k) n1N n12 hstep
  by_cases cneg : c ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg cneg (Real.sqrt_nonneg _)).trans (by positivity)
  have le : ((n0-k : ℕ):ℝ) ≤ (n0:ℝ) := by exact_mod_cast Nat.sub_le n0 k
  have st := sqrt_step (a := ((n0-k : ℕ):ℝ)) (b := (n0:ℝ)) (by exact_mod_cast n12) le
  have cast : ((n0-k:ℕ):ℝ) = (n0:ℝ) - k := by rw [Nat.cast_sub (by omega)]
  have hs : (deficit (n0-k):ℝ) + k ≤ deficit n0 := by exact_mod_cast hsum
  have dnn : 0 ≤ √(n0:ℝ) - √((n0-k:ℕ):ℝ) := sub_nonneg.mpr (Real.sqrt_le_sqrt le)
  nlinarith [mul_le_mul_of_nonneg_right hc dnn]

/-- Long intervals: every instance, not only extremal ones. -/
def WideSharp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ),
    A.card = n → (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → (2*n)^5 ≤ M →
    (tau A M s : ℝ) + (√6 - ε) * √(n:ℝ) ≤ 2*(n:ℝ)

/-- Short intervals: an attaining instance at an index where the deficit does not increase. -/
def NarrowSharp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ),
    A.card = n → M ∈ A → (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) → tau A M s = g n →
    M < (2*n)^5 → deficit n ≤ deficit (n-1) →
    (√6 - ε) * √(n:ℝ) ≤ (deficit n : ℝ)

/-- The record reduction of Section 3. -/
theorem lower_of_cases (w : WideSharp) (nr : NarrowSharp) : EventualLower := by
  intro ε he
  obtain ⟨N1,h1⟩ := eventually_atTop.mp (w ε he)
  obtain ⟨N2,h2⟩ := eventually_atTop.mp (nr ε he)
  rw [eventually_atTop]
  refine ⟨2*(max N1 N2)+24, lower_of_step _ (by linarith) _ ?_⟩
  intro n hN hn step
  have np : 0 < n := by omega
  obtain ⟨A,M,s,c,m,b,e⟩ := (g_isGreatest n np).1
  by_cases wide : (2*n)^5 ≤ M
  · have t := h1 n (le_of_max_le_left hN) A M s c b wide
    rw [e] at t
    rw [cast_deficit n np]
    linarith
  · exact h2 n (le_of_max_le_right hN) A M s c m b e (lt_of_not_ge wide) step

theorem sharpLaw_of_cases (w : WideSharp) (nr : NarrowSharp) : SharpLaw :=
  sharpLaw_of_lower (lower_of_cases w nr)

end Sharp708

#print axioms Sharp708.sharpLaw_of_lower
#print axioms Sharp708.littleO_of_lower
#print axioms Sharp708.lower_of_sharpLaw
#print axioms Sharp708.lower_of_cases
#print axioms Sharp708.sharpLaw_of_cases

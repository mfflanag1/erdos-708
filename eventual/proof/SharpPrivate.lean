import SharpNarrowBase
import SiftShort

/-!
# Short intervals: the private primes below `√M` (manuscript equation (3))

For sharp records with `Δ ≤ K √n` and `n` large:

* `margin` : `M^(Δ+1) ≤ 2^m₀` and `n ≤ m₀`, where `m₀ = g(n) - 1` (uses `M < (2n)^5`).
* `SharpRecord.in_window` : a private prime `p ≤ √M` has `√M - p ≤ 20 Δ log(2n)`, and
  `√M ≤ 4n`. This is the window of Section 4 obtained from (2).
* `private_count` : **equation (3)**, `#{p ≤ √M : E_p = 1} ≤ 5√n + 400 L Δ` with an
  absolute `L`, through Paliy's sieve bound `prime_window`.

`window` and `in_window` follow Paliy's `Demand.window` and `Data.in_window`; `log_small`
and `margin` replace his `Record.margin`, which needs `Δ ≤ √n/600`.
-/

namespace Sharp708
open Finset Filter Real Erdos708.IntegralBound Erdos708.IntegralBound.Root

theorem log_small (c : ℕ) : ∀ᶠ n : ℕ in atTop, c * (Nat.log 2 (2*n) + 1) ≤ n.sqrt := by
  filter_upwards [eventually_ge_atTop ((9*c+1)^8)] with n hn
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = t.sqrt := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = u.sqrt := ⟨_, rfl⟩
  rw [← ht]
  have h1 : (9*c+1)^4 ≤ t := by
    rw [ht]; exact Nat.le_sqrt.mpr (by
      calc (9*c+1)^4 * (9*c+1)^4 = (9*c+1)^8 := by ring
        _ ≤ n := hn)
  have h2 : (9*c+1)^2 ≤ u := by
    rw [hu]; exact Nat.le_sqrt.mpr (by
      calc (9*c+1)^2 * (9*c+1)^2 = (9*c+1)^4 := by ring
        _ ≤ t := h1)
  have h3 : 9*c+1 ≤ r := by
    rw [hr]; exact Nat.le_sqrt.mpr (by
      calc (9*c+1) * (9*c+1) = (9*c+1)^2 := by ring
        _ ≤ u := h2)
  have nt : n < (t+1)*(t+1) := by rw [ht]; exact Nat.lt_succ_sqrt n
  have tu : t < (u+1)*(u+1) := by rw [hu]; exact Nat.lt_succ_sqrt t
  have ur : u < (r+1)*(r+1) := by rw [hr]; exact Nat.lt_succ_sqrt u
  have rr : r*r ≤ u := by rw [hr]; exact Nat.sqrt_le u
  have uu : u*u ≤ t := by rw [hu]; exact Nat.sqrt_le t
  have r2 : r + 1 ≤ 2^r := Nat.lt_two_pow_self
  have big : n < (r+1)^8 := by
    have a1 : u + 1 ≤ (r+1)^2 := by rw [sq]; omega
    have a2 : t + 1 ≤ (u+1)^2 := by rw [sq]; omega
    calc n < (t+1)^2 := by rw [sq]; exact nt
      _ ≤ ((u+1)^2)^2 := Nat.pow_le_pow_left a2 2
      _ ≤ (((r+1)^2)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left a1 2) 2
      _ = (r+1)^8 := by ring
  have pw : 2*n < 2^(8*r+1) := by
    calc 2*n < 2*(r+1)^8 := by omega
      _ ≤ 2*(2^r)^8 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left r2 8)
      _ = 2^(8*r+1) := by rw [← pow_mul, pow_succ, mul_comm r 8, mul_comm]
  have npos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have lg : Nat.log 2 (2*n) < 8*r+1 := Nat.log_lt_of_lt_pow (by omega) pw
  have s1 : c*(8*r+1) ≤ (9*c+1)*r := by
    nlinarith [Nat.mul_le_mul_left c (show 1 ≤ r by omega)]
  have s2 : (9*c+1)*r ≤ r*r := Nat.mul_le_mul_right r h3
  have s3 : r*r ≤ r*r*(r*r) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  calc c * (Nat.log 2 (2*n) + 1) ≤ c * (8*r+1) := Nat.mul_le_mul_left c (by omega)
    _ ≤ r*r*(r*r) := s1.trans (s2.trans s3)
    _ ≤ u*u := Nat.mul_le_mul rr rr
    _ ≤ t := uu

theorem margin (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ M Δ m0 : ℕ, M < (2*n)^5 → Δ ≤ K * n.sqrt →
    m0 + Δ + 1 = 2*n → M^(Δ+1) ≤ 2^m0 ∧ n ≤ m0 := by
  filter_upwards [log_small (10*(K+1)), eventually_ge_atTop ((K+2)^2)] with n hl hn M Δ m0 hM hΔ hm
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 (2*n) + 1 := ⟨_, rfl⟩
  rw [← ht] at hl hΔ
  rw [← hℓ] at hl
  have tt : t*t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have tK : K + 2 ≤ t := by rw [ht]; exact Nat.le_sqrt.mpr (by rw [← sq]; exact hn)
  have two : 2*n < 2^ℓ := by rw [hℓ]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have Mle : M ≤ 2^(5*ℓ) := by
    calc M ≤ (2*n)^5 := hM.le
      _ ≤ (2^ℓ)^5 := Nat.pow_le_pow_left two.le 5
      _ = 2^(5*ℓ) := by rw [← pow_mul, mul_comm]
  have d1 : Δ + 1 ≤ (K+1)*t := by nlinarith
  have h1 : 5*ℓ*(Δ+1) ≤ 5*ℓ*((K+1)*t) := Nat.mul_le_mul_left _ d1
  have h2 : 2*(5*ℓ*((K+1)*t)) ≤ t*t := by
    calc 2*(5*ℓ*((K+1)*t)) = (10*(K+1)*ℓ)*t := by ring
      _ ≤ t*t := Nat.mul_le_mul_right t hl
  have h3 : Δ + 1 ≤ t*t := by nlinarith
  have key : 5*ℓ*(Δ+1) ≤ m0 := by omega
  constructor
  · calc M^(Δ+1) ≤ (2^(5*ℓ))^(Δ+1) := Nat.pow_le_pow_left Mle _
      _ = 2^(5*ℓ*(Δ+1)) := by rw [← pow_mul]
      _ ≤ 2^m0 := Nat.pow_le_pow_right (by norm_num) key
  · omega

variable {n M s T : ℕ} {A : Finset ℕ}

theorem SharpRecord.window (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (p : ℕ) (hp : p ∈ T.primeFactors) :
    M^(g n-1) < ((p*T.factorization p)^2)^(g n-1) * M^(deficit n+1) := by
  have pos : 0 < n := by have := r.big; omega
  have st := r.step
  have mp := (r.bound M r.top).1
  have v := Nat.pow_lt_pow_left (r.power d p hp) (show 2 ≠ 0 by decide)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at v
  apply (mul_lt_mul_iff_left₀ (pow_pos (by omega : 0 < M) (g n-1))).mp
  have eq : (g n-1)+(deficit n+1) = n*2 := by
    have := g_lt_two_mul_unconditional n pos
    unfold deficit
    omega
  rw [← pow_add, ← pow_mul, mul_assoc, mul_comm (M^(deficit n+1)), ← pow_add, eq,
    ← two_mul, mul_comm 2 (g n-1)]
  exact v

theorem SharpRecord.in_window (r : SharpRecord n A M s) {b : ℕ → ℕ}
    (d : Demand A M s (g n) T) (al : Allocation A T b)
    (mg : M^(deficit n+1) ≤ 2^(g n-1)) (gn : n ≤ g n - 1)
    (p : ℕ) (hp : p ∈ fringe T M) :
    M.sqrt ≤ 4*n ∧ p ∈ Root.window n M.sqrt (deficit n) := by
  obtain ⟨m, ep, le⟩ := mem_filter.mp hp
  have pr := (Nat.mem_primeFactors.mp m).1
  have mp := (r.bound M r.top).1
  have v := r.window d p m
  rw [ep, mul_one] at v
  have np : 0 < n := by have := r.big; omega
  have gg := v.trans_le (Nat.mul_le_mul_left _ mg)
  rw [← mul_pow] at gg
  have ps := Nat.le_sqrt.mpr le
  have fit : M.sqrt ≤ 4*n := by
    have low : M < p^2*2 := lt_of_not_ge (fun no => gg.not_ge (Nat.pow_le_pow_left no _))
    have up := r.private_le d al p m ep
    have sqt := Nat.sqrt_le M
    nlinarith
  refine ⟨fit, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨ps, pr⟩, ?_⟩⟩
  have rp : (0:ℝ) < M.sqrt := by exact_mod_cast pr.pos.trans_le ps
  have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
  have pm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have step := Real.log_le_sub_one_of_pos (div_pos pp rp)
  rw [log_div pp.ne' rp.ne'] at step
  have l := (le_div_iff₀ rp).mp (show log (p:ℝ)-log (M.sqrt:ℝ)+1 ≤ (p:ℝ)/M.sqrt by linarith)
  have vs : (M:ℝ)^(g n-1) < ((p:ℝ)^2)^(g n-1) * (M:ℝ)^(deficit n+1) := by exact_mod_cast v
  have vl := Real.log_lt_log (by positivity) vs
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow] at vl
  have top := log_le_log pm (show (M:ℝ) ≤ (2*(n:ℝ))^5 by exact_mod_cast r.narrow.le)
  rw [log_pow] at top
  have bot := log_le_log (mul_pos rp rp)
    (show (M.sqrt:ℝ)*M.sqrt ≤ M by exact_mod_cast Nat.sqrt_le M)
  rw [log_mul rp.ne' rp.ne'] at bot
  have diff := sub_nonneg.mpr (log_le_log pp (by exact_mod_cast ps : (p:ℝ) ≤ M.sqrt))
  have dp := deficit_pos n np
  have hh : ((deficit n+1:ℕ):ℝ) ≤ 2*(deficit n:ℝ) := by
    exact_mod_cast (by omega : deficit n+1 ≤ 2*deficit n)
  have posn : 0 < (n:ℝ) := by exact_mod_cast np
  have high := mul_le_mul_of_nonneg_left bot (Nat.cast_nonneg (α := ℝ) (g n-1))
  have mid := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr gn) diff
  have maxLog := mul_le_mul hh top (log_nonneg (by exact_mod_cast (by omega : 1 ≤ M)))
    (by positivity)
  have upper := mul_le_mul_of_nonneg_right
    (show (M.sqrt:ℝ) ≤ 4*(n:ℝ) by exact_mod_cast fit) diff
  norm_num only [Nat.cast_ofNat] at vl maxLog
  linarith

/-- **Equation (3).** Private primes at most `√M` number `O(√n)` when `Δ = O(√n)`. -/
theorem private_count : ∃ L : ℕ, 1 ≤ L ∧ ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ), SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b →
      (fringe T M).card ≤ 5 * n.sqrt + 400 * L * deficit n := by
  obtain ⟨L, lp, sv⟩ := sieve_range
  refine ⟨L, lp, fun K => ?_⟩
  filter_upwards [margin K, eventually_ge_atTop ((2^(2*L))^2)] with n hm hn A M s T b r hΔ d al
  have g2 := g_lt_two_mul_unconditional n (by have := r.big; omega)
  have st := r.step
  obtain ⟨mg, gn⟩ := hm M (deficit n) (g n - 1) r.narrow hΔ (by unfold deficit; omega)
  have sub : fringe T M ⊆ Root.window n M.sqrt (deficit n) :=
    fun p hp => (r.in_window d al mg gn p hp).2
  have np : 1 ≤ n := by have := r.big; omega
  have ts : 2^(2*L) ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact hn)
  obtain ⟨z, _, lo, hi⟩ := root_cut (2*L) n.sqrt (by omega)
    (by have := Nat.two_pow_pos (2*L); omega)
  have zp : 2 ≤ z := by
    by_contra! bad
    exact hi.not_ge ((Nat.pow_le_pow_left bad (2*L)).trans ts)
  have l := prime_window L n M.sqrt (deficit n) z sv lp zp np hi
  have zL : z^L ≤ n.sqrt :=
    (Nat.pow_le_pow_right (by omega) (by omega : L ≤ 2*L)).trans lo
  calc (fringe T M).card ≤ (Root.window n M.sqrt (deficit n)).card := card_le_card sub
    _ ≤ 5*z^L + 400*L*deficit n := l
    _ ≤ 5 * n.sqrt + 400 * L * deficit n := by omega

end Sharp708

#print axioms Sharp708.margin
#print axioms Sharp708.SharpRecord.in_window
#print axioms Sharp708.private_count

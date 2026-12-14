import SharpDensity

/-!
# Section 9: the sharpened restoration estimate, part 1 (row bounds)

`share p = c_p / E_p` is the residual share of the prime `p`, so that
`σ(b) = mass P share b` and `Σ_a σ(b_a) = remaining / D`.

* `SharpRecord.root_power` : equation (2) in the form `M < 2 (p E_p)²`.
* `fringe_row`             : (record-free) a row `x = p·d` with `M < 2p²` has
  `σ(x) ≤ (2 − W(x))₊ + 2δ + 1/k`, given (11) and that small primes have tiny shares.
* `share_le`, `share_total`: `share p · E_p ≤ 1 − z_p`, `mass P share T = remaining / D`.
* `SharpRecord.share_row`  : Paliy's row bound `σ(b_a) ≤ u(b_a)` for rows without a
  private prime below `√M`.
* `SharpRecord.fringe_share` : `fringe_row` for the rows of a sharp record.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem omega_le_log (y : ℕ) (hy : 0 < y) : y.primeFactorsList.length ≤ Nat.log 2 y := by
  apply Nat.le_log_of_pow_le (by norm_num)
  have key : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      rw [List.length_cons, List.prod_cons, pow_succ, mul_comm]
      exact Nat.mul_le_mul (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))
  have := key y.primeFactorsList (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rwa [Nat.prod_primeFactorsList hy.ne'] at this

theorem small_mass (P : Finset ℕ) (σ : ℕ → ℝ) (c : ℝ) (y : ℕ) (hy : 0 < y)
    (sub : y.primeFactors ⊆ P) (h : ∀ p ∈ y.primeFactors, σ p ≤ c) (c0 : 0 ≤ c) :
    mass P σ y ≤ c * (Nat.log 2 y : ℝ) := by
  rw [mass_list P σ y sub]
  have h1 : (y.primeFactorsList.map σ).sum ≤ (y.primeFactorsList.map σ).length • c := by
    apply List.sum_le_card_nsmul
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact h p ((Nat.mem_primeFactors_of_ne_zero hy.ne').mpr
      ((Nat.mem_primeFactorsList hy.ne').mp hp))
  rw [List.length_map, nsmul_eq_mul] at h1
  have h2 : (y.primeFactorsList.length : ℝ) ≤ (Nat.log 2 y : ℝ) := by
    exact_mod_cast omega_le_log y hy
  exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 c0)

/-- A row `x = p·d` with `p ≥ √(M/2)`: the residual shares are at most
`(2 − W(x))₊ + 2δ + 1/k`. -/
theorem fringe_row (P : Finset ℕ) (z σ : ℕ → ℝ) (M k : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (pr : ∀ p ∈ P, p.Prime)
    (hσ : ∀ p ∈ P, σ p ≤ 1 - z p)
    (hσs : ∀ p ∈ P, p^(4*k) ≤ M^(2*k-1) → σ p * (Nat.log 2 M : ℝ) ≤ δ)
    (h11 : ∀ d : ℕ, 0 < d → d * d ≤ 4^k * M → mass P z d ≤ 2)
    (h11' : ∀ d : ℕ, 0 < d → d * d ≤ 2 * M → mass P z d ≤ 1 + δ)
    (k2 : 2 ≤ k) (M16 : 16 ≤ M)
    (p x : ℕ) (hp : p ∈ P) (hx : 0 < x) (hxM : x ≤ M) (sub : x.primeFactors ⊆ P)
    (px : p ∣ x) (pbig : M < 2 * (p * p)) :
    mass P σ x ≤ max (2 - mass P z x) 0 + (2 * δ + 1 / k) := by
  obtain ⟨d, rfl⟩ := px
  have pp := pr p hp
  have dpos : 0 < d := Nat.pos_of_mul_pos_left hx
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have Λpos : (0:ℝ) < (Nat.log 2 M : ℝ) := by
    have : 0 < Nat.log 2 M := Nat.log_pos (by norm_num) (by omega)
    exact_mod_cast this
  have subd : d.primeFactors ⊆ P := fun q hq =>
    sub (Nat.primeFactors_mono (Dvd.intro_left p rfl) hx.ne' hq)
  have split (f : ℕ → ℝ) : mass P f (p * d) = f p + mass P f d := by
    rw [mass_mul P f pp.ne_zero dpos.ne', prime_mass P f pp, if_pos hp]
  have dM : d * p ≤ M := by rw [mul_comm]; exact hxM
  have dsq : d * d ≤ 2 * M := by
    by_contra hcon
    push Not at hcon
    have h1 : (d * p) * (d * p) ≤ M * M := Nat.mul_le_mul dM dM
    have h2 : (2 * M + 1) * (p * p) ≤ (d * d) * (p * p) := Nat.mul_le_mul_right _ hcon
    have h3 : (d * p) * (d * p) = (d * d) * (p * p) := by ring
    have h4 : M * (M + 1) ≤ M * (2 * (p * p)) := Nat.mul_le_mul_left _ pbig
    nlinarith [h1, h2, h3, h4, pp.pos]
  have small_all : ∀ y : ℕ, 0 < y → y ≤ M → y.primeFactors ⊆ P →
      (∀ q ∈ y.primeFactors, q^(4*k) ≤ M^(2*k-1)) → mass P σ y ≤ δ := by
    intro y ypos yM suby hs
    have h := small_mass P σ (δ / (Nat.log 2 M : ℝ)) y ypos suby
      (fun q hq => by
        have := hσs q (suby hq) (hs q hq)
        rw [le_div_iff₀ Λpos]; exact this) (div_nonneg hδ Λpos.le)
    have lg : (Nat.log 2 y : ℝ) ≤ (Nat.log 2 M : ℝ) := by
      exact_mod_cast Nat.log_mono_right yM
    calc mass P σ y ≤ δ / (Nat.log 2 M : ℝ) * (Nat.log 2 y : ℝ) := h
      _ ≤ δ / (Nat.log 2 M : ℝ) * (Nat.log 2 M : ℝ) :=
        mul_le_mul_of_nonneg_left lg (div_nonneg hδ Λpos.le)
      _ = δ := div_mul_cancel₀ _ Λpos.ne'
  have k0 : (0:ℝ) ≤ 1 / (k:ℝ) := by positivity
  by_cases small : ∀ q ∈ d.primeFactors, q^(4*k) ≤ M^(2*k-1)
  · have s1 : mass P σ d ≤ δ :=
      small_all d dpos ((Nat.le_mul_of_pos_right d pp.pos).trans dM) subd small
    have s2 := h11' d dpos dsq
    rw [split σ, split z]
    have a1 := hσ p hp
    have a2 := le_max_left (2 - (z p + mass P z d)) 0
    linarith
  · push Not at small
    obtain ⟨q, hq, qbig⟩ := small
    have qp := (Nat.mem_primeFactors.mp hq).1
    obtain ⟨y, rfl⟩ := (Nat.mem_primeFactors.mp hq).2.1
    have ypos : 0 < y := Nat.pos_of_mul_pos_left dpos
    have qP : q ∈ P := subd hq
    have dpow : (q*y)^(4*k) ≤ 4^k * M^(2*k) := by
      calc (q*y)^(4*k) = ((q*y)*(q*y))^(2*k) := by
            rw [← sq, ← pow_mul]; congr 1; omega
        _ ≤ (2*M)^(2*k) := Nat.pow_le_pow_left dsq _
        _ = 4^k * M^(2*k) := by rw [Nat.mul_pow, pow_mul]; norm_num
    have hM : M^(2*k) = M^(2*k-1) * M := by rw [← pow_succ]; congr 1; omega
    have ylt : y^(4*k) < 4^k * M := by
      have h1 : q^(4*k) * y^(4*k) ≤ 4^k * M^(2*k) := by rw [← Nat.mul_pow]; exact dpow
      have h2 : M^(2*k-1) * y^(4*k) < q^(4*k) * y^(4*k) :=
        Nat.mul_lt_mul_of_pos_right qbig (pow_pos ypos _)
      rw [hM] at h1
      have h4 : M^(2*k-1) * y^(4*k) < M^(2*k-1) * (4^k * M) := by
        calc M^(2*k-1) * y^(4*k) < q^(4*k) * y^(4*k) := h2
          _ ≤ 4^k * (M^(2*k-1) * M) := h1
          _ = M^(2*k-1) * (4^k * M) := by ring
      exact Nat.lt_of_mul_lt_mul_left h4
    have ysq : y^(2*k) * y^(2*k) ≤ 4^k * M := by
      rw [← pow_add, show 2*k + 2*k = 4*k by omega]; exact ylt.le
    have ysmall : ∀ t ∈ y.primeFactors, t^(4*k) ≤ M^(2*k-1) := by
      intro t ht
      by_contra hcon
      push Not at hcon
      have ty : t ≤ y := Nat.le_of_dvd ypos (Nat.dvd_of_mem_primeFactors ht)
      have h1 : t^(4*k) ≤ y^(4*k) := Nat.pow_le_pow_left ty _
      have h2 : M^(2*k-1) < 4^k * M := by omega
      have h3 : M^(2*k-1) = M^(2*k-2) * M := by rw [← pow_succ]; congr 1; omega
      have h4 : 4^k ≤ M^(2*k-2) := by
        calc 4^k ≤ 4^(4*k-4) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 16^(2*k-2) := by
            rw [show (16:ℕ) = 4^2 by norm_num, ← pow_mul]; congr 1; omega
          _ ≤ M^(2*k-2) := Nat.pow_le_pow_left M16 _
      rw [h3] at h2
      have := Nat.mul_le_mul_right M h4
      omega
    have yM : y ≤ M :=
      ((Nat.le_mul_of_pos_left y qp.pos).trans (Nat.le_mul_of_pos_right _ pp.pos)).trans dM
    have suby : y.primeFactors ⊆ P := fun t ht =>
      subd (Nat.primeFactors_mono (Dvd.intro_left q rfl) dpos.ne' ht)
    have s1 := small_all y ypos yM suby ysmall
    have s2 : mass P z y ≤ 1 / k := by
      have h := h11 (y^(2*k)) (pow_pos ypos _) ysq
      rw [mass_power P z y (2*k) ypos] at h
      rw [le_div_iff₀ kp]
      push_cast at h
      linarith
    have splitq (f : ℕ → ℝ) : mass P f (q * y) = f q + mass P f y := by
      rw [mass_mul P f qp.ne_zero ypos.ne', prime_mass P f qp, if_pos qP]
    rw [split σ, split z, splitq σ, splitq z]
    have a1 := hσ p hp
    have a2 := hσ q qP
    have a3 := le_max_left (2 - (z p + (z q + mass P z y))) 0
    linarith

variable {n M s T : ℕ} {A : Finset ℕ} {D : ℤ} {u : ℕ → ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ}

/-- **Equation (2)** in the form `M < 2 (p E_p)²`. -/
theorem SharpRecord.root_power (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (mg : M^(deficit n+1) ≤ 2^(g n-1)) (p : ℕ) (hp : p ∈ T.primeFactors) :
    M < 2 * (p * T.factorization p)^2 := by
  have w := r.window d p hp
  have h : M^(g n-1) < (2 * (p * T.factorization p)^2)^(g n-1) := by
    calc M^(g n-1) < ((p*T.factorization p)^2)^(g n-1) * M^(deficit n+1) := w
      _ ≤ ((p*T.factorization p)^2)^(g n-1) * 2^(g n-1) := Nat.mul_le_mul_left _ mg
      _ = (2 * (p * T.factorization p)^2)^(g n-1) := by rw [mul_comm, ← Nat.mul_pow]
  exact lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) h

/-- The residual share `c_p / E_p` of a prime. -/
def share (T M : ℕ) (D : ℤ) (u : ℕ → ℕ) (p : ℕ) : ℝ :=
  ((Erdos708.IntegralBound.residual D (ledgerEntry M D (primesOf T) u p) : ℤ) : ℝ) /
    ((D:ℝ) * (T.factorization p : ℝ))

theorem share_nonneg (T M : ℕ) (D : ℤ) (u : ℕ → ℕ) (posD : 0 < D) (p : ℕ) :
    0 ≤ share T M D u p := by
  unfold share
  apply div_nonneg
  · have : (0:ℤ) ≤ Erdos708.IntegralBound.residual D (ledgerEntry M D (primesOf T) u p) :=
      le_max_right _ _
    exact_mod_cast this
  · exact mul_nonneg (by exact_mod_cast posD.le) (Nat.cast_nonneg _)

theorem residual_le (T M : ℕ) (D : ℤ) (u : ℕ → ℕ)
    (up : ∀ p ∈ primesOf T, (u p:ℤ) ≤ D) (p : ℕ) (hp : p ∈ T.primeFactors) :
    Erdos708.IntegralBound.residual D (ledgerEntry M D (primesOf T) u p) ≤ D - (u p:ℤ) := by
  have he : ledgerEntry M D (primesOf T) u p ∈ entries M D (primesOf T) u :=
    List.mem_map_of_mem (mem_toList.mpr hp)
  obtain ⟨g1, g2, g3, g4⟩ := actual_good up _ he
  change max (D - (u p:ℤ) - (ledgerEntry M D (primesOf T) u p).stock -
    (ledgerEntry M D (primesOf T) u p).delta) 0 ≤ D - (u p:ℤ)
  have g2' : (u p:ℤ) ≤ D := g2
  omega

theorem share_le (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (hz1 : ∀ p ∈ T.primeFactors, z p ≤ 1) (p : ℕ) (hp : p ∈ T.primeFactors)
    (e1 : 1 ≤ T.factorization p) :
    share T M D u p * (T.factorization p : ℝ) ≤ 1 - z p := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast posD
  have up (q) (m : q ∈ primesOf T) : (u q:ℤ) ≤ D := by
    have h := mem_toList.mp m
    have a : (u q:ℝ) ≤ D := by
      rw [← scaleD q h]; exact mul_le_of_le_one_right dp.le (hz1 q h)
    exact_mod_cast a
  have h := residual_le T M D u up p hp
  have hR : ((Erdos708.IntegralBound.residual D (ledgerEntry M D (primesOf T) u p) : ℤ) : ℝ)
      ≤ (D:ℝ) - u p := by exact_mod_cast h
  have e0 : (0:ℝ) < T.factorization p := by exact_mod_cast e1
  unfold share
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos dp e0)]
  have := scaleD p hp
  nlinarith

end
end Sharp708

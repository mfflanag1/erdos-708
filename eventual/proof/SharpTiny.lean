import SharpBright
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Section 9, last paragraph: small primes have negligible prices

* `share_zero`  : `c_p = 0` at a prime `p ≤ √M` with `z_p ≥ 2/3` (test (7) with `j = 2`).
* `surplus_sq`  : `h_p − u_p ≥ 3 z_p − 2` at a prime `p ≤ √M` with `z_p ≥ 1/2`.
* `SharpRecord.good_slack` : a row `a = pq = b_a` with such a `p` has
  `(u(b_a) − σ(b_a))₊ ≥ 1 − z_p`.
* `tiny_arith`, `tiny_floor`, `tiny_scale` : arithmetic.
* `SharpRecord.tiny_core`, **`sharp_tiny`** : eventually every prime `t ∈ P` with
  `t ≤ M^{0.26}` has `z_t ≤ 2 / ⌊n^{1/10}⌋`.
* **`sharp_tiny_mass`** : hence `W(y) ≤ ε` whenever all prime factors of `y ≤ M` are at
  most `M^{0.26}`.

Deviation from the manuscript: the set `B` consists of the small endpoints of price at
least `1 − 1/⌊n^{1/10}⌋` (instead of `1 − n^{-1/3}`), its size is bounded below through the
degree bound `deg(p) ≤ 2Φ` (instead of the global vertex count), and (10) is used with
`k = 400`. The conclusion `z_t ≤ 2n^{-1/10}` replaces `z_t ≤ n^{-1/5}`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

variable {n M s T : ℕ} {A : Finset ℕ} {D : ℤ} {u : ℕ → ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ}

/-- `c_p = 0` at a small prime of price at least `2/3`. -/
theorem share_zero (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (hz : ∀ p ∈ T.primeFactors, 0 ≤ z p ∧ z p ≤ 1) (p : ℕ) (hp : p ∈ T.primeFactors)
    (sq : p * p ≤ M) (h : 2/3 ≤ z p) : share T M D u p = 0 := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast posD
  have pr : ∀ q ∈ T.primeFactors, q.Prime := fun q hq => (Nat.mem_primeFactors.mp hq).1
  have st : (D:ℝ) * (2 * z p - 1) ≤ ((stockSum M D (primesOf T) u p : ℤ) : ℝ) :=
    square_stock T.primeFactors z M D u posD scaleD pr hz p hp sq (by linarith)
  have up (q) (m : q ∈ primesOf T) : (u q:ℤ) ≤ D := by
    have hq := mem_toList.mp m
    have a : (u q:ℝ) ≤ D := by
      rw [← scaleD q hq]; exact mul_le_of_le_one_right dp.le (hz q hq).2
    exact_mod_cast a
  have he : ledgerEntry M D (primesOf T) u p ∈ entries M D (primesOf T) u :=
    List.mem_map_of_mem (mem_toList.mpr hp)
  obtain ⟨g1, g2, g3, g4⟩ := actual_good up _ he
  have stZ : D - (u p : ℤ) ≤ stockSum M D (primesOf T) u p := by
    have hR : ((D:ℝ) - u p) ≤ ((stockSum M D (primesOf T) u p : ℤ) : ℝ) := by
      have e := scaleD p hp
      have := mul_le_mul_of_nonneg_left h dp.le
      linarith
    exact_mod_cast hR
  have res : Erdos708.IntegralBound.residual D (ledgerEntry M D (primesOf T) u p) = 0 := by
    change max (D - (u p:ℤ) - stockSum M D (primesOf T) u p -
      (ledgerEntry M D (primesOf T) u p).delta) 0 = 0
    omega
  unfold share
  rw [res]; simp

/-- `h_p − u_p ≥ 3 z_p − 2` at a small prime. -/
theorem surplus_sq (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) (D : ℤ) (u : ℕ → ℕ) (posD : 0 < D)
    (scaleD : ∀ p ∈ P, (D:ℝ) * z p = u p) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (p : ℕ) (hp : p ∈ P) (sq : p * p ≤ M)
    (h1 : 1/2 ≤ z p) : 3 * z p - 2 ≤ surplus P M D u p := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast posD
  have st := square_stock P z M D u posD scaleD pr hz p hp sq h1
  unfold surplus
  rw [le_div_iff₀ dp]
  have e := scaleD p hp
  have := le_max_left ((stockSum M D P.toList u p : ℝ) - ((D:ℝ) - u p)) 0
  linarith

/-- A semiprime row with a small bright endpoint `p` has slack at least `1 − z_p`. -/
theorem good_slack (d : Demand A M s (g n) T) (pz : Prices T M s (g n) z)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (a p q : ℕ) (hp : p ∈ T.primeFactors) (hq : q ∈ T.primeFactors)
    (e : a = p * q) (ba : b a = a) (sq : p * p ≤ M) (h : 2/3 ≤ z p) :
    1 - z p ≤ max (max (2 - mass T.primeFactors z (b a)) 0 -
      mass T.primeFactors (share T M D u) (b a)) 0 := by
  have pp := (Nat.mem_primeFactors.mp hp).1
  have qp := (Nat.mem_primeFactors.mp hq).1
  have hz1 : ∀ q ∈ T.primeFactors, z q ≤ 1 := fun q hq => (pz.unit q hq).2
  have split (f : ℕ → ℝ) : mass T.primeFactors f (p * q) = f p + f q := by
    rw [mass_mul T.primeFactors f pp.ne_zero qp.ne_zero, prime_mass T.primeFactors f pp,
      prime_mass T.primeFactors f qp, if_pos hp, if_pos hq]
  have s0 := share_zero (M := M) posD scaleD pz.unit p hp sq h
  have eq : 1 ≤ T.factorization q :=
    (qp.pow_dvd_iff_le_factorization d.pos.ne').mp
      (by simpa using (Nat.mem_primeFactors.mp hq).2.1 : q^1 ∣ T)
  have sq' := share_le (M := M) posD scaleD hz1 q hq eq
  have s1 := share_nonneg T M D u posD q
  have eqR : (1:ℝ) ≤ T.factorization q := by exact_mod_cast eq
  have s2 : share T M D u q ≤ 1 - z q := by nlinarith
  rw [ba, e, split, split, s0]
  refine le_trans ?_ (le_max_left _ _)
  have := le_max_left (2 - (z p + z q)) 0
  linarith

theorem tiny_arith (n m N B Φ : ℝ) (n0 : (16:ℝ)^14 ≤ n) (m1 : 1 ≤ m) (hm : m^10 ≤ n)
    (Nint : N = 0 ∨ 1 ≤ N) (Φ0 : 0 ≤ Φ) (hΦ : Φ^800 ≤ n^426) (hB : n / 4 ≤ B * Φ)
    (hN : n^24 < (N+1)^100) (h : (B - 1) * N ≤ m * Φ) : False := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 16 := ⟨_, rfl⟩
  rw [← hc] at n0
  have c1 : (1:ℝ) ≤ c := by rw [hc]; norm_num
  have c0 : (0:ℝ) < c := by linarith
  have n1 : (1:ℝ) ≤ n := (one_le_pow₀ c1).trans n0
  have npos : (0:ℝ) < n := by linarith
  have n4 : c^4 ≤ n := (pow_le_pow_right₀ c1 (by norm_num)).trans n0
  have s1 : Φ ≤ n / c := by
    by_contra hcon
    push Not at hcon
    have h1 : (n/c)^800 < Φ^800 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
    have h2 : n^3 ≤ (n/c)^4 := by
      have e : (n/c)^4 = n^3 * (n / c^4) := by field_simp
      rw [e]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr n4)
    have h3 : (n^3)^200 ≤ ((n/c)^4)^200 := pow_le_pow_left₀ (by positivity) h2 _
    rw [← pow_mul, ← pow_mul] at h3
    have h4 : n^426 ≤ n^(3*200) := pow_le_pow_right₀ n1 (by norm_num)
    have h5 : (n/c)^(4*200) = (n/c)^800 := by norm_num
    rw [h5] at h3
    exact absurd (h1.trans_le (hΦ.trans (h4.trans h3))) (lt_irrefl _)
  have s2 : 2 ≤ B := by
    by_contra hcon
    push Not at hcon
    have h1 : B * Φ ≤ 2 * Φ := mul_le_mul_of_nonneg_right hcon.le Φ0
    have h2 : n / c = n / 16 := by rw [hc]
    rw [h2] at s1
    linarith
  have s3 : 1 ≤ N := by
    rcases Nint with h0 | h1
    · rw [h0] at hN
      have : (1:ℝ) ≤ n^24 := one_le_pow₀ n1
      norm_num at hN
      linarith
    · exact h1
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℝ, N1 = N + 1 := ⟨_, rfl⟩
  rw [← hN1] at hN
  have N1pos : (0:ℝ) < N1 := by linarith
  have s4 : (B/2) * (N1/2) ≤ (B - 1) * N :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have s5 : B * N1 ≤ 4 * (m * Φ) := by linarith
  have s6 : n * N1 ≤ c * (m * Φ^2) := by
    have h1 : (n/4) * N1 ≤ (B*Φ) * N1 := mul_le_mul_of_nonneg_right hB N1pos.le
    have h2 : Φ * (B * N1) ≤ Φ * (4 * (m * Φ)) := mul_le_mul_of_nonneg_left s5 Φ0
    rw [hc]
    linarith
  have s7 : (n * N1)^400 ≤ (c * (m * Φ^2))^400 :=
    pow_le_pow_left₀ (mul_nonneg npos.le N1pos.le) s6 _
  have e1 : (c * (m * Φ^2))^400 = c^400 * (m^10)^40 * Φ^800 := by ring
  have e2 : (n * N1)^400 = n^400 * (N1^100)^4 := by ring
  have h8 : (n^24)^4 < (N1^100)^4 := pow_lt_pow_left₀ hN (by positivity) (by norm_num)
  have h9 : (m^10)^40 ≤ n^40 := pow_le_pow_left₀ (by positivity) hm _
  have h10 : n^400 * (n^24)^4 < c^400 * n^40 * n^426 := by
    calc n^400 * (n^24)^4 < n^400 * (N1^100)^4 := mul_lt_mul_of_pos_left h8 (by positivity)
      _ = (n * N1)^400 := e2.symm
      _ ≤ (c * (m * Φ^2))^400 := s7
      _ = c^400 * (m^10)^40 * Φ^800 := e1
      _ ≤ c^400 * n^40 * n^426 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h9 (pow_nonneg c0.le _)) hΦ (pow_nonneg Φ0 _)
          (mul_nonneg (pow_nonneg c0.le _) (pow_nonneg npos.le _))
  have e3 : n^400 * (n^24)^4 = n^466 * n^30 := by ring
  have e4 : c^400 * n^40 * n^426 = n^466 * c^400 := by ring
  rw [e3, e4] at h10
  have h11 : n^30 < c^400 := lt_of_mul_lt_mul_left h10 (by positivity)
  have h12 : c^400 ≤ c^(14*30) := pow_le_pow_right₀ c1 (show 400 ≤ 14*30 by omega)
  have h13 : (c^14)^30 ≤ n^30 := pow_le_pow_left₀ (by positivity) n0 _
  rw [← pow_mul] at h13
  exact absurd (h11.trans_le (h12.trans h13)) (lt_irrefl _)

theorem tiny_floor (M R t N : ℕ) (hR : R * R ≤ M) (ht : t^100 ≤ M^26)
    (hN : M < (R * t) * (N + 1)) : M^24 < (N+1)^100 := by
  have h1 : M^100 < ((R * t) * (N + 1))^100 := Nat.pow_lt_pow_left hN (by norm_num)
  have h2 : ((R * t) * (N + 1))^100 = (R*R)^50 * t^100 * (N+1)^100 := by ring
  have h3 : (R*R)^50 * t^100 ≤ M^50 * M^26 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hR _) ht
  have h4 : M^76 * M^24 < M^76 * (N+1)^100 := by
    calc M^76 * M^24 = M^100 := by rw [← pow_add]
      _ < ((R * t) * (N + 1))^100 := h1
      _ = (R*R)^50 * t^100 * (N+1)^100 := h2
      _ ≤ (M^50 * M^26) * (N+1)^100 := Nat.mul_le_mul_right _ h3
      _ = M^76 * (N+1)^100 := by rw [← pow_add]
  exact Nat.lt_of_mul_lt_mul_left h4

theorem tiny_scale (n m t c : ℕ) (hc : c^3 ≤ n) (c1 : 1 ≤ c) (hm : m^10 ≤ n)
    (ht : t * t ≤ n) : c * m * t ≤ n := by
  have npos : 0 < n := (pow_pos c1 3).trans_le hc
  have h1 : (c * m * t)^10 = c^10 * m^10 * (t*t)^5 := by ring
  have h2 : c^10 ≤ n^4 := by
    calc c^10 ≤ c^12 := Nat.pow_le_pow_right c1 (by norm_num)
      _ = (c^3)^4 := by rw [← pow_mul]
      _ ≤ n^4 := Nat.pow_le_pow_left hc _
  have h3 : (c * m * t)^10 ≤ n^10 := by
    rw [h1]
    calc c^10 * m^10 * (t*t)^5 ≤ n^4 * n * n^5 :=
          Nat.mul_le_mul (Nat.mul_le_mul h2 hm) (Nat.pow_le_pow_left ht _)
      _ = n^10 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h3

/-- The price estimate before the choice of parameters. -/
theorem SharpRecord.tiny_core (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (pz : Prices T M s (g n) z) (posD : 0 < D)
    (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ)*z p = u p)
    (m K : ℕ) (m1 : 1 ≤ m) (hm : m^10 ≤ n) (n0 : 16^14 ≤ n)
    (G : Finset ℕ) (hGA : G ⊆ A) (hGood : ∀ a ∈ G, GoodRow T.primeFactors z b (1/4) a)
    (hGc : 3 * n ≤ 4 * G.card)
    (hS : ∑ a ∈ A, max (max (2 - mass T.primeFactors z (b a)) 0 -
        mass T.primeFactors (share T M D u) (b a)) 0 ≤ ((K + 1 : ℕ) : ℝ) * n.sqrt)
    (hscale : 4 * (K + 1) * m * n.sqrt ≤ n)
    (hov : (∑ x ∈ Ioc s (s+M), max (hotCapped T.primeFactors z x - 1) 0)^800 ≤ (n:ℝ)^426)
    (t : ℕ) (ht : t ∈ T.primeFactors) (tt : t^100 ≤ M^26) :
    z t * (m : ℝ) ≤ 2 := by
  by_contra hcon
  push Not at hcon
  have pr : ∀ q ∈ T.primeFactors, q.Prime := fun q hq => (Nat.mem_primeFactors.mp hq).1
  have hz := pz.unit
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = ∑ x ∈ Ioc s (s+M), max (hotCapped T.primeFactors z x - 1) 0 :=
    ⟨_, rfl⟩
  rw [← hΦ] at hov
  have Φ0 : 0 ≤ Φ := by rw [hΦ]; exact sum_nonneg fun _ _ => le_max_right _ _
  have mR : (1:ℝ) ≤ m := by exact_mod_cast m1
  have mpos : (0:ℝ) < m := by linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / m := ⟨_, rfl⟩
  have βpos : 0 < β := by rw [hβ]; exact div_pos one_pos mpos
  have βm : β * m = 1 := by rw [hβ]; field_simp
  -- small and large endpoints of the good rows
  have ex : ∀ a ∈ G, ∃ p q, p ∈ T.primeFactors ∧ q ∈ T.primeFactors ∧ p < q ∧ a = p * q ∧
      b a = a ∧ 3/4 ≤ z p ∧ 3/4 ≤ z q := by
    intro a ha
    obtain ⟨p, q, hp, hq, ne, e, ba, zp, zq⟩ := hGood a ha
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨p, q, hp, hq, h, e, ba, by linarith, by linarith⟩
    · exact ⟨q, p, hq, hp, h, by rw [e, mul_comm], ba, by linarith, by linarith⟩
  choose! sm lg hsl using ex
  obtain ⟨sl, hsl'⟩ : ∃ sl : ℕ → ℝ, sl = fun a =>
      max (max (2 - mass T.primeFactors z (b a)) 0 -
        mass T.primeFactors (share T M D u) (b a)) 0 := ⟨_, rfl⟩
  have sl0 : ∀ a, 0 ≤ sl a := fun a => by rw [hsl']; exact le_max_right _ _
  have hG : ∀ a ∈ G, sm a ∈ T.primeFactors ∧ lg a ∈ T.primeFactors ∧ sm a < lg a ∧
      a = sm a * lg a ∧ a ≤ M ∧ 3/4 ≤ z (sm a) ∧ 3/4 ≤ z (lg a) ∧ 1 - z (sm a) ≤ sl a := by
    intro a ha
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsl a ha
    have aM := (r.bound a (hGA ha)).2
    have sq : sm a * sm a ≤ M := by
      calc sm a * sm a ≤ sm a * lg a := Nat.mul_le_mul_left _ h3.le
        _ = a := h4.symm
        _ ≤ M := aM
    refine ⟨h1, h2, h3, h4, aM, h6, h7, ?_⟩
    rw [hsl']
    exact good_slack d pz posD scaleD a (sm a) (lg a) h1 h2 h4 h5 sq (by linarith)
  have hSG : ∑ a ∈ G, sl a ≤ ((K + 1 : ℕ) : ℝ) * n.sqrt := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hGA (fun a _ _ => sl0 a)) ?_
    rw [hsl']; exact hS
  have bc := bright_count T.primeFactors z pr hz M s β βpos G sm lg sl _ hG hSG
  obtain ⟨B, hB⟩ : ∃ B, B = T.primeFactors.filter (fun p => p * p ≤ M ∧ 1 - β ≤ z p) :=
    ⟨_, rfl⟩
  rw [← hB, ← hΦ] at bc
  -- the tiny prime
  have tpr := pr t ht
  have Mpos : 0 < M := by have := r.lt_top; omega
  have Rpos : 0 < M.sqrt := Nat.sqrt_pos.mpr Mpos
  obtain ⟨N, hN⟩ : ∃ N, N = M / (M.sqrt * t) := ⟨_, rfl⟩
  have tp := tiny_price T.primeFactors z pr hz M s β t ht (B.erase t) (by
    intro p hp
    obtain ⟨ne, pB⟩ := mem_erase.mp hp
    rw [hB] at pB
    exact ⟨(mem_filter.mp pB).1, ne, (mem_filter.mp pB).2.2⟩) N (by
    intro p hp
    obtain ⟨_, pB⟩ := mem_erase.mp hp
    rw [hB] at pB
    have pP := (mem_filter.mp pB).1
    have psq := (mem_filter.mp pB).2.1
    have ple : p ≤ M.sqrt := Nat.le_sqrt.mpr psq
    rw [hN]
    exact Nat.div_le_div_left (Nat.mul_le_mul_right t ple)
      (Nat.mul_pos (pr p pP).pos tpr.pos))
  rw [← hΦ] at tp
  -- conversion to the arithmetic lemma
  have fl := tiny_floor M M.sqrt t N (Nat.sqrt_le M) tt (by
    rw [hN]; exact Nat.lt_mul_div_succ M (Nat.mul_pos Rpos tpr.pos))
  have hNn : (n:ℝ)^24 < ((N:ℝ)+1)^100 := by
    have h1 : n^24 ≤ M^24 := Nat.pow_le_pow_left r.lt_top.le _
    have h2 : n^24 < (N+1)^100 := lt_of_le_of_lt h1 fl
    exact_mod_cast h2
  have Nint : (N:ℝ) = 0 ∨ (1:ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h1
    · left; exact_mod_cast h0
    · right; exact_mod_cast h1
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have Bs0 : (0:ℝ) ≤ ((B.erase t).card : ℝ) := Nat.cast_nonneg _
  have cardE : (B.card : ℝ) - 1 ≤ ((B.erase t).card : ℝ) := by
    have := Finset.pred_card_le_card_erase (s := B) (a := t)
    have h : (B.card : ℝ) ≤ ((B.erase t).card : ℝ) + 1 := by
      exact_mod_cast (by omega : B.card ≤ (B.erase t).card + 1)
    linarith
  have hfin : ((B.card:ℝ) - 1) * N ≤ m * Φ := by
    have zt : 2 * β < z t := by
      have e : z t = (z t * m) * β := by rw [mul_assoc, mul_comm (m:ℝ) β, βm, mul_one]
      rw [e]; exact mul_lt_mul_of_pos_right hcon βpos
    have h1 : ((B.card:ℝ) - 1) * N ≤ ((B.erase t).card : ℝ) * N :=
      mul_le_mul_of_nonneg_right cardE N0
    have h2 : β * (((B.erase t).card : ℝ) * N) ≤ (z t - β) * (((B.erase t).card : ℝ) * N) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg Bs0 N0)
    have h3 : β * (((B.card:ℝ) - 1) * N) ≤ Φ := by
      have := mul_le_mul_of_nonneg_left h1 βpos.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 mpos.le
    have e : (m:ℝ) * (β * (((B.card:ℝ) - 1) * N)) = ((B.card:ℝ) - 1) * N := by
      rw [← mul_assoc, mul_comm (m:ℝ) β, βm, one_mul]
    linarith
  have hBΦ : (n:ℝ) / 4 ≤ (B.card : ℝ) * Φ := by
    have h1 := mul_le_mul_of_nonneg_left bc mpos.le
    have e1 : (m:ℝ) * (β * (G.card : ℝ)) = G.card := by
      rw [← mul_assoc, mul_comm (m:ℝ) β, βm, one_mul]
    have e2 : (m:ℝ) * (((K + 1 : ℕ) : ℝ) * n.sqrt + 2 * β * (B.card : ℝ) * Φ) =
        (m:ℝ) * (((K + 1 : ℕ) : ℝ) * n.sqrt) + 2 * ((B.card : ℝ) * Φ) := by
      have : (m:ℝ) * (2 * β * (B.card : ℝ) * Φ) = 2 * (β * m) * ((B.card : ℝ) * Φ) := by ring
      rw [mul_add, this, βm]; ring
    rw [e1, e2] at h1
    have h2 : (3:ℝ) * n ≤ 4 * (G.card : ℝ) := by exact_mod_cast hGc
    have h3 : (4:ℝ) * ((m:ℝ) * (((K + 1 : ℕ) : ℝ) * n.sqrt)) ≤ n := by
      have : 4 * (m * ((K+1) * n.sqrt)) ≤ n := by
        calc 4 * (m * ((K+1) * n.sqrt)) = 4 * (K + 1) * m * n.sqrt := by ring
          _ ≤ n := hscale
      exact_mod_cast this
    linarith
  have hmR : (m:ℝ)^10 ≤ n := by exact_mod_cast hm
  have n0R : (16:ℝ)^14 ≤ n := by exact_mod_cast n0
  exact tiny_arith n m N B.card Φ n0R mR hmR Nint Φ0 hov hBΦ hNn hfin

/-- **Small primes have negligible prices**: eventually, in every sharp record with
`Δ ≤ K√n`, each prime `t ∈ P` with `t ≤ M^{0.26}` has `z_t ≤ 2/⌊n^{1/10}⌋`. -/
theorem sharp_tiny (K : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ∀ t ∈ T.primeFactors, t^100 ≤ M^26 → z t * (Nat.nthRoot 10 n : ℝ) ≤ 2 := by
  filter_upwards [sharp_twelve K 1 one_pos,
    sharp_semiprime K (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num),
    sharp_overlap K 400 (by norm_num), eventually_ge_atTop (16^14),
    eventually_ge_atTop ((4*(K+1))^3)] with n htw hsemi hov hn hnK
  intro A M s T b z r hΔ d al pz t ht tt
  classical
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  have n2401 : 2401 ≤ n := le_trans (by norm_num) hn
  have big : 2401 ≤ M := by have := r.lt_top; omega
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.nthRoot 10 n := ⟨_, rfl⟩
  rw [← hm]
  have m10 : m^10 ≤ n := by rw [hm]; exact Nat.pow_nthRoot_le_iff.mpr (Or.inl (by norm_num))
  have m1 : 1 ≤ m := by
    rw [hm]; exact (Nat.le_nthRoot_iff (by norm_num)).mpr (by rw [one_pow]; omega)
  have tw := htw A M s T b z D u r hΔ d al pz posD scaleD ∅ (empty_subset _) (by simp)
  rw [sum_empty, add_zero, one_mul] at tw
  obtain ⟨_, cp⟩ := r.balance big d al pz
  have c0 : 0 ≤ cost T.primeFactors z M s :=
    sum_nonneg fun _ _ => le_min zero_le_one (le_max_right _ _)
  have sur0 : 0 ≤ ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q :=
    sum_nonneg fun q _ => surplus_nonneg _ _ _ _ posD q
  have hS : ∑ a ∈ A, max (max (2 - mass T.primeFactors z (b a)) 0 -
      mass T.primeFactors (share T M D u) (b a)) 0 ≤ ((K + 1 : ℕ) : ℝ) * n.sqrt := by
    have hΔR : (deficit n : ℝ) ≤ K * n.sqrt := by exact_mod_cast hΔ
    push_cast
    linarith
  have bad := hsemi A M s T b z r hΔ d al pz
  have split := card_filter_add_card_filter_not (s := A)
    (fun a => GoodRow T.primeFactors z b (1/4) a)
  have badN : 4 * (A.filter (fun a => ¬ GoodRow T.primeFactors z b (1/4) a)).card ≤ n := by
    have h : (4:ℝ) * ((A.filter (fun a => ¬ GoodRow T.primeFactors z b (1/4) a)).card : ℝ) ≤
        n := by
      have e : ((A.filter (fun a => ¬ GoodRow T.primeFactors z b (1/4) a)).card : ℝ) ≤
          1/4 * n := by convert bad using 4
      linarith
    exact_mod_cast h
  have size := r.size
  have hscale : 4 * (K + 1) * m * n.sqrt ≤ n :=
    tiny_scale n m n.sqrt (4*(K+1)) hnK (by omega) m10 (Nat.sqrt_le n)
  have hov' := hov A M s T b z r hΔ d al pz
  rw [show 2 * 400 = 800 by norm_num, show 400 + 26 = 426 by norm_num] at hov'
  exact r.tiny_core d pz posD scaleD m K m1 m10 hn
    (A.filter (fun a => GoodRow T.primeFactors z b (1/4) a))
    (filter_subset _ _) (fun a ha => (mem_filter.mp ha).2) (by omega) hS hscale hov' t ht tt

theorem small_mass' (P : Finset ℕ) (σ : ℕ → ℝ) (c : ℝ) (y : ℕ) (hy : 0 < y)
    (h : ∀ p ∈ P, p ∣ y → σ p ≤ c) (c0 : 0 ≤ c) : mass P σ y ≤ c * (Nat.log 2 y : ℝ) := by
  unfold mass
  have h1 : ∑ p ∈ P, σ p * (y.factorization p : ℝ) ≤ ∑ p ∈ P, c * (y.factorization p : ℝ) := by
    apply sum_le_sum
    intro p hp
    by_cases dv : p ∣ y
    · exact mul_le_mul_of_nonneg_right (h p hp dv) (Nat.cast_nonneg _)
    · rw [Nat.factorization_eq_zero_of_not_dvd dv]; simp
  have h2 : ∑ p ∈ P, c * (y.factorization p : ℝ) ≤
      ∑ p ∈ y.primeFactors, c * (y.factorization p : ℝ) := by
    rw [← sum_filter_add_sum_filter_not P (fun p => p ∈ y.primeFactors)]
    have z0 : ∑ p ∈ P.filter (fun p => ¬ p ∈ y.primeFactors),
        c * (y.factorization p : ℝ) = 0 := by
      apply sum_eq_zero
      intro p hp
      have h0 : y.factorization p = 0 := by
        have hn := (mem_filter.mp hp).2
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hn
        exact hn
      rw [h0]; simp
    rw [z0, add_zero]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp; exact (mem_filter.mp hp).2
    · intro p _ _; exact mul_nonneg c0 (Nat.cast_nonneg _)
  have h3 : ∑ p ∈ y.primeFactors, c * (y.factorization p : ℝ) =
      c * (y.primeFactorsList.length : ℝ) := by
    rw [omega_eq, Nat.cast_sum, mul_sum]
  have h4 : (y.primeFactorsList.length : ℝ) ≤ (Nat.log 2 y : ℝ) := by
    exact_mod_cast omega_le_log y hy
  calc ∑ p ∈ P, σ p * (y.factorization p : ℝ) ≤ c * (y.primeFactorsList.length : ℝ) := by
        rw [← h3]; exact h1.trans h2
    _ ≤ c * (Nat.log 2 y : ℝ) := mul_le_mul_of_nonneg_left h4 c0

/-- Integers all of whose prime factors are at most `M^{0.26}` have negligible mass. -/
theorem sharp_tiny_mass (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ∀ y : ℕ, 0 < y → y ≤ M → (∀ t ∈ y.primeFactors, t^100 ≤ M^26) →
        mass T.primeFactors z y ≤ ε := by
  obtain ⟨cε, hcε⟩ := exists_nat_gt (10 / ε)
  filter_upwards [sharp_tiny K, polylog_small 10 (cε^10), eventually_ge_atTop 1]
    with n htiny hpoly hn
  intro A M s T b z r hΔ d al pz y ypos yM ysmall
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.nthRoot 10 n := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 (2*n) + 1 := ⟨_, rfl⟩
  rw [← hℓ, ← Nat.mul_pow] at hpoly
  have mge : cε * ℓ ≤ m := by rw [hm]; exact (Nat.le_nthRoot_iff (by norm_num)).mpr hpoly
  have cpos : (0:ℝ) < cε := lt_trans (div_pos (by norm_num) hε) hcε
  have ℓ1 : 1 ≤ ℓ := by rw [hℓ]; omega
  have ℓR : (1:ℝ) ≤ ℓ := by exact_mod_cast ℓ1
  have mgeR : (cε:ℝ) * ℓ ≤ m := by exact_mod_cast mge
  have mpos : (0:ℝ) < m := lt_of_lt_of_le (mul_pos cpos (by linarith)) mgeR
  have ht := htiny A M s T b z r hΔ d al pz
  rw [← hm] at ht
  have sm := small_mass' T.primeFactors z (2 / m) y ypos (by
    intro p hp dv
    have := ht p hp (ysmall p (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, dv,
      ypos.ne'⟩))
    rw [le_div_iff₀ mpos]; exact this) (by positivity)
  have ln := log_narrow n M r.narrow
  rw [← hℓ] at ln
  have lg : (Nat.log 2 y : ℝ) ≤ 5 * (ℓ:ℝ) := by
    have h1 : Nat.log 2 y ≤ Nat.log 2 M := Nat.log_mono_right yM
    have h2 : Nat.log 2 y ≤ 5 * ℓ := by omega
    exact_mod_cast h2
  have h10 : 10 < (cε:ℝ) * ε := (div_lt_iff₀ hε).mp hcε
  calc mass T.primeFactors z y ≤ 2 / m * (Nat.log 2 y : ℝ) := sm
    _ ≤ 2 / m * (5 * (ℓ:ℝ)) := mul_le_mul_of_nonneg_left lg (by positivity)
    _ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ mpos]
      have h1 : (10:ℝ) * ℓ ≤ ((cε:ℝ) * ε) * ℓ := mul_le_mul_of_nonneg_right h10.le (by linarith)
      have h2 : ε * ((cε:ℝ) * ℓ) ≤ ε * m := mul_le_mul_of_nonneg_left mgeR hε.le
      linarith

end
end Sharp708

#print axioms Sharp708.share_zero
#print axioms Sharp708.surplus_sq
#print axioms Sharp708.good_slack
#print axioms Sharp708.tiny_arith
#print axioms Sharp708.tiny_floor
#print axioms Sharp708.tiny_scale
#print axioms Sharp708.SharpRecord.tiny_core
#print axioms Sharp708.sharp_tiny
#print axioms Sharp708.sharp_tiny_mass

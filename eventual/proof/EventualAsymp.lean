import EventualDensity

/-!
# Eventual exact value: the final comparison (manuscript end of Section 12)

Pure real inequalities. `finalA` is the range `M³ ≤ n⁴` (`L = 1`, second bound of (17)),
`finalB` the range `n⁴ < M³` (`L^100 ≤ 2n`, first bound of (17)). In both, the hypotheses
are what the record-level lemmas deliver; the conclusion is `False` for all large `n`.
-/

namespace Eventual708
open Filter Real

theorem small_of_pow {X c D n : ℝ} {k d : ℕ} (hdk : d ≤ k) (hk : 0 < k) (X0 : 0 ≤ X)
    (c0 : 0 ≤ c) (n0 : 0 ≤ n) (h : X^k ≤ D * n^(k-d)) (hc : c^k * D ≤ n^d) : c * X ≤ n := by
  have : (c*X)^k ≤ n^k := by
    rw [mul_pow]
    calc c^k * X^k ≤ c^k * (D * n^(k-d)) := mul_le_mul_of_nonneg_left h (pow_nonneg c0 k)
      _ = (c^k * D) * n^(k-d) := by ring
      _ ≤ n^d * n^(k-d) := mul_le_mul_of_nonneg_right hc (pow_nonneg n0 _)
      _ = n^k := by rw [← pow_add]; congr 1; omega
  exact le_of_pow_le_pow_left₀ hk.ne' n0 this

theorem lam_pow {lam ℓ : ℝ} (l0 : 0 ≤ lam) (hl : lam ≤ 5 * ℓ) (j : ℕ) :
    lam^j ≤ 5^j * ℓ^j := by
  rw [← mul_pow]; exact pow_le_pow_left₀ l0 hl j

theorem log_big (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ Real.log n := by
  filter_upwards [eventually_ge_atTop (⌈Real.exp c⌉₊ + 1)] with n hn
  have h1 : Real.exp c ≤ n := by
    have := Nat.le_ceil (Real.exp c)
    have : ((⌈Real.exp c⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈Real.exp c⌉₊ ≤ n)
    linarith
  exact (Real.le_log_iff_exp_le (by linarith [Real.exp_pos c])).mpr h1

/-- Range `M³ ≤ n⁴`. -/
theorem finalA (Cv K1 Clow Cw : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (M t Ov lam R4t G : ℝ),
    1 ≤ t → t^3 ≤ M → (n:ℝ) ≤ M → M^3 ≤ (n:ℝ)^4 → 0 ≤ Ov → Ov^520 ≤ (n:ℝ)^286 →
    1 ≤ lam → lam ≤ 5 * ((Nat.log 2 (2*n) + 1 : ℕ) : ℝ) → 0 ≤ R4t →
    R4t^2 ≤ Cw * √(n:ℝ) * M → (n:ℝ)/2 ≤ G →
    G * Real.log M / 20 ≤ t * Cv * √(n:ℝ) + 15/2 * (t * Ov) + K1 * n +
      t * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) + lam * R4t → False := by
  filter_upwards [eventually_ge_atTop (Cv^18), eventually_ge_atTop (8^180),
    Sharp708.polylog_small 36 ((Clow + 1000)^18 * 5^36), Sharp708.polylog_small 12 (Cw^6 * 5^12),
    log_big (40 * ((K1:ℝ) + 5)), eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 h6
  intro M t Ov lam R4t G t1 t3 nM M3 Ov0 Ovb l1 lb R0 Rb hG main
  set ℓ : ℝ := ((Nat.log 2 (2*n) + 1 : ℕ) : ℝ) with hℓ
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast h6
  have n0 : (0:ℝ) ≤ n := by linarith
  set r := √(n:ℝ) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r^2 = n := Real.sq_sqrt n0
  have M0 : 0 ≤ M := by linarith
  have t0 : 0 ≤ t := by linarith
  have t9 : t^9 ≤ (n:ℝ)^4 := by
    calc t^9 = (t^3)^3 := by ring
      _ ≤ M^3 := pow_le_pow_left₀ (by positivity) t3 3
      _ ≤ _ := M3
  have ℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  -- four small terms
  have T1 : (Cv:ℝ) * (t * r) ≤ n := by
    apply small_of_pow (k := 18) (d := 1) (D := 1) (by norm_num) (by norm_num) (by positivity)
      (Nat.cast_nonneg _) n0
    · calc (t * r)^18 = (t^9)^2 * (r^2)^9 := by ring
        _ ≤ ((n:ℝ)^4)^2 * (n:ℝ)^9 := by rw [r2]; gcongr
        _ = 1 * (n:ℝ)^(18-1) := by ring
    · have : ((Cv^18 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
      push_cast at this; linarith
  have T2 : 15/2 * (t * Ov) ≤ n := by
    apply small_of_pow (k := 4680) (d := 26) (D := 1) (by norm_num) (by norm_num) (by positivity)
      (by norm_num) n0
    · calc (t * Ov)^4680 = (t^9)^520 * (Ov^520)^9 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ ((n:ℝ)^4)^520 * ((n:ℝ)^286)^9 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) t9 520)
              (pow_le_pow_left₀ (pow_nonneg Ov0 _) Ovb 9) (pow_nonneg (pow_nonneg Ov0 _) _)
              (pow_nonneg (pow_nonneg n0 _) _)
        _ = 1 * (n:ℝ)^(4680-26) := by rw [one_mul, ← pow_mul, ← pow_mul, ← pow_add]
    · have e8 : ((8^180 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
      simp only [Nat.cast_pow, Nat.cast_ofNat] at e8
      calc (15/2 : ℝ)^4680 * 1 ≤ (8:ℝ)^4680 := by
            rw [mul_one]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = ((8:ℝ)^180)^26 := by rw [← pow_mul]
        _ ≤ (n:ℝ)^26 := pow_le_pow_left₀ (pow_nonneg (by norm_num) _) e8 _
  have T3 : ((Clow:ℝ) + 1000) * lam^2 * (t * r) ≤ n := by
    apply small_of_pow (k := 18) (d := 1) (D := 1) (by norm_num) (by norm_num) (by positivity)
      (by positivity) n0
    · calc (t * r)^18 = (t^9)^2 * (r^2)^9 := by ring
        _ ≤ ((n:ℝ)^4)^2 * (n:ℝ)^9 := by rw [r2]; gcongr
        _ = 1 * (n:ℝ)^(18-1) := by ring
    · have p3 : (((Clow + 1000)^18 * 5^36 * (Nat.log 2 (2*n) + 1)^36 : ℕ) : ℝ) ≤ n := by
        exact_mod_cast h3
      push_cast at p3
      have lp := lam_pow (by linarith) lb 36
      calc (((Clow:ℝ) + 1000) * lam^2)^18 * 1 = ((Clow:ℝ) + 1000)^18 * lam^36 := by ring
        _ ≤ ((Clow:ℝ) + 1000)^18 * (5^36 * ℓ^36) := by gcongr
        _ ≤ (n:ℝ)^1 := by rw [pow_one, hℓ]; push_cast; linarith
  have T4 : lam * R4t ≤ n := by
    apply small_of_pow (k := 12) (d := 1) (D := (Cw:ℝ)^6) (by norm_num) (by norm_num) R0
      (by linarith) n0
    · calc R4t^12 = (R4t^2)^6 := by ring
        _ ≤ ((Cw:ℝ) * r * M)^6 := by gcongr
        _ = (Cw:ℝ)^6 * (r^2)^3 * (M^3)^2 := by ring
        _ ≤ (Cw:ℝ)^6 * (n:ℝ)^3 * ((n:ℝ)^4)^2 := by rw [r2]; gcongr
        _ = (Cw:ℝ)^6 * (n:ℝ)^(12-1) := by ring
    · have p4 : ((Cw^6 * 5^12 * (Nat.log 2 (2*n) + 1)^12 : ℕ) : ℝ) ≤ n := by exact_mod_cast h4
      push_cast at p4
      have lp := lam_pow (by linarith) lb 12
      calc lam^12 * (Cw:ℝ)^6 ≤ (5^12 * ℓ^12) * (Cw:ℝ)^6 := by gcongr
        _ ≤ (n:ℝ)^1 := by rw [pow_one, hℓ]; push_cast; linarith
  -- the main term
  have lM : Real.log n ≤ Real.log M := Real.log_le_log (by linarith) nM
  have G0 : 0 ≤ G := by linarith
  have lhs : (n:ℝ) * ((K1:ℝ) + 5) ≤ G * Real.log M / 20 := by
    have : (n:ℝ)/2 * (40 * ((K1:ℝ) + 5)) ≤ G * Real.log M :=
      mul_le_mul hG (h5.trans lM) (by positivity) G0
    linarith
  have e3 : t * lam * ((Clow:ℝ) * r * lam + 1000 * r) ≤ ((Clow:ℝ) + 1000) * lam^2 * (t * r) := by
    have q1 : t * lam * ((Clow:ℝ) * r * lam + 1000 * r) =
        (Clow:ℝ) * lam^2 * (t * r) + 1000 * (lam * (t * r)) := by ring
    have q2 : ((Clow:ℝ) + 1000) * lam^2 * (t * r) =
        (Clow:ℝ) * lam^2 * (t * r) + 1000 * (lam^2 * (t * r)) := by ring
    have ll : lam ≤ lam^2 := by
      have := mul_le_mul_of_nonneg_left l1 (by linarith : (0:ℝ) ≤ lam)
      rw [mul_one] at this; rw [pow_two]; exact this
    have tr : 0 ≤ t * r := by positivity
    have q3 : lam * (t * r) ≤ lam^2 * (t * r) := mul_le_mul_of_nonneg_right ll tr
    rw [q1, q2]; linarith
  have e1 : t * Cv * r = (Cv:ℝ) * (t * r) := by ring
  rw [e1] at main
  have e4 : (K1:ℝ) * n ≤ (n:ℝ) * K1 := by rw [mul_comm]
  linarith

theorem castN {a : ℕ} {n : ℕ} (h : a ≤ n) : (a:ℝ) ≤ n := by exact_mod_cast h

theorem bpow (n M : ℝ) (n1 : 1 ≤ n) (M3 : n^4 < M^3) (k : ℕ) : n^(4*k) ≤ M^(3*k) := by
  rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) M3.le k

theorem bK1 (n M L K : ℝ) (n1 : 1 ≤ n) (L0 : 0 ≤ L) (Lb : L^100 ≤ 2 * n)
    (M3 : n^4 < M^3) (K0 : 0 ≤ K) (c : K^300 * 8 ≤ n) : (K * L * n)^2 ≤ n * M := by
  have n0 : 0 ≤ n := by linarith
  have M0 : 0 ≤ M := by
    by_contra h; push Not at h
    have : M^3 < 0 := Odd.pow_neg (by decide) h
    nlinarith [pow_nonneg n0 4]
  have key : K^2 * L^2 * n ≤ M := by
    apply le_of_pow_le_pow_left₀ (n := 150) (by norm_num) M0
    have i1 : L^300 ≤ (2*n)^3 := by
      calc L^300 = (L^100)^3 := by rw [← pow_mul]
        _ ≤ (2*n)^3 := pow_le_pow_left₀ (pow_nonneg L0 _) Lb 3
    have e1 : (K^2 * L^2 * n)^150 = K^300 * L^300 * n^150 := by ring
    have e2 : K^300 * (2*n)^3 * n^150 = (K^300 * 8) * n^153 := by ring
    have i2 : K^300 * L^300 * n^150 ≤ K^300 * (2*n)^3 * n^150 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i1 (pow_nonneg K0 _)) (pow_nonneg n0 _)
    have i3 : (K^300 * 8) * n^153 ≤ n * n^153 := mul_le_mul_of_nonneg_right c (by positivity)
    have i4 : n * n^153 ≤ n^(4*50) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ n1 (by norm_num)
    have i5 := bpow n M n1 M3 50
    have e3 : M^(3*50) = M^150 := by norm_num
    rw [e1]; linarith
  calc (K * L * n)^2 = n * (K^2 * L^2 * n) := by ring
    _ ≤ n * M := mul_le_mul_of_nonneg_left key n0

theorem bOv (n M t Ov L K : ℝ) (n1 : 1 ≤ n) (M1 : 1 ≤ M) (t0 : 0 ≤ t) (Ov0 : 0 ≤ Ov)
    (L1 : 1 ≤ L) (t3 : t^3 ≤ M) (Ovb : Ov^520 ≤ n^286) (Lb : L^100 ≤ 2 * n)
    (M3 : n^4 < M^3) (K0 : 0 ≤ K) (c3 : K^1560 * 2^16 ≤ n) :
    (K * L * t * Ov)^2 ≤ n * M := by
  have n0 : 0 ≤ n := by linarith
  have M0 : 0 ≤ M := by linarith
  have A0 : 0 ≤ K^1560 := pow_nonneg K0 _
  apply le_of_pow_le_pow_left₀ (n := 780) (by norm_num) (by positivity)
  have i1 : L^1560 ≤ (2 * n)^16 := by
    calc L^1560 ≤ L^(100*16) := pow_le_pow_right₀ L1 (by norm_num)
      _ = (L^100)^16 := by rw [← pow_mul]
      _ ≤ (2 * n)^16 := pow_le_pow_left₀ (by positivity) Lb 16
  have i2 : (t^3)^520 ≤ M^520 := pow_le_pow_left₀ (pow_nonneg t0 _) t3 520
  have i3 : (Ov^520)^3 ≤ (n^286)^3 := pow_le_pow_left₀ (pow_nonneg Ov0 _) Ovb 3
  have Mp : n^344 ≤ M^260 := by
    calc n^344 = (n^4)^86 := by rw [← pow_mul]
      _ ≤ (M^3)^86 := pow_le_pow_left₀ (by positivity) M3.le 86
      _ = M^258 := by rw [← pow_mul]
      _ ≤ M^260 := pow_le_pow_right₀ M1 (by norm_num)
  have np : n^875 ≤ n^780 * n^344 := by
    rw [← pow_add]; exact pow_le_pow_right₀ n1 (by norm_num)
  have e0 : ((K * L * t * Ov)^2)^780 = K^1560 * (L^1560 * (t^3)^520 * (Ov^520)^3) := by ring
  have step1 : K^1560 * (L^1560 * (t^3)^520 * (Ov^520)^3) ≤
      K^1560 * ((2 * n)^16 * M^520 * (n^286)^3) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul i1 i2 (pow_nonneg (pow_nonneg t0 _) _)
      (pow_nonneg (by positivity) _)) i3 (pow_nonneg (pow_nonneg Ov0 _) _)
      (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg M0 _))) A0
  have e2 : K^1560 * ((2 * n)^16 * M^520 * (n^286)^3) = (K^1560 * 2^16) * (n^874 * M^520) := by
    ring
  have step2 : (K^1560 * 2^16) * (n^874 * M^520) ≤ n * (n^874 * M^520) :=
    mul_le_mul_of_nonneg_right c3 (by positivity)
  have e3 : n * (n^874 * M^520) = n^875 * M^520 := by ring
  have step3 : n^875 * M^520 ≤ (n^780 * n^344) * M^520 :=
    mul_le_mul_of_nonneg_right np (pow_nonneg M0 _)
  have step4 : (n^780 * n^344) * M^520 ≤ (n^780 * M^260) * M^520 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Mp (pow_nonneg n0 _)) (pow_nonneg M0 _)
  have e5 : (n^780 * M^260) * M^520 = (n * M)^780 := by ring
  rw [e0]; linarith

/-- `(K L lam² t)² ≤ M` style bound. -/
theorem bLam (n M t L K lam ℓ : ℝ) (n1 : 1 ≤ n) (M1 : 1 ≤ M) (t0 : 0 ≤ t) (L0 : 0 ≤ L)
    (t3 : t^3 ≤ M) (Lb : L^100 ≤ 2 * n) (M3 : n^4 < M^3) (K0 : 0 ≤ K) (l0 : 0 ≤ lam)
    (lb : lam ≤ 5 * ℓ) (c : K^300 * 8 * 5^600 * ℓ^600 ≤ n) :
    (K * L * lam^2 * t)^2 ≤ M := by
  have n0 : 0 ≤ n := by linarith
  have M0 : 0 ≤ M := by linarith
  have ℓ0 : 0 ≤ ℓ := by linarith
  have key : (K * L * lam^2)^6 ≤ M := by
    apply le_of_pow_le_pow_left₀ (n := 50) (by norm_num) M0
    have i1 : L^300 ≤ (2*n)^3 := by
      calc L^300 = (L^100)^3 := by rw [← pow_mul]
        _ ≤ (2*n)^3 := pow_le_pow_left₀ (pow_nonneg L0 _) Lb 3
    have i2 : lam^600 ≤ (5*ℓ)^600 := pow_le_pow_left₀ l0 lb 600
    have e1 : ((K * L * lam^2)^6)^50 = K^300 * L^300 * lam^600 := by ring
    have e2 : K^300 * (2*n)^3 * (5*ℓ)^600 = (K^300 * 8 * 5^600 * ℓ^600) * n^3 := by ring
    have i3 : K^300 * L^300 * lam^600 ≤ K^300 * (2*n)^3 * (5*ℓ)^600 :=
      mul_le_mul (mul_le_mul_of_nonneg_left i1 (pow_nonneg K0 _)) i2 (pow_nonneg l0 _)
        (mul_nonneg (pow_nonneg K0 _) (pow_nonneg (by linarith) _))
    have i4 : (K^300 * 8 * 5^600 * ℓ^600) * n^3 ≤ n * n^3 :=
      mul_le_mul_of_nonneg_right c (by positivity)
    have i5 : n * n^3 ≤ n^(4*16) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ n1 (by norm_num)
    have i6 := bpow n M n1 M3 16
    have i7 : M^(3*16) ≤ M^50 := pow_le_pow_right₀ M1 (by norm_num)
    rw [e1]; linarith
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) M0
  have e : ((K * L * lam^2 * t)^2)^3 = (K * L * lam^2)^6 * (t^3)^2 := by ring
  have i : (K * L * lam^2)^6 * (t^3)^2 ≤ M * M^2 :=
    mul_le_mul key (pow_le_pow_left₀ (by positivity) t3 2) (by positivity) M0
  rw [e]; nlinarith

theorem bR4 (n M L K lam ℓ R Cw r : ℝ) (n1 : 1 ≤ n) (M0 : 0 ≤ M) (L0 : 0 ≤ L)
    (Lb : L^100 ≤ 2 * n) (K0 : 0 ≤ K) (l0 : 0 ≤ lam) (lb : lam ≤ 5 * ℓ) (Cw0 : 0 ≤ Cw)
    (r0 : 0 ≤ r) (r2 : r^2 = n) (Rb : R^2 ≤ Cw * r * M)
    (c : 2 * (K^2 * Cw)^50 * 5^100 * ℓ^100 ≤ n) :
    (K * L * lam * R)^2 ≤ n * M := by
  have n0 : 0 ≤ n := by linarith
  have ℓ0 : 0 ≤ ℓ := by linarith
  -- `K² Cw L² lam² r ≤ n`
  have key : (K^2 * Cw * L^2 * lam^2)^2 ≤ n := by
    apply le_of_pow_le_pow_left₀ (n := 25) (by norm_num) n0
    have i2 : lam^100 ≤ (5*ℓ)^100 := pow_le_pow_left₀ l0 lb 100
    have e1 : ((K^2 * Cw * L^2 * lam^2)^2)^25 = (K^2 * Cw)^50 * L^100 * lam^100 := by ring
    have i3 : (K^2 * Cw)^50 * L^100 * lam^100 ≤ (K^2 * Cw)^50 * (2*n) * (5*ℓ)^100 :=
      mul_le_mul (mul_le_mul_of_nonneg_left Lb (pow_nonneg (by positivity) _)) i2
        (pow_nonneg l0 _) (mul_nonneg (pow_nonneg (by positivity) _) (by linarith))
    have e2 : (K^2 * Cw)^50 * (2*n) * (5*ℓ)^100 = (2 * (K^2 * Cw)^50 * 5^100 * ℓ^100) * n := by
      ring
    have i4 : (2 * (K^2 * Cw)^50 * 5^100 * ℓ^100) * n ≤ n * n :=
      mul_le_mul_of_nonneg_right c n0
    have i5 : n * n ≤ n^25 := by
      rw [← pow_two]; exact pow_le_pow_right₀ n1 (by norm_num)
    rw [e1]; linarith
  have key2 : K^2 * Cw * L^2 * lam^2 * r ≤ n := by
    have hX : 0 ≤ K^2 * Cw * L^2 * lam^2 := by positivity
    have : (K^2 * Cw * L^2 * lam^2 * r)^2 ≤ n^2 := by
      calc (K^2 * Cw * L^2 * lam^2 * r)^2 = (K^2 * Cw * L^2 * lam^2)^2 * r^2 := by ring
        _ ≤ n * n := by rw [r2]; exact mul_le_mul_of_nonneg_right key n0
        _ = n^2 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) n0 this
  calc (K * L * lam * R)^2 = (K^2 * L^2 * lam^2) * R^2 := by ring
    _ ≤ (K^2 * L^2 * lam^2) * (Cw * r * M) := mul_le_mul_of_nonneg_left Rb (by positivity)
    _ = (K^2 * Cw * L^2 * lam^2 * r) * M := by ring
    _ ≤ n * M := mul_le_mul_of_nonneg_right key2 M0

/-- Range `n⁴ < M³`. -/
theorem finalB (Cv K1 Clow Cw : ℕ) (hCv : 1 ≤ Cv) : ∀ᶠ n : ℕ in atTop,
    ∀ (M t Ov lam R4t G w L : ℝ),
    1 ≤ t → t^3 ≤ M → (n:ℝ)^4 < M^3 → 0 ≤ Ov → Ov^520 ≤ (n:ℝ)^286 →
    1 ≤ lam → lam ≤ 5 * ((Nat.log 2 (2*n) + 1 : ℕ) : ℝ) → 0 ≤ R4t →
    R4t^2 ≤ Cw * √(n:ℝ) * M → 1 ≤ L → L^100 ≤ 2 * n → (n:ℝ)/2 ≤ G →
    G ≤ w * (Cv * √(n:ℝ)) →
    w * (√M / L - t) ≤ 15/2 * (t * Ov) + K1 * n +
      t * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) + lam * R4t → False := by
  obtain ⟨K1', hK1⟩ : ∃ k : ℕ, k = 20 * Cv * K1 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ k : ℕ, k = 150 * Cv := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ k : ℕ, k = 20 * Cv * (Clow + 1000) := ⟨_, rfl⟩
  obtain ⟨K4, hK4⟩ : ∃ k : ℕ, k = 20 * Cv := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (64^150 * 2^9), eventually_ge_atTop (K1'^300 * 8),
    eventually_ge_atTop (K2^1560 * 2^16),
    Sharp708.polylog_small 600 (K3^300 * 8 * 5^600),
    Sharp708.polylog_small 100 (2 * (K4^2 * Cw)^50 * 5^100), eventually_ge_atTop 1]
    with n h1 h2 h3 h4 h5 h6
  intro M t Ov lam R4t G w L t1 t3 M3 Ov0 Ovb l1 lb R0 Rb L1 Lb hG hw main
  have c1 : ((64^150 * 2^9 : ℕ) : ℝ) ≤ n := castN h1
  have c2 : ((K1'^300 * 8 : ℕ) : ℝ) ≤ n := castN h2
  have c3 : ((K2^1560 * 2^16 : ℕ) : ℝ) ≤ n := castN h3
  have c4 : ((K3^300 * 8 * 5^600 * (Nat.log 2 (2*n) + 1)^600 : ℕ) : ℝ) ≤ n := castN h4
  have c5 : ((2 * (K4^2 * Cw)^50 * 5^100 * (Nat.log 2 (2*n) + 1)^100 : ℕ) : ℝ) ≤ n := castN h5
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at c1 c2 c3 c4 c5
  have eK1 : ((K1':ℕ):ℝ) = 20 * Cv * K1 := by rw [hK1]; push_cast; ring
  have eK2 : ((K2:ℕ):ℝ) = 150 * Cv := by rw [hK2]; push_cast; ring
  have eK3 : ((K3:ℕ):ℝ) = 20 * Cv * (Clow + 1000) := by rw [hK3]; push_cast; ring
  have eK4 : ((K4:ℕ):ℝ) = 20 * Cv := by rw [hK4]; push_cast; ring
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast h6
  have n0 : (0:ℝ) ≤ n := by linarith
  have r2 : (√(n:ℝ))^2 = n := Real.sq_sqrt n0
  have rpos : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have r0 := rpos.le
  have t0 : 0 ≤ t := by linarith
  have M1 : 1 ≤ M := le_trans (one_le_pow₀ t1) t3
  have M0 : 0 ≤ M := by linarith
  have m2 : (√M)^2 = M := Real.sq_sqrt M0
  have m0 : 0 ≤ √M := Real.sqrt_nonneg _
  have L0 : 0 ≤ L := by linarith
  have Cv1 : (1:ℝ) ≤ Cv := by exact_mod_cast hCv
  have l0 : 0 ≤ lam := by linarith
  -- `64 L⁶ ≤ M`, hence `2 t L ≤ √M`
  have L6 : 64 * L^6 ≤ M := by
    apply le_of_pow_le_pow_left₀ (n := 150) (by norm_num) M0
    have i1 : L^900 ≤ (2*(n:ℝ))^9 := by
      calc L^900 = (L^100)^9 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_left₀ (pow_nonneg L0 _) Lb 9
    have e1 : (64 * L^6)^150 = (64:ℝ)^150 * L^900 := by ring
    have e2 : (64:ℝ)^150 * (2*(n:ℝ))^9 = ((64:ℝ)^150 * 2^9) * (n:ℝ)^9 := by ring
    have i2 : (64:ℝ)^150 * L^900 ≤ (64:ℝ)^150 * (2*(n:ℝ))^9 :=
      mul_le_mul_of_nonneg_left i1 (pow_nonneg (by norm_num) _)
    have i3 : ((64:ℝ)^150 * 2^9) * (n:ℝ)^9 ≤ (n:ℝ) * (n:ℝ)^9 :=
      mul_le_mul_of_nonneg_right c1 (pow_nonneg n0 _)
    have i4 : (n:ℝ) * (n:ℝ)^9 ≤ (n:ℝ)^(4*50) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ n1 (by norm_num)
    have i5 := bpow (n:ℝ) M n1 M3 50
    have e3 : M^(3*50) = M^150 := by norm_num
    rw [e1]; linarith
  have tL : 2 * t * L ≤ √M := by
    have h : (2 * t * L)^2 ≤ (√M)^2 := by
      rw [m2]
      apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) M0
      have e : ((2 * t * L)^2)^3 = (64 * L^6) * (t^3)^2 := by ring
      have i : (64 * L^6) * (t^3)^2 ≤ M * M^2 :=
        mul_le_mul L6 (pow_le_pow_left₀ (by positivity) t3 2) (by positivity) M0
      rw [e]; nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) m0 h
  have Lpos : 0 < L := by linarith
  -- the left side
  have wpos : √(n:ℝ) / (2 * Cv) ≤ w := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : (n:ℝ)/2 ≤ w * (Cv * √(n:ℝ)) := hG.trans hw
    have h1 : √(n:ℝ) * √(n:ℝ) ≤ (w * (2 * Cv)) * √(n:ℝ) := by
      have e : (w * (2 * Cv)) * √(n:ℝ) = 2 * (w * (Cv * √(n:ℝ))) := by ring
      rw [e, ← pow_two]; linarith only [h0, r2]
    exact le_of_mul_le_mul_right h1 rpos
  have w0 : 0 ≤ w := le_trans (by positivity) wpos
  have lhs : 5 * (√(n:ℝ) * √M) ≤ w * (√M / L - t) * (20 * Cv * L) := by
    have e : w * (√M / L - t) * (20 * Cv * L) = 20 * Cv * w * (√M - t * L) := by
      field_simp
    rw [e]
    have h1 : √M / 2 ≤ √M - t * L := by linarith
    have h2 : 20 * Cv * w * (√M / 2) ≤ 20 * Cv * w * (√M - t * L) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : √(n:ℝ) / (2 * Cv) * (10 * Cv * √M) ≤ w * (10 * Cv * √M) :=
      mul_le_mul_of_nonneg_right wpos (by positivity)
    have h4 : √(n:ℝ) / (2 * Cv) * (10 * Cv * √M) = 5 * (√(n:ℝ) * √M) := by
      field_simp; norm_num
    have h5 : 20 * Cv * w * (√M / 2) = w * (10 * Cv * √M) := by ring
    linarith only [h2, h3, h4, h5]
  have rm2 : (√(n:ℝ) * √M)^2 = n * M := by rw [mul_pow, r2, m2]
  have toRM : ∀ Z : ℝ, 0 ≤ Z → Z^2 ≤ n * M → Z ≤ √(n:ℝ) * √M := fun Z Z0 h => by
    rw [← rm2] at h; exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
  have B1 : (20 * Cv * L) * ((K1:ℝ) * n) ≤ √(n:ℝ) * √M := by
    have := bK1 n M L K1' n1 L0 Lb M3 (Nat.cast_nonneg _) c2
    apply toRM _ (by positivity)
    have e : (20 * Cv * L) * ((K1:ℝ) * n) = (K1':ℝ) * L * n := by rw [eK1]; ring
    rw [e]; exact this
  have B2 : (20 * Cv * L) * (15/2 * (t * Ov)) ≤ √(n:ℝ) * √M := by
    have := bOv n M t Ov L K2 n1 M1 t0 Ov0 L1 t3 Ovb Lb M3 (Nat.cast_nonneg _) c3
    apply toRM _ (by positivity)
    have e : (20 * Cv * L) * (15/2 * (t * Ov)) = (K2:ℝ) * L * t * Ov := by rw [eK2]; ring
    rw [e]; exact this
  have B3 : (20 * Cv * L) * (t * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ))) ≤
      √(n:ℝ) * √M := by
    have h := bLam n M t L K3 lam _ n1 M1 t0 L0 t3 Lb M3 (Nat.cast_nonneg _) l0 lb c4
    have h' : (K3:ℝ) * L * lam^2 * t ≤ √M := by
      rw [← m2] at h; exact le_of_pow_le_pow_left₀ (by norm_num) m0 h
    have ll : lam ≤ lam^2 := by
      have := mul_le_mul_of_nonneg_left l1 l0
      rw [mul_one] at this; rw [pow_two]; exact this
    have q1 : t * lam * ((Clow:ℝ) * √(n:ℝ) * lam + 1000 * √(n:ℝ)) ≤
        ((Clow:ℝ) + 1000) * lam^2 * t * √(n:ℝ) := by
      have : 1000 * (lam * (t * √(n:ℝ))) ≤ 1000 * (lam^2 * (t * √(n:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ll (by positivity)) (by norm_num)
      have e1 : t * lam * ((Clow:ℝ) * √(n:ℝ) * lam + 1000 * √(n:ℝ)) =
          (Clow:ℝ) * lam^2 * t * √(n:ℝ) + 1000 * (lam * (t * √(n:ℝ))) := by ring
      have e2 : ((Clow:ℝ) + 1000) * lam^2 * t * √(n:ℝ) =
          (Clow:ℝ) * lam^2 * t * √(n:ℝ) + 1000 * (lam^2 * (t * √(n:ℝ))) := by ring
      rw [e1, e2]; linarith only [this]
    calc (20 * Cv * L) * (t * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)))
        ≤ (20 * Cv * L) * (((Clow:ℝ) + 1000) * lam^2 * t * √(n:ℝ)) :=
          mul_le_mul_of_nonneg_left q1 (by positivity)
      _ = ((K3:ℝ) * L * lam^2 * t) * √(n:ℝ) := by rw [eK3]; ring
      _ ≤ √M * √(n:ℝ) := mul_le_mul_of_nonneg_right h' r0
      _ = √(n:ℝ) * √M := by ring
  have B4 : (20 * Cv * L) * (lam * R4t) ≤ √(n:ℝ) * √M := by
    have := bR4 n M L K4 lam _ R4t Cw (√(n:ℝ)) n1 M0 L0 Lb (Nat.cast_nonneg _) l0 lb
      (Nat.cast_nonneg _) r0 r2 Rb c5
    apply toRM _ (by positivity)
    have e : (20 * Cv * L) * (lam * R4t) = (K4:ℝ) * L * lam * R4t := by rw [eK4]; ring
    rw [e]; exact this
  have hpos : 0 ≤ 20 * Cv * L := by positivity
  have main' := mul_le_mul_of_nonneg_right main hpos
  have mpos : 0 < √M := by
    have : 0 < 2 * t * L := by positivity
    linarith only [this, tL]
  have rmpos : 0 < √(n:ℝ) * √M := mul_pos rpos mpos
  have ex : (15/2 * (t * Ov) + K1 * n + t * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) +
      lam * R4t) * (20 * Cv * L) = (20 * Cv * L) * ((K1:ℝ) * n) +
      (20 * Cv * L) * (15/2 * (t * Ov)) +
      (20 * Cv * L) * (t * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ))) +
      (20 * Cv * L) * (lam * R4t) := by ring
  linarith only [lhs, main', ex, B1, B2, B3, B4, rmpos]

end Eventual708

#print axioms Eventual708.finalA
#print axioms Eventual708.finalB

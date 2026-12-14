import EventualAsymp

/-!
# Eventual exact value: auxiliary estimates for the final assembly

* `delta_le`: outside the good range, `Δ(n) ≤ 4 ⌊√n⌋`.
* `smallA`: in the range `M³ ≤ n⁴`, the low/residual/`R4` row terms are `≤ n/200`.
* `capB`, `badB`: the cap condition and the bad-site bound when `L^100 ≤ 2n < (L+1)^100`.
* `floor_ge`: `M/k - 1 ≤ ⌊M/k⌋`.
-/

namespace Eventual708
open Filter Real Erdos708.IntegralBound

theorem delta_le {n : ℕ} (h : ¬ Good n) : deficit n ≤ 4 * n.sqrt := by
  unfold Good at h
  push Not at h
  have hs := Nat.lt_succ_sqrt n
  by_contra hc
  push Not at hc
  have h1 : (4 * n.sqrt + 2) * (4 * n.sqrt + 3) ≤ (deficit n + 1) * (deficit n + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : 6 * (n.sqrt.succ * n.sqrt.succ) ≤ (4 * n.sqrt + 2) * (4 * n.sqrt + 3) := by
    simp only [Nat.succ_eq_add_one]; nlinarith
  omega

theorem floor_ge (M k : ℕ) (hk : 0 < k) : (M:ℝ) / k - 1 ≤ ((M / k : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := M) hk
  have h' : (M:ℝ) < ((M / k : ℕ) : ℝ) * k + k := by exact_mod_cast h
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_sub_one kp.ne', div_le_iff₀ kp]
  linarith

theorem smallA (Clow Cw : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (M lam R4t : ℝ),
    0 ≤ M → M^3 ≤ (n:ℝ)^4 → 1 ≤ lam → lam ≤ 5 * ((Nat.log 2 (2*n) + 1 : ℕ) : ℝ) →
    0 ≤ R4t → R4t^2 ≤ Cw * √(n:ℝ) * M →
    200 * (lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ))) ≤ n ∧ 200 * (lam * R4t) ≤ n := by
  obtain ⟨c1, hc1⟩ : ∃ c : ℕ, c = (200 * (Clow + 1000))^2 * 5^4 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℕ, c = 200^12 * 5^12 * Cw^6 := ⟨_, rfl⟩
  filter_upwards [Sharp708.polylog_small 4 c1, Sharp708.polylog_small 12 c2,
    eventually_ge_atTop 1] with n h1 h2 h3
  intro M lam R4t M0 M3 l1 lb R0 Rb
  have p1 : ((c1 * (Nat.log 2 (2*n) + 1)^4 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
  have p2 : ((c2 * (Nat.log 2 (2*n) + 1)^12 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
  simp only [Nat.cast_mul, Nat.cast_pow] at p1 p2
  set ℓ : ℝ := ((Nat.log 2 (2*n) + 1 : ℕ) : ℝ)
  have ec1 : (c1:ℝ) = (200 * ((Clow:ℝ) + 1000))^2 * 5^4 := by rw [hc1]; push_cast; ring
  have ec2 : (c2:ℝ) = (200:ℝ)^12 * 5^12 * (Cw:ℝ)^6 := by rw [hc2]; push_cast; ring
  rw [ec1] at p1
  rw [ec2] at p2
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast h3
  have n0 : (0:ℝ) ≤ n := by linarith
  have r0 : 0 ≤ √(n:ℝ) := Real.sqrt_nonneg _
  have r2 : (√(n:ℝ))^2 = n := Real.sq_sqrt n0
  have l0 : 0 ≤ lam := by linarith
  have ℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  constructor
  · have ll : lam ≤ lam^2 := by
      have := mul_le_mul_of_nonneg_left l1 l0
      rw [mul_one] at this; rw [pow_two]; exact this
    have q : 200 * (lam * ((Clow:ℝ) * √(n:ℝ) * lam + 1000 * √(n:ℝ))) ≤
        (200 * ((Clow:ℝ) + 1000)) * (lam^2 * √(n:ℝ)) := by
      have e1 : 200 * (lam * ((Clow:ℝ) * √(n:ℝ) * lam + 1000 * √(n:ℝ))) =
          200 * (Clow:ℝ) * (lam^2 * √(n:ℝ)) + 200000 * (lam * √(n:ℝ)) := by ring
      have e2 : (200 * ((Clow:ℝ) + 1000)) * (lam^2 * √(n:ℝ)) =
          200 * (Clow:ℝ) * (lam^2 * √(n:ℝ)) + 200000 * (lam^2 * √(n:ℝ)) := by ring
      have i : lam * √(n:ℝ) ≤ lam^2 * √(n:ℝ) := mul_le_mul_of_nonneg_right ll r0
      rw [e1, e2]; linarith only [i]
    refine q.trans (small_of_pow (k := 2) (d := 1) (D := lam^4) (by norm_num) (by norm_num)
      (by positivity) (by positivity) n0 ?_ ?_)
    · calc (lam^2 * √(n:ℝ))^2 = lam^4 * (√(n:ℝ))^2 := by ring
        _ = lam^4 * (n:ℝ)^(2-1) := by rw [r2]; norm_num
        _ ≤ lam^4 * (n:ℝ)^(2-1) := le_refl _
    · have i : lam^4 ≤ (5 * ℓ)^4 := pow_le_pow_left₀ l0 lb 4
      calc (200 * ((Clow:ℝ) + 1000))^2 * lam^4 ≤ (200 * ((Clow:ℝ) + 1000))^2 * (5 * ℓ)^4 :=
            mul_le_mul_of_nonneg_left i (by positivity)
        _ = (200 * ((Clow:ℝ) + 1000))^2 * 5^4 * ℓ^4 := by ring
        _ ≤ (n:ℝ)^1 := by rw [pow_one]; exact p1
  · refine small_of_pow (k := 12) (d := 1) (D := lam^12 * (Cw:ℝ)^6) (by norm_num) (by norm_num)
      (by positivity) (by norm_num) n0 ?_ ?_
    · have M8 : M^6 ≤ (n:ℝ)^8 := by
        calc M^6 = (M^3)^2 := by ring
          _ ≤ ((n:ℝ)^4)^2 := pow_le_pow_left₀ (by positivity) M3 2
          _ = (n:ℝ)^8 := by ring
      have R12 : R4t^12 ≤ ((Cw:ℝ) * √(n:ℝ) * M)^6 := by
        calc R4t^12 = (R4t^2)^6 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) Rb 6
      calc (lam * R4t)^12 = lam^12 * R4t^12 := by ring
        _ ≤ lam^12 * ((Cw:ℝ) * √(n:ℝ) * M)^6 :=
            mul_le_mul_of_nonneg_left R12 (by positivity)
        _ = lam^12 * (Cw:ℝ)^6 * ((√(n:ℝ))^2)^3 * M^6 := by ring
        _ ≤ lam^12 * (Cw:ℝ)^6 * ((√(n:ℝ))^2)^3 * (n:ℝ)^8 :=
            mul_le_mul_of_nonneg_left M8 (by positivity)
        _ = lam^12 * (Cw:ℝ)^6 * (n:ℝ)^(12-1) := by rw [r2]; ring
    · have i : lam^12 ≤ (5 * ℓ)^12 := pow_le_pow_left₀ l0 lb 12
      calc (200:ℝ)^12 * (lam^12 * (Cw:ℝ)^6) ≤ (200:ℝ)^12 * ((5 * ℓ)^12 * (Cw:ℝ)^6) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right i (by positivity))
              (by positivity)
        _ = (200:ℝ)^12 * 5^12 * (Cw:ℝ)^6 * ℓ^12 := by ring
        _ ≤ (n:ℝ)^1 := by rw [pow_one]; exact p2

theorem capB : ∀ᶠ n : ℕ in atTop, ∀ M L : ℕ, n^4 < M^3 → L^100 ≤ 2*n → 2*n*(L*L) ≤ M := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  intro M L M3 Lb
  have M1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at M3
    · exact h
  have c : 2^51 ≤ n^13 := by
    calc 2^51 ≤ 2^52 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ = 16^13 := by norm_num
      _ ≤ n^13 := Nat.pow_le_pow_left hn 13
  have key : (2*n*(L*L))^50 ≤ M^50 := by
    calc (2*n*(L*L))^50 = 2^50 * n^50 * L^100 := by ring
      _ ≤ 2^50 * n^50 * (2*n) := Nat.mul_le_mul_left _ Lb
      _ = 2^51 * n^51 := by ring
      _ ≤ n^13 * n^51 := Nat.mul_le_mul_right _ c
      _ = (n^4)^16 := by ring
      _ ≤ (M^3)^16 := Nat.pow_le_pow_left M3.le 16
      _ = M^48 := by ring
      _ ≤ M^50 := Nat.pow_le_pow_right M1 (by norm_num)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp key

theorem badB {n L M Bad c : ℕ} (hn : 1 ≤ n) (hL : 2*n < (L+1)^100) (hM : M < (2*n)^5)
    (h : (L+1)^Bad ≤ M^c) : Bad ≤ 500 * c := by
  have key : (2*n)^Bad ≤ (2*n)^(500*c) := by
    calc (2*n)^Bad ≤ ((L+1)^100)^Bad := Nat.pow_le_pow_left hL.le _
      _ = ((L+1)^Bad)^100 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (M^c)^100 := Nat.pow_le_pow_left h _
      _ ≤ (((2*n)^5)^c)^100 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hM.le _) _
      _ = (2*n)^(500*c) := by rw [← pow_mul, ← pow_mul]; ring_nf
  exact (Nat.pow_le_pow_iff_right (by omega)).mp key

end Eventual708

#print axioms Eventual708.delta_le
#print axioms Eventual708.smallA
#print axioms Eventual708.capB
#print axioms Eventual708.badB
#print axioms Eventual708.floor_ge

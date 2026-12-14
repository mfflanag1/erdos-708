import SharpOverlapA
import SharpShort

/-!
# The bounded overlap estimate (10) for sharp records (manuscript Section 7)

`sharp_overlap`: for every `K` and `k ≥ 1`, eventually every sharp record with `Δ ≤ K√n` has

    (Σ_{x ∈ I} φ(V(x)))^{2k} ≤ n^{k+26},     i.e.   Σ_{x ∈ I} φ(V(x)) ≤ n^{1/2 + 13/k}.

This is the manuscript's `Σ_I φ(V) ≤ n^{1/2+o(1)}`: `Σ_I φ(V) = F + Σ_{i ≤ M}(V(i)-2)_+`,
`F, S = O(√n)` by (8), and the excess is `≤ (log₂ M + 1)·2·D·S` with `D^{2k} ≪_k M^5`
(`excess_bound`), `M < (2n)^5`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem polylog_small (j c : ℕ) :
    ∀ᶠ n : ℕ in atTop, c * (Nat.log 2 (2*n) + 1)^j ≤ n := by
  obtain ⟨E0, h0⟩ := eventually_atTop.mp (pow_dominates (j+1))
  obtain ⟨T, hT⟩ : ∃ T, T = max E0 (c * 9^j + 1) := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (2^(4*T+6))] with n hn
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 (2*n) := ⟨_, rfl⟩
  rw [← hl]
  have npos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have l1 : 4*T + 7 ≤ l := by
    rw [hl]
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 2^(4*T+7) = 2 * 2^(4*T+6) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hn
  obtain ⟨E', hE'⟩ : ∃ E', E' = (l - 1)/4 := ⟨_, rfl⟩
  have e1 : 4 * E' ≤ l - 1 := by rw [hE']; exact Nat.mul_div_le _ _
  have e2 : l - 1 < 4 * (E' + 1) := by
    have := Nat.lt_mul_div_succ (l-1) (show 0 < 4 by norm_num)
    rw [← hE'] at this
    exact this
  have e3 : T ≤ E' := by omega
  have TE0 : E0 ≤ T := by rw [hT]; exact le_max_left _ _
  have Tc : c * 9^j + 1 ≤ T := by rw [hT]; exact le_max_right _ _
  have e4 : l + 1 ≤ 9 * E' := by omega
  have h1 := h0 E' (TE0.trans e3)
  have h2 : 2^(l-1) ≤ n := by
    have a : 2^l ≤ 2*n := by rw [hl]; exact Nat.pow_log_le_self 2 (by omega)
    have b : 2^l = 2 * 2^(l-1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have cE : c * 9^j ≤ E' := by omega
  calc c * (l+1)^j ≤ c * (9*E')^j := Nat.mul_le_mul_left c (Nat.pow_le_pow_left e4 j)
    _ = (c * 9^j) * E'^j := by rw [mul_pow]; ring
    _ ≤ E' * E'^j := Nat.mul_le_mul_right _ cE
    _ = E'^(j+1) := by ring
    _ ≤ E'^(5*(j+1)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ 2^(4*E') := h1
    _ ≤ 2^(l-1) := Nat.pow_le_pow_right (by norm_num) e1
    _ ≤ n := h2

theorem log_narrow (n M : ℕ) (h : M < (2*n)^5) :
    Nat.log 2 M + 1 ≤ 5 * (Nat.log 2 (2*n) + 1) := by
  have a : 2*n < 2^(Nat.log 2 (2*n) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have c : M < 2^(5 * (Nat.log 2 (2*n) + 1)) := by
    calc M < (2*n)^5 := h
      _ ≤ (2^(Nat.log 2 (2*n) + 1))^5 := Nat.pow_le_pow_left a.le 5
      _ = 2^(5 * (Nat.log 2 (2*n) + 1)) := by rw [← pow_mul, mul_comm]
  have d : Nat.log 2 M < 5 * (Nat.log 2 (2*n) + 1) :=
    Nat.log_lt_of_lt_pow' (by omega) c
  omega

/-- The natural-number arithmetic behind (10). -/
theorem overlap_arith (n M k c0 C Dm : ℕ) (Cpos : 0 < C)
    (hM : M < (2*n)^5) (M1 : 1 ≤ M) (hDm : Dm^(2*k) ≤ C * M^5)
    (hpoly : (75*c0)^(2*k) * C * 2^25 * (Nat.log 2 (2*n) + 1)^(2*k) ≤ n) :
    (15 * (Nat.log 2 M + 1) * max 1 Dm * (c0 * n.sqrt))^(2*k) ≤ n^(k+26) := by
  have Λle := log_narrow n M hM
  have Dle : (max 1 Dm)^(2*k) ≤ C * M^5 := by
    rcases Nat.eq_zero_or_pos Dm with h0 | h0
    · rw [h0, max_eq_left (Nat.zero_le 1), one_pow]
      exact Nat.mul_pos Cpos (pow_pos M1 5)
    · rw [max_eq_right h0]; exact hDm
  have M5 : M^5 ≤ 2^25 * n^25 := by
    calc M^5 ≤ ((2*n)^5)^5 := Nat.pow_le_pow_left hM.le 5
      _ = 2^25 * n^25 := by ring
  have sq : n.sqrt^(2*k) ≤ n^k := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.sqrt_le' n) k
  have lin : 15 * (Nat.log 2 M + 1) * c0 ≤ 75 * c0 * (Nat.log 2 (2*n) + 1) := by
    calc 15 * (Nat.log 2 M + 1) * c0 ≤ 15 * (5 * (Nat.log 2 (2*n) + 1)) * c0 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Λle)
      _ = 75 * c0 * (Nat.log 2 (2*n) + 1) := by ring
  calc (15 * (Nat.log 2 M + 1) * max 1 Dm * (c0 * n.sqrt))^(2*k)
      = (15 * (Nat.log 2 M + 1) * c0)^(2*k) * (max 1 Dm)^(2*k) * (n.sqrt)^(2*k) := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ (75 * c0 * (Nat.log 2 (2*n) + 1))^(2*k) * (C * (2^25 * n^25)) * n^k :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left lin _)
          (Dle.trans (Nat.mul_le_mul_left _ M5))) sq
    _ = ((75*c0)^(2*k) * C * 2^25 * (Nat.log 2 (2*n) + 1)^(2*k)) * n^(k+25) := by
        rw [mul_pow]; ring
    _ ≤ n * n^(k+25) := Nat.mul_le_mul_right _ hpoly
    _ = n^(k+26) := by ring

/-- The real-number step: `F + excess ≤ 15·Λ·max(1,D)·E`. -/
theorem overlap_real (gapv excessv costv E Λ Dm : ℝ) (E0 : 0 ≤ E) (Λ1 : 1 ≤ Λ) (D0 : 0 ≤ Dm)
    (h1 : costv ≤ 6 * E) (h2 : gapv ≤ 3 * E) (hex : excessv ≤ Λ * (2 * Dm * costv)) :
    gapv + excessv ≤ 15 * Λ * max 1 Dm * E := by
  have D1 : Dm ≤ max 1 Dm := le_max_right _ _
  have D1' : (1:ℝ) ≤ max 1 Dm := le_max_left _ _
  have a1 : Λ * (2 * Dm * costv) ≤ Λ * (2 * Dm * (6 * E)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith)
  have a2 : Λ * (2 * Dm * (6 * E)) ≤ Λ * (2 * max 1 Dm * (6 * E)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left D1 (by norm_num)) (by positivity)) (by linarith)
  have a3 : E ≤ Λ * max 1 Dm * E :=
    le_mul_of_one_le_left E0 (one_le_mul_of_one_le_of_one_le Λ1 D1')
  have e : Λ * (2 * max 1 Dm * (6 * E)) = 12 * (Λ * max 1 Dm * E) := by ring
  have e' : 15 * Λ * max 1 Dm * E = 15 * (Λ * max 1 Dm * E) := by ring
  rw [e'] 
  linarith

/-- **Equation (10)**: bounded overlap on the translated interval. -/
theorem sharp_overlap (K k : ℕ) (hk : 0 < k) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      (∑ x ∈ Ioc s (s+M), max (hotCapped T.primeFactors z x - 1) 0)^(2*k) ≤
        (n:ℝ)^(k+26) := by
  obtain ⟨L, _, hL⟩ := sharp_remainders
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ, c0 = 18 + 1203 * L * K := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = (2*k)^(2*k*2^(2*k)) := ⟨_, rfl⟩
  have Cpos : 0 < C := by rw [hC]; exact pow_pos (by omega) _
  filter_upwards [hL K, polylog_small (2*k) ((75*c0)^(2*k) * C * 2^25),
    eventually_ge_atTop 2] with n hn hpoly n2
  intro A M s T b z r hΔ d al pz
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  obtain ⟨h1, h2, _, _⟩ := hn A M s T b z D u r hΔ d al pz posD scaleD
  rw [← hc0] at h1 h2
  have lt := r.lt_top
  have M2 : 2 ≤ M := by omega
  have pr : ∀ q ∈ T.primeFactors, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
  obtain ⟨Dm, hDm, hex⟩ := excess_bound (2*k) (by omega) T.primeFactors z M s M2
    (fun p hp => (pz.unit p hp).1) pr
  rw [← hC] at hDm
  have key := overlap_arith n M k c0 C Dm Cpos r.narrow (by omega) hDm hpoly
  have hX : ∑ x ∈ Ioc s (s+M), max (hotCapped T.primeFactors z x - 1) 0 =
      gap T.primeFactors z M s + excess T.primeFactors z M := by
    unfold gap; ring
  have X0 : 0 ≤ ∑ x ∈ Ioc s (s+M), max (hotCapped T.primeFactors z x - 1) 0 :=
    sum_nonneg (fun _ _ => le_max_right _ _)
  have Xle : ∑ x ∈ Ioc s (s+M), max (hotCapped T.primeFactors z x - 1) 0 ≤
      ((15 * (Nat.log 2 M + 1) * max 1 Dm * (c0 * n.sqrt) : ℕ) : ℝ) := by
    rw [hX]
    push_cast
    push_cast at hex
    exact overlap_real _ _ _ ((c0:ℝ) * (n.sqrt:ℝ)) ((Nat.log 2 M : ℝ) + 1) (Dm:ℝ)
      (by positivity) (by have : (0:ℝ) ≤ (Nat.log 2 M : ℝ) := Nat.cast_nonneg _; linarith)
      (Nat.cast_nonneg _) h1 h2 hex
  calc (∑ x ∈ Ioc s (s+M), max (hotCapped T.primeFactors z x - 1) 0)^(2*k)
      ≤ (((15 * (Nat.log 2 M + 1) * max 1 Dm * (c0 * n.sqrt) : ℕ) : ℝ))^(2*k) :=
        pow_le_pow_left₀ X0 Xle _
    _ ≤ (n:ℝ)^(k+26) := by exact_mod_cast key

end
end Sharp708

#print axioms Sharp708.polylog_small
#print axioms Sharp708.sharp_overlap

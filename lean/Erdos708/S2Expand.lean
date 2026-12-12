import Mathlib
import Erdos708.S2Decomp

/-!
# §2.3: the largest-index expansion (9)

For `ψ ≥ 0` and a cutoff `r`, there are coefficients `κ ≥ 0` such that for every nonzero
`n` with all prime factors below `r`,

  E_{plist n} ψ = Σ_{D | n} κ(D) 2^{−Ω(n/D)}.

This is proved prime by prime. For one prime it is the identity
`E_{c^a} G = Σ_{d ≤ a} 2^{−(a−d)} λ_G(d)`, where `λ_G(0) = G(0)` and
`λ_G(d+1) = ½ E_{c^d} G(· + c)`: condition on the largest sampled index.
-/

namespace Erdos708

open Finset

noncomputable section

/-- `Ω(n)`, the number of prime factors with multiplicity. -/
def Om (n : ℕ) : ℕ := n.primeFactorsList.length

lemma Om_one : Om 1 = 0 := by simp [Om]

lemma Om_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : Om (a * b) = Om a + Om b := by
  rw [Om, (Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append, Om, Om]

lemma Om_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : Om (p ^ k) = k := by
  simp [Om, hp.primeFactorsList_pow]

/-- All prime factors of `n` are below `r`. -/
def Smooth (r n : ℕ) : Prop := ∀ q ∈ n.primeFactors, q < r

/-- The coefficient of the largest sampled index `d`. -/
def lam (c : ℝ) (G : ℝ → ℝ) : ℕ → ℝ
  | 0 => G 0
  | d + 1 => Ex (List.replicate d c) (fun t => G (t + c)) / 2

lemma lam_nonneg {c : ℝ} (hc : 0 ≤ c) {G : ℝ → ℝ} (hG : ∀ s, 0 ≤ G s) (d : ℕ) :
    0 ≤ lam c G d := by
  cases d with
  | zero => exact hG 0
  | succ d =>
    simp only [lam]
    have : 0 ≤ Ex (List.replicate d c) (fun t => G (t + c)) :=
      Ex_nonneg _ (fun a ha => by rw [List.eq_of_mem_replicate ha]; exact hc) _
        fun _ _ _ => hG _
    linarith

lemma Ex_rep_expand (c : ℝ) (G : ℝ → ℝ) (a : ℕ) :
    Ex (List.replicate a c) G = ∑ d ∈ range (a + 1), (1 / 2 : ℝ) ^ (a - d) * lam c G d := by
  induction a generalizing G with
  | zero => simp [lam]
  | succ a ih =>
    rw [List.replicate_succ, Ex_cons, ih G, sum_range_succ _ (a + 1)]
    simp only [Nat.sub_self, pow_zero, one_mul, lam]
    rw [add_div, sum_div]
    congr 1
    refine sum_congr rfl fun d hd => ?_
    have hd' : d ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hd)
    rw [show a + 1 - d = (a - d) + 1 by omega, pow_succ]
    ring

lemma smooth_zero {n : ℕ} (hn : n ≠ 0) (h : Smooth 0 n) : n = 1 := by
  by_contra h1
  obtain ⟨q, hq⟩ := (Nat.nonempty_primeFactors (n := n)).2 (by omega)
  exact absurd (h q hq) (Nat.not_lt_zero _)

/-- The expansion (9). -/
theorem expand (z : ℕ → ℝ) (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) (r : ℕ) :
    ∀ ψ : ℝ → ℝ, (∀ s, 0 ≤ ψ s) → ∃ κ : ℕ → ℝ, (∀ D, 0 ≤ κ D) ∧
      ∀ n, n ≠ 0 → Smooth r n →
        Ex (plist z n) ψ = ∑ D ∈ n.divisors, κ D * (1 / 2 : ℝ) ^ Om (n / D) := by
  induction r with
  | zero =>
    intro ψ hψ
    refine ⟨fun _ => ψ 0, fun _ => hψ 0, fun n hn hs => ?_⟩
    rw [smooth_zero hn hs]
    simp [plist_one, Om_one]
  | succ r ih =>
    intro ψ hψ
    by_cases hr : r.Prime
    swap
    · obtain ⟨κ, hκ, h⟩ := ih ψ hψ
      refine ⟨κ, hκ, fun n hn hs => h n hn fun q hq => ?_⟩
      have hq' := hs q hq
      have : q ≠ r := fun h => hr (h ▸ Nat.prime_of_mem_primeFactors hq)
      omega
    -- the prime case
    have hK : ∀ t : ℝ, ∃ κ : ℕ → ℝ, (∀ D, 0 ≤ κ D) ∧ ∀ n, n ≠ 0 → Smooth r n →
        Ex (plist z n) (fun y => ψ (t + y)) =
          ∑ D ∈ n.divisors, κ D * (1 / 2 : ℝ) ^ Om (n / D) :=
      fun t => ih (fun y => ψ (t + y)) fun _ => hψ _
    choose K hK0 hK1 using hK
    let G : ℕ → ℝ → ℝ := fun D' t => K t D'
    refine ⟨fun D => lam (z r) (G (D / r ^ D.factorization r)) (D.factorization r),
      fun D => lam_nonneg (hz r).1 (fun t => hK0 t _) _, fun n hn hs => ?_⟩
    set a := n.factorization r with ha
    set n' := n / r ^ a with hn'
    have hsplit : r ^ a * n' = n := Nat.ordProj_mul_ordCompl_eq_self n r
    have hn'0 : n' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hsplit; exact hn hsplit.symm
    have hra0 : r ^ a ≠ 0 := pow_ne_zero _ hr.ne_zero
    have hndvd : ¬ r ∣ n' := Nat.not_dvd_ordCompl hr hn
    have hcop : Nat.Coprime (r ^ a) n' := (Nat.coprime_ordCompl hr hn).pow_left a
    have hs' : Smooth r n' := by
      intro q hq
      have hqn : q ∈ n.primeFactors := by
        rw [← hsplit, Nat.primeFactors_mul hra0 hn'0]; exact mem_union_right _ hq
      have h1 := hs q hqn
      have h2 : q ≠ r := by
        rintro rfl; exact hndvd (Nat.dvd_of_mem_primeFactors hq)
      omega
    -- left side
    have hL : Ex (plist z n) ψ = ∑ D' ∈ n'.divisors, (1 / 2 : ℝ) ^ Om (n' / D') *
        ∑ d ∈ range (a + 1), (1 / 2 : ℝ) ^ (a - d) * lam (z r) (G D') d := by
      conv_lhs => rw [← hsplit]
      rw [Ex_plist_mul z hra0 hn'0, plist_pow z hr]
      have e1 : (fun s => Ex (plist z n') (fun u => ψ (s + u))) =
          (fun s => ∑ D' ∈ n'.divisors, (1 / 2 : ℝ) ^ Om (n' / D') * G D' s) := by
        funext s
        rw [hK1 s n' hn'0 hs']
        exact sum_congr rfl fun D' _ => mul_comm _ _
      rw [e1, Ex_finset_sum]
      refine sum_congr rfl fun D' _ => ?_
      rw [Ex_mul_left, Ex_rep_expand]
    rw [hL]
    -- right side: divisors of r^a * n'
    conv_rhs => rw [← hsplit]
    rw [Nat.divisors_mul, Finset.mul_def, sum_image (hcop.mul_injOn_divisors), sum_product,
      Nat.sum_divisors_prime_pow hr, sum_comm]
    refine sum_congr rfl fun D' hD' => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hD'0 : D' ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hD')
    have hD'dvd : D' ∣ n' := Nat.dvd_of_mem_divisors hD'
    have hd' : d ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hd)
    have hrD' : ¬ r ∣ D' := fun h => hndvd (h.trans hD'dvd)
    have hfac : (r ^ d * D').factorization r = d := by
      rw [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hD'0, Finsupp.add_apply,
        hr.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hrD', add_zero]
    have hdiv : r ^ d * D' / r ^ d = D' := by
      rw [Nat.mul_div_cancel_left _ (pow_pos hr.pos d)]
    have hq : r ^ a * n' / (r ^ d * D') = r ^ (a - d) * (n' / D') := by
      rw [← Nat.div_mul_div_comm (pow_dvd_pow r hd') hD'dvd, Nat.pow_div hd' hr.pos]
    have hq0 : n' / D' ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn'0) hD'dvd)
        (Nat.pos_of_ne_zero hD'0)).ne'
    simp only
    rw [hfac, hdiv, hq, Om_mul (pow_ne_zero _ hr.ne_zero) hq0, Om_pow hr, pow_add]
    ring

end

end Erdos708

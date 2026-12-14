import EventualNarrow

/-!
# Eventual exact value: the cover of `T/t` (manuscript Section 12, finite part)

Let `T` be minimal for the budget `k` and `t` a prime of `T`. A cover `B` of `T/t` with fewer than
`k` sites is allocated as loads `d x ∣ x` with `∏ d = T/t`.

* `tcover`, `tcover_card` : such a cover exists and has at least `k - 1` sites.
* `tcover_replace` : every multiple of `t · d x` in the interval is selected, and is not `x`.
* `tcover_tsites` : fewer than `E_t` selected sites are divisible by `t`.
* `hot_ge_distinct` : `θ` times the number of distinct primes of price `≥ θ` dividing `y` is at
  most `V(y)`.
* `witness_count` : (18) — for sites `x ∈ X` with distinct designated primes of price `≥ 9/10`
  dividing their loads, `Σ_x #{multiples of t·d x} ≤ (E_t - 1) + (5/2) Σ_I (V - 1)_+`.
-/

namespace Eventual708
open Finset Erdos708.IntegralBound

variable {A : Finset ℕ} {M s k T t : ℕ}

theorem tcover (D : Root.Demand A M s k T) (tp : t.Prime) (tT : t ∣ T) :
    ∃ (B : Finset ℕ) (d : ℕ → ℕ), B ⊆ Ioc s (s+M) ∧ B.card < k ∧ (∀ x ∈ B, d x ∣ x) ∧
      ∏ x ∈ B, d x = T / t := by
  obtain ⟨B, hB, dB, cB⟩ :=
    D.minimal (T/t) (Nat.div_dvd_of_dvd tT) (Nat.div_lt_self D.pos tp.one_lt)
  obtain ⟨d, hd⟩ := Root.allocate B (T/t) dB
  exact ⟨B, d, hB, cB, hd.divides, hd.total⟩

theorem tcover_card (D : Root.Demand A M s k T) (tp : t.Prime) (tT : t ∣ T) {N : ℕ}
    (hkN : k ≤ N) (supply : T ∣ ∏ i ∈ Ioc s (s+M), i) {B : Finset ℕ} {d : ℕ → ℕ}
    (hB : B ⊆ Ioc s (s+M)) (hd : ∀ x ∈ B, d x ∣ x) (hp : ∏ x ∈ B, d x = T / t)
    (cB : B.card < k) : k ≤ B.card + 1 := by
  obtain ⟨C, hC, sz, dv⟩ := place_listed M s N T t 1 B d hB hd (Listed.prime tp) (by omega)
    (by rw [hp, Nat.div_mul_cancel tT]) supply
  have := D.lower C hC dv
  omega

theorem tcover_replace (D : Root.Demand A M s k T) (tT : t ∣ T) {B : Finset ℕ} {d : ℕ → ℕ}
    (hB : B ⊆ Ioc s (s+M)) (hd : ∀ x ∈ B, d x ∣ x) (hp : ∏ x ∈ B, d x = T / t)
    (cB : B.card < k) {x y : ℕ} (hx : x ∈ B) (hy : y ∈ Ioc s (s+M)) (hdy : t * d x ∣ y) :
    y ∈ B ∧ y ≠ x := by
  classical
  have e : T = t * d x * ∏ z ∈ B.erase x, d z := by
    rw [mul_assoc, mul_prod_erase B d hx, hp, Nat.mul_div_cancel' tT]
  have rest : ∏ z ∈ B.erase x, d z ∣ ∏ z ∈ B.erase x, z :=
    prod_dvd_prod_of_dvd _ _ (fun z hz => hd z (mem_of_mem_erase hz))
  refine ⟨?_, ?_⟩
  · by_contra hyB
    have hyE : y ∉ B.erase x := fun h => hyB (mem_of_mem_erase h)
    have dv : T ∣ ∏ z ∈ insert y (B.erase x), z := by
      rw [prod_insert hyE, e]
      exact Nat.mul_dvd_mul hdy rest
    have := D.lower _ (insert_subset hy ((erase_subset _ _).trans hB)) dv
    rw [card_insert_of_notMem hyE, card_erase_of_mem hx] at this
    have := card_pos.mpr ⟨x, hx⟩
    omega
  · rintro rfl
    have dv : T ∣ ∏ z ∈ B, z := by
      rw [← mul_prod_erase B (fun z => z) hx, e]
      exact Nat.mul_dvd_mul hdy rest
    have := D.lower _ hB dv
    omega

theorem tcover_tsites (D : Root.Demand A M s k T) (tp : t.Prime) (tT : t ∣ T) {B : Finset ℕ}
    (hB : B ⊆ Ioc s (s+M)) (dB : T / t ∣ ∏ x ∈ B, x) (cB : B.card < k) :
    (B.filter (fun y => t ∣ y)).card < T.factorization t := by
  classical
  by_contra! h
  obtain ⟨E, hE⟩ : ∃ E, E = T.factorization t := ⟨_, rfl⟩
  rw [← hE] at h
  have Tne : T ≠ 0 := D.pos.ne'
  have E1 : 1 ≤ E := hE ▸ (tp.dvd_iff_one_le_factorization Tne).mp tT
  obtain ⟨c, hc⟩ : ∃ c, c = ordCompl[t] T := ⟨_, rfl⟩
  have e0 : t ^ E * c = T := by rw [hc, hE]; exact Nat.ordProj_mul_ordCompl_eq_self T t
  have cop : Nat.Coprime (t ^ E) c := by
    rw [hc]; exact Nat.Coprime.pow_left _ (Nat.coprime_ordCompl tp Tne)
  have h1 : t ^ E ∣ ∏ x ∈ B, x := by
    have : t ^ (B.filter (fun y => t ∣ y)).card ∣ ∏ x ∈ B.filter (fun y => t ∣ y), x := by
      rw [← prod_const]
      exact prod_dvd_prod_of_dvd _ _ (fun y hy => (mem_filter.mp hy).2)
    exact (pow_dvd_pow t h).trans (this.trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)))
  have h2 : c ∣ ∏ x ∈ B, x := by
    refine Dvd.dvd.trans ?_ dB
    have st : t ^ E = t ^ (E-1) * t := by rw [← pow_succ, Nat.sub_add_cancel E1]
    have e2 : T / t = t ^ (E-1) * c := by
      apply Nat.div_eq_of_eq_mul_left tp.pos
      rw [← e0, st]
      ring
    rw [e2]
    exact dvd_mul_left _ _
  have dv : T ∣ ∏ x ∈ B, x := by
    have := cop.mul_dvd_of_dvd_of_dvd h1 h2
    rwa [e0] at this
  have := D.lower B hB dv
  omega

theorem hot_ge_distinct (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (Q : Finset ℕ)
    (hQ : Q ⊆ P) (y : ℕ) (hy : y ≠ 0) (θ : ℝ) (hθ : θ ≤ 1)
    (h : ∀ p ∈ Q, p.Prime ∧ p ∣ y ∧ θ ≤ z p) : θ * Q.card ≤ hotCapped P z y := by
  unfold hotCapped
  calc θ * Q.card = ∑ p ∈ Q, θ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ Q, min 1 (z p * (y.factorization p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨pp, pd, zp⟩ := h p hp
        have v1 : (1:ℝ) ≤ y.factorization p := by
          exact_mod_cast (pp.dvd_iff_one_le_factorization hy).mp pd
        apply le_min hθ
        nlinarith [hz p (hQ hp)]
    _ ≤ ∑ p ∈ P, min 1 (z p * (y.factorization p : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg hQ
        intro p hp _
        exact le_min zero_le_one (mul_nonneg (hz p hp) (Nat.cast_nonneg _))

/-- (18): counting the forced multiples of `t · d x` over witnesses with distinct heavy primes. -/
theorem witness_count {B : Finset ℕ} {d : ℕ → ℕ} {E : ℕ} (P : Finset ℕ) (z : ℕ → ℝ)
    (hz : ∀ p ∈ P, 0 ≤ z p)
    (rep : ∀ x ∈ B, ∀ y ∈ Ioc s (s+M), t * d x ∣ y → y ∈ B)
    (tsites : (B.filter (fun y => t ∣ y)).card < E)
    (X : Finset ℕ) (hX : X ⊆ B) (pr : ℕ → ℕ) (inj : Set.InjOn pr X)
    (hpr : ∀ x ∈ X, pr x ∈ P ∧ (pr x).Prime ∧ pr x ∣ d x ∧ 9/10 ≤ z (pr x)) :
    (∑ x ∈ X, (((Ioc s (s+M)).filter (fun y => t * d x ∣ y)).card : ℝ)) ≤
      ((E:ℝ) - 1) + 5/2 * ∑ y ∈ Ioc s (s+M), max (hotCapped P z y - 1) 0 := by
  classical
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℕ, h = fun y => (X.filter (fun x => t * d x ∣ y)).card := ⟨_, rfl⟩
  have swap : ∑ x ∈ X, ((Ioc s (s+M)).filter (fun y => t * d x ∣ y)).card =
      ∑ y ∈ Ioc s (s+M), h y := by
    rw [hh]
    simp only [card_filter]
    exact sum_comm
  have split : ∀ y, h y = min (h y) 1 + (h y - 1) := fun y => by omega
  have s1 : ∑ y ∈ Ioc s (s+M), min (h y) 1 ≤ (B.filter (fun y => t ∣ y)).card := by
    calc ∑ y ∈ Ioc s (s+M), min (h y) 1
        ≤ ∑ y ∈ Ioc s (s+M), (if y ∈ B.filter (fun y => t ∣ y) then 1 else 0) := by
          apply sum_le_sum
          intro y hy
          by_cases h0 : h y = 0
          · rw [h0]; exact Nat.zero_le _
          · obtain ⟨x, hx⟩ := card_pos.mp (by rw [hh] at h0; exact Nat.pos_of_ne_zero h0)
            obtain ⟨hxX, hdv⟩ := mem_filter.mp hx
            have m : y ∈ B.filter (fun y => t ∣ y) :=
              mem_filter.mpr ⟨rep x (hX hxX) y hy hdv, (dvd_mul_right t _).trans hdv⟩
            rw [if_pos m]
            exact min_le_right _ _
      _ = ((Ioc s (s+M)).filter (fun y => y ∈ B.filter (fun y => t ∣ y))).card :=
          (card_filter _ _).symm
      _ ≤ _ := card_le_card (fun y hy => (mem_filter.mp hy).2)
  have s2 : ∀ y ∈ Ioc s (s+M), ((h y - 1 : ℕ) : ℝ) ≤ 5/2 * max (hotCapped P z y - 1) 0 := by
    intro y hy
    by_cases h2 : h y ≤ 1
    · have : h y - 1 = 0 := by omega
      rw [this, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (le_max_right _ _)
    · have y0 : y ≠ 0 := by have := (mem_Ioc.mp hy).1; omega
      have hQ : (X.filter (fun x => t * d x ∣ y)).image pr ⊆ P := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
        exact (hpr x (mem_filter.mp hx).1).1
      have hv := hot_ge_distinct P z hz _ hQ y y0 (9/10) (by norm_num) (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
        obtain ⟨hxX, hdv⟩ := mem_filter.mp hx
        obtain ⟨_, pp, pd, zp⟩ := hpr x hxX
        exact ⟨pp, (pd.trans (dvd_mul_left _ _)).trans hdv, zp⟩)
      rw [card_image_of_injOn (inj.mono (fun x hx => (mem_filter.mp hx).1))] at hv
      have hy' : (h y : ℝ) = ((X.filter (fun x => t * d x ∣ y)).card : ℝ) := by rw [hh]
      have c1 : ((h y - 1 : ℕ) : ℝ) = (h y : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have c2 : (2:ℝ) ≤ h y := by exact_mod_cast (show 2 ≤ h y by omega)
      rw [c1]
      have := le_max_left (hotCapped P z y - 1) 0
      nlinarith
  have total : (∑ x ∈ X, (((Ioc s (s+M)).filter (fun y => t * d x ∣ y)).card : ℝ)) =
      ((∑ y ∈ Ioc s (s+M), min (h y) 1 : ℕ) : ℝ) + ∑ y ∈ Ioc s (s+M), ((h y - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, swap, ← Nat.cast_sum, ← Nat.cast_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl (fun y _ => split y)
  rw [total]
  have r1 : ((∑ y ∈ Ioc s (s+M), (min (h y) 1 : ℕ) : ℕ) : ℝ) ≤ (E:ℝ) - 1 := by
    have : ∑ y ∈ Ioc s (s+M), min (h y) 1 ≤ E - 1 := by omega
    have e1 : ((E - 1 : ℕ) : ℝ) = (E:ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← e1]
    exact_mod_cast this
  have r2 := sum_le_sum s2
  rw [← mul_sum] at r2
  linarith

end Eventual708

#print axioms Eventual708.tcover_replace
#print axioms Eventual708.tcover_tsites
#print axioms Eventual708.witness_count

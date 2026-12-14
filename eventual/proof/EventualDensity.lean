import EventualSites

/-!
# Eventual exact value: (17), witnessed small primes of core rows

For core rows whose least prime is witnessed, with `𝒫' = {minFac a}`:
* (17a) `#G' ≤ |𝒫'| · V₀` and `|𝒫'| ≤ V₀`, where `V₀` bounds the vertices (Track 1
  `sharp_vertices`);
* (17b) `#G' · log M ≤ 20 Σ_{p∈𝒫'} M/p`, from Chebyshev's bound
  `π(x) ≤ log 4 · x / log √x + √x` (Mathlib `Chebyshev.pi_le_log4_mul_div`).
-/

namespace Eventual708
open Finset Real

theorem pi_bound_real (K : ℕ) (hK : 2 ≤ K) :
    (Nat.primeCounting K : ℝ) ≤ 5 * ((K:ℝ) / Real.log K) := by
  have K1 : (1:ℝ) < K := by exact_mod_cast hK
  have h := Chebyshev.pi_le_log4_mul_div K1
  rw [Nat.floor_natCast] at h
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have Λ0 : 0 < Real.log K := Real.log_pos K1
  rw [Real.log_sqrt K0] at h
  have l4 : Real.log 4 < 1.3863 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [this]; have := Real.log_two_lt_d9; linarith
  have l40 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have e1 : Real.log 4 * K / (Real.log K / 2) = 2 * Real.log 4 * ((K:ℝ) / Real.log K) := by
    field_simp
  have s0 : 0 < √(K:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hl : Real.log K ≤ 2 * √(K:ℝ) := by
    have := Real.log_le_sub_one_of_pos s0
    rw [Real.log_sqrt K0] at this
    linarith
  have e2 : √(K:ℝ) ≤ 2 * ((K:ℝ) / Real.log K) := by
    rw [mul_div_assoc', le_div_iff₀ Λ0]
    have := Real.mul_self_sqrt K0
    nlinarith
  have X0 : 0 ≤ (K:ℝ) / Real.log K := div_nonneg K0 Λ0.le
  rw [e1] at h
  nlinarith

theorem pi_le_part (M p : ℕ) (hM : 16 ≤ M) (hp : 1 ≤ p) (hpM : p * p ≤ M) :
    (Nat.primeCounting (M / p) : ℝ) ≤ 20 * ((M:ℝ) / p) / Real.log M := by
  obtain ⟨K, hK⟩ : ∃ K, K = M / p := ⟨_, rfl⟩
  rw [← hK]
  have pR : (0:ℝ) < p := by exact_mod_cast hp
  have MR : (16:ℝ) ≤ M := by exact_mod_cast hM
  have Kle : (K:ℝ) ≤ (M:ℝ) / p := by rw [hK]; exact Nat.cast_div_le
  have Kgt : (M:ℝ) / p < K + 1 := by
    have h1 : M < p * (K + 1) := by
      have := Nat.div_add_mod M p
      have := Nat.mod_lt M (show p > 0 by omega)
      rw [hK]; nlinarith
    rw [div_lt_iff₀ pR]
    have : ((M:ℕ):ℝ) < ((p * (K+1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this; linarith
  have sM : (4:ℝ) ≤ √(M:ℝ) := by
    rw [show (4:ℝ) = √16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt MR
  have psq : (p:ℝ) ≤ √(M:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : ((p * p : ℕ) : ℝ) ≤ M := by exact_mod_cast hpM
    push_cast at this; nlinarith
  have Mp : √(M:ℝ) ≤ (M:ℝ) / p := by
    rw [le_div_iff₀ pR]
    have := Real.mul_self_sqrt (show (0:ℝ) ≤ M by linarith)
    nlinarith [Real.sqrt_nonneg (M:ℝ)]
  have Kbig : √(M:ℝ) / 2 ≤ K := by linarith
  have K2 : 2 ≤ K := by
    have : (2:ℝ) ≤ K := by linarith
    exact_mod_cast this
  have Kpos : (0:ℝ) < K := by linarith
  have lK : Real.log M / 4 ≤ Real.log K := by
    have h1 : Real.log (√(M:ℝ) / 2) ≤ Real.log K :=
      Real.log_le_log (by linarith) Kbig
    rw [Real.log_div (by linarith) (by norm_num), Real.log_sqrt (by linarith)] at h1
    have h2 : Real.log 16 ≤ Real.log M := Real.log_le_log (by norm_num) MR
    have h3 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
    linarith
  have lM : 0 < Real.log M := Real.log_pos (by linarith)
  have h := pi_bound_real K K2
  have h2 : (K:ℝ) / Real.log K ≤ ((M:ℝ) / p) / (Real.log M / 4) :=
    div_le_div₀ (by positivity) Kle (by positivity) lK
  calc (Nat.primeCounting K : ℝ) ≤ 5 * ((K:ℝ) / Real.log K) := h
    _ ≤ 5 * (((M:ℝ) / p) / (Real.log M / 4)) := by linarith
    _ = 20 * ((M:ℝ) / p) / Real.log M := by field_simp; ring

theorem card_primesLE (K : ℕ) : (Nat.primesLE K).card = Nat.primeCounting K := by
  unfold Nat.primesLE
  rw [Nat.primesBelow_card_eq_primeCounting']
  rfl

/-- (17a) and (17b). -/
theorem density_at (P : Finset ℕ) (z : ℕ → ℝ) (M : ℕ) (V0 : ℝ) (C W : Finset ℕ)
    (hC : ∀ a ∈ C, ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ a = p * q ∧ p ∈ P ∧ q ∈ P ∧
      9/10 ≤ z p ∧ 9/10 ≤ z q ∧ a ≤ M)
    (hv : ∀ (G : Finset ℕ) (pe qe : ℕ → ℕ),
      (∀ a ∈ G, a ≤ M ∧ a = pe a * qe a ∧ pe a ∈ P ∧ qe a ∈ P ∧
        9/10 ≤ z (pe a) ∧ 9/10 ≤ z (qe a)) →
      ((G.image pe ∪ G.image qe).card : ℝ) ≤ V0) :
    let G' := C.filter (fun a => a.minFac ∈ W)
    let W' := G'.image Nat.minFac
    W' ⊆ W ∧ (∀ p ∈ W', p.Prime ∧ p * p ≤ M) ∧ (G'.card : ℝ) ≤ W'.card * V0 ∧
      (W'.card : ℝ) ≤ V0 ∧
      (16 ≤ M → (G'.card : ℝ) * Real.log M ≤ 20 * ∑ p ∈ W', (M:ℝ) / p) := by
  classical
  intro G' W'
  have GC : G' ⊆ C := filter_subset _ _
  -- the shape of a core row through its least prime
  have info : ∀ a ∈ C, a.minFac.Prime ∧ (a / a.minFac).Prime ∧ a = a.minFac * (a / a.minFac) ∧
      a.minFac ∈ P ∧ a / a.minFac ∈ P ∧ 9/10 ≤ z a.minFac ∧ 9/10 ≤ z (a / a.minFac) ∧
      a ≤ M ∧ a.minFac * a.minFac ≤ a := by
    intro a ha
    obtain ⟨p, q, pp, qp, ne, e, hp, hq, zp, zq, aM⟩ := hC a ha
    have sq : a.minFac ^ 2 ≤ a := Nat.minFac_sq_le_self (by rw [e]; exact Nat.mul_pos pp.pos qp.pos)
      (by rw [e]; exact Nat.not_prime_mul pp.ne_one qp.ne_one)
    rw [pow_two] at sq
    rcases pair_minFac pp qp ne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [e, h2, h1]; rw [e, h1] at sq; exact ⟨pp, qp, rfl, hp, hq, zp, zq, e ▸ aM, sq⟩
    · rw [e, h2, h1]; rw [e, h1] at sq
      exact ⟨qp, pp, mul_comm p q, hq, hp, zq, zp, e ▸ aM, sq⟩
  obtain ⟨V, hV⟩ : ∃ V, V = G'.image Nat.minFac ∪ G'.image (fun a : ℕ => a / a.minFac) := ⟨_, rfl⟩
  have Vb : (V.card : ℝ) ≤ V0 := by
    rw [hV]
    apply hv
    intro a ha
    obtain ⟨_, _, e, h1, h2, h3, h4, h5, _⟩ := info a (GC ha)
    exact ⟨h5, e, h1, h2, h3, h4⟩
  have WV : W' ⊆ V := by rw [hV]; exact subset_union_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp ha).2
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨h0, _, _, _, _, _, _, aM, sq⟩ := info a (GC ha)
    exact ⟨h0, sq.trans aM⟩
  · have inj : Set.InjOn (fun a : ℕ => (a.minFac, a / a.minFac)) G' := by
      intro a ha a' ha' e
      simp only [Prod.mk.injEq] at e
      calc a = a.minFac * (a / a.minFac) := (info a (GC ha)).2.2.1
        _ = a'.minFac * (a' / a'.minFac) := by rw [e.2, e.1]
        _ = a' := ((info a' (GC ha')).2.2.1).symm
    have sub : G'.image (fun a : ℕ => (a.minFac, a / a.minFac)) ⊆ W' ×ˢ V := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      refine mem_product.mpr ⟨mem_image_of_mem _ ha, ?_⟩
      rw [hV]; exact mem_union_right _ (mem_image_of_mem _ ha)
    have c1 := card_le_card sub
    rw [card_image_of_injOn inj, card_product] at c1
    have c2 : (G'.card : ℝ) ≤ (W'.card : ℝ) * V.card := by exact_mod_cast c1
    have : (W'.card : ℝ) * V.card ≤ W'.card * V0 :=
      mul_le_mul_of_nonneg_left Vb (Nat.cast_nonneg _)
    linarith
  · have := card_le_card WV
    have : (W'.card : ℝ) ≤ V.card := by exact_mod_cast this
    linarith
  · intro hM
    have maps : ∀ a ∈ G', a.minFac ∈ W' := fun a ha => mem_image_of_mem _ ha
    have fib : ∀ p ∈ W', (G'.filter (fun a => a.minFac = p)).card ≤ Nat.primeCounting (M / p) := by
      intro p hp
      rw [← card_primesLE]
      have pp : p.Prime := by
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
        exact (info a (GC ha)).1
      have inj : Set.InjOn (fun a => a / p) (G'.filter (fun a => a.minFac = p)) := by
        intro a ha a' ha' e
        obtain ⟨ha1, e1⟩ := mem_filter.mp ha
        obtain ⟨ha1', e1'⟩ := mem_filter.mp ha'
        simp only at e
        calc a = a.minFac * (a / a.minFac) := (info a (GC ha1)).2.2.1
          _ = a'.minFac * (a' / a'.minFac) := by rw [e1, e1', e]
          _ = a' := ((info a' (GC ha1')).2.2.1).symm
      calc (G'.filter (fun a => a.minFac = p)).card
          = ((G'.filter (fun a => a.minFac = p)).image (fun a => a / p)).card :=
            (card_image_of_injOn inj).symm
        _ ≤ (Nat.primesLE (M / p)).card := by
            apply card_le_card
            intro x hx
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
            obtain ⟨ha1, e1⟩ := mem_filter.mp ha
            obtain ⟨_, qp, _, _, _, _, _, aM, _⟩ := info a (GC ha1)
            rw [e1] at qp
            exact Nat.mem_primesLE.mpr ⟨Nat.div_le_div_right aM, qp⟩
    have total : G'.card ≤ ∑ p ∈ W', Nat.primeCounting (M / p) := by
      rw [card_eq_sum_card_fiberwise maps]; exact sum_le_sum fib
    have lM : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hp : ∀ p ∈ W', (Nat.primeCounting (M / p) : ℝ) ≤ 20 * ((M:ℝ) / p) / Real.log M := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      obtain ⟨h0, _, _, _, _, _, _, aM, sq⟩ := info a (GC ha)
      exact pi_le_part M _ hM h0.one_lt.le (sq.trans aM)
    have t1 : (G'.card : ℝ) ≤ ∑ p ∈ W', 20 * ((M:ℝ) / p) / Real.log M := by
      have : (G'.card : ℝ) ≤ ∑ p ∈ W', (Nat.primeCounting (M / p) : ℝ) := by exact_mod_cast total
      exact this.trans (sum_le_sum hp)
    rw [← sum_div, le_div_iff₀ lM, ← mul_sum] at t1
    exact t1

end Eventual708

#print axioms Eventual708.density_at

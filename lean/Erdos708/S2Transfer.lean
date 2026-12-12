import Mathlib
import Erdos708.S2Expand

/-!
# §2.3: transferring the interval lemma (6) to every nonnegative kernel

`Lemma6` is the interval lemma (6) of the manuscript, with `w_r(m) = 2^{−Ω(sp r m)}`, where
`sp r m` is the part of `m` built from primes below `r`. With the expansion (9), it transfers to
`Φ(m) = E_{plist(sp r m)} ψ` for every `ψ ≥ 0` (`lemma6_psi`), and then to the multiples of any
`e` whose prime factors are all at least `r` (`transfer`).
-/

namespace Erdos708

open Finset

noncomputable section

instance (r : ℕ) : DecidablePred (Smooth r) := fun n => by unfold Smooth; infer_instance

/-- The weight `w_r(m) = 2^{−Σ_{q<r} v_q(m)}`. -/
def wr (r m : ℕ) : ℝ := (1 / 2 : ℝ) ^ Om (sp r m)

/-- The interval lemma (6): on any `N` consecutive positive integers the `w_r`-mass is at least
the mass of the integers up to `N` that have a prime factor `≥ r`. -/
def Lemma6 : Prop :=
  ∀ r : ℕ, r.Prime → ∀ s N : ℕ,
    ∑ m ∈ (Icc 1 N).filter (fun m => ¬ Smooth r m), wr r m ≤ ∑ m ∈ Icc (s + 1) (s + N), wr r m

lemma sp_ne_zero (r m : ℕ) : sp r m ≠ 0 :=
  Y_ne_zero (fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.1 hq).1) _

lemma sp_factorization (r m q : ℕ) :
    (sp r m).factorization q = if q < r then m.factorization q else 0 := by
  unfold sp Y
  have hne : ∀ p ∈ m.primeFactors.filter (· < r), p ^ m.factorization p ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  rw [sum_congr rfl fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).factorization_pow]]
  simp only [Finsupp.single_apply]
  rw [sum_ite_eq' (m.primeFactors.filter (· < r)) q (fun x => m.factorization x)]
  by_cases hq : q ∈ m.primeFactors
  · by_cases hqr : q < r <;> simp [hq, hqr]
  · have h0 : m.factorization q = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
    simp [hq, h0]

lemma smooth_of_fact {r n : ℕ} (h : ∀ q, r ≤ q → n.factorization q = 0) : Smooth r n := by
  intro q hq
  by_contra hlt
  have := h q (not_lt.1 hlt)
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq
  exact hq this

lemma fact_of_smooth {r n : ℕ} (h : Smooth r n) {q : ℕ} (hq : r ≤ q) : n.factorization q = 0 := by
  by_contra h0
  have : q ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h0
  exact absurd (h q this) (not_lt.2 hq)

lemma smooth_sp (r m : ℕ) : Smooth r (sp r m) :=
  smooth_of_fact fun q hq => by rw [sp_factorization, if_neg (not_lt.2 hq)]

lemma dvd_sp_iff {r m D : ℕ} (hD : D ≠ 0) (hm : m ≠ 0) :
    D ∣ sp r m ↔ D ∣ m ∧ Smooth r D := by
  rw [← Nat.factorization_le_iff_dvd hD (sp_ne_zero r m), ← Nat.factorization_le_iff_dvd hD hm]
  constructor
  · intro h
    refine ⟨fun q => ?_, smooth_of_fact fun q hq => ?_⟩
    · have := h q; rw [sp_factorization] at this
      split_ifs at this
      · exact this
      · omega
    · have := h q; rw [sp_factorization, if_neg (not_lt.2 hq)] at this; omega
  · rintro ⟨h1, h2⟩ q
    rw [sp_factorization]
    split_ifs with hq
    · exact h1 q
    · rw [fact_of_smooth h2 (not_lt.1 hq)]

lemma sp_div {r m D : ℕ} (hm : m ≠ 0) (hD : D ∣ m) (hs : Smooth r D) :
    sp r m / D = sp r (m / D) := by
  have hD0 : D ≠ 0 := fun h => hm (Nat.eq_zero_of_zero_dvd (h ▸ hD))
  have hDs : D ∣ sp r m := (dvd_sp_iff hD0 hm).2 ⟨hD, hs⟩
  have h1 : sp r m / D ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (sp_ne_zero r m)) hDs)
      (Nat.pos_of_ne_zero hD0)).ne'
  refine Nat.eq_of_factorization_eq h1 (sp_ne_zero r _) fun q => ?_
  rw [Nat.factorization_div hDs, Finsupp.tsub_apply, sp_factorization, sp_factorization,
    Nat.factorization_div hD, Finsupp.tsub_apply]
  split_ifs with hq
  · rfl
  · rw [fact_of_smooth hs (not_lt.1 hq)]

/-- The smooth part ignores cofactors whose primes are all at least `r`. -/
lemma sp_div_rough {r x e : ℕ} (hx : x ≠ 0) (he : e ∣ x) (hrough : ∀ q ∈ e.primeFactors, r ≤ q) :
    sp r (x / e) = sp r x := by
  have he0 : e ≠ 0 := fun h => hx (Nat.eq_zero_of_zero_dvd (h ▸ he))
  have h1 : x / e ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) he) (Nat.pos_of_ne_zero he0)).ne'
  refine Nat.eq_of_factorization_eq (sp_ne_zero r _) (sp_ne_zero r _) fun q => ?_
  rw [sp_factorization, sp_factorization, Nat.factorization_div he, Finsupp.tsub_apply]
  split_ifs with hq
  · have : e.factorization q = 0 := by
      by_contra h0
      have hmem : q ∈ e.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h0
      exact absurd (hrough q hmem) (not_le.2 hq)
    rw [this, Nat.sub_zero]
  · rfl

lemma divisors_sp (r : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (sp r m).divisors = m.divisors.filter (Smooth r) := by
  ext D
  simp only [Nat.mem_divisors, mem_filter]
  constructor
  · rintro ⟨h, _⟩
    have hD0 : D ≠ 0 := fun h0 => sp_ne_zero r m (Nat.eq_zero_of_zero_dvd (h0 ▸ h))
    exact ⟨⟨((dvd_sp_iff hD0 hm).1 h).1, hm⟩, ((dvd_sp_iff hD0 hm).1 h).2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    have hD0 : D ≠ 0 := fun h0 => hm (Nat.eq_zero_of_zero_dvd (h0 ▸ h1))
    exact ⟨(dvd_sp_iff hD0 hm).2 ⟨h1, h2⟩, sp_ne_zero r m⟩

/-- (9) in terms of `m`. -/
lemma Phi_expand (z : ℕ → ℝ) (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) (r : ℕ) (ψ : ℝ → ℝ)
    (hψ : ∀ s, 0 ≤ ψ s) : ∃ κ : ℕ → ℝ, (∀ D, 0 ≤ κ D) ∧ ∀ m, m ≠ 0 →
      Ex (plist z (sp r m)) ψ = ∑ D ∈ m.divisors.filter (Smooth r), κ D * wr r (m / D) := by
  obtain ⟨κ, hκ, h⟩ := expand z hz r ψ hψ
  refine ⟨κ, hκ, fun m hm => ?_⟩
  rw [h _ (sp_ne_zero r m) (smooth_sp r m), divisors_sp r hm]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hD1, hD2⟩ := mem_filter.1 hD
  rw [wr, sp_div hm (Nat.dvd_of_mem_divisors hD1) hD2]

lemma dil_lower {e : ℕ} (he : 0 < e) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) (s N : ℕ) :
    ∑ m ∈ Icc (s / e + 1) (s / e + N / e), g m ≤
      ∑ x ∈ (Icc (s + 1) (s + N)).filter (e ∣ ·), g (x / e) := by
  have hinj : Set.InjOn (fun m => e * m) (Icc (s / e + 1) (s / e + N / e) : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left he h
  have hsub : (Icc (s / e + 1) (s / e + N / e)).image (fun m => e * m) ⊆
      (Icc (s + 1) (s + N)).filter (e ∣ ·) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2⟩ := mem_Icc.1 hm
    refine mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, dvd_mul_right e m⟩
    · have := Nat.lt_mul_div_succ s he
      have : e * (s / e + 1) ≤ e * m := Nat.mul_le_mul_left e h1
      omega
    · have h3 : e * m ≤ e * (s / e + N / e) := Nat.mul_le_mul_left e h2
      have h4 := Nat.mul_div_le s e
      have h5 := Nat.mul_div_le N e
      rw [mul_add] at h3
      linarith [mul_comm e (s / e), mul_comm e (N / e)]
  calc ∑ m ∈ Icc (s / e + 1) (s / e + N / e), g m
      = ∑ x ∈ (Icc (s / e + 1) (s / e + N / e)).image (fun m => e * m), g (x / e) := by
        rw [sum_image hinj]
        exact sum_congr rfl fun m _ => by rw [Nat.mul_div_cancel_left m he]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _

lemma dil_upper {e : ℕ} (he : 0 < e) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) (N : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    ∑ x ∈ (Icc 1 N).filter (fun x => e ∣ x ∧ P (x / e)), g (x / e) ≤
      ∑ m ∈ (Icc 1 (N / e)).filter P, g m := by
  have hinj : Set.InjOn (fun m => e * m) (((Icc 1 (N / e)).filter P : Finset ℕ) : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left he h
  have hsub : (Icc 1 N).filter (fun x => e ∣ x ∧ P (x / e)) ⊆
      ((Icc 1 (N / e)).filter P).image (fun m => e * m) := by
    intro x hx
    simp only [mem_filter] at hx
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨h1, h2⟩ := mem_Icc.1 hx1
    refine mem_image.2 ⟨x / e, mem_filter.2 ⟨mem_Icc.2 ⟨?_, Nat.div_le_div_right h2⟩, hx3⟩,
      Nat.mul_div_cancel' hx2⟩
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hx2) he
  calc _ ≤ ∑ x ∈ ((Icc 1 (N / e)).filter P).image (fun m => e * m), g (x / e) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _
    _ = _ := by
        rw [sum_image hinj]
        exact sum_congr rfl fun m _ => by rw [Nat.mul_div_cancel_left m he]

lemma smooth_mul {r a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : Smooth r a) (h2 : Smooth r b) :
    Smooth r (a * b) := by
  intro q hq
  rw [Nat.primeFactors_mul ha hb] at hq
  rcases mem_union.1 hq with h | h
  · exact h1 q h
  · exact h2 q h

lemma swap_div (A : Finset ℕ) (T : ℕ) (hA : ∀ m ∈ A, 1 ≤ m ∧ m ≤ T) (F : ℕ → ℕ → ℝ)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ m ∈ A, ∑ D ∈ m.divisors.filter P, F m D =
      ∑ D ∈ (Icc 1 T).filter P, ∑ m ∈ A.filter (D ∣ ·), F m D := by
  refine sum_comm' fun m D => ?_
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨hm, ⟨hD, _⟩, hP⟩
    have := hA m hm
    exact ⟨⟨hm, hD⟩, ⟨Nat.pos_of_dvd_of_pos hD (by omega),
      (Nat.le_of_dvd (by omega) hD).trans this.2⟩, hP⟩
  · rintro ⟨⟨hm, hD⟩, _, hP⟩
    have := hA m hm
    exact ⟨hm, ⟨hD, by omega⟩, hP⟩

/-- (6) for every nonnegative kernel. -/
theorem lemma6_psi (h6 : Lemma6) (z : ℕ → ℝ) (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) {r : ℕ}
    (hr : r.Prime) (ψ : ℝ → ℝ) (hψ : ∀ s, 0 ≤ ψ s) (s N : ℕ) :
    ∑ m ∈ (Icc 1 N).filter (fun m => ¬ Smooth r m), Ex (plist z (sp r m)) ψ ≤
      ∑ m ∈ Icc (s + 1) (s + N), Ex (plist z (sp r m)) ψ := by
  obtain ⟨κ, hκ, hexp⟩ := Phi_expand z hz r ψ hψ
  have hw : ∀ m, 0 ≤ wr r m := fun m => pow_nonneg (by norm_num) _
  have hA1 : ∀ m ∈ (Icc 1 N).filter (fun m => ¬ Smooth r m), 1 ≤ m ∧ m ≤ s + N := by
    intro m hm
    have := mem_Icc.1 (mem_filter.1 hm).1
    omega
  have hA2 : ∀ m ∈ Icc (s + 1) (s + N), 1 ≤ m ∧ m ≤ s + N := by
    intro m hm
    have := mem_Icc.1 hm
    omega
  have hL : ∑ m ∈ (Icc 1 N).filter (fun m => ¬ Smooth r m), Ex (plist z (sp r m)) ψ =
      ∑ m ∈ (Icc 1 N).filter (fun m => ¬ Smooth r m),
        ∑ D ∈ m.divisors.filter (Smooth r), κ D * wr r (m / D) :=
    sum_congr rfl fun m hm => hexp m (by have := hA1 m hm; omega)
  have hR : ∑ m ∈ Icc (s + 1) (s + N), Ex (plist z (sp r m)) ψ =
      ∑ m ∈ Icc (s + 1) (s + N), ∑ D ∈ m.divisors.filter (Smooth r), κ D * wr r (m / D) :=
    sum_congr rfl fun m hm => hexp m (by have := hA2 m hm; omega)
  rw [hL, hR, swap_div _ (s + N) hA1, swap_div _ (s + N) hA2]
  refine sum_le_sum fun D hD => ?_
  obtain ⟨hD1, hDs⟩ := mem_filter.1 hD
  have hDpos : 0 < D := (mem_Icc.1 hD1).1
  have hD0 : D ≠ 0 := hDpos.ne'
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hκ D)
  have hsub : ((Icc 1 N).filter (fun m => ¬ Smooth r m)).filter (D ∣ ·) ⊆
      (Icc 1 N).filter (fun x => D ∣ x ∧ ¬ Smooth r (x / D)) := by
    intro x hx
    simp only [mem_filter] at hx ⊢
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
    refine ⟨hx1, hx3, fun hs => hx2 ?_⟩
    have hx0 : x ≠ 0 := by have := (mem_Icc.1 hx1).1; omega
    have hq0 : x / D ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hx3) hDpos).ne'
    rw [← Nat.mul_div_cancel' hx3]
    exact smooth_mul hD0 hq0 hDs hs
  have s1 := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hw (i / D)
  have s2 := dil_upper hDpos (wr r) hw N (fun m => ¬ Smooth r m)
  have s3 : ∑ m ∈ (Icc 1 (N / D)).filter (fun m => ¬ Smooth r m), wr r m ≤
      ∑ m ∈ Icc (s / D + 1) (s / D + N / D), wr r m := h6 r hr (s / D) (N / D)
  have s4 := dil_lower hDpos (wr r) hw s N
  exact s1.trans (s2.trans (s3.trans s4))

/-- (6) on the multiples of `e`, for `e` whose primes are all at least `r`. -/
theorem transfer (h6 : Lemma6) (z : ℕ → ℝ) (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) {r : ℕ}
    (hr : r.Prime) (ψ : ℝ → ℝ) (hψ : ∀ s, 0 ≤ ψ s) {e : ℕ} (he : 0 < e)
    (hrough : ∀ q ∈ e.primeFactors, r ≤ q) (K M : ℕ) :
    ∑ x ∈ (Icc 1 M).filter (fun x => e ∣ x ∧ ¬ Smooth r (x / e)), Ex (plist z (sp r x)) ψ ≤
      ∑ x ∈ (Icc (K + 1) (K + M)).filter (e ∣ ·), Ex (plist z (sp r x)) ψ := by
  set Φ : ℕ → ℝ := fun m => Ex (plist z (sp r m)) ψ
  have hΦ : ∀ m, 0 ≤ Φ m := fun m => Ex_nonneg _ (plist_nonneg hz _) _ fun _ _ _ => hψ _
  have hshift : ∀ x, x ≠ 0 → e ∣ x → Φ x = Φ (x / e) := fun x hx hex => by
    simp only [Φ]; rw [sp_div_rough hx hex hrough]
  have h1 : ∑ x ∈ (Icc 1 M).filter (fun x => e ∣ x ∧ ¬ Smooth r (x / e)), Φ x =
      ∑ x ∈ (Icc 1 M).filter (fun x => e ∣ x ∧ ¬ Smooth r (x / e)), Φ (x / e) :=
    sum_congr rfl fun x hx => by
      simp only [mem_filter] at hx
      obtain ⟨hx1, hx2, _⟩ := hx
      exact hshift x (by have := (mem_Icc.1 hx1).1; omega) hx2
  have h2 : ∑ x ∈ (Icc (K + 1) (K + M)).filter (e ∣ ·), Φ x =
      ∑ x ∈ (Icc (K + 1) (K + M)).filter (e ∣ ·), Φ (x / e) :=
    sum_congr rfl fun x hx => by
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      exact hshift x (by have := (mem_Icc.1 hx1).1; omega) hx2
  show ∑ x ∈ _, Φ x ≤ ∑ x ∈ _, Φ x
  rw [h1, h2]
  calc _ ≤ ∑ m ∈ (Icc 1 (M / e)).filter (fun m => ¬ Smooth r m), Φ m :=
        dil_upper he Φ hΦ M _
    _ ≤ ∑ m ∈ Icc (K / e + 1) (K / e + M / e), Φ m := lemma6_psi h6 z hz hr ψ hψ _ _
    _ ≤ _ := dil_lower he Φ hΦ K M

end

end Erdos708

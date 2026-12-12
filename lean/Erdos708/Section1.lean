import Mathlib
import Erdos708.LP
import Erdos708.S1Lemmas

/-!
# §1: from the weighted comparison (★) to distinct integers

(★) is the sum of the manuscript's (1) and the pointwise gap (2) over the target interval:

  Σ_{b∈I} f(L b) ≥ Σ_{a=1}^{M} (L a − 2)₊ + ½ Σ_{b∈I} min(1, f(L b))

for every price vector z ∈ [0,1] on the primes up to M. Given (★), every A ⊆ [1, M] of size n
divides the product of at most 2n distinct integers of any interval of length M.
-/

namespace Erdos708

open Finset

noncomputable section

/-- `f t = (t − 1)₊`. -/
def fp (t : ℝ) : ℝ := max (t - 1) 0

/-- `L_z(x) = Σ_{q ≤ M prime} z_q v_q(x)`. -/
def Lz (M : ℕ) (z : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ q ∈ (range (M + 1)).filter Nat.Prime, z q * (x.factorization q : ℝ)

/-- The interface (★) between §1 and the rest of the proof. -/
def Star (M K : ℕ) : Prop :=
  ∀ z : ℕ → ℝ, (∀ q, 0 ≤ z q ∧ z q ≤ 1) →
    ∑ a ∈ Icc 1 M, max (Lz M z a - 2) 0 +
        (1 / 2) * ∑ b ∈ Icc (K + 1) (K + M), min 1 (fp (Lz M z b))
      ≤ ∑ b ∈ Icc (K + 1) (K + M), fp (Lz M z b)

lemma fp_mono {s t : ℝ} (h : s ≤ t) : fp s ≤ fp t := by
  unfold fp; exact max_le_max (by linarith) le_rfl

lemma fp_nonneg (t : ℝ) : 0 ≤ fp t := le_max_right _ _

lemma prod_dvd_interval (A : Finset ℕ) (M K : ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    (∏ a ∈ A, a) ∣ ∏ b ∈ Icc (K + 1) (K + M), b := by
  have h1 : (∏ a ∈ A, a) ∣ ∏ b ∈ Ico 1 (M + 1), b :=
    prod_dvd_prod_of_subset A _ id (fun a ha => by
      have := hA a ha; simp only [mem_Ico]; omega)
  rw [prod_Ico_id_eq_factorial] at h1
  have h2 : ∏ b ∈ Icc (K + 1) (K + M), b = (K + 1).ascFactorial M := by
    rw [Nat.ascFactorial_eq_prod_range, ← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range,
      show K + M + 1 - (K + 1) = M by omega]
  rw [h2]
  exact h1.trans (Nat.factorial_dvd_ascFactorial _ _)

lemma sum_fact_le_of_dvd {S T : Finset ℕ} (hS : ∀ a ∈ S, a ≠ 0) (hT : ∀ b ∈ T, b ≠ 0)
    (h : (∏ a ∈ S, a) ∣ ∏ b ∈ T, b) (p : ℕ) :
    ∑ a ∈ S, a.factorization p ≤ ∑ b ∈ T, b.factorization p := by
  have h1 := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.2 hS) (prod_ne_zero_iff.2 hT)).2 h p
  rwa [Nat.factorization_prod hS, Nat.factorization_prod hT, Finsupp.coe_finsetSum,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_apply] at h1

lemma dvd_of_sum_fact_le {S T : Finset ℕ} (hS : ∀ a ∈ S, a ≠ 0) (hT : ∀ b ∈ T, b ≠ 0)
    (h : ∀ p, p.Prime → ∑ a ∈ S, a.factorization p ≤ ∑ b ∈ T, b.factorization p) :
    (∏ a ∈ S, a) ∣ ∏ b ∈ T, b := by
  refine (Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.2 hS)
    (prod_ne_zero_iff.2 hT)).1 fun p hp => ?_
  rw [Nat.factorization_prod hS, Nat.factorization_prod hT, Finsupp.coe_finsetSum,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
  exact h p hp

/-- The charge of one match is at most `h = min(1 − z, f(X))` (manuscript, after (5)). -/
lemma charge_le (z X Lb La : ℝ) (hz1 : z ≤ 1) (hLb : X ≤ Lb) (hLa : La = X + z) :
    (1 - z) + max (1 - Lb) 0 - max (2 - La) 0 ≤ min (1 - z) (fp X) := by
  unfold fp
  rw [hLa]
  refine le_min ?_ ?_
  · simp only [max_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith

theorem sec1 (M K : ℕ) (hstar : Star M K) (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    ∃ B ⊆ Icc (K + 1) (K + M), B.card ≤ 2 * A.card ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  set I := Icc (K + 1) (K + M) with hIdef
  have hIpos : ∀ b ∈ I, b ≠ 0 := fun b hb => by simp only [hIdef, mem_Icc] at hb; omega
  have hApos : ∀ a ∈ A, a ≠ 0 := fun a ha => by have := hA a ha; omega
  obtain ⟨Mt, hMt, hinj1, hinj2, hmax⟩ := exists_max_matching A M hA
  let mm : ℕ × ℕ → ℕ := fun e => e.2 / e.1
  have hmm : ∀ e ∈ Mt, e.2 = e.1 * mm e := fun e he =>
    (Nat.mul_div_cancel' (hMt e he).2.2).symm
  have he2 : ∀ e ∈ Mt, 1 ≤ e.2 ∧ e.2 ≤ M := fun e he => hA _ (hMt e he).2.1
  have hmmpos : ∀ e ∈ Mt, 0 < mm e ∧ mm e * e.1 ≤ M := by
    intro e he
    have h1 := hmm e he
    have h2 := he2 e he
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, ?_⟩
    · rw [h0, mul_zero] at h1; omega
    · rw [mul_comm, ← h1]; exact h2.2
  have he1le : ∀ e ∈ Mt, e.1 ≤ M := fun e he =>
    (Nat.le_of_dvd (by have := he2 e he; omega) (hMt e he).2.2).trans (he2 e he).2
  obtain ⟨E, hE, hEdisj, hEsum⟩ :=
    reservations K M Mt mm (fun e he => (hMt e he).1) hinj1 hmmpos
  have hEne : ∀ e ∈ Mt, (E e).Nonempty := fun e he =>
    card_pos.1 (by have := (hE e he).2.2.1; omega)
  let u : ℕ × ℕ → ℕ := fun e => if h : e ∈ Mt then (E e).min' (hEne e h) else 0
  have hu : ∀ e ∈ Mt, u e ∈ E e := fun e he => by
    simp only [u, dif_pos he]; exact min'_mem _ _
  have huI : ∀ e ∈ Mt, u e ∈ I := fun e he => (hE e he).1 (hu e he)
  have hudvd : ∀ e ∈ Mt, mm e ∣ u e := fun e he => (hE e he).2.1 _ (hu e he)
  -- index type of matches
  let κ := {e // e ∈ Mt}
  have huinj : Set.InjOn (fun e : κ => u e.1) (univ : Finset κ) := by
    intro e _ e' _ h
    by_contra hne
    have hne' : e.1 ≠ e'.1 := fun h' => hne (Subtype.ext h')
    exact disjoint_left.1 (hEdisj e.1 e.2 e'.1 e'.2 hne') (hu e.1 e.2)
      (by simp only at h; rw [h]; exact hu e'.1 e'.2)
  set U := (univ : Finset κ).image (fun e => u e.1) with hUdef
  have hUcard : U.card = Fintype.card κ := by
    rw [hUdef, card_image_of_injOn huinj, card_univ]
  have hUI : U ⊆ I := fun b hb => by
    obtain ⟨e, _, rfl⟩ := mem_image.1 hb; exact huI e.1 e.2
  set J := I \ U with hJdef
  let ι := {b // b ∈ J}
  let V : κ → ι → ℕ := fun e b => b.1.factorization e.1.1
  let r : κ → ℤ := fun e =>
    ∑ a ∈ A, (a.factorization e.1.1 : ℤ) - ∑ b ∈ U, (b.factorization e.1.1 : ℤ)
  have hAI : ∀ p, ∑ a ∈ A, a.factorization p ≤ ∑ b ∈ I, b.factorization p :=
    sum_fact_le_of_dvd hApos hIpos (prod_dvd_interval A M K hA)
  have hsplitI : ∀ p, ∑ b ∈ J, b.factorization p + ∑ b ∈ U, b.factorization p =
      ∑ b ∈ I, b.factorization p := fun p => sum_sdiff hUI
  have hfeas : ∀ e, r e ≤ ∑ b, (V e b : ℤ) := by
    intro e
    have h1 := hAI e.1.1
    have h2 := hsplitI e.1.1
    have h3 : ∑ b : ι, (V e b : ℤ) = ∑ b ∈ J, (b.factorization e.1.1 : ℤ) :=
      sum_coe_sort J (fun b => (b.factorization e.1.1 : ℤ))
    rw [h3]
    simp only [r]
    have : ((∑ a ∈ A, a.factorization e.1.1 : ℕ) : ℤ) ≤
        ((∑ b ∈ J, b.factorization e.1.1 : ℕ) : ℤ) + ((∑ b ∈ U, b.factorization e.1.1 : ℕ) : ℤ) := by
      exact_mod_cast (h2 ▸ h1)
    push_cast at this
    linarith
  obtain ⟨z, Y, hz, hY, hcard⟩ := lp_round V r hfeas
  set Yn : Finset ℕ := Y.image Subtype.val with hYndef
  have hYnJ : Yn ⊆ J := fun b hb => by
    obtain ⟨c, _, rfl⟩ := mem_image.1 hb; exact c.2
  have hdisjUY : Disjoint U Yn :=
    disjoint_of_subset_right hYnJ (by rw [hJdef]; exact disjoint_sdiff)
  have hYncard : Yn.card = Y.card := card_image_of_injective _ Subtype.val_injective
  have hBI : U ∪ Yn ⊆ I := union_subset hUI (hYnJ.trans sdiff_subset)
  refine ⟨U ∪ Yn, hBI, ?_, ?_⟩
  · ---------------------------------------------------------------- cardinality
    let zz : ℕ → ℝ := fun q => ∑ e : κ, if e.1.1 = q then z e else 0
    have hzz : ∀ q, 0 ≤ zz q ∧ zz q ≤ 1 := by
      intro q
      by_cases hq : ∃ e : κ, e.1.1 = q
      · obtain ⟨e0, he0⟩ := hq
        have : zz q = z e0 := by
          simp only [zz]
          rw [sum_eq_single e0]
          · simp [he0]
          · intro e _ hne
            have : e.1.1 ≠ q := by
              intro h
              exact hne (Subtype.ext (hinj1 _ e.2 _ e0.2 (h.trans he0.symm)))
            simp [this]
          · simp
        rw [this]; exact hz e0
      · push Not at hq
        have : zz q = 0 := by
          simp only [zz]; exact sum_eq_zero fun e _ => by simp [hq e]
        rw [this]; exact ⟨le_rfl, zero_le_one⟩
    let Λ : ℕ → ℝ := fun x => ∑ e : κ, z e * (x.factorization e.1.1 : ℝ)
    have hLz : ∀ x, Lz M zz x = Λ x := by
      intro x
      simp only [Lz, zz, Λ, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_ite_eq, if_pos]
      simp only [mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le (he1le _ e.2), (hMt _ e.2).1⟩
    have hst := hstar zz hzz
    simp only [hLz] at hst
    -- monotonicity of Λ under divisibility
    have hΛmono : ∀ x y, x ∣ y → y ≠ 0 → Λ x ≤ Λ y := by
      intro x y hxy hy
      have hx : x ≠ 0 := fun h => hy (Nat.eq_zero_of_zero_dvd (h ▸ hxy))
      have hle := (Nat.factorization_le_iff_dvd hx hy).2 hxy
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hle e.1.1)
        (hz e).1
    -- Λ(a_e) = Λ(m_e) + z_e
    have hΛe2 : ∀ e : κ, Λ e.1.2 = Λ (mm e.1) + z e := by
      intro e
      have hp := (hMt _ e.2).1
      have hm0 : mm e.1 ≠ 0 := (hmmpos _ e.2).1.ne'
      rw [hmm _ e.2]
      simp only [Λ]
      rw [Nat.factorization_mul hp.ne_zero hm0]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, mul_add, sum_add_distrib]
      rw [add_comm]
      congr 1
      rw [hp.factorization, sum_eq_single e]
      · simp
      · intro e' _ hne
        have : e.1.1 ≠ e'.1.1 := fun h =>
          hne (Subtype.ext (hinj1 _ e'.2 _ e.2 h.symm))
        simp [this]
      · simp
    -- LP inequality in terms of Λ
    have hcard' : (Y.card : ℝ) ≤ ∑ e, z e * (r e : ℝ) - ∑ b ∈ J, fp (Λ b) + ∑ e, (1 - z e) := by
      have : ∑ b : ι, max (∑ e, z e * (V e b : ℝ) - 1) 0 = ∑ b ∈ J, fp (Λ b) :=
        sum_coe_sort J (fun b => fp (Λ b))
      rw [← this]; exact hcard
    have hr : ∑ e, z e * (r e : ℝ) = ∑ a ∈ A, Λ a - ∑ b ∈ U, Λ b := by
      simp only [r, Λ, Int.cast_sub, Int.cast_sum, Int.cast_natCast, mul_sub, sum_sub_distrib,
        mul_sum]
      rw [sum_comm (s := (univ : Finset κ)) (t := A),
        sum_comm (s := (univ : Finset κ)) (t := U)]
    have hJsum : ∑ b ∈ J, fp (Λ b) + ∑ b ∈ U, fp (Λ b) = ∑ b ∈ I, fp (Λ b) := sum_sdiff hUI
    have hsrc : ∑ a ∈ A, max (Λ a - 2) 0 ≤ ∑ a ∈ Icc 1 M, max (Λ a - 2) 0 :=
      sum_le_sum_of_subset_of_nonneg (fun a ha => by
        have := hA a ha; simp only [mem_Icc]; omega) fun _ _ _ => le_max_right _ _
    have hAterm : ∑ a ∈ A, Λ a - ∑ a ∈ A, max (Λ a - 2) 0 = 2 * A.card - ∑ a ∈ A, max (2 - Λ a) 0 := by
      rw [← sum_sub_distrib]
      have : ∀ a ∈ A, Λ a - max (Λ a - 2) 0 = 2 - max (2 - Λ a) 0 := fun a _ => by
        simp only [max_def]; split_ifs <;> linarith
      rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring
    have hmatchA : ∑ e : κ, max (2 - Λ e.1.2) 0 ≤ ∑ a ∈ A, max (2 - Λ a) 0 := by
      have hinj : Set.InjOn (fun e : κ => e.1.2) (univ : Finset κ) := fun e _ e' _ h =>
        Subtype.ext (hinj2 _ e.2 _ e'.2 h)
      rw [← sum_image (f := fun a => max (2 - Λ a) 0) hinj]
      exact sum_le_sum_of_subset_of_nonneg (fun a ha => by
        obtain ⟨e, _, rfl⟩ := mem_image.1 ha; exact (hMt _ e.2).2.1)
        fun _ _ _ => le_max_right _ _
    have hUsum : ∀ g : ℕ → ℝ, ∑ b ∈ U, g b = ∑ e : κ, g (u e.1) := fun g => by
      rw [hUdef, sum_image huinj]
    have hUterm : ∑ b ∈ U, fp (Λ b) - ∑ b ∈ U, Λ b + (Fintype.card κ : ℝ) =
        ∑ e : κ, max (1 - Λ (u e.1)) 0 := by
      rw [hUsum, hUsum, ← sum_sub_distrib]
      have : (Fintype.card κ : ℝ) = ∑ _e : κ, (1 : ℝ) := by simp
      rw [this, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      unfold fp; simp only [max_def]; split_ifs <;> linarith
    -- charges
    let h : κ → ℝ := fun e => min (1 - z e) (fp (Λ (mm e.1)))
    have hh0 : ∀ e, 0 ≤ h e := fun e => le_min (by linarith [(hz e).2]) (fp_nonneg _)
    have hh1 : ∀ e, h e ≤ 1 := fun e => (min_le_left _ _).trans (by linarith [(hz e).1])
    have hΛu : ∀ e : κ, Λ (mm e.1) ≤ Λ (u e.1) := fun e =>
      hΛmono _ _ (hudvd _ e.2) (hIpos _ (huI _ e.2))
    have hc : ∑ e, (1 - z e) + ∑ e : κ, max (1 - Λ (u e.1)) 0 - ∑ e : κ, max (2 - Λ e.1.2) 0
        ≤ ∑ e, h e := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_le_sum fun e _ =>
        charge_le (z e) (Λ (mm e.1)) (Λ (u e.1)) (Λ e.1.2) (hz e).2 (hΛu e) (hΛe2 e)
    -- each reserved site pays at least h
    have hEh : ∀ e : κ, ((E e.1).card : ℝ) * h e ≤ ∑ b ∈ E e.1, min 1 (fp (Λ b)) := by
      intro e
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun b hb => ?_
      have hb0 : b ≠ 0 := hIpos _ ((hE _ e.2).1 hb)
      have hmono := fp_mono (hΛmono _ _ ((hE _ e.2).2.1 b hb) hb0)
      exact le_min ((min_le_left _ _).trans (by linarith [(hz e).1]))
        ((min_le_right _ _).trans hmono)
    have hIsum : ∑ e : κ, ∑ b ∈ E e.1, min 1 (fp (Λ b)) ≤ ∑ b ∈ I, min 1 (fp (Λ b)) := by
      have hpd : ((univ : Finset κ) : Set κ).PairwiseDisjoint (fun e : κ => E e.1) :=
        fun e _ e' _ hne => hEdisj _ e.2 _ e'.2 (fun h' => hne (Subtype.ext h'))
      rw [← sum_biUnion hpd]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => le_min zero_le_one (fp_nonneg _)
      intro b hb
      obtain ⟨e, _, hbe⟩ := mem_biUnion.1 hb
      exact (hE _ e.2).1 hbe
    have hcardh : 2 * ∑ e, h e - 1 ≤ ∑ e, ((E e.1).card : ℝ) * h e := by
      have hsumE : (∑ e : κ, ((E e.1).card : ℝ)) + 1 = 2 * Fintype.card κ ∨ Fintype.card κ = 0 := by
        rcases hEsum with h0 | h0
        · right; simp [κ, h0]
        · left
          have : ∑ e : κ, (E e.1).card = ∑ e ∈ Mt, (E e).card :=
            sum_coe_sort Mt (fun e => (E e).card)
          rw [Fintype.card_coe]
          exact_mod_cast (this ▸ h0)
      have hle : ∑ e : κ, (2 - ((E e.1).card : ℝ)) * h e ≤ ∑ e : κ, (2 - ((E e.1).card : ℝ)) :=
        sum_le_sum fun e _ => by
          have h2 : ((E e.1).card : ℝ) ≤ 2 := by exact_mod_cast (hE _ e.2).2.2.2
          nlinarith [hh1 e, hh0 e]
      have hexp : ∑ e : κ, (2 - ((E e.1).card : ℝ)) * h e =
          2 * ∑ e, h e - ∑ e, ((E e.1).card : ℝ) * h e := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun e _ => by ring
      have hexp2 : ∑ e : κ, (2 - ((E e.1).card : ℝ)) =
          2 * Fintype.card κ - ∑ e : κ, ((E e.1).card : ℝ) := by
        rw [sum_sub_distrib]; simp [mul_comm]
      rcases hsumE with hs | hs
      · linarith
      · have hemp : IsEmpty κ := Fintype.card_eq_zero_iff.1 hs
        simp
    -- assemble
    have hBcard : ((U ∪ Yn).card : ℝ) ≤ Fintype.card κ + Y.card := by
      have := card_union_le U Yn
      rw [hUcard, hYncard] at this
      exact_mod_cast this
    have hreal : ((U ∪ Yn).card : ℝ) ≤ 2 * A.card + 1 / 2 := by
      linarith [hst, hcard', hr, hJsum, hsrc, hAterm, hmatchA, hUterm, hc, hIsum, hcardh,
        sum_le_sum fun e (_ : e ∈ (univ : Finset κ)) => hEh e]
    have : (U ∪ Yn).card < 2 * A.card + 1 := by
      have : ((U ∪ Yn).card : ℝ) < 2 * A.card + 1 := by linarith
      exact_mod_cast this
    omega
  · ---------------------------------------------------------------- divisibility
    apply dvd_of_sum_fact_le hApos (fun b hb => hIpos b (hBI hb))
    intro q hq
    rw [sum_union hdisjUY]
    by_cases hqm : ∃ e : κ, e.1.1 = q
    · obtain ⟨e, rfl⟩ := hqm
      have h1 := hY e
      have h2 : ∑ b ∈ Y, (V e b : ℤ) = ∑ b ∈ Yn, (b.factorization e.1.1 : ℤ) := by
        rw [hYndef, sum_image (fun x _ y _ hxy => Subtype.val_injective hxy)]
      rw [h2] at h1
      simp only [r] at h1
      have : ((∑ a ∈ A, a.factorization e.1.1 : ℕ) : ℤ) ≤
          ((∑ b ∈ U, b.factorization e.1.1 : ℕ) : ℤ) + ((∑ b ∈ Yn, b.factorization e.1.1 : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    · push Not at hqm
      have hinj : Set.InjOn (fun e : κ => e.1.2) (univ : Finset κ) := fun e _ e' _ h =>
        Subtype.ext (hinj2 _ e.2 _ e'.2 h)
      have hA0 : ∑ a ∈ A, a.factorization q = ∑ e : κ, (mm e.1).factorization q := by
        have hsub : (univ : Finset κ).image (fun e => e.1.2) ⊆ A := fun a ha => by
          obtain ⟨e, _, rfl⟩ := mem_image.1 ha; exact (hMt _ e.2).2.1
        rw [← sum_subset hsub fun a ha hna => ?_, sum_image hinj]
        · refine sum_congr rfl fun e _ => ?_
          have hp := (hMt _ e.2).1
          rw [hmm _ e.2, Nat.factorization_mul hp.ne_zero (hmmpos _ e.2).1.ne',
            Finsupp.coe_add, Pi.add_apply, hp.factorization,
            Finsupp.single_apply, if_neg (hqm e), zero_add]
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro hqa
          rcases hmax a ha q hq hqa with ⟨e, he, heq⟩ | ⟨e, he, heq⟩
          · exact hqm ⟨e, he⟩ heq
          · exact hna (mem_image.2 ⟨⟨e, he⟩, mem_univ _, heq⟩)
      have hU : ∑ e : κ, (mm e.1).factorization q ≤ ∑ b ∈ U, b.factorization q := by
        rw [hUdef, sum_image huinj]
        exact sum_le_sum fun e _ =>
          (Nat.factorization_le_iff_dvd (hmmpos _ e.2).1.ne' (hIpos _ (huI _ e.2))).2
            (hudvd _ e.2) q
      omega

end

end Erdos708

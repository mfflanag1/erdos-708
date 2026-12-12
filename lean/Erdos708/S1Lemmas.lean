import Mathlib

/-!
# Combinatorial lemmas for §1: prime counting, multiples in an interval, matching, reservations
-/

namespace Erdos708

open Finset

/-- A set of primes, all at most `q`, has at most `(q + 1) / 2` elements. -/
lemma two_mul_card_primes_le {Q : Finset ℕ} {q : ℕ} (hQ : ∀ p ∈ Q, p.Prime ∧ p ≤ q)
    (hq : 1 ≤ q) : 2 * Q.card ≤ q + 1 := by
  have hinj : Set.InjOn (fun p => (p - 1) / 2) Q := by
    intro p hp p' hp' h
    simp only at h
    have h1 := (hQ p hp).1.eq_two_or_odd
    have h2 := (hQ p' hp').1.eq_two_or_odd
    have h3 := (hQ p hp).1.two_le
    have h4 := (hQ p' hp').1.two_le
    omega
  have hsub : Q.image (fun p => (p - 1) / 2) ⊆ range ((q - 1) / 2 + 1) := by
    intro y hy
    simp only [mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    simp only [mem_range]
    have := (hQ p hp).2
    omega
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  omega

/-- An interval of `M` consecutive positive integers contains at least `M / m` multiples of `m`. -/
lemma card_multiples_ge (K M m : ℕ) (hm : 0 < m) :
    M / m ≤ ((Icc (K + 1) (K + M)).filter (fun b => m ∣ b)).card := by
  have hmap : (Icc 1 (M / m)).image (fun j => m * (K / m + j)) ⊆
      (Icc (K + 1) (K + M)).filter (fun b => m ∣ b) := by
    intro b hb
    simp only [mem_image, mem_Icc] at hb
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hb
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · have h1 := Nat.lt_mul_div_succ K hm
      have h2 : m * (K / m + 1) ≤ m * (K / m + j) := Nat.mul_le_mul_left _ (by omega)
      omega
    · have h1 : m * (K / m) ≤ K := Nat.mul_div_le K m
      have h2 : m * (M / m) ≤ M := Nat.mul_div_le M m
      have h3 : m * j ≤ m * (M / m) := Nat.mul_le_mul_left _ hj2
      rw [Nat.mul_add]
      omega
  have hinj : Set.InjOn (fun j => m * (K / m + j)) (Icc 1 (M / m)) := by
    intro j _ j' _ h
    simp only at h
    have := Nat.eq_of_mul_eq_mul_left hm h
    omega
  have := card_le_card hmap
  rwa [card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at this

/-- A maximum (hence maximal) matching between inputs and primes dividing them. -/
lemma exists_max_matching (A : Finset ℕ) (M : ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    ∃ Mt : Finset (ℕ × ℕ),
      (∀ e ∈ Mt, e.1.Prime ∧ e.2 ∈ A ∧ e.1 ∣ e.2) ∧
      (∀ e ∈ Mt, ∀ e' ∈ Mt, e.1 = e'.1 → e = e') ∧
      (∀ e ∈ Mt, ∀ e' ∈ Mt, e.2 = e'.2 → e = e') ∧
      (∀ a ∈ A, ∀ q, q.Prime → q ∣ a → (∃ e ∈ Mt, e.1 = q) ∨ (∃ e ∈ Mt, e.2 = a)) := by
  classical
  let Pairs := ((range (M + 1)) ×ˢ A).filter (fun e : ℕ × ℕ => e.1.Prime ∧ e.1 ∣ e.2)
  let isM : Finset (ℕ × ℕ) → Prop := fun T =>
    (∀ e ∈ T, ∀ e' ∈ T, e.1 = e'.1 → e = e') ∧ (∀ e ∈ T, ∀ e' ∈ T, e.2 = e'.2 → e = e')
  let Cands := Pairs.powerset.filter isM
  have hne : Cands.Nonempty := ⟨∅, by simp [Cands, isM]⟩
  obtain ⟨Mt, hMt, hmax⟩ := Cands.exists_max_image card hne
  simp only [Cands, mem_filter, mem_powerset] at hMt
  obtain ⟨hsub, hi1, hi2⟩ := hMt
  refine ⟨Mt, fun e he => ?_, hi1, hi2, ?_⟩
  · have := hsub he
    simp only [Pairs, mem_filter, mem_product] at this
    exact ⟨this.2.1, this.1.2, this.2.2⟩
  · intro a ha q hq hqa
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hnot : (q, a) ∉ Mt := fun h => h1 _ h rfl
    have hmem : insert (q, a) Mt ∈ Cands := by
      simp only [Cands, mem_filter, mem_powerset]
      refine ⟨insert_subset ?_ hsub, ?_, ?_⟩
      · simp only [Pairs, mem_filter, mem_product, mem_range]
        have := (hA a ha)
        exact ⟨⟨by have := Nat.le_of_dvd (by omega) hqa; omega, ha⟩, hq, hqa⟩
      · intro e he e' he' h
        rcases mem_insert.1 he with he | he <;> rcases mem_insert.1 he' with he' | he'
        · rw [he, he']
        · rw [he] at h; exact absurd h.symm (h1 e' he')
        · rw [he'] at h; exact absurd h (h1 e he)
        · exact hi1 e he e' he' h
      · intro e he e' he' h
        rcases mem_insert.1 he with he | he <;> rcases mem_insert.1 he' with he' | he'
        · rw [he, he']
        · rw [he] at h; exact absurd h.symm (h2 e' he')
        · rw [he'] at h; exact absurd h (h2 e he)
        · exact hi2 e he e' he' h
    have := hmax _ hmem
    rw [card_insert_of_notMem hnot] at this
    omega

/-- Disjoint reserved sites: one multiple of the cofactor for the smallest matched prime,
two for every other, all in the interval. -/
lemma reservations (K M : ℕ) (Mt : Finset (ℕ × ℕ)) (mm : ℕ × ℕ → ℕ)
    (hprime : ∀ e ∈ Mt, e.1.Prime)
    (hinj : ∀ e ∈ Mt, ∀ e' ∈ Mt, e.1 = e'.1 → e = e')
    (hm : ∀ e ∈ Mt, 0 < mm e ∧ mm e * e.1 ≤ M) :
    ∃ E : ℕ × ℕ → Finset ℕ,
      (∀ e ∈ Mt, E e ⊆ Icc (K + 1) (K + M) ∧ (∀ b ∈ E e, mm e ∣ b) ∧
        1 ≤ (E e).card ∧ (E e).card ≤ 2) ∧
      (∀ e ∈ Mt, ∀ e' ∈ Mt, e ≠ e' → Disjoint (E e) (E e')) ∧
      (Mt = ∅ ∨ ∑ e ∈ Mt, (E e).card + 1 = 2 * Mt.card) := by
  classical
  suffices H : ∀ S ⊆ Mt, ∃ E : ℕ × ℕ → Finset ℕ,
      (∀ e ∈ S, E e ⊆ Icc (K + 1) (K + M) ∧ (∀ b ∈ E e, mm e ∣ b) ∧
        1 ≤ (E e).card ∧ (E e).card ≤ 2) ∧
      (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Disjoint (E e) (E e')) ∧
      (S = ∅ ∨ ∑ e ∈ S, (E e).card + 1 = 2 * S.card) from H Mt subset_rfl
  intro S
  induction S using Finset.induction_on_max_value (α := ℕ) (ι := ℕ × ℕ) (f := Prod.fst) with
  | empty => intro _; exact ⟨fun _ => ∅, by simp, by simp, Or.inl rfl⟩
  | insert a S haS hmaxa ih =>
    intro hsub
    obtain ⟨E, hE, hEd, hEs⟩ := ih ((subset_insert a S).trans hsub)
    have haM : a ∈ Mt := hsub (mem_insert_self a S)
    set used := S.biUnion E with hused
    set mult := (Icc (K + 1) (K + M)).filter (fun b => mm a ∣ b) with hmult
    set avail := mult \ used with havail
    have hpa : a.1 ≤ mult.card := by
      have h1 : M / mm a ≤ mult.card := card_multiples_ge K M (mm a) (hm a haM).1
      have h2 : a.1 ≤ M / mm a := (Nat.le_div_iff_mul_le (hm a haM).1).2
        (by rw [mul_comm]; exact (hm a haM).2)
      omega
    have hprimes : 2 * (S.card + 1) ≤ a.1 + 1 := by
      have hQ := two_mul_card_primes_le (Q := (insert a S).image Prod.fst) (q := a.1)
        (fun p hp => by
          simp only [mem_image] at hp
          obtain ⟨e, he, rfl⟩ := hp
          refine ⟨hprime e (hsub he), ?_⟩
          rcases mem_insert.1 he with he | he
          · rw [he]
          · exact hmaxa e he)
        (hprime a haM).one_lt.le
      rwa [card_image_of_injOn (fun e he e' he' h => hinj e (hsub he) e' (hsub he') h),
        card_insert_of_notMem haS] at hQ
    have hused_card : used.card + 1 ≤ 2 * S.card ∨ S = ∅ := by
      rcases hEs with h | h
      · exact Or.inr h
      · left
        have : used.card ≤ ∑ e ∈ S, (E e).card := card_biUnion_le
        omega
    have hneed : (if S = ∅ then 1 else 2) ≤ avail.card := by
      have hsd : mult.card - used.card ≤ avail.card := le_card_sdiff used mult
      split_ifs with hS
      · have hu0 : used.card = 0 := by simp [hused, hS]
        have := (hprime a haM).two_le
        omega
      · rcases hused_card with h | h
        · omega
        · exact absurd h hS
    obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hneed
    have htmult : t ⊆ mult := ht.trans sdiff_subset
    have htused : Disjoint t used := disjoint_of_subset_left ht sdiff_disjoint
    have hEq : ∀ x ∈ S, Function.update E a t x = E x := fun x hx =>
      Function.update_of_ne (by rintro rfl; exact haS hx) _ _
    refine ⟨Function.update E a t, ?_, ?_, ?_⟩
    · intro e he
      by_cases hea : e = a
      · rw [hea, Function.update_self]
        refine ⟨htmult.trans (filter_subset _ _), fun b hb => ?_, ?_, ?_⟩
        · have := htmult hb
          simp only [hmult, mem_filter] at this
          exact this.2
        · rw [htc]; split_ifs <;> omega
        · rw [htc]; split_ifs <;> omega
      · have heS : e ∈ S := (mem_insert.1 he).resolve_left hea
        rw [hEq e heS]
        exact hE e heS
    · intro e he e' he' hee'
      have hdisj_new : ∀ x ∈ S, Disjoint t (E x) := fun x hx =>
        disjoint_of_subset_right (subset_biUnion_of_mem E hx) htused
      by_cases hea : e = a <;> by_cases hea' : e' = a
      · exact absurd (hea.trans hea'.symm) hee'
      · have he'S : e' ∈ S := (mem_insert.1 he').resolve_left hea'
        rw [hea, Function.update_self, hEq e' he'S]
        exact hdisj_new e' he'S
      · have heS : e ∈ S := (mem_insert.1 he).resolve_left hea
        rw [hea', Function.update_self, hEq e heS]
        exact (hdisj_new e heS).symm
      · have heS : e ∈ S := (mem_insert.1 he).resolve_left hea
        have he'S : e' ∈ S := (mem_insert.1 he').resolve_left hea'
        rw [hEq e heS, hEq e' he'S]
        exact hEd e heS e' he'S hee'
    · right
      rw [sum_insert haS, Function.update_self, card_insert_of_notMem haS]
      have hsum : ∑ x ∈ S, (Function.update E a t x).card = ∑ x ∈ S, (E x).card :=
        sum_congr rfl fun x hx => by
          rw [Function.update_of_ne (by rintro rfl; exact haS hx)]
      rw [hsum, htc]
      split_ifs with hS
      · subst hS; simp
      · rcases hEs with h | h
        · exact absurd h hS
        · omega

end Erdos708

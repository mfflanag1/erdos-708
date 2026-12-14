import SharpWideRows

/-!
# Long intervals: the grouping lemma (manuscript Section 2, "Grouping")

Each pair row `a = p a * q a * r a` carries two prime *occurrences*, indexed by `(a,false)`
(label `p a`) and `(a,true)` (label `q a`). A configuration is a set `U` of used occurrences
with a site map whose fibres are the groups. Its score is `U.card - (U.image site).card`.

* `group_budget` : groups, then one block per unused occurrence with the cofactors attached.
* `truncate` : the score can be lowered to any smaller value keeping all groups of size ≥ 2.
* `group_saving` : a configuration of score at least `h`, with `2h ≤ #rows`, saves `h` sites.
-/

namespace Sharp708
open Finset Erdos708.IntegralBound

/-- The prime label of an occurrence. -/
def lab (p q : ℕ → ℕ) (o : ℕ × Bool) : ℕ := if o.2 then q o.1 else p o.1

theorem attach {α β : Type*} (f : α → ℕ) (g : β → ℕ) (P : ℕ → Prop) :
    ∀ (L2 : List β) (L1 : List α), L2.length ≤ L1.length →
      (∀ o ∈ L1, ∀ a ∈ L2, P (f o * g a)) → (∀ o ∈ L1, P (f o)) →
      ∃ B : List ℕ, (∀ d ∈ B, P d) ∧ B.prod = (L1.map f).prod * (L2.map g).prod ∧
        B.length = L1.length := by
  intro L2
  induction L2 with
  | nil =>
    intro L1 _ _ h1
    exact ⟨L1.map f, by simpa using h1, by simp, by simp⟩
  | cons a L2 ih =>
    intro L1 hl h2 h1
    match L1, hl, h2, h1 with
    | [], hl, _, _ => simp at hl
    | o :: L1, hl, h2, h1 =>
      obtain ⟨B, hB, hp, hlen⟩ := ih L1 (by simpa using hl)
        (fun o' ho' a' ha' => h2 o' (List.mem_cons_of_mem _ ho') a' (List.mem_cons_of_mem _ ha'))
        (fun o' ho' => h1 o' (List.mem_cons_of_mem _ ho'))
      refine ⟨(f o * g a) :: B, ?_, ?_, by simp [hlen]⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact h2 o List.mem_cons_self a List.mem_cons_self
        · exact hB d hd
      · simp only [List.prod_cons, List.map_cons, hp]; ring

theorem prod_dvd_sites {α : Type*} [DecidableEq α] (U : Finset α) (site : α → ℕ) (f : α → ℕ)
    (hdiv : ∀ x ∈ U.image site, (∏ o ∈ U.filter (fun o => site o = x), f o) ∣ x) :
    (∏ o ∈ U, f o) ∣ ∏ x ∈ U.image site, x := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := site) (t := U.image site)
    (fun o ho => mem_image_of_mem _ ho)]
  exact Finset.prod_dvd_prod_of_dvd _ _ hdiv

theorem group_budget (M s t : ℕ) (T : Finset ℕ) (p q r : ℕ → ℕ) (ht : 2 ≤ t) (wide : t^5 ≤ M)
    (rows : ∀ a ∈ T, a ≤ M ∧ a = p a * q a * r a ∧ M < t*(p a)^2 ∧ M < t*(q a)^2 ∧
      0 < r a ∧ r a < t)
    (U : Finset (ℕ × Bool)) (site : ℕ × Bool → ℕ)
    (hU : ∀ o ∈ U, o.1 ∈ T) (hcard : U.card ≤ T.card)
    (hsite : ∀ o ∈ U, site o ∈ Ioc s (s+M))
    (hdiv : ∀ x ∈ U.image site, (∏ o ∈ U.filter (fun o => site o = x), lab p q o) ∣ x) :
    ∃ F ⊆ Ioc s (s+M), ∃ B : List ℕ, (∀ d ∈ B, 0 < d ∧ t*d ≤ M) ∧
      (∏ a ∈ T, a) ∣ (∏ i ∈ F, i) * B.prod ∧
      F.card + B.length + U.card = 2*T.card + (U.image site).card := by
  classical
  have tp : 0 < t := by omega
  let O := T ×ˢ (univ : Finset Bool)
  have UO : U ⊆ O := fun o ho => mem_product.mpr ⟨hU o ho, mem_univ _⟩
  have cO : O.card = 2*T.card := by simp [O, card_product, mul_comm]
  have cO' : (O \ U).card + U.card = 2*T.card := by
    rw [← cO]; exact card_sdiff_add_card_eq_card UO
  have labfit : ∀ o ∈ O, 0 < lab p q o ∧ ∀ c, c ≤ t → t*(lab p q o * c) ≤ M := by
    rintro ⟨a,b⟩ ho
    obtain ⟨le, eq, hp, hq, rp, _⟩ := rows a (mem_product.mp ho).1
    have pq : p a * q a ≤ M := by
      calc p a * q a ≤ p a * q a * r a := Nat.le_mul_of_pos_right _ rp
        _ = a := eq.symm
        _ ≤ M := le
    cases b
    · refine ⟨Nat.pos_of_ne_zero fun z => ?_, fun c hc => ?_⟩
      · simp [lab] at z; rw [z] at hp; simp at hp
      · simpa [lab] using pair_block tp wide pq hq hc
    · refine ⟨Nat.pos_of_ne_zero fun z => ?_, fun c hc => ?_⟩
      · simp [lab] at z; rw [z] at hq; simp at hq
      · simpa [lab] using pair_block tp wide (by rwa [mul_comm]) hp hc
  have len : T.toList.length ≤ (O \ U).toList.length := by
    rw [length_toList, length_toList]; omega
  obtain ⟨B, hB, hp, hlen⟩ := attach (lab p q) r (fun d => 0 < d ∧ t*d ≤ M)
    T.toList (O \ U).toList len
    (fun o ho a ha => by
      have oO := (mem_sdiff.mp (mem_toList.mp ho)).1
      have rr := rows a (mem_toList.mp ha)
      exact ⟨Nat.mul_pos (labfit o oO).1 rr.2.2.2.2.1, (labfit o oO).2 _ rr.2.2.2.2.2.le⟩)
    (fun o ho => by
      have oO := (mem_sdiff.mp (mem_toList.mp ho)).1
      have := (labfit o oO).2 1 (by omega)
      rw [mul_one] at this
      exact ⟨(labfit o oO).1, this⟩)
  rw [prod_map_toList, prod_map_toList] at hp
  rw [length_toList] at hlen
  refine ⟨U.image site, ?_, B, hB, ?_, by omega⟩
  · intro x hx
    obtain ⟨o, ho, rfl⟩ := mem_image.mp hx
    exact hsite o ho
  · have e1 : (∏ a ∈ T, a) = (∏ o ∈ O, lab p q o) * ∏ a ∈ T, r a := by
      rw [prod_product, ← prod_mul_distrib]
      refine prod_congr rfl fun a ha => ?_
      rw [Fintype.prod_bool]
      have e := (rows a ha).2.1
      have l1 : lab p q (a, true) = q a := by simp [lab]
      have l2 : lab p q (a, false) = p a := by simp [lab]
      rw [l1, l2]
      conv_lhs => rw [e]
      ring
    rw [e1, ← prod_sdiff UO, hp]
    have := prod_dvd_sites U site (lab p q) hdiv
    calc (∏ o ∈ O \ U, lab p q o) * (∏ o ∈ U, lab p q o) * ∏ a ∈ T, r a
        = (∏ o ∈ U, lab p q o) * ((∏ o ∈ O \ U, lab p q o) * ∏ a ∈ T, r a) := by ring
      _ ∣ _ := Nat.mul_dvd_mul this dvd_rfl

theorem card_le_two_score {α : Type*} [DecidableEq α] (U : Finset α) (site : α → ℕ)
    (hg : ∀ x ∈ U.image site, 2 ≤ (U.filter (fun o => site o = x)).card) :
    2 * (U.image site).card ≤ U.card := by
  rw [Finset.card_eq_sum_card_image site U]
  calc 2 * (U.image site).card = ∑ _x ∈ U.image site, 2 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum hg

theorem score_step {α : Type*} [DecidableEq α] (U : Finset α) (site : α → ℕ)
    (hg : ∀ x ∈ U.image site, 2 ≤ (U.filter (fun o => site o = x)).card)
    (hpos : (U.image site).card < U.card) :
    ∃ U' ⊆ U, (∀ x ∈ U'.image site, 2 ≤ (U'.filter (fun o => site o = x)).card) ∧
      U'.card + (U.image site).card + 1 = U.card + (U'.image site).card := by
  have ne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨o, ho⟩ := ne
  have xin : site o ∈ U.image site := mem_image_of_mem _ ho
  have g2 := hg _ xin
  by_cases big : 3 ≤ (U.filter (fun o' => site o' = site o)).card
  · have im : (U.erase o).image site = U.image site := by
      apply Subset.antisymm (image_subset_image (erase_subset _ _))
      intro y hy
      obtain ⟨o', ho', rfl⟩ := mem_image.mp hy
      by_cases e : o' = o
      · obtain ⟨b, hb, bne⟩ := exists_mem_ne (show 1 < (U.filter (fun o' => site o' = site o)).card
          by omega) o
        obtain ⟨bU, bs⟩ := mem_filter.mp hb
        rw [e, ← bs]
        exact mem_image_of_mem _ (mem_erase.mpr ⟨bne, bU⟩)
      · exact mem_image_of_mem _ (mem_erase.mpr ⟨e, ho'⟩)
    refine ⟨U.erase o, erase_subset _ _, ?_, ?_⟩
    · intro y hy
      rw [im] at hy
      rw [filter_erase]
      by_cases e : y = site o
      · subst e
        have := pred_card_le_card_erase (s := U.filter (fun o' => site o' = site o)) (a := o)
        omega
      · rw [erase_eq_of_notMem (by
          intro h; exact e (mem_filter.mp h).2.symm)]
        exact hg y hy
    · rw [im, card_erase_of_mem ho]
      have : 0 < U.card := card_pos.mpr ⟨o, ho⟩
      omega
  · have two : (U.filter (fun o' => site o' = site o)).card = 2 := by omega
    have im : (U.filter (fun o' => ¬ site o' = site o)).image site = (U.image site).erase (site o) := by
      ext y
      simp only [mem_image, mem_filter, mem_erase]
      constructor
      · rintro ⟨o', ⟨h1, h2⟩, rfl⟩
        exact ⟨h2, o', h1, rfl⟩
      · rintro ⟨h2, o', h1, rfl⟩
        exact ⟨o', ⟨h1, h2⟩, rfl⟩
    refine ⟨U.filter (fun o' => ¬ site o' = site o), filter_subset _ _, ?_, ?_⟩
    · intro y hy
      rw [im] at hy
      obtain ⟨yne, yin⟩ := mem_erase.mp hy
      have e : (U.filter (fun o' => ¬ site o' = site o)).filter (fun o' => site o' = y) =
          U.filter (fun o' => site o' = y) := by
        ext o'
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact yne⟩, h3⟩
      rw [e]
      exact hg y yin
    · rw [im, card_erase_of_mem xin]
      have := card_filter_add_card_filter_not (s := U) (fun o' => site o' = site o)
      have : 0 < (U.image site).card := card_pos.mpr ⟨_, xin⟩
      omega

theorem truncate {α : Type*} [DecidableEq α] (site : α → ℕ) (h : ℕ) :
    ∀ (n : ℕ) (U : Finset α), U.card = n →
      (∀ x ∈ U.image site, 2 ≤ (U.filter (fun o => site o = x)).card) →
      h + (U.image site).card ≤ U.card →
      ∃ U' ⊆ U, (∀ x ∈ U'.image site, 2 ≤ (U'.filter (fun o => site o = x)).card) ∧
        h + (U'.image site).card = U'.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hn hg hh
    by_cases e : h + (U.image site).card = U.card
    · exact ⟨U, Subset.rfl, hg, e⟩
    obtain ⟨U1, sub, hg1, eq⟩ := score_step U site hg (by omega)
    have imle := card_le_card (image_subset_image (f := site) sub)
    obtain ⟨U2, sub2, hg2, eq2⟩ := ih U1.card (by omega) U1 rfl hg1 (by omega)
    exact ⟨U2, sub2.trans sub, hg2, eq2⟩

/-- A configuration with all groups of size at least two and score at least `h ≤ k/2`
saves `h` sites on the `k` pair rows. -/
theorem group_saving (M s t : ℕ) (T : Finset ℕ) (p q r : ℕ → ℕ) (ht : 2 ≤ t) (wide : t^5 ≤ M)
    (rows : ∀ a ∈ T, a ≤ M ∧ a = p a * q a * r a ∧ M < t*(p a)^2 ∧ M < t*(q a)^2 ∧
      0 < r a ∧ r a < t)
    (U : Finset (ℕ × Bool)) (site : ℕ × Bool → ℕ)
    (hU : ∀ o ∈ U, o.1 ∈ T)
    (hsite : ∀ o ∈ U, site o ∈ Ioc s (s+M))
    (hdiv : ∀ x ∈ U.image site, (∏ o ∈ U.filter (fun o => site o = x), lab p q o) ∣ x)
    (hg : ∀ x ∈ U.image site, 2 ≤ (U.filter (fun o => site o = x)).card)
    (h : ℕ) (hh : h + (U.image site).card ≤ U.card) (hk : 2*h ≤ T.card) :
    ∃ F ⊆ Ioc s (s+M), ∃ B : List ℕ, (∀ d ∈ B, 0 < d ∧ t*d ≤ M) ∧
      (∏ a ∈ T, a) ∣ (∏ i ∈ F, i) * B.prod ∧ F.card + B.length + h = 2*T.card := by
  classical
  obtain ⟨U', sub, hg', eq⟩ := truncate site h U.card U rfl hg hh
  have small := card_le_two_score U' site hg'
  obtain ⟨F, hF, B, hB, dv, cnt⟩ := group_budget M s t T p q r ht wide rows U' site
    (fun o ho => hU o (sub ho)) (by omega) (fun o ho => hsite o (sub ho)) (by
      intro x hx
      exact (prod_dvd_prod_of_subset _ _ _ (filter_subset_filter _ sub)).trans
        (hdiv x (image_subset_image sub hx)))
  exact ⟨F, hF, B, hB, dv, by omega⟩

end Sharp708

#print axioms Sharp708.group_budget
#print axioms Sharp708.truncate
#print axioms Sharp708.group_saving

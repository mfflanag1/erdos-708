import SharpCount

/-!
# Section 1: the graph inequality

A graph on natural-number vertices given by rows `a = p a * q a ≤ M` (a loop when
`p a = q a`), with a set `D` of designated small vertices (`v² ≤ M`) containing every loop
vertex. If `N` counts the rows avoiding undesignated small vertices, then

    6 N ≤ w² + 6 w,        w = f + |D|,

where `f` is the size of a spanning forest (`graph_inequality`). This is the inequality
`N ≤ w²/6 + w` of manuscript Section 1, in the form needed in Section 11, where every small
vertex is designated. No primality is used: only `p a * q a ≤ M` excludes edges between two
vertices above `√M`.
-/

namespace Sharp708
open Finset

theorem component_count (M : ℕ) (T1 F D : Finset ℕ) (p q root ch : ℕ → ℕ)
    (rows : ∀ a ∈ T1, a ≤ M ∧ a = p a * q a)
    (sub : F ⊆ T1)
    (hroot : ∀ a ∈ T1, root (p a) = root (q a))
    (hV : ∀ v ∈ T1.image p ∪ T1.image q,
      root v ∈ T1.image p ∪ T1.image q ∧ root (root v) = root v)
    (hch : ∀ a ∈ F, (ch a = p a ∨ ch a = q a) ∧ p a ≠ q a ∧ root (ch a) ≠ ch a)
    (hsurj : ∀ v ∈ T1.image p ∪ T1.image q, root v ≠ v → ∃ a ∈ F, ch a = v)
    (hinj : ∀ a ∈ F, ∀ a' ∈ F, ch a = ch a' → a = a')
    (hD : ∀ v ∈ D, v ∈ T1.image p ∪ T1.image q ∧ v*v ≤ M)
    (loops : ∀ a ∈ T1, p a = q a → p a ∈ D) :
    6 * (T1.filter (fun a => (p a ∈ D ∨ M < p a * p a) ∧ (q a ∈ D ∨ M < q a * q a))).card ≤
      (F.card + D.card)^2 + 6 * (F.card + D.card) := by
  classical
  let V := T1.image p ∪ T1.image q
  have pV : ∀ a ∈ T1, p a ∈ V := fun a ha => mem_union_left _ (mem_image_of_mem _ ha)
  have qV : ∀ a ∈ T1, q a ∈ V := fun a ha => mem_union_right _ (mem_image_of_mem _ ha)
  have DV : ∀ v ∈ D, v ∈ V := fun v hv => (hD v hv).1
  have rowinj : ∀ a ∈ T1, ∀ a' ∈ T1, p a * q a = p a' * q a' → a = a' := by
    intro a ha a' ha' e
    calc a = p a * q a := (rows a ha).2
      _ = p a' * q a' := e
      _ = a' := (rows a' ha').2.symm
  let NR := V.filter (fun v => root v ≠ v)
  have cF : F.card = NR.card := by
    apply card_bij (fun a _ => ch a)
    · intro a ha
      obtain ⟨h1, _, h3⟩ := hch a ha
      refine mem_filter.mpr ⟨?_, h3⟩
      rcases h1 with e | e
      · rw [e]; exact pV a (sub ha)
      · rw [e]; exact qV a (sub ha)
    · intro a ha a' ha' e; exact hinj a ha a' ha' e
    · intro v hv
      obtain ⟨vV, ne⟩ := mem_filter.mp hv
      obtain ⟨a, aF, e⟩ := hsurj v vV ne
      exact ⟨a, aF, e⟩
  let Rts := V.filter (fun v => root v = v)
  have rootR : ∀ v ∈ V, root v ∈ Rts := fun v hv => mem_filter.mpr (hV v hv)
  let fc : ℕ → ℕ := fun ρ => (NR.filter (fun v => root v = ρ)).card
  let ac : ℕ → ℕ := fun ρ => (D.filter (fun v => root v = ρ)).card
  let bc : ℕ → ℕ := fun ρ => (V.filter (fun v => root v = ρ ∧ M < v*v)).card
  let Good := T1.filter (fun a => (p a ∈ D ∨ M < p a * p a) ∧ (q a ∈ D ∨ M < q a * q a))
  let ec : ℕ → ℕ := fun ρ => (Good.filter (fun a => root (p a) = ρ)).card
  have sF : ∑ ρ ∈ Rts, fc ρ = NR.card :=
    (card_eq_sum_card_fiberwise (fun v hv => rootR v (mem_filter.mp hv).1)).symm
  have sD : ∑ ρ ∈ Rts, ac ρ = D.card :=
    (card_eq_sum_card_fiberwise (fun v hv => rootR v (DV v hv))).symm
  have sE : ∑ ρ ∈ Rts, ec ρ = Good.card :=
    (card_eq_sum_card_fiberwise (fun a ha => rootR _ (pV a (mem_filter.mp ha).1))).symm
  have hpos : ∀ ρ ∈ Rts, 1 ≤ fc ρ + ac ρ := by
    intro ρ hρ
    obtain ⟨ρV, ρr⟩ := mem_filter.mp hρ
    have : ∃ a ∈ T1, p a = ρ ∨ q a = ρ := by
      rcases mem_union.mp ρV with h | h
      · obtain ⟨a, ha, e⟩ := mem_image.mp h; exact ⟨a, ha, Or.inl e⟩
      · obtain ⟨a, ha, e⟩ := mem_image.mp h; exact ⟨a, ha, Or.inr e⟩
    obtain ⟨a, ha, e⟩ := this
    by_cases loop : p a = q a
    · have pe : p a = ρ := by
        rcases e with e | e
        · exact e
        · exact loop.trans e
      have ρD : ρ ∈ D := pe ▸ loops a ha loop
      have : 0 < ac ρ := card_pos.mpr ⟨ρ, mem_filter.mpr ⟨ρD, ρr⟩⟩
      omega
    · have : ∃ u ∈ V, u ≠ ρ ∧ root u = ρ := by
        rcases e with e | e
        · refine ⟨q a, qV a ha, fun h => loop (e.trans h.symm), ?_⟩
          rw [← hroot a ha, e]; exact ρr
        · refine ⟨p a, pV a ha, fun h => loop (h.trans e.symm), ?_⟩
          rw [hroot a ha, e]; exact ρr
      obtain ⟨u, uV, une, ur⟩ := this
      have : 0 < fc ρ := card_pos.mpr ⟨u, mem_filter.mpr
        ⟨mem_filter.mpr ⟨uV, by rw [ur]; exact fun h => une h.symm⟩, ur⟩⟩
      omega
  have compV : ∀ ρ, (V.filter (fun v => root v = ρ)).card ≤ fc ρ + 1 := by
    intro ρ
    have subV : V.filter (fun v => root v = ρ) ⊆
        insert ρ (NR.filter (fun v => root v = ρ)) := by
      intro v hv
      obtain ⟨vV, vr⟩ := mem_filter.mp hv
      by_cases e : v = ρ
      · rw [e]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr
          ⟨mem_filter.mpr ⟨vV, by rw [vr]; exact fun h => e h.symm⟩, vr⟩)
    exact (card_le_card subV).trans (card_insert_le _ _)
  have hv : ∀ ρ ∈ Rts, 2 * ac ρ + bc ρ ≤ (fc ρ + ac ρ) + 1 := by
    intro ρ _
    have dj : Disjoint (D.filter (fun v => root v = ρ))
        (V.filter (fun v => root v = ρ ∧ M < v*v)) := by
      rw [disjoint_left]
      intro v h1 h2
      have s1 := (hD v (mem_filter.mp h1).1).2
      have s2 := (mem_filter.mp h2).2.2
      omega
    have subV : (D.filter (fun v => root v = ρ)) ∪ (V.filter (fun v => root v = ρ ∧ M < v*v)) ⊆
        V.filter (fun v => root v = ρ) := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact mem_filter.mpr ⟨DV v (mem_filter.mp h).1, (mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
    have c := card_le_card subV
    rw [card_union_of_disjoint dj] at c
    have : ac ρ + bc ρ ≤ fc ρ + 1 := c.trans (compV ρ)
    omega
  have he : ∀ ρ ∈ Rts, 2 * ec ρ ≤ ac ρ * (ac ρ + 1) + 2 * ac ρ * bc ρ := by
    intro ρ _
    let Dρ := D.filter (fun v => root v = ρ)
    let Lρ := V.filter (fun v => root v = ρ ∧ M < v*v)
    let Gρ := Good.filter (fun a => root (p a) = ρ)
    let Tg : Finset ((ℕ × ℕ) × Bool) :=
      ((Dρ ×ˢ Dρ ∪ Dρ ×ˢ Lρ ∪ Lρ ×ˢ Dρ) ×ˢ ({false} : Finset Bool)) ∪
        ((Dρ.image (fun u => (u, u))) ×ˢ ({true} : Finset Bool))
    let φ : ℕ × Bool → (ℕ × ℕ) × Bool := fun o =>
      if o.2 = false then ((p o.1, q o.1), false)
      else if p o.1 = q o.1 then ((p o.1, p o.1), true) else ((q o.1, p o.1), false)
    have φf : ∀ a, φ (a, false) = ((p a, q a), false) := fun a => by simp [φ]
    have φt1 : ∀ a, p a = q a → φ (a, true) = ((p a, p a), true) := fun a h => by
      simp [φ, h]
    have φt2 : ∀ a, p a ≠ q a → φ (a, true) = ((q a, p a), false) := fun a h => by
      simp [φ, h]
    have mem : ∀ a ∈ Gρ, a ∈ T1 ∧ (p a ∈ Dρ ∨ p a ∈ Lρ) ∧ (q a ∈ Dρ ∨ q a ∈ Lρ) ∧
        ¬ (p a ∈ Lρ ∧ q a ∈ Lρ) := by
      intro a ha
      obtain ⟨aG, ar⟩ := mem_filter.mp ha
      obtain ⟨aT, hp, hq⟩ := mem_filter.mp aG
      have qr : root (q a) = ρ := by rw [← hroot a aT]; exact ar
      refine ⟨aT, ?_, ?_, ?_⟩
      · rcases hp with h | h
        · exact Or.inl (mem_filter.mpr ⟨h, ar⟩)
        · exact Or.inr (mem_filter.mpr ⟨pV a aT, ar, h⟩)
      · rcases hq with h | h
        · exact Or.inl (mem_filter.mpr ⟨h, qr⟩)
        · exact Or.inr (mem_filter.mpr ⟨qV a aT, qr, h⟩)
      · rintro ⟨h1, h2⟩
        have l1 := (mem_filter.mp h1).2.2
        have l2 := (mem_filter.mp h2).2.2
        obtain ⟨le, e⟩ := rows a aT
        have big : M * M < (p a * q a) * (p a * q a) := by nlinarith
        rw [← e] at big
        nlinarith
    have pairs : ∀ u v, (u ∈ Dρ ∨ u ∈ Lρ) → (v ∈ Dρ ∨ v ∈ Lρ) → ¬(u ∈ Lρ ∧ v ∈ Lρ) →
        ((u, v), false) ∈ Tg := by
      intro u v hu hv nb
      apply mem_union_left
      refine mem_product.mpr ⟨?_, mem_singleton_self _⟩
      rcases hu with hu | hu
      · rcases hv with hv | hv
        · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hu, hv⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hu, hv⟩))
      · rcases hv with hv | hv
        · exact mem_union_right _ (mem_product.mpr ⟨hu, hv⟩)
        · exact (nb ⟨hu, hv⟩).elim
    have maps : ∀ o ∈ Gρ ×ˢ (univ : Finset Bool), φ o ∈ Tg := by
      rintro ⟨a, b⟩ ho
      obtain ⟨aT, hp, hq, nb⟩ := mem a (mem_product.mp ho).1
      cases b
      · rw [φf]; exact pairs _ _ hp hq nb
      · by_cases loop : p a = q a
        · rw [φt1 a loop]
          have pd : p a ∈ Dρ := by
            rcases hp with h | h
            · exact h
            · exact (nb ⟨h, loop ▸ h⟩).elim
          exact mem_union_right _ (mem_product.mpr
            ⟨mem_image_of_mem _ pd, mem_singleton_self _⟩)
        · rw [φt2 a loop]; exact pairs _ _ hq hp (fun h => nb ⟨h.2, h.1⟩)
    have inj : ∀ o ∈ Gρ ×ˢ (univ : Finset Bool), ∀ o' ∈ Gρ ×ˢ (univ : Finset Bool),
        φ o = φ o' → o = o' := by
      rintro ⟨a, b⟩ ho ⟨a', b'⟩ ho' e
      have ha := (mem a (mem_product.mp ho).1).1
      have ha' := (mem a' (mem_product.mp ho').1).1
      cases b <;> cases b'
      · rw [φf, φf] at e
        simp only [Prod.mk.injEq, and_true] at e
        rw [rowinj a ha a' ha' (by rw [e.1, e.2])]
      · by_cases l' : p a' = q a'
        · rw [φf, φt1 a' l'] at e; simp at e
        · rw [φf, φt2 a' l'] at e
          simp only [Prod.mk.injEq, and_true] at e
          have aa := rowinj a ha a' ha' (by rw [e.1, e.2, mul_comm])
          subst aa
          exact (l' e.1).elim
      · by_cases l : p a = q a
        · rw [φt1 a l, φf] at e; simp at e
        · rw [φt2 a l, φf] at e
          simp only [Prod.mk.injEq, and_true] at e
          have aa := rowinj a ha a' ha' (by rw [← e.1, ← e.2, mul_comm])
          subst aa
          exact (l e.1.symm).elim
      · by_cases l : p a = q a
        · by_cases l' : p a' = q a'
          · rw [φt1 a l, φt1 a' l'] at e
            simp only [Prod.mk.injEq, and_true, and_self] at e
            rw [rowinj a ha a' ha' (by rw [← l, ← l', e])]
          · rw [φt1 a l, φt2 a' l'] at e; simp at e
        · by_cases l' : p a' = q a'
          · rw [φt2 a l, φt1 a' l'] at e; simp at e
          · rw [φt2 a l, φt2 a' l'] at e
            simp only [Prod.mk.injEq, and_true] at e
            rw [rowinj a ha a' ha' (by rw [e.1, e.2])]
    have c1 : (Gρ ×ˢ (univ : Finset Bool)).card ≤ Tg.card :=
      card_le_card_of_injOn φ (fun o ho => maps o ho) (fun o ho o' ho' e => inj o ho o' ho' e)
    have c2 : Tg.card ≤ Dρ.card * Dρ.card + Dρ.card * Lρ.card + Lρ.card * Dρ.card +
        Dρ.card := by
      have h0 := card_union_le ((Dρ ×ˢ Dρ ∪ Dρ ×ˢ Lρ ∪ Lρ ×ˢ Dρ) ×ˢ ({false} : Finset Bool))
        ((Dρ.image (fun u => (u, u))) ×ˢ ({true} : Finset Bool))
      have h1 := card_union_le (Dρ ×ˢ Dρ ∪ Dρ ×ˢ Lρ) (Lρ ×ˢ Dρ)
      have h2 := card_union_le (Dρ ×ˢ Dρ) (Dρ ×ˢ Lρ)
      have h3 : (Dρ.image (fun u => (u, u))).card ≤ Dρ.card := card_image_le
      simp only [card_product, card_singleton, mul_one] at h0 h1 h2
      have h4 : Tg.card ≤ (Dρ ×ˢ Dρ ∪ Dρ ×ˢ Lρ ∪ Lρ ×ˢ Dρ).card +
          (Dρ.image (fun u => (u, u))).card := h0
      omega
    have c0 : (Gρ ×ˢ (univ : Finset Bool)).card = 2 * Gρ.card := by
      rw [card_product, card_univ, Fintype.card_bool, mul_comm]
    have c3 : 2 * Gρ.card ≤ Dρ.card * Dρ.card + Dρ.card * Lρ.card + Lρ.card * Dρ.card +
        Dρ.card := by rw [← c0]; exact c1.trans c2
    show 2 * Gρ.card ≤ Dρ.card * (Dρ.card + 1) + 2 * Dρ.card * Lρ.card
    calc 2 * Gρ.card ≤ _ := c3
      _ = Dρ.card * (Dρ.card + 1) + 2 * Dρ.card * Lρ.card := by ring
  have main : 6 * ∑ ρ ∈ Rts, ec ρ ≤ (∑ ρ ∈ Rts, (fc ρ + ac ρ))^2 +
      6 * ∑ ρ ∈ Rts, (fc ρ + ac ρ) :=
    forest Rts ac bc (fun ρ => fc ρ + ac ρ) ec hpos (fun ρ _ => Nat.le_add_left _ _) hv he
  rw [sum_add_distrib, sF, sD, sE, ← cF] at main
  exact main

/-- **Section 1.** Rows avoiding undesignated small vertices number at most `w²/6 + w`,
where `w` is the spanning forest size plus the number of designated small vertices. -/
theorem graph_inequality (M : ℕ) (E D : Finset ℕ) (p q : ℕ → ℕ)
    (rows : ∀ a ∈ E, a ≤ M ∧ a = p a * q a)
    (hD : ∀ v ∈ D, v ∈ E.image p ∪ E.image q ∧ v*v ≤ M)
    (loops : ∀ a ∈ E, p a = q a → p a ∈ D)
    (good : ∀ a ∈ E, (p a ∈ D ∨ M < p a * p a) ∧ (q a ∈ D ∨ M < q a * q a)) :
    ∃ F ⊆ E, (∀ S ⊆ F, S.Nonempty → S.card + 1 ≤ (S.image p ∪ S.image q).card) ∧
      6 * E.card ≤ (F.card + D.card)^2 + 6 * (F.card + D.card) := by
  classical
  obtain ⟨root, ch, F, sub, hroot, hV, hch, hsurj, hinj, sparse⟩ := forest_struct E p q
  refine ⟨F, sub, sparse, ?_⟩
  have h := component_count M E F D p q root ch rows sub hroot hV hch hsurj hinj hD loops
  rwa [filter_true_of_mem good] at h

/-- Section 1 with every small vertex designated and no loops: `√(6N) ≤ f + a + 3`. -/
theorem graph_sqrt (M : ℕ) (E D : Finset ℕ) (p q : ℕ → ℕ)
    (rows : ∀ a ∈ E, a ≤ M ∧ a = p a * q a)
    (hD : ∀ v ∈ D, v ∈ E.image p ∪ E.image q ∧ v*v ≤ M)
    (loops : ∀ a ∈ E, p a = q a → p a ∈ D)
    (good : ∀ a ∈ E, (p a ∈ D ∨ M < p a * p a) ∧ (q a ∈ D ∨ M < q a * q a)) :
    ∃ F ⊆ E, (∀ S ⊆ F, S.Nonempty → S.card + 1 ≤ (S.image p ∪ S.image q).card) ∧
      Real.sqrt (6 * (E.card : ℝ)) ≤ ((F.card + D.card : ℕ) : ℝ) + 3 := by
  obtain ⟨F, sub, sparse, h⟩ := graph_inequality M E D p q rows hD loops good
  exact ⟨F, sub, sparse, by exact_mod_cast forest_sqrt E.card (F.card + D.card) h⟩

end Sharp708

#print axioms Sharp708.component_count
#print axioms Sharp708.graph_inequality
#print axioms Sharp708.graph_sqrt

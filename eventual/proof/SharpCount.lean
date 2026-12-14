import SharpForest
import Sharp

/-!
# Long intervals: counting the semiprime rows (manuscript Sections 1 and 3)

With `w = |F| + |Des|` the score of `forest_config`, the number `l` of semiprime rows
satisfies `6 l ≤ w² + 24 w` (`forest_count`). Rows avoiding undesignated small vertices are
counted component by component through `Sharp708.forest`; the other rows are forest rows or
the single spare occurrence of an undesignated small vertex.

`semiprime_config` packages the structure, the configuration and the count.
-/

namespace Sharp708
open Finset

theorem forest_count (M : ℕ) (T1 F : Finset ℕ) (p q root ch : ℕ → ℕ)
    (rows : ∀ a ∈ T1, a ≤ M ∧ a = p a * q a ∧ (p a).Prime ∧ (q a).Prime)
    (sub : F ⊆ T1)
    (hroot : ∀ a ∈ T1, root (p a) = root (q a))
    (hV : ∀ v ∈ T1.image p ∪ T1.image q,
      root v ∈ T1.image p ∪ T1.image q ∧ root (root v) = root v)
    (hch : ∀ a ∈ F, (ch a = p a ∨ ch a = q a) ∧ p a ≠ q a ∧ root (ch a) ≠ ch a)
    (hsurj : ∀ v ∈ T1.image p ∪ T1.image q, root v ≠ v → ∃ a ∈ F, ch a = v)
    (hinj : ∀ a ∈ F, ∀ a' ∈ F, ch a = ch a' → a = a') :
    6 * T1.card ≤ (F.card + (Des M T1 F p q).card)^2 +
      24 * (F.card + (Des M T1 F p q).card) := by
  classical
  let V := T1.image p ∪ T1.image q
  let D := Des M T1 F p q
  let sp : Finset (ℕ × Bool) := (T1 \ F) ×ˢ (univ : Finset Bool)
  have lf : ∀ a, lab p q (a, false) = p a := fun a => by simp [lab]
  have ltr : ∀ a, lab p q (a, true) = q a := fun a => by simp [lab]
  have pV : ∀ a ∈ T1, p a ∈ V := fun a ha => mem_union_left _ (mem_image_of_mem _ ha)
  have qV : ∀ a ∈ T1, q a ∈ V := fun a ha => mem_union_right _ (mem_image_of_mem _ ha)
  have DV : ∀ v ∈ D, v ∈ V := fun v hv => (mem_Des.mp hv).1
  have rowinj : ∀ a ∈ T1, ∀ a' ∈ T1, p a * q a = p a' * q a' → a = a' := by
    intro a ha a' ha' e
    calc a = p a * q a := (rows a ha).2.1
      _ = p a' * q a' := e
      _ = a' := (rows a' ha').2.1.symm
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
      have qe : q a = ρ := loop.symm.trans pe
      have aF : a ∉ F := fun h => (hch a h).2.1 loop
      have asp : ∀ b, (a, b) ∈ sp := fun b =>
        mem_product.mpr ⟨mem_sdiff.mpr ⟨ha, aF⟩, mem_univ _⟩
      have ρD : ρ ∈ D := by
        apply mem_Des.mpr
        refine ⟨ρV, ?_, ?_⟩
        · calc ρ * ρ = p a * q a := by rw [pe, qe]
            _ = a := (rows a ha).2.1.symm
            _ ≤ M := (rows a ha).1
        · apply Finset.one_lt_card.mpr
          exact ⟨(a, false), mem_filter.mpr ⟨asp false, (lf a).trans pe⟩,
            (a, true), mem_filter.mpr ⟨asp true, (ltr a).trans qe⟩, by simp⟩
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
      have s1 := (mem_Des.mp (mem_filter.mp h1).1).2.1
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
        obtain ⟨le, e, _, _⟩ := rows a aT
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
  have hT : T1.card ≤ Good.card + F.card + V.card := by
    let Bad := (T1 \ Good) \ F
    have cov : T1 ⊆ Good ∪ F ∪ Bad := by
      intro a ha
      by_cases g : a ∈ Good
      · exact mem_union_left _ (mem_union_left _ g)
      · by_cases f : a ∈ F
        · exact mem_union_left _ (mem_union_right _ f)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha, g⟩, f⟩)
    let ψ : ℕ → ℕ := fun a => if (p a ∈ D ∨ M < p a * p a) then q a else p a
    have hψ : ∀ a ∈ Bad, ψ a ∈ V ∧ ψ a ∉ D ∧ ψ a * ψ a ≤ M ∧ (ψ a = p a ∨ ψ a = q a) := by
      intro a ha
      obtain ⟨h1, _⟩ := mem_sdiff.mp ha
      obtain ⟨aT, ng⟩ := mem_sdiff.mp h1
      by_cases c : p a ∈ D ∨ M < p a * p a
      · have e : ψ a = q a := if_pos c
        have nq : ¬ (q a ∈ D ∨ M < q a * q a) := fun h => ng (mem_filter.mpr ⟨aT, c, h⟩)
        rw [e]
        exact ⟨qV a aT, fun h => nq (Or.inl h), not_lt.mp (fun h => nq (Or.inr h)), Or.inr rfl⟩
      · have e : ψ a = p a := if_neg c
        rw [e]
        exact ⟨pV a aT, fun h => c (Or.inl h), not_lt.mp (fun h => c (Or.inr h)), Or.inl rfl⟩
    have aSp : ∀ a ∈ Bad, ∀ b, (a, b) ∈ sp := fun a ha b => by
      obtain ⟨h1, nf⟩ := mem_sdiff.mp ha
      exact mem_product.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp h1).1, nf⟩, mem_univ _⟩
    have injψ : ∀ a ∈ Bad, ∀ a' ∈ Bad, ψ a = ψ a' → a = a' := by
      intro a ha a' ha' e
      obtain ⟨vV, nD, small, por⟩ := hψ a ha
      obtain ⟨_, _, _, por'⟩ := hψ a' ha'
      have le1 : (sp.filter (fun o => lab p q o = ψ a)).card ≤ 1 := by
        by_contra h
        exact nD (mem_Des.mpr ⟨vV, small, not_le.mp h⟩)
      have occ : ∃ b, lab p q (a, b) = ψ a := by
        rcases por with h | h
        · exact ⟨false, (lf a).trans h.symm⟩
        · exact ⟨true, (ltr a).trans h.symm⟩
      have occ' : ∃ b, lab p q (a', b) = ψ a := by
        rw [e]
        rcases por' with h | h
        · exact ⟨false, (lf a').trans h.symm⟩
        · exact ⟨true, (ltr a').trans h.symm⟩
      obtain ⟨b, hb⟩ := occ
      obtain ⟨b', hb'⟩ := occ'
      have := Finset.card_le_one.mp le1 (a, b) (mem_filter.mpr ⟨aSp a ha b, hb⟩)
        (a', b') (mem_filter.mpr ⟨aSp a' ha' b', hb'⟩)
      exact congrArg Prod.fst this
    have cB : Bad.card ≤ V.card :=
      card_le_card_of_injOn ψ (fun a ha => (hψ a ha).1)
        (fun a ha a' ha' e => injψ a ha a' ha' e)
    have u1 := card_le_card cov
    have u2 := card_union_le (Good ∪ F) Bad
    have u3 := card_union_le Good F
    omega
  have sV : V.card ≤ ∑ ρ ∈ Rts, (fc ρ + 1) := by
    rw [card_eq_sum_card_fiberwise (f := root) (s := V) (t := Rts) (fun v hv => rootR v hv)]
    exact sum_le_sum (fun ρ _ => compV ρ)
  have main : 6 * ∑ ρ ∈ Rts, ec ρ ≤ (∑ ρ ∈ Rts, (fc ρ + ac ρ))^2 +
      6 * ∑ ρ ∈ Rts, (fc ρ + ac ρ) :=
    forest Rts ac bc (fun ρ => fc ρ + ac ρ) ec hpos (fun ρ _ => Nat.le_add_left _ _) hv he
  rw [sum_add_distrib, sF, sD, sE] at main
  have sV' : V.card ≤ 2 * (NR.card + D.card) := by
    calc V.card ≤ ∑ ρ ∈ Rts, (fc ρ + 1) := sV
      _ ≤ ∑ ρ ∈ Rts, ((fc ρ + ac ρ) + (fc ρ + ac ρ)) :=
          sum_le_sum (fun ρ hρ => by have := hpos ρ hρ; omega)
      _ = 2 * (NR.card + D.card) := by
          rw [sum_add_distrib, sum_add_distrib, sF, sD]; ring
  rw [← cF] at main sV'
  show 6 * T1.card ≤ (F.card + D.card)^2 + 24 * (F.card + D.card)
  nlinarith [main, sV', hT, Nat.le_add_right F.card D.card]

/-- Semiprime rows: a configuration of score `w` with `6 l ≤ w² + 24 w`. -/
theorem semiprime_config (M s : ℕ) (T1 : Finset ℕ) (p q : ℕ → ℕ)
    (rows : ∀ a ∈ T1, a ≤ M ∧ a = p a * q a ∧ (p a).Prime ∧ (q a).Prime) :
    ∃ (U : Finset (ℕ × Bool)) (site : ℕ × Bool → ℕ), (∀ o ∈ U, o.1 ∈ T1) ∧
      (∀ o ∈ U, site o ∈ Ioc s (s+M)) ∧
      (∀ x ∈ U.image site, (∏ o ∈ U.filter (fun o => site o = x), lab p q o) ∣ x) ∧
      (∀ x ∈ U.image site, 2 ≤ (U.filter (fun o => site o = x)).card) ∧
      ∃ w : ℕ, w + (U.image site).card ≤ U.card ∧ 6 * T1.card ≤ w^2 + 24*w := by
  obtain ⟨root, ch, F, sub, hroot, hV, hch, hsurj, hinj, sparse⟩ := forest_struct T1 p q
  obtain ⟨U, site, h1, h2, h3, h4, h5⟩ := forest_config M s T1 F p q rows sub sparse
  exact ⟨U, site, h1, h2, h3, h4, F.card + (Des M T1 F p q).card, h5,
    forest_count M T1 F p q root ch rows sub hroot hV hch hsurj hinj⟩

end Sharp708

#print axioms Sharp708.forest_count
#print axioms Sharp708.semiprime_config

import SharpFifteen

/-!
# Section 11: site inequalities for the forest and for the large vertices (record-free)

* `gain_min`    : `min(V_L, V₀ + V_L − 1) ≤ gainAt`.
* `forest_gain` : a forest `F` of edges `a = p·q ≤ M` with both endpoints removed and of
  price at least `1 − η` has `(1 − 2η)|F| ≤ J`.
* `large_gain`  : removed vertices each having a retained partner of price at least `1 − η`
  number at most `J/(1 − 2η)`.
* `bad_rows`    : rows with an endpoint `v`, `c·v² ≤ M`, number at most
  `#{such v}·#{vertices}`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem gain_min (P L : Finset ℕ) (z : ℕ → ℝ) (hL : L ⊆ P) (x : ℕ) :
    min (hotCapped L z x) (hotCapped (P \ L) z x + hotCapped L z x - 1) ≤ gainAt P L z x := by
  unfold gainAt
  rw [hot_split P L z hL x]
  rcases le_total 1 (hotCapped (P \ L) z x) with h | h
  · have m1 : max (hotCapped (P \ L) z x - 1) 0 = hotCapped (P \ L) z x - 1 :=
      max_eq_left (by linarith)
    have m2 := le_max_left (hotCapped (P \ L) z x + hotCapped L z x - 1) 0
    have := min_le_left (hotCapped L z x) (hotCapped (P \ L) z x + hotCapped L z x - 1)
    rw [m1]; linarith
  · have m1 : max (hotCapped (P \ L) z x - 1) 0 = 0 := max_eq_right (by linarith)
    have m2 := le_max_left (hotCapped (P \ L) z x + hotCapped L z x - 1) 0
    have := min_le_right (hotCapped L z x) (hotCapped (P \ L) z x + hotCapped L z x - 1)
    rw [m1]; linarith

theorem forest_gain (P L : Finset ℕ) (z : ℕ → ℝ) (hL : L ⊆ P) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M s : ℕ) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (F : Finset ℕ) (p q : ℕ → ℕ)
    (hF : ∀ a ∈ F, a = p a * q a ∧ 0 < a ∧ a ≤ M ∧ p a ∈ L ∧ q a ∈ L ∧
      1 - η ≤ z (p a) ∧ 1 - η ≤ z (q a))
    (forest : ∀ S ⊆ F, S.Nonempty → S.card + 1 ≤ (S.image p ∪ S.image q).card) :
    (1 - 2*η) * (F.card : ℝ) ≤ ∑ x ∈ Ioc s (s+M), gainAt P L z x := by
  classical
  have nnP : ∀ p ∈ P, 0 ≤ z p := fun p hp => (hz p hp).1
  apply fiber_count F (Ioc s (s+M)) (fun a => a * (s/a + 1)) (gainAt P L z) (1 - 2*η)
  · intro a ha
    obtain ⟨_, apos, aM, _⟩ := hF a ha
    exact multiple_mem M s a 1 apos one_pos ((Nat.one_le_div_iff apos).mpr aM)
  · intro x hx
    have xpos : 0 < x := by have := (mem_Ioc.mp hx).1; omega
    obtain ⟨S, hS⟩ : ∃ S, S = F.filter (fun a => a * (s/a + 1) = x) := ⟨_, rfl⟩
    rw [← hS]
    have memS : ∀ a ∈ S, a ∈ F ∧ a ∣ x := by
      intro a ha
      rw [hS] at ha
      exact ⟨(mem_filter.mp ha).1, ⟨s/a + 1, (mem_filter.mp ha).2.symm⟩⟩
    rcases Finset.eq_empty_or_nonempty S with he | hne
    · rw [he, card_empty, Nat.cast_zero, mul_zero]
      exact gainAt_nonneg P L z hL nnP x
    · have fo := forest S (fun a ha => (memS a ha).1) hne
      obtain ⟨Vs, hVs⟩ : ∃ Vs, Vs = S.image p ∪ S.image q := ⟨_, rfl⟩
      rw [← hVs] at fo
      have memV : ∀ v ∈ Vs, (v ∈ L ∧ v ∣ x) ∧ 1 - η ≤ z v := by
        intro v hv
        rw [hVs] at hv
        rcases mem_union.mp hv with h | h
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
          obtain ⟨aF, ax⟩ := memS a ha
          obtain ⟨e, _, _, pL, _, zp, _⟩ := hF a aF
          exact ⟨⟨pL, Dvd.dvd.trans ⟨q a, e⟩ ax⟩, zp⟩
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
          obtain ⟨aF, ax⟩ := memS a ha
          obtain ⟨e, _, _, _, qL, _, zq⟩ := hF a aF
          exact ⟨⟨qL, Dvd.dvd.trans ⟨p a, e.trans (mul_comm _ _)⟩ ax⟩, zq⟩
      have ss := site_sum L z (fun p hp => pr p (hL hp)) (fun p hp => hz p (hL hp)) x xpos Vs
        (fun v hv => (memV v hv).1)
      have low : (1 - η) * (Vs.card : ℝ) ≤ ∑ v ∈ Vs, z v := by
        calc (1 - η) * (Vs.card : ℝ) = ∑ _v ∈ Vs, (1 - η) := by
              rw [sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ Vs, z v := sum_le_sum fun v hv => (memV v hv).2
      have foR : (S.card : ℝ) + 1 ≤ (Vs.card : ℝ) := by exact_mod_cast fo
      have c1 : (1:ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
      have h1 : (1 - η) * ((S.card : ℝ) + 1) ≤ (1 - η) * (Vs.card : ℝ) :=
        mul_le_mul_of_nonneg_left foR (by linarith)
      have V0 := hot_nonneg (P \ L) z (fun p hp => nnP p (mem_sdiff.mp hp).1) x
      have gm := gain_min P L z hL x
      have h2 : η * 1 ≤ η * (S.card : ℝ) := mul_le_mul_of_nonneg_left c1 hη
      refine le_trans ?_ gm
      apply le_min <;> linarith

theorem large_gain (P L : Finset ℕ) (z : ℕ → ℝ) (hL : L ⊆ P) (pr : ∀ p ∈ P, p.Prime)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (M s : ℕ) (η : ℝ) (hη : 0 ≤ η)
    (Q : Finset ℕ) (w : ℕ → ℕ)
    (hQ : ∀ v ∈ Q, v ∈ L ∧ 1 - η ≤ z v ∧ w v ∈ P \ L ∧ 1 - η ≤ z (w v) ∧ v * w v ≤ M) :
    (1 - 2*η) * (Q.card : ℝ) ≤ ∑ x ∈ Ioc s (s+M), gainAt P L z x := by
  classical
  have nnP : ∀ p ∈ P, 0 ≤ z p := fun p hp => (hz p hp).1
  have prodpos : ∀ v ∈ Q, 0 < v * w v := by
    intro v hv
    obtain ⟨vL, _, wP, _, _⟩ := hQ v hv
    exact Nat.mul_pos (pr v (hL vL)).pos (pr _ (mem_sdiff.mp wP).1).pos
  apply fiber_count Q (Ioc s (s+M)) (fun v => (v * w v) * (s/(v * w v) + 1)) (gainAt P L z)
    (1 - 2*η)
  · intro v hv
    obtain ⟨_, _, _, _, le⟩ := hQ v hv
    exact multiple_mem M s (v * w v) 1 (prodpos v hv) one_pos
      ((Nat.one_le_div_iff (prodpos v hv)).mpr le)
  · intro x hx
    have xpos : 0 < x := by have := (mem_Ioc.mp hx).1; omega
    obtain ⟨S, hS⟩ : ∃ S, S = Q.filter (fun v => (v * w v) * (s/(v * w v) + 1) = x) :=
      ⟨_, rfl⟩
    rw [← hS]
    have memS : ∀ v ∈ S, v ∈ Q ∧ v * w v ∣ x := by
      intro v hv
      rw [hS] at hv
      exact ⟨(mem_filter.mp hv).1, ⟨s/(v * w v) + 1, (mem_filter.mp hv).2.symm⟩⟩
    rcases Finset.eq_empty_or_nonempty S with he | hne
    · rw [he, card_empty, Nat.cast_zero, mul_zero]
      exact gainAt_nonneg P L z hL nnP x
    · obtain ⟨v0, hv0⟩ := hne
      obtain ⟨v0Q, v0x⟩ := memS v0 hv0
      obtain ⟨_, _, w0P, zw0, _⟩ := hQ v0 v0Q
      have ssL := site_sum L z (fun p hp => pr p (hL hp)) (fun p hp => hz p (hL hp)) x xpos S
        (fun v hv => ⟨(hQ v (memS v hv).1).1, Dvd.dvd.trans ⟨w v, rfl⟩ (memS v hv).2⟩)
      have ss0 := site_sum (P \ L) z (fun p hp => pr p (mem_sdiff.mp hp).1)
        (fun p hp => hz p (mem_sdiff.mp hp).1) x xpos {w v0}
        (fun v hv => by
          rw [mem_singleton.mp hv]
          exact ⟨w0P, Dvd.dvd.trans ⟨v0, mul_comm _ _⟩ v0x⟩)
      rw [sum_singleton] at ss0
      have low : (1 - η) * (S.card : ℝ) ≤ ∑ v ∈ S, z v := by
        calc (1 - η) * (S.card : ℝ) = ∑ _v ∈ S, (1 - η) := by
              rw [sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ S, z v := sum_le_sum fun v hv => (hQ v (memS v hv).1).2.1
      have c1 : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr ⟨v0, hv0⟩
      have h2 : η * 1 ≤ η * (S.card : ℝ) := mul_le_mul_of_nonneg_left c1 hη
      have gm := gain_min P L z hL x
      refine le_trans ?_ gm
      apply le_min <;> linarith

theorem bad_rows (M c : ℕ) (G : Finset ℕ) (p q : ℕ → ℕ)
    (rows : ∀ a ∈ G, a = p a * q a) :
    (G.filter (fun a => c * (p a * p a) ≤ M ∨ c * (q a * q a) ≤ M)).card ≤
      ((G.image p ∪ G.image q).filter (fun v => c * (v * v) ≤ M)).card *
        (G.image p ∪ G.image q).card := by
  classical
  obtain ⟨Vx, hVx⟩ : ∃ Vx, Vx = G.image p ∪ G.image q := ⟨_, rfl⟩
  rw [← hVx]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ × ℕ, φ = fun a =>
      if c * (p a * p a) ≤ M then (p a, q a) else (q a, p a) := ⟨_, rfl⟩
  have key : ∀ a ∈ G, a = (φ a).1 * (φ a).2 := by
    intro a ha
    rw [hφ]
    by_cases h : c * (p a * p a) ≤ M
    · simp only [if_pos h]; exact rows a ha
    · simp only [if_neg h]; rw [mul_comm]; exact rows a ha
  rw [← card_product]
  apply card_le_card_of_injOn φ
  · intro a ha
    obtain ⟨aG, h⟩ := mem_filter.mp ha
    have pV : p a ∈ Vx := by rw [hVx]; exact mem_union_left _ (mem_image_of_mem p aG)
    have qV : q a ∈ Vx := by rw [hVx]; exact mem_union_right _ (mem_image_of_mem q aG)
    show φ a ∈ (Vx.filter (fun v => c * (v * v) ≤ M)) ×ˢ Vx
    rw [hφ]
    by_cases h1 : c * (p a * p a) ≤ M
    · simp only [if_pos h1]
      exact mem_product.mpr ⟨mem_filter.mpr ⟨pV, h1⟩, qV⟩
    · simp only [if_neg h1]
      exact mem_product.mpr ⟨mem_filter.mpr ⟨qV, h.resolve_left h1⟩, pV⟩
  · intro a ha a' ha' e
    have aG := (mem_filter.mp ha).1
    have a'G := (mem_filter.mp ha').1
    rw [key a aG, key a' a'G, e]

end
end Sharp708

#print axioms Sharp708.forest_gain
#print axioms Sharp708.large_gain
#print axioms Sharp708.bad_rows

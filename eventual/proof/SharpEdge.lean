import SharpSites

/-!
# Long intervals: nonsquare rows with a cofactor `r ≥ 2` (manuscript Section 2)

Each such row `a = p q r` gives two sites `top` and `top - pq`, both multiples of `pq`.
The manuscript orients these edges at random. Here the orientation is deterministic:
each edge goes to its endpoint of smaller degree (`orient`), so at most `√(2m)` edges
arrive at any site. With `h` distinct labels at a site at most `2h(h-1)` edges arrive
there. Together these give a score `S` with `m³ ≤ 32 S⁴` (`edge_config`), the same exponent
`3/4` as in the manuscript.
-/

namespace Sharp708
open Finset

theorem orient (T : Finset ℕ) (tp bt : ℕ → ℕ)
    (lt : ∀ a ∈ T, bt a < tp a)
    (inj : ∀ a ∈ T, ∀ a' ∈ T, tp a = tp a' → bt a = bt a' → a = a') :
    ∃ σ : ℕ → ℕ, (∀ a, σ a = tp a ∨ σ a = bt a) ∧
      ∀ x, ((T.filter (fun a => σ a = x)).card)^2 ≤ 2 * T.card := by
  classical
  let deg : ℕ → ℕ := fun x => (T.filter (fun a => tp a = x ∨ bt a = x)).card
  let σ : ℕ → ℕ := fun a => if deg (bt a) ≤ deg (tp a) then bt a else tp a
  let oth : ℕ → ℕ := fun a => if deg (bt a) ≤ deg (tp a) then tp a else bt a
  have hσ : ∀ a, σ a = tp a ∨ σ a = bt a := by
    intro a; simp only [σ]; split_ifs <;> simp
  have hdeg : ∀ a, deg (σ a) ≤ deg (oth a) := by
    intro a; simp only [σ, oth]; split_ifs with h
    · exact h
    · exact (not_le.mp h).le
  have hoth : ∀ a ∈ T, ∀ a' ∈ T, σ a = σ a' → oth a = oth a' → a = a' := by
    intro a ha a' ha' e1 e2
    have l1 := lt a ha
    have l2 := lt a' ha'
    simp only [σ, oth] at e1 e2
    split_ifs at e1 e2
    · exact inj a ha a' ha' e2 e1
    · omega
    · omega
    · exact inj a ha a' ha' e1 e2
  refine ⟨σ, hσ, fun x => ?_⟩
  have degx : (T.filter (fun a => σ a = x)).card ≤ deg x := by
    apply card_le_card
    intro a ha
    obtain ⟨aT, ax⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨aT, ?_⟩
    rcases hσ a with h | h
    · left; rw [← h]; exact ax
    · right; rw [← h]; exact ax
  calc (T.filter (fun a => σ a = x)).card^2
      = ∑ _a ∈ T.filter (fun a => σ a = x), (T.filter (fun a => σ a = x)).card := by
        rw [sum_const, smul_eq_mul, sq]
    _ ≤ ∑ a ∈ T.filter (fun a => σ a = x), deg (oth a) := by
        apply sum_le_sum
        intro a ha
        have ax := (mem_filter.mp ha).2
        calc (T.filter (fun a => σ a = x)).card ≤ deg x := degx
          _ = deg (σ a) := by rw [ax]
          _ ≤ deg (oth a) := hdeg a
    _ = ∑ a ∈ T.filter (fun a => σ a = x), ∑ b ∈ T,
          (if tp b = oth a ∨ bt b = oth a then 1 else 0) := by
        apply sum_congr rfl
        intro a _
        simp only [deg]
        rw [card_filter]
    _ = ∑ b ∈ T, ∑ a ∈ T.filter (fun a => σ a = x),
          (if tp b = oth a ∨ bt b = oth a then 1 else 0) := sum_comm
    _ ≤ ∑ _b ∈ T, 2 := by
        apply sum_le_sum
        intro b _
        rw [← card_filter]
        calc ((T.filter (fun a => σ a = x)).filter (fun a => tp b = oth a ∨ bt b = oth a)).card
            ≤ ({tp b, bt b} : Finset ℕ).card := by
              apply card_le_card_of_injOn oth
              · intro a ha
                have h := (mem_filter.mp ha).2
                have : oth a = tp b ∨ oth a = bt b := by
                  rcases h with h | h
                  · exact Or.inl h.symm
                  · exact Or.inr h.symm
                simpa using this
              · intro a ha a' ha' e
                obtain ⟨aS, _⟩ := mem_filter.mp (mem_coe.mp ha)
                obtain ⟨aS', _⟩ := mem_filter.mp (mem_coe.mp ha')
                obtain ⟨aT, ax⟩ := mem_filter.mp aS
                obtain ⟨aT', ax'⟩ := mem_filter.mp aS'
                exact hoth a aT a' aT' (ax.trans ax'.symm) e
          _ ≤ 2 := card_le_two
    _ = 2 * T.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem quartic_sum {ι : Type*} (X : Finset ι) (a c : ι → ℕ) (K : ℕ)
    (h : ∀ x ∈ X, (a x)^4 ≤ K * (c x)^4) :
    (∑ x ∈ X, a x)^4 ≤ K * (∑ x ∈ X, c x)^4 := by
  let κ : ℝ := √(√(K:ℝ))
  have k0 : 0 ≤ κ := Real.sqrt_nonneg _
  have k4 : κ^4 = (K:ℝ) := by
    have e1 : κ^2 = √(K:ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have e2 : (√(K:ℝ))^2 = (K:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    calc κ^4 = (κ^2)^2 := by ring
      _ = (K:ℝ) := by rw [e1, e2]
  have each : ∀ x ∈ X, (a x : ℝ) ≤ κ * c x := by
    intro x hx
    apply le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
    rw [mul_pow, k4]
    exact_mod_cast h x hx
  have total : ((∑ x ∈ X, a x : ℕ) : ℝ) ≤ κ * ((∑ x ∈ X, c x : ℕ) : ℝ) := by
    push_cast
    rw [mul_sum]
    exact sum_le_sum each
  have := pow_le_pow_left₀ (by positivity) total 4
  rw [mul_pow, k4] at this
  exact_mod_cast this

theorem edge_config (M s : ℕ) (T3 : Finset ℕ) (p q r : ℕ → ℕ)
    (rows : ∀ a ∈ T3, a ≤ M ∧ a = p a * q a * r a ∧ (p a).Prime ∧ (q a).Prime ∧
      p a ≠ q a ∧ 2 ≤ r a) :
    ∃ (U : Finset (ℕ × Bool)) (site : ℕ × Bool → ℕ), (∀ o ∈ U, o.1 ∈ T3) ∧
      (∀ o ∈ U, site o ∈ Ioc s (s+M)) ∧
      (∀ x ∈ U.image site, (∏ o ∈ U.filter (fun o => site o = x), lab p q o) ∣ x) ∧
      (∀ x ∈ U.image site, 2 ≤ (U.filter (fun o => site o = x)).card) ∧
      ∃ S : ℕ, S + (U.image site).card ≤ U.card ∧ T3.card^3 ≤ 32 * S^4 := by
  classical
  let d : ℕ → ℕ := fun a => p a * q a
  let tp : ℕ → ℕ := fun a => top s (d a) a
  let bt : ℕ → ℕ := fun a => top s (d a) a - d a
  have dpos : ∀ a ∈ T3, 0 < d a := fun a ha => by
    obtain ⟨_, _, pp, pq, _, _⟩ := rows a ha
    exact Nat.mul_pos pp.pos pq.pos
  have ddv : ∀ a ∈ T3, d a ∣ a := fun a ha => Dvd.intro (r a) (rows a ha).2.1.symm
  have d2 : ∀ a ∈ T3, 2 * d a ≤ a := fun a ha => by
    obtain ⟨_, e, _, _, _, r2⟩ := rows a ha
    have : d a * 2 ≤ d a * r a := Nat.mul_le_mul_left _ r2
    have e' : a = d a * r a := e
    omega
  have tple : ∀ a ∈ T3, 2 * d a ≤ tp a := fun a ha => by
    have := d2 a ha
    have : a ≤ tp a := Nat.le_add_left _ _
    omega
  have lt : ∀ a ∈ T3, bt a < tp a := fun a ha => by
    have := tple a ha
    have := dpos a ha
    simp only [bt, tp] at *
    omega
  have inj : ∀ a ∈ T3, ∀ a' ∈ T3, tp a = tp a' → bt a = bt a' → a = a' := by
    intro a ha a' ha' e1 e2
    have h1 := tple a ha
    have h2 := tple a' ha'
    have dd : d a = d a' := by
      simp only [bt, tp] at e1 e2 h1 h2
      omega
    simp only [tp] at e1
    rw [dd] at e1
    exact top_inj e1
  obtain ⟨σ, hσ, hsq⟩ := orient T3 tp bt lt inj
  let site : ℕ × Bool → ℕ := fun o => σ o.1
  let O := T3 ×ˢ (univ : Finset Bool)
  have lf : ∀ a, lab p q (a, false) = p a := fun a => by simp [lab]
  have ltr : ∀ a, lab p q (a, true) = q a := fun a => by simp [lab]
  have dvs : ∀ a ∈ T3, d a ∣ σ a := fun a aT => by
    rcases hσ a with h | h
    · rw [h]; exact top_dvd (ddv a aT)
    · rw [h]; exact bot_dvd (ddv a aT)
  have hl : ∀ o ∈ O, (lab p q o).Prime ∧ lab p q o ∣ site o := by
    rintro ⟨a, b⟩ ho
    have aT := (mem_product.mp ho).1
    obtain ⟨_, _, pp, pq, _, _⟩ := rows a aT
    cases b
    · show (lab p q (a, false)).Prime ∧ lab p q (a, false) ∣ σ a
      rw [lf]
      exact ⟨pp, (Dvd.intro (q a) rfl : p a ∣ d a).trans (dvs a aT)⟩
    · show (lab p q (a, true)).Prime ∧ lab p q (a, true) ∣ σ a
      rw [ltr]
      exact ⟨pq, (Dvd.intro_left (p a) rfl : q a ∣ d a).trans (dvs a aT)⟩
  obtain ⟨U, sub, hdiv, im, fc⟩ := reps O site (lab p q) hl
  have imX : U.image site = T3.image σ := by
    rw [im]
    ext x
    constructor
    · intro hx
      obtain ⟨o, ho, rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem σ (mem_product.mp ho).1
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨(a, false), mem_product.mpr ⟨ha, mem_univ _⟩, rfl⟩
  let Lx : ℕ → Finset ℕ := fun x => (O.filter (fun o => site o = x)).image (lab p q)
  have inL : ∀ a ∈ T3, p a ∈ Lx (σ a) ∧ q a ∈ Lx (σ a) := fun a aT =>
    ⟨mem_image.mpr ⟨(a, false), mem_filter.mpr ⟨mem_product.mpr ⟨aT, mem_univ _⟩, rfl⟩, lf a⟩,
     mem_image.mpr ⟨(a, true), mem_filter.mpr ⟨mem_product.mpr ⟨aT, mem_univ _⟩, rfl⟩, ltr a⟩⟩
  have h2 : ∀ x ∈ T3.image σ, 2 ≤ (Lx x).card := by
    intro x hx
    obtain ⟨a, aT, rfl⟩ := mem_image.mp hx
    exact Finset.one_lt_card.mpr ⟨p a, (inL a aT).1, q a, (inL a aT).2, (rows a aT).2.2.2.2.1⟩
  have cnt : ∀ x, (T3.filter (fun a => σ a = x)).card ≤
      2 * ((Lx x).card * (Lx x).card - (Lx x).card) := by
    intro x
    have c : (T3.filter (fun a => σ a = x)).card ≤
        ((Lx x).offDiag ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn (fun a => ((p a, q a), decide (tp a = x)))
      · intro a ha
        obtain ⟨aT, ax⟩ := mem_filter.mp (mem_coe.mp ha)
        have := inL a aT
        rw [ax] at this
        exact mem_coe.mpr (mem_product.mpr
          ⟨mem_offDiag.mpr ⟨this.1, this.2, (rows a aT).2.2.2.2.1⟩, mem_univ _⟩)
      · intro a ha a' ha' e
        obtain ⟨aT, ax⟩ := mem_filter.mp (mem_coe.mp ha)
        obtain ⟨aT', ax'⟩ := mem_filter.mp (mem_coe.mp ha')
        simp only [Prod.mk.injEq, decide_eq_decide] at e
        obtain ⟨⟨ep, eq⟩, ef⟩ := e
        have dd : d a = d a' := by simp only [d]; rw [ep, eq]
        have h1 := tple a aT
        have h2 := tple a' aT'
        have both : tp a = tp a' ∧ bt a = bt a' := by
          by_cases c : tp a = x
          · have c' := ef.mp c
            refine ⟨c.trans c'.symm, ?_⟩
            simp only [bt, tp] at c c' ⊢
            rw [dd] at c ⊢
            rw [c, c']
          · have c' : ¬ tp a' = x := fun h => c (ef.mpr h)
            have b1 : bt a = x := by
              rcases hσ a with h | h
              · exact (c (h ▸ ax)).elim
              · exact h ▸ ax
            have b2 : bt a' = x := by
              rcases hσ a' with h | h
              · exact (c' (h ▸ ax')).elim
              · exact h ▸ ax'
            refine ⟨?_, b1.trans b2.symm⟩
            simp only [bt, tp] at b1 b2 h1 h2 ⊢
            omega
        exact inj a aT a' aT' both.1 both.2
    rw [card_product, offDiag_card, card_univ, Fintype.card_bool, mul_comm] at c
    exact c
  have each : ∀ x ∈ T3.image σ, ((T3.filter (fun a => σ a = x)).card)^4 ≤
      (32 * T3.card) * ((Lx x).card - 1)^4 := by
    intro x hx
    have g := h2 x hx
    have c1 := cnt x
    have c2 := hsq x
    obtain ⟨c, hc⟩ : ∃ c, (Lx x).card = c + 1 := ⟨(Lx x).card - 1, by omega⟩
    have cpos : 1 ≤ c := by omega
    rw [hc] at c1 ⊢
    have e : (c + 1) * (c + 1) - (c + 1) = (c + 1) * c := by
      have : (c + 1) * (c + 1) = (c + 1) * c + (c + 1) := by ring
      omega
    rw [e] at c1
    have c3 : (T3.filter (fun a => σ a = x)).card ≤ 4 * c^2 := by nlinarith
    rw [Nat.add_sub_cancel]
    calc ((T3.filter (fun a => σ a = x)).card)^4
        = ((T3.filter (fun a => σ a = x)).card)^2 * ((T3.filter (fun a => σ a = x)).card)^2 := by
          ring
      _ ≤ (2 * T3.card) * (4 * c^2)^2 := Nat.mul_le_mul c2 (Nat.pow_le_pow_left c3 2)
      _ = (32 * T3.card) * c^4 := by ring
  have q4 := quartic_sum (T3.image σ) (fun x => (T3.filter (fun a => σ a = x)).card)
    (fun x => (Lx x).card - 1) (32 * T3.card) each
  rw [← card_eq_sum_card_image σ T3] at q4
  refine ⟨U, site, fun o ho => (mem_product.mp (sub ho)).1, ?_, fun x _ => hdiv x, ?_,
    ∑ x ∈ T3.image σ, ((Lx x).card - 1), ?_, ?_⟩
  · intro o ho
    have aT := (mem_product.mp (sub ho)).1
    have le := (rows o.1 aT).1
    have pos := dpos o.1 aT
    have two := d2 o.1 aT
    show σ o.1 ∈ Ioc s (s+M)
    rcases hσ o.1 with h | h
    · rw [h]; exact top_mem pos (by omega) le
    · rw [h]; exact bot_mem pos two le
  · intro x hx
    rw [imX] at hx
    rw [fc x]
    exact h2 x hx
  · rw [imX, card_eq_sum_card_image site U, imX]
    have : ∀ x ∈ T3.image σ, ((Lx x).card - 1) + 1 = (U.filter (fun o => site o = x)).card := by
      intro x hx
      rw [fc x]
      exact Nat.sub_add_cancel (le_trans (by norm_num) (h2 x hx))
    rw [← sum_congr rfl this, sum_add_distrib]
    simp
  · rcases Nat.eq_zero_or_pos T3.card with z | pos
    · rw [z]; simp
    · apply Nat.le_of_mul_le_mul_left _ pos
      calc T3.card * T3.card^3 = T3.card^4 := by ring
        _ ≤ 32 * T3.card * (∑ x ∈ T3.image σ, ((Lx x).card - 1))^4 := q4
        _ = T3.card * (32 * (∑ x ∈ T3.image σ, ((Lx x).card - 1))^4) := by ring

end Sharp708

#print axioms Sharp708.orient
#print axioms Sharp708.edge_config

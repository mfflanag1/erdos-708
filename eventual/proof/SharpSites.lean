import SharpGroup

/-!
# Long intervals: sites and two elementary configurations

* `top s d a = d*(s/d) + a` is a multiple of `d` in `(s, s+M]` when `d ∣ a`, `0 < a ≤ M`;
  `top s d a - d` is a second one when `2d ≤ a` (manuscript Section 2, "Extra cofactors").
* `reps` : one occurrence for each (site, prime label), the form in which all groups of
  distinct primes are built.
* `square_config` : rows `p² r` with `r ≥ 2` score one point each.
-/

namespace Sharp708
open Finset

def top (s d a : ℕ) : ℕ := d*(s/d) + a

theorem top_mem {M s d a : ℕ} (hd : 0 < d) (hda : d ≤ a) (le : a ≤ M) :
    top s d a ∈ Ioc s (s+M) := by
  have h1 := Nat.div_add_mod s d
  have h2 := Nat.mod_lt s hd
  rw [mem_Ioc]
  unfold top
  obtain ⟨y, hy⟩ : ∃ y, y = d*(s/d) := ⟨_, rfl⟩
  rw [← hy] at h1 ⊢
  omega

theorem bot_mem {M s d a : ℕ} (hd : 0 < d) (hda : 2*d ≤ a) (le : a ≤ M) :
    top s d a - d ∈ Ioc s (s+M) := by
  have h1 := Nat.div_add_mod s d
  have h2 := Nat.mod_lt s hd
  rw [mem_Ioc]
  unfold top
  obtain ⟨y, hy⟩ : ∃ y, y = d*(s/d) := ⟨_, rfl⟩
  rw [← hy] at h1 ⊢
  omega

theorem top_dvd {s d a : ℕ} (h : d ∣ a) : d ∣ top s d a :=
  dvd_add (dvd_mul_right _ _) h

theorem bot_dvd {s d a : ℕ} (h : d ∣ a) : d ∣ top s d a - d :=
  Nat.dvd_sub (top_dvd h) dvd_rfl

theorem top_inj {s d a a' : ℕ} (h : top s d a = top s d a') : a = a' := by
  unfold top at h; omega

theorem prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    (x : ℕ) (hd : ∀ i ∈ S, f i ∣ x)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (f i) (f j)) :
    ∏ i ∈ S, f i ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hd a (mem_insert_self _ _))
      (ih (fun i hi => hd i (mem_insert_of_mem hi))
        (fun i hi j hj => hc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)))
    exact Nat.coprime_prod_right_iff.mpr (fun i hi =>
      hc a (mem_insert_self _ _) i (mem_insert_of_mem hi) (by rintro rfl; exact ha hi))

/-- One representative occurrence for each (site, label). -/
theorem reps {α : Type*} [DecidableEq α] (O : Finset α) (site lb : α → ℕ)
    (hl : ∀ o ∈ O, (lb o).Prime ∧ lb o ∣ site o) :
    ∃ U ⊆ O, (∀ x, (∏ o ∈ U.filter (fun o => site o = x), lb o) ∣ x) ∧
      U.image site = O.image site ∧
      ∀ x, (U.filter (fun o => site o = x)).card =
        ((O.filter (fun o => site o = x)).image lb).card := by
  obtain ⟨U, sub, inj, im⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn O
    (O.image (fun o => (site o, lb o))) (by
      rw [coe_image]; exact Set.surjOn_image _ _)
  refine ⟨U, sub, ?_, ?_, ?_⟩
  · intro x
    apply prod_dvd_of_pairwise_coprime
    · intro o ho
      obtain ⟨oU, os⟩ := mem_filter.mp ho
      exact os ▸ (hl o (sub oU)).2
    · intro i hi j hj ne
      obtain ⟨iU, is⟩ := mem_filter.mp hi
      obtain ⟨jU, js⟩ := mem_filter.mp hj
      apply (Nat.coprime_primes (hl i (sub iU)).1 (hl j (sub jU)).1).mpr
      intro e
      exact ne (inj (mem_coe.mpr iU) (mem_coe.mpr jU) (by simp [is, js, e]))
  · have a := congrArg (fun S => S.image Prod.fst) im
    simpa [image_image, Function.comp_def] using a
  · intro x
    have e : (U.filter (fun o => site o = x)).image lb =
        (O.filter (fun o => site o = x)).image lb := by
      apply Subset.antisymm (image_subset_image (filter_subset_filter _ sub))
      intro l hl'
      obtain ⟨o, ho, rfl⟩ := mem_image.mp hl'
      obtain ⟨oO, os⟩ := mem_filter.mp ho
      have : (site o, lb o) ∈ U.image (fun o => (site o, lb o)) := by
        rw [im]; exact mem_image_of_mem _ oO
      obtain ⟨u, uU, ue⟩ := mem_image.mp this
      have e1 : site u = site o := congrArg Prod.fst ue
      have e2 : lb u = lb o := congrArg Prod.snd ue
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨uU, e1.trans os⟩, e2⟩
    rw [← e]
    refine (card_image_of_injOn ?_).symm
    intro i hi j hj eq
    obtain ⟨iU, is⟩ := mem_filter.mp (mem_coe.mp hi)
    obtain ⟨jU, js⟩ := mem_filter.mp (mem_coe.mp hj)
    exact inj (mem_coe.mpr iU) (mem_coe.mpr jU) (by simp [is, js, eq])

/-- Rows `p² r`, `r ≥ 2`: each row gets its own multiple of `p²`. -/
theorem square_config (M s : ℕ) (T2 : Finset ℕ) (p q r : ℕ → ℕ)
    (rows : ∀ a ∈ T2, a ≤ M ∧ a = p a * q a * r a ∧ (p a).Prime ∧ p a = q a ∧ 0 < r a) :
    ∃ (U : Finset (ℕ × Bool)) (site : ℕ × Bool → ℕ), (∀ o ∈ U, o.1 ∈ T2) ∧
      (∀ o ∈ U, site o ∈ Ioc s (s+M)) ∧
      (∀ x ∈ U.image site, (∏ o ∈ U.filter (fun o => site o = x), lab p q o) ∣ x) ∧
      (∀ x ∈ U.image site, 2 ≤ (U.filter (fun o => site o = x)).card) ∧
      T2.card + (U.image site).card ≤ U.card := by
  classical
  let st : ℕ → ℕ := fun a => top s (p a * q a) a
  let site : ℕ × Bool → ℕ := fun o => st o.1
  have dv : ∀ a ∈ T2, p a * q a ∣ a := fun a ha => by
    have e := (rows a ha).2.1
    exact Dvd.intro (r a) e.symm
  have dpos : ∀ a ∈ T2, 0 < p a * q a := fun a ha => by
    obtain ⟨_, _, pp, pq, _⟩ := rows a ha
    rw [← pq]; exact Nat.mul_pos pp.pos pp.pos
  have fib : ∀ x, (T2 ×ˢ (univ : Finset Bool)).filter (fun o => site o = x) =
      (T2.filter (fun a => st a = x)) ×ˢ (univ : Finset Bool) := by
    intro x; ext ⟨a, b⟩; simp [site]
  refine ⟨T2 ×ˢ (univ : Finset Bool), site, fun o ho => (mem_product.mp ho).1, ?_, ?_, ?_, ?_⟩
  · intro o ho
    have ha := (mem_product.mp ho).1
    have pos : 0 < o.1 := by
      obtain ⟨_, e, _, _, rp⟩ := rows o.1 ha
      rw [e]; exact Nat.mul_pos (dpos o.1 ha) rp
    exact top_mem (dpos o.1 ha) (Nat.le_of_dvd pos (dv o.1 ha)) (rows o.1 ha).1
  · intro x _
    rw [fib, prod_product]
    simp only [Fintype.prod_bool]
    apply prod_dvd_of_pairwise_coprime
    · intro a ha
      obtain ⟨aT, ax⟩ := mem_filter.mp ha
      have l1 : lab p q (a, true) = q a := by simp [lab]
      have l2 : lab p q (a, false) = p a := by simp [lab]
      rw [l1, l2, mul_comm, ← ax]
      exact top_dvd (dv a aT)
    · intro a ha a' ha' ne
      obtain ⟨aT, ax⟩ := mem_filter.mp ha
      obtain ⟨aT', ax'⟩ := mem_filter.mp ha'
      obtain ⟨_, _, pp, pq, _⟩ := rows a aT
      obtain ⟨_, _, pp', pq', _⟩ := rows a' aT'
      have pne : p a ≠ p a' := by
        intro e
        apply ne
        have : st a = st a' := ax.trans ax'.symm
        simp only [st] at this
        rw [← pq, ← pq', e] at this
        exact top_inj this
      have l1 : lab p q (a, true) = p a := by simp [lab, pq]
      have l2 : lab p q (a, false) = p a := by simp [lab]
      have l1' : lab p q (a', true) = p a' := by simp [lab, pq']
      have l2' : lab p q (a', false) = p a' := by simp [lab]
      rw [l1, l2, l1', l2']
      have c := (Nat.coprime_primes pp pp').mpr pne
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_right c c) (Nat.Coprime.mul_right c c)
  · intro x hx
    obtain ⟨⟨a, b⟩, ho, rfl⟩ := mem_image.mp hx
    have aT := (mem_product.mp ho).1
    apply Finset.one_lt_card.mpr
    exact ⟨(a, false), mem_filter.mpr ⟨mem_product.mpr ⟨aT, mem_univ _⟩, rfl⟩,
      (a, true), mem_filter.mpr ⟨mem_product.mpr ⟨aT, mem_univ _⟩, rfl⟩, by simp⟩
  · have c1 : (T2 ×ˢ (univ : Finset Bool)).card = 2 * T2.card := by
      simp [card_product, mul_comm]
    have c2 : ((T2 ×ˢ (univ : Finset Bool)).image site).card ≤ T2.card := by
      have : (T2 ×ˢ (univ : Finset Bool)).image site ⊆ T2.image st := by
        intro x hx
        obtain ⟨o, ho, rfl⟩ := mem_image.mp hx
        exact mem_image_of_mem _ (mem_product.mp ho).1
      exact (card_le_card this).trans card_image_le
    omega

end Sharp708

#print axioms Sharp708.reps
#print axioms Sharp708.square_config

import SharpSites
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Long intervals: the semiprime forest (manuscript Section 3, first two paragraphs)

Rows `a = p a * q a` with no cofactor form a graph on primes (a loop when `p a = q a`).

* `bfs` : component roots (least reachable vertex) and a parent of smaller depth.
* `forest_struct` : the breadth-first spanning forest `F`, one row per non-root vertex,
  with the sparse property `|labels S| ≥ |S| + 1` for nonempty `S ⊆ F`.
* `capreps`, `cap_dvd` : occurrences chosen with a cap on each (site, label) multiplicity.
* `forest_config` : forest rows at one multiple of their product, and each designated
  small vertex at multiplicity two at a multiple of its square: score `≥ |F| + |Des|`.
-/

namespace Sharp708
open Finset

theorem bfs (G : SimpleGraph ℕ) : ∃ (root dep par : ℕ → ℕ),
    (∀ u v, G.Reachable u v → root u = root v) ∧
    (∀ v, G.Reachable (root v) v) ∧
    (∀ v, root v ≠ v → G.Adj v (par v) ∧ dep (par v) < dep v) := by
  classical
  have ex : ∀ v, ∃ u, G.Reachable u v := fun v => ⟨v, SimpleGraph.Reachable.refl v⟩
  let root : ℕ → ℕ := fun v => Nat.find (ex v)
  have hr : ∀ v, G.Reachable (root v) v := fun v => Nat.find_spec (ex v)
  have heq : ∀ u v, G.Reachable u v → root u = root v := by
    intro u v h
    apply le_antisymm
    · exact Nat.find_min' (ex u) ((hr v).trans h.symm)
    · exact Nat.find_min' (ex v) ((hr u).trans h)
  let dep : ℕ → ℕ := fun v => G.dist v (root v)
  have step : ∀ v, root v ≠ v → ∃ u, G.Adj v u ∧ dep u < dep v := by
    intro v hv
    obtain ⟨w, hw⟩ := (hr v).symm.exists_walk_length_eq_dist
    obtain ⟨u, h, w', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (Ne.symm hv) w
    refine ⟨u, h, ?_⟩
    have e : root u = root v := heq u v h.symm.reachable
    show G.dist u (root u) < G.dist v (root v)
    rw [e, ← hw, SimpleGraph.Walk.length_cons]
    exact Nat.lt_succ_of_le (SimpleGraph.dist_le w')
  choose! par hpar using step
  exact ⟨root, dep, par, heq, hr, hpar⟩

theorem forest_struct (T1 : Finset ℕ) (p q : ℕ → ℕ) :
    ∃ (root ch : ℕ → ℕ) (F : Finset ℕ), F ⊆ T1 ∧
      (∀ a ∈ T1, root (p a) = root (q a)) ∧
      (∀ v ∈ T1.image p ∪ T1.image q,
        root v ∈ T1.image p ∪ T1.image q ∧ root (root v) = root v) ∧
      (∀ a ∈ F, (ch a = p a ∨ ch a = q a) ∧ p a ≠ q a ∧ root (ch a) ≠ ch a) ∧
      (∀ v ∈ T1.image p ∪ T1.image q, root v ≠ v → ∃ a ∈ F, ch a = v) ∧
      (∀ a ∈ F, ∀ a' ∈ F, ch a = ch a' → a = a') ∧
      (∀ S ⊆ F, S.Nonempty → S.card + 1 ≤ (S.image p ∪ S.image q).card) := by
  classical
  let G : SimpleGraph ℕ := SimpleGraph.fromRel (fun u v => ∃ a ∈ T1, p a = u ∧ q a = v)
  obtain ⟨root, dep, par, heq, hreach, hpar⟩ := bfs G
  have adjrow : ∀ u v, G.Adj u v →
      ∃ a ∈ T1, (p a = u ∧ q a = v) ∨ (p a = v ∧ q a = u) := by
    intro u v h
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, ⟨a, ha, e⟩ | ⟨a, ha, e⟩⟩
    · exact ⟨a, ha, Or.inl e⟩
    · exact ⟨a, ha, Or.inr e⟩
  have rowadj : ∀ a ∈ T1, p a ≠ q a → G.Adj (p a) (q a) := fun a ha ne =>
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne, Or.inl ⟨a, ha, rfl, rfl⟩⟩
  have ex : ∀ v, root v ≠ v →
      ∃ a, a ∈ T1 ∧ ((p a = v ∧ q a = par v) ∨ (p a = par v ∧ q a = v)) := fun v hv => by
    obtain ⟨a, ha, h⟩ := adjrow v (par v) (hpar v hv).1
    exact ⟨a, ha, h⟩
  choose! erow herow using ex
  let ch : ℕ → ℕ := fun a => if dep (q a) < dep (p a) then p a else q a
  let oth : ℕ → ℕ := fun a => if dep (q a) < dep (p a) then q a else p a
  let NR := (T1.image p ∪ T1.image q).filter (fun v => root v ≠ v)
  have chrow : ∀ v, root v ≠ v → ch (erow v) = v ∧ p (erow v) ≠ q (erow v) ∧
      dep (oth (erow v)) < dep (ch (erow v)) := by
    intro v hv
    have d := (hpar v hv).2
    rcases (herow v hv).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have lt : dep (q (erow v)) < dep (p (erow v)) := by rw [e1, e2]; exact d
      have c : ch (erow v) = p (erow v) := if_pos lt
      have o : oth (erow v) = q (erow v) := if_pos lt
      refine ⟨c.trans e1, ?_, ?_⟩
      · intro e; rw [e] at lt; exact lt_irrefl _ lt
      · rw [c, o]; exact lt
    · have lt : dep (p (erow v)) < dep (q (erow v)) := by rw [e1, e2]; exact d
      have c : ch (erow v) = q (erow v) := if_neg (not_lt.mpr lt.le)
      have o : oth (erow v) = p (erow v) := if_neg (not_lt.mpr lt.le)
      refine ⟨c.trans e2, ?_, ?_⟩
      · intro e; rw [e] at lt; exact lt_irrefl _ lt
      · rw [c, o]; exact lt
  have chor : ∀ a, (ch a = p a ∨ ch a = q a) ∧ (oth a = p a ∨ oth a = q a) := by
    intro a
    by_cases h : dep (q a) < dep (p a)
    · exact ⟨Or.inl (if_pos h), Or.inr (if_pos h)⟩
    · exact ⟨Or.inr (if_neg h), Or.inl (if_neg h)⟩
  have inF : ∀ a ∈ NR.image erow, ∃ v, root v ≠ v ∧ a = erow v := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    exact ⟨v, (mem_filter.mp hv).2, rfl⟩
  have chinj : ∀ a ∈ NR.image erow, ∀ a' ∈ NR.image erow, ch a = ch a' → a = a' := by
    intro a ha a' ha' e
    obtain ⟨v, hv, rfl⟩ := inF a ha
    obtain ⟨v', hv', rfl⟩ := inF a' ha'
    rw [(chrow v hv).1, (chrow v' hv').1] at e
    rw [e]
  refine ⟨root, ch, NR.image erow, ?_, ?_, ?_, ?_, ?_, chinj, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := inF a ha
    exact (herow v hv).1
  · intro a ha
    by_cases e : p a = q a
    · rw [e]
    · exact heq _ _ (rowadj a ha e).reachable
  · intro v hv
    refine ⟨?_, heq _ _ (hreach v)⟩
    by_cases e : root v = v
    · rw [e]; exact hv
    · obtain ⟨w⟩ := hreach v
      obtain ⟨u, h, _, _⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne e w
      obtain ⟨a, ha, h' | h'⟩ := adjrow _ _ h
      · rw [← h'.1]; exact mem_union_left _ (mem_image_of_mem _ ha)
      · rw [← h'.2]; exact mem_union_right _ (mem_image_of_mem _ ha)
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := inF a ha
    refine ⟨(chor _).1, (chrow v hv).2.1, ?_⟩
    rw [(chrow v hv).1]; exact hv
  · intro v hv ne
    exact ⟨erow v, mem_image_of_mem _ (mem_filter.mpr ⟨hv, ne⟩), (chrow v ne).1⟩
  · intro S hS hne
    obtain ⟨a0, a0S, hmin⟩ := exists_min_image S (fun a => dep (ch a)) hne
    obtain ⟨v0, hv0, rfl⟩ := inF a0 (hS a0S)
    have lt := (chrow v0 hv0).2.2
    have notin : oth (erow v0) ∉ S.image ch := by
      intro h
      obtain ⟨a, aS, e⟩ := mem_image.mp h
      have := hmin a aS
      simp only at this
      rw [e] at this
      omega
    have sub : insert (oth (erow v0)) (S.image ch) ⊆ S.image p ∪ S.image q := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rcases (chor (erow v0)).2 with e | e
        · rw [e]; exact mem_union_left _ (mem_image_of_mem _ a0S)
        · rw [e]; exact mem_union_right _ (mem_image_of_mem _ a0S)
      · obtain ⟨a, aS, rfl⟩ := mem_image.mp hx
        rcases (chor a).1 with e | e
        · rw [e]; exact mem_union_left _ (mem_image_of_mem _ aS)
        · rw [e]; exact mem_union_right _ (mem_image_of_mem _ aS)
    have c1 : (S.image ch).card = S.card :=
      card_image_of_injOn (fun a ha a' ha' e => chinj a (hS ha) a' (hS ha') e)
    calc S.card + 1 = (insert (oth (erow v0)) (S.image ch)).card := by
          rw [card_insert_of_notMem notin, c1]
      _ ≤ _ := card_le_card sub

theorem capreps {α : Type*} [DecidableEq α] (O : Finset α) (site lb : α → ℕ)
    (cap : ℕ → ℕ → ℕ) :
    ∃ U ⊆ O, ∀ x v, (U.filter (fun o => site o = x ∧ lb o = v)).card =
      min (cap x v) (O.filter (fun o => site o = x ∧ lb o = v)).card := by
  classical
  have ex : ∀ k : ℕ × ℕ, ∃ C, C ⊆ O.filter (fun o => site o = k.1 ∧ lb o = k.2) ∧
      C.card = min (cap k.1 k.2) (O.filter (fun o => site o = k.1 ∧ lb o = k.2)).card :=
    fun k => by
      obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq
        (min_le_right (cap k.1 k.2) (O.filter (fun o => site o = k.1 ∧ lb o = k.2)).card)
      exact ⟨C, hC, hc⟩
  choose C hC hcard using ex
  refine ⟨O.filter (fun o => o ∈ C (site o, lb o)), filter_subset _ _, fun x v => ?_⟩
  rw [← hcard (x, v)]
  congr 1
  ext o
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨_, h⟩, hx, hv⟩
    rw [hx, hv] at h
    exact h
  · intro h
    obtain ⟨hO, hx, hv⟩ := mem_filter.mp (hC (x, v) h)
    simp only at hx hv
    refine ⟨⟨hO, ?_⟩, hx, hv⟩
    rw [hx, hv]; exact h

theorem cap_dvd {α : Type*} [DecidableEq α] (U : Finset α) (site lb : α → ℕ)
    (hp : ∀ o ∈ U, (lb o).Prime)
    (hd : ∀ o ∈ U,
      (lb o)^(U.filter (fun o' => site o' = site o ∧ lb o' = lb o)).card ∣ site o) (x : ℕ) :
    (∏ o ∈ U.filter (fun o => site o = x), lb o) ∣ x := by
  have key : ∀ v, (∏ o ∈ (U.filter (fun o => site o = x)).filter (fun o => lb o = v), lb o) =
      v ^ (U.filter (fun o => site o = x ∧ lb o = v)).card := by
    intro v
    rw [prod_congr rfl (fun o ho => (mem_filter.mp ho).2), prod_const, filter_filter]
  rw [← Finset.prod_fiberwise_of_maps_to (g := lb)
    (t := (U.filter (fun o => site o = x)).image lb) (fun o ho => mem_image_of_mem _ ho)]
  apply prod_dvd_of_pairwise_coprime
  · intro v hv
    obtain ⟨o, ho, rfl⟩ := mem_image.mp hv
    obtain ⟨oU, ox⟩ := mem_filter.mp ho
    rw [key]
    have := hd o oU
    rw [ox] at this
    exact this
  · intro v hv v' hv' ne
    obtain ⟨o, ho, rfl⟩ := mem_image.mp hv
    obtain ⟨o', ho', rfl⟩ := mem_image.mp hv'
    rw [key, key]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp o (mem_filter.mp ho).1)
      (hp o' (mem_filter.mp ho').1)).mpr ne)

/-- Small vertices with two occurrences outside the forest. -/
noncomputable def Des (M : ℕ) (T1 F : Finset ℕ) (p q : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (T1.image p ∪ T1.image q).filter (fun v => v*v ≤ M ∧
    2 ≤ (((T1 \ F) ×ˢ (univ : Finset Bool)).filter (fun o => lab p q o = v)).card)

theorem mem_Des {M : ℕ} {T1 F : Finset ℕ} {p q : ℕ → ℕ} {v : ℕ} :
    v ∈ Des M T1 F p q ↔ v ∈ T1.image p ∪ T1.image q ∧ v*v ≤ M ∧
      2 ≤ (((T1 \ F) ×ˢ (univ : Finset Bool)).filter (fun o => lab p q o = v)).card := by
  classical
  unfold Des
  rw [mem_filter]

theorem forest_config (M s : ℕ) (T1 F : Finset ℕ) (p q : ℕ → ℕ)
    (rows : ∀ a ∈ T1, a ≤ M ∧ a = p a * q a ∧ (p a).Prime ∧ (q a).Prime)
    (sub : F ⊆ T1)
    (sparse : ∀ S ⊆ F, S.Nonempty → S.card + 1 ≤ (S.image p ∪ S.image q).card) :
    ∃ (U : Finset (ℕ × Bool)) (site : ℕ × Bool → ℕ), (∀ o ∈ U, o.1 ∈ T1) ∧
      (∀ o ∈ U, site o ∈ Ioc s (s+M)) ∧
      (∀ x ∈ U.image site, (∏ o ∈ U.filter (fun o => site o = x), lab p q o) ∣ x) ∧
      (∀ x ∈ U.image site, 2 ≤ (U.filter (fun o => site o = x)).card) ∧
      F.card + (Des M T1 F p q).card + (U.image site).card ≤ U.card := by
  classical
  let D := Des M T1 F p q
  let sp : Finset (ℕ × Bool) := (T1 \ F) ×ˢ (univ : Finset Bool)
  have lf : ∀ a, lab p q (a, false) = p a := fun a => by simp [lab]
  have ltr : ∀ a, lab p q (a, true) = q a := fun a => by simp [lab]
  have labP : ∀ o : ℕ × Bool, o.1 ∈ T1 → (lab p q o).Prime ∧ lab p q o ∣ o.1 := by
    rintro ⟨a, b⟩ ha
    obtain ⟨_, e, pp, pq⟩ := rows a ha
    cases b
    · rw [lf]; exact ⟨pp, Dvd.intro _ e.symm⟩
    · rw [ltr]; exact ⟨pq, Dvd.intro_left _ e.symm⟩
  have ex : ∀ v, ∃ o1 o2 : ℕ × Bool, v ∈ D →
      (o1 ∈ sp ∧ o2 ∈ sp ∧ lab p q o1 = v ∧ lab p q o2 = v ∧ o1 ≠ o2) := by
    intro v
    by_cases hv : v ∈ D
    · obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp (mem_Des.mp hv).2.2
      exact ⟨a, b, fun _ => ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1, (mem_filter.mp ha).2,
        (mem_filter.mp hb).2, ne⟩⟩
    · exact ⟨(0, false), (0, false), fun h => (hv h).elim⟩
  choose o1 o2 hsp using ex
  let xs : ℕ → ℕ := fun a => top s a a
  let ys : ℕ → ℕ := fun v => top s (v*v) (v*v)
  let site : ℕ × Bool → ℕ := fun o => if o.1 ∈ F then xs o.1 else ys (lab p q o)
  let O : Finset (ℕ × Bool) := (F ×ˢ (univ : Finset Bool)) ∪ (D.image o1 ∪ D.image o2)
  let cap : ℕ → ℕ → ℕ := fun x v => if v ∈ D ∧ ys v = x then 2 else 1
  obtain ⟨U, UO, hU⟩ := capreps O site (lab p q) cap
  have siteF : ∀ o : ℕ × Bool, o.1 ∈ F → site o = xs o.1 := fun o h => if_pos h
  have siteN : ∀ o : ℕ × Bool, o.1 ∉ F → site o = ys (lab p q o) := fun o h => if_neg h
  have Ocase : ∀ o ∈ O, (o.1 ∈ F ∧ site o = xs o.1) ∨
      (o.1 ∈ T1 ∧ o.1 ∉ F ∧ lab p q o ∈ D ∧ site o = ys (lab p q o)) := by
    intro o ho
    rcases mem_union.mp ho with h | h
    · have := (mem_product.mp h).1
      exact Or.inl ⟨this, siteF o this⟩
    · have : ∃ v ∈ D, o = o1 v ∨ o = o2 v := by
        rcases mem_union.mp h with h | h
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp h; exact ⟨v, hv, Or.inl rfl⟩
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp h; exact ⟨v, hv, Or.inr rfl⟩
      obtain ⟨v, hv, e⟩ := this
      obtain ⟨h1, h2, l1, l2, _⟩ := hsp v hv
      have osp : o ∈ sp ∧ lab p q o = v := by
        rcases e with rfl | rfl
        · exact ⟨h1, l1⟩
        · exact ⟨h2, l2⟩
      have m := mem_sdiff.mp (mem_product.mp osp.1).1
      exact Or.inr ⟨m.1, m.2, osp.2 ▸ hv, siteN o m.2⟩
  have inT : ∀ o ∈ U, o.1 ∈ T1 := by
    intro o ho
    rcases Ocase o (UO ho) with h | h
    · exact sub h.1
    · exact h.1
  have Dsmall : ∀ v ∈ D, v*v ≤ M := fun v hv => (mem_Des.mp hv).2.1
  have inI : ∀ o ∈ U, site o ∈ Ioc s (s+M) := by
    intro o ho
    rcases Ocase o (UO ho) with h | h
    · rw [h.2]
      obtain ⟨le, e, pp, pq⟩ := rows o.1 (sub h.1)
      have pos : 0 < o.1 := by rw [e]; exact Nat.mul_pos pp.pos pq.pos
      exact top_mem pos le_rfl le
    · rw [h.2.2.2]
      have pr := (labP o h.1).1
      exact top_mem (Nat.mul_pos pr.pos pr.pos) le_rfl (Dsmall _ h.2.2.1)
  have dvd : ∀ x, (∏ o ∈ U.filter (fun o => site o = x), lab p q o) ∣ x := by
    apply cap_dvd U site (lab p q) (fun o ho => (labP o (inT o ho)).1)
    intro o ho
    have cnt := hU (site o) (lab p q o)
    have le : (U.filter (fun o' => site o' = site o ∧ lab p q o' = lab p q o)).card ≤
        cap (site o) (lab p q o) := by rw [cnt]; exact min_le_left _ _
    by_cases c : lab p q o ∈ D ∧ ys (lab p q o) = site o
    · have c2 : cap (site o) (lab p q o) = 2 := if_pos c
      rw [c2] at le
      refine (pow_dvd_pow _ le).trans ?_
      rw [← c.2, sq]
      exact top_dvd dvd_rfl
    · have c1 : cap (site o) (lab p q o) = 1 := if_neg c
      rw [c1] at le
      refine (pow_dvd_pow _ le).trans ?_
      rw [pow_one]
      rcases Ocase o (UO ho) with h | h
      · rw [h.2]
        exact (labP o (sub h.1)).2.trans (top_dvd dvd_rfl)
      · rw [h.2.2.2]
        exact (Dvd.intro _ rfl).trans (top_dvd dvd_rfl)
  let X' : Finset ℕ := F.image xs ∪ D.image ys
  have siteX : ∀ o ∈ U, site o ∈ X' := by
    intro o ho
    rcases Ocase o (UO ho) with h | h
    · rw [h.2]; exact mem_union_left _ (mem_image_of_mem _ h.1)
    · rw [h.2.2.2]; exact mem_union_right _ (mem_image_of_mem _ h.2.2.1)
  have persite : ∀ x ∈ X', (F.filter (fun a => xs a = x)).card +
      (D.filter (fun v => ys v = x)).card + 1 ≤ (U.filter (fun o => site o = x)).card ∧
      2 ≤ (U.filter (fun o => site o = x)).card := by
    intro x hx
    let Sx := F.filter (fun a => xs a = x)
    let Dx := D.filter (fun v => ys v = x)
    let K := (Sx.image p ∪ Sx.image q) ∪ Dx
    have low : ∀ v ∈ K, (if v ∈ Dx then 2 else 1) ≤
        (U.filter (fun o => site o = x ∧ lab p q o = v)).card := by
      intro v hv
      rw [hU x v]
      by_cases vd : v ∈ Dx
      · rw [if_pos vd]
        obtain ⟨vD, vy⟩ := mem_filter.mp vd
        obtain ⟨h1, h2, l1, l2, ne⟩ := hsp v vD
        have c2 : cap x v = 2 := if_pos ⟨vD, vy⟩
        have s1 : site (o1 v) = x := by
          rw [siteN _ (mem_sdiff.mp (mem_product.mp h1).1).2, l1]; exact vy
        have s2 : site (o2 v) = x := by
          rw [siteN _ (mem_sdiff.mp (mem_product.mp h2).1).2, l2]; exact vy
        have big : 2 ≤ (O.filter (fun o => site o = x ∧ lab p q o = v)).card := by
          apply Finset.one_lt_card.mpr
          exact ⟨o1 v, mem_filter.mpr ⟨mem_union_right _ (mem_union_left _
              (mem_image_of_mem _ vD)), s1, l1⟩,
            o2 v, mem_filter.mpr ⟨mem_union_right _ (mem_union_right _
              (mem_image_of_mem _ vD)), s2, l2⟩, ne⟩
        rw [c2]; exact le_min le_rfl big
      · rw [if_neg vd]
        have vL : v ∈ Sx.image p ∪ Sx.image q := (mem_union.mp hv).resolve_right vd
        have one : 1 ≤ (O.filter (fun o => site o = x ∧ lab p q o = v)).card := by
          apply Finset.card_pos.mpr
          rcases mem_union.mp vL with h | h
          · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
            obtain ⟨aF, ax⟩ := mem_filter.mp ha
            exact ⟨(a, false), mem_filter.mpr ⟨mem_union_left _ (mem_product.mpr
              ⟨aF, mem_univ _⟩), (siteF (a, false) aF).trans ax, lf a⟩⟩
          · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
            obtain ⟨aF, ax⟩ := mem_filter.mp ha
            exact ⟨(a, true), mem_filter.mpr ⟨mem_union_left _ (mem_product.mpr
              ⟨aF, mem_univ _⟩), (siteF (a, true) aF).trans ax, ltr a⟩⟩
        have c1 : 1 ≤ cap x v := by
          show 1 ≤ (if v ∈ D ∧ ys v = x then 2 else 1)
          split_ifs <;> norm_num
        exact le_min c1 one
    have sumK : ∑ v ∈ K, (U.filter (fun o => site o = x ∧ lab p q o = v)).card ≤
        (U.filter (fun o => site o = x)).card := by
      have e := Finset.card_eq_sum_card_fiberwise
        (s := U.filter (fun o => site o = x ∧ lab p q o ∈ K)) (t := K) (f := lab p q)
        (fun o ho => (mem_filter.mp ho).2.2)
      have fib : ∀ v ∈ K, ((U.filter (fun o => site o = x ∧ lab p q o ∈ K)).filter
          (fun o => lab p q o = v)).card =
          (U.filter (fun o => site o = x ∧ lab p q o = v)).card := by
        intro v hv
        congr 1
        ext o
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨h1, h2, h4⟩
        · rintro ⟨h1, h2, h4⟩; exact ⟨⟨h1, h2, h4 ▸ hv⟩, h4⟩
      rw [← sum_congr rfl fib, ← e]
      apply card_le_card
      intro o ho
      obtain ⟨h1, h2, _⟩ := mem_filter.mp ho
      exact mem_filter.mpr ⟨h1, h2⟩
    have sumlow : K.card + Dx.card ≤ ∑ v ∈ K, (if v ∈ Dx then 2 else 1) := by
      have split : ∀ v ∈ K, (if v ∈ Dx then 2 else 1) = 1 + (if v ∈ Dx then 1 else 0) := by
        intro v _; split_ifs <;> rfl
      rw [sum_congr rfl split, sum_add_distrib, ← card_filter]
      have h1 : Dx ⊆ K.filter (fun v => v ∈ Dx) := fun v hv =>
        mem_filter.mpr ⟨mem_union_right _ hv, hv⟩
      have h2 := card_le_card h1
      simp only [sum_const, smul_eq_mul, mul_one]
      omega
    have nonemp : Sx.Nonempty ∨ Dx.Nonempty := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨a, aF, ax⟩ := mem_image.mp h
        exact Or.inl ⟨a, mem_filter.mpr ⟨aF, ax⟩⟩
      · obtain ⟨v, vD, vy⟩ := mem_image.mp h
        exact Or.inr ⟨v, mem_filter.mpr ⟨vD, vy⟩⟩
    have Kbig : Sx.card + 1 ≤ K.card := by
      by_cases ne : Sx.Nonempty
      · exact (sparse Sx (filter_subset _ _) ne).trans (card_le_card subset_union_left)
      · have z : Sx.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
        have dn : Dx.Nonempty := nonemp.resolve_left ne
        have kp : 0 < K.card :=
          (card_pos.mpr dn).trans_le (card_le_card (subset_union_right : Dx ⊆ K))
        omega
    have pos : 1 ≤ Sx.card + Dx.card := by
      rcases nonemp with h | h
      · have := card_pos.mpr h; omega
      · have := card_pos.mpr h; omega
    have chain : K.card + Dx.card ≤ (U.filter (fun o => site o = x)).card :=
      sumlow.trans ((sum_le_sum low).trans sumK)
    constructor
    · show Sx.card + Dx.card + 1 ≤ _
      omega
    · omega
  refine ⟨U, site, inT, inI, fun x _ => dvd x, ?_, ?_⟩
  · intro x hx
    obtain ⟨o, ho, rfl⟩ := mem_image.mp hx
    exact (persite _ (siteX o ho)).2
  · have e := Finset.card_eq_sum_card_fiberwise (s := U) (t := X') (f := site) siteX
    have eF := Finset.card_eq_sum_card_fiberwise (s := F) (t := X') (f := xs)
      (fun a ha => mem_union_left _ (mem_image_of_mem _ ha))
    have eD := Finset.card_eq_sum_card_fiberwise (s := D) (t := X') (f := ys)
      (fun v hv => mem_union_right _ (mem_image_of_mem _ hv))
    have imle : (U.image site).card ≤ X'.card := card_le_card (fun x hx => by
      obtain ⟨o, ho, rfl⟩ := mem_image.mp hx; exact siteX o ho)
    have tot : ∑ x ∈ X', ((F.filter (fun a => xs a = x)).card +
        (D.filter (fun v => ys v = x)).card + 1) ≤
        ∑ x ∈ X', (U.filter (fun o => site o = x)).card :=
      sum_le_sum (fun x hx => (persite x hx).1)
    rw [sum_add_distrib, sum_add_distrib, ← eF, ← eD, ← e] at tot
    simp only [sum_const, smul_eq_mul, mul_one] at tot
    show F.card + D.card + _ ≤ _
    omega

end Sharp708

#print axioms Sharp708.forest_struct
#print axioms Sharp708.forest_config

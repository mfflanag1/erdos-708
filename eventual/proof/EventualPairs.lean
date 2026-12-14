import SharpBlocks.ColoredFormula
import EventualCover

/-!
# Eventual exact value: pair rows through the colored envelope

Rows are indexed by distinct naturals `a ∈ R` and carry two primes `p a`, `q a` with
`p a * q a ∣ a`, `0 < a ≤ M`. The row `a` is sent to the site
`rsite a = top st (p a * q a) a ∈ (st, st+M]`, a multiple of `p a * q a`; rows with the same
product get different sites. The sites are the *colors* of John Tripodo's colored
parallel-edge envelope (`SharpBlocks/`, see `SharpBlocks/PROVENANCE.md`), and the rows at a
site are its edges. Loops may not repeat across colors there, so of the loop rows `v * v` only
the least one (`dmin v`) enters the graph; the others (`extraRows`) each earn one point on
their own multiple of `v²`.

Main result: `pair_cover`, a cover of `∏ p a * q a` by sites and single leftover primes saving
`σ` places with `6·#rows ≤ (σ+1)(σ+2)` once `#rows ≥ 18`. No distinctness of the products and
no asymptotics are needed. This replaces Section 2 and Section 2.1 of `Eventual708.tex`.
-/

namespace Eventual708
open Finset Sym2 Erdos708.SharpBlocks.ColoredGraph
open Erdos708.SharpBlocks (H F H_seven H_mono H_eq_F)

noncomputable section
open scoped Classical

/-- Rows carrying two primes. -/
def PairRows (M : ℕ) (R : Finset ℕ) (p q : ℕ → ℕ) : Prop :=
  ∀ a ∈ R, 0 < a ∧ a ≤ M ∧ (p a).Prime ∧ (q a).Prime ∧ p a * q a ∣ a

/-- The canonical multiple of `p a * q a` attached to the row `a`. -/
def rsite (st : ℕ) (p q : ℕ → ℕ) (a : ℕ) : ℕ := Sharp708.top st (p a * q a) a

/-- The least loop row at the prime `v`. -/
def dmin (R : Finset ℕ) (p q : ℕ → ℕ) (v : ℕ) : ℕ := sInf {a | a ∈ R ∧ p a = v ∧ q a = v}

/-- Loop rows other than the least one at their prime. -/
def extraRows (R : Finset ℕ) (p q : ℕ → ℕ) : Finset ℕ :=
  R.filter (fun a => p a = q a ∧ a ≠ dmin R p q (p a))

/-- The rows entering the colored graph. -/
def graphRows (R : Finset ℕ) (p q : ℕ → ℕ) : Finset ℕ :=
  R.filter (fun a => ¬ (p a = q a ∧ a ≠ dmin R p q (p a)))

def colors (st : ℕ) (R : Finset ℕ) (p q : ℕ → ℕ) : Finset ℕ :=
  (graphRows R p q).image (rsite st p q)

def colorE (st : ℕ) (R : Finset ℕ) (p q : ℕ → ℕ) (x : ℕ) : Finset (Sym2 ℕ) :=
  ((graphRows R p q).filter (fun a => rsite st p q a = x)).image (fun a => s(p a, q a))

/-- Primes whose square fits. -/
def low (M : ℕ) : Finset ℕ := (Icc 1 M).filter (fun v => v * v ≤ M)

variable {st M : ℕ} {R : Finset ℕ} {p q : ℕ → ℕ}

theorem rsite_mem (h : PairRows M R p q) {a : ℕ} (ha : a ∈ R) :
    rsite st p q a ∈ Ioc st (st+M) := by
  obtain ⟨a0, aM, pp, pq, dv⟩ := h a ha
  exact Sharp708.top_mem (Nat.mul_pos pp.pos pq.pos) (Nat.le_of_dvd a0 dv) aM

theorem rsite_dvd {a : ℕ} (h : p a * q a ∣ a) : p a * q a ∣ rsite st p q a :=
  Sharp708.top_dvd h

theorem rsite_inj {a a' : ℕ} (e : p a * q a = p a' * q a')
    (h : rsite st p q a = rsite st p q a') : a = a' := by
  unfold rsite at h
  rw [e] at h
  exact Sharp708.top_inj h

theorem sym_prod {a a' : ℕ} (h : s(p a, q a) = s(p a', q a')) :
    p a * q a = p a' * q a' := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, mul_comm]

theorem diag_row {a v : ℕ} (h : s(p a, q a) = Sym2.diag v) : p a = v ∧ q a = v := by
  have h' : s(p a, q a) = s(v, v) := h
  rcases Sym2.eq_iff.mp h' with h | h <;> exact h

theorem dmin_mem {v : ℕ} (h : ∃ a ∈ R, p a = v ∧ q a = v) :
    dmin R p q v ∈ R ∧ p (dmin R p q v) = v ∧ q (dmin R p q v) = v := by
  obtain ⟨a, ha, h1, h2⟩ := h
  exact Nat.sInf_mem (s := {a | a ∈ R ∧ p a = v ∧ q a = v}) ⟨a, ha, h1, h2⟩

theorem card_rows : (extraRows R p q).card + (graphRows R p q).card = R.card :=
  Finset.card_filter_add_card_filter_not (s := R) (fun a => p a = q a ∧ a ≠ dmin R p q (p a))

theorem graph_sub : graphRows R p q ⊆ R := filter_subset _ _

theorem extra_sub : extraRows R p q ⊆ R := filter_subset _ _

theorem graph_loop {a : ℕ} (ha : a ∈ graphRows R p q) (hl : p a = q a) :
    a = dmin R p q (p a) := by
  by_contra hne
  exact (mem_filter.mp ha).2 ⟨hl, hne⟩

theorem mem_colorE {x : ℕ} {e : Sym2 ℕ} : e ∈ colorE st R p q x ↔
    ∃ a ∈ graphRows R p q, rsite st p q a = x ∧ s(p a, q a) = e := by
  unfold colorE
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hx⟩, he⟩
    exact ⟨a, ha, hx, he⟩
  · rintro ⟨a, ha, hx, he⟩
    exact ⟨a, ⟨ha, hx⟩, he⟩

theorem injOn_fiber (x : ℕ) : Set.InjOn (fun a => s(p a, q a))
    (((graphRows R p q).filter (fun a => rsite st p q a = x) : Finset ℕ) : Set ℕ) := by
  intro a ha a' ha' h
  have h1 := (mem_filter.mp (mem_coe.mp ha)).2
  have h2 := (mem_filter.mp (mem_coe.mp ha')).2
  exact rsite_inj (sym_prod h) (h1.trans h2.symm)

theorem card_colorE (x : ℕ) : (colorE st R p q x).card =
    ((graphRows R p q).filter (fun a => rsite st p q a = x)).card :=
  card_image_of_injOn (injOn_fiber x)

theorem edgeTotal_eq :
    edgeTotal (colors st R p q) (colorE st R p q) = (graphRows R p q).card := by
  unfold edgeTotal colors
  rw [Finset.card_eq_sum_card_image (rsite st p q) (graphRows R p q)]
  exact Finset.sum_congr rfl (fun x _ => card_colorE x)

theorem valid (h : PairRows M R p q) :
    Valid (colors st R p q) (colorE st R p q) (low M) := by
  refine ⟨?_, ?_⟩
  · intro x _ u w huw
    obtain ⟨a, ha, _, he⟩ := mem_colorE.mp huw
    obtain ⟨a0, aM, pp, pq, dv⟩ := h a (graph_sub ha)
    have le : p a * q a ≤ M := (Nat.le_of_dvd a0 dv).trans aM
    have key : p a ∈ low M ∨ q a ∈ low M := by
      rcases le_total (p a) (q a) with hpq | hpq
      · left
        unfold low
        rw [mem_filter, mem_Icc]
        exact ⟨⟨pp.one_le, (Nat.le_mul_of_pos_right _ pq.pos).trans le⟩,
          (Nat.mul_le_mul_left _ hpq).trans le⟩
      · right
        unfold low
        rw [mem_filter, mem_Icc]
        exact ⟨⟨pq.one_le, (Nat.le_mul_of_pos_left _ pp.pos).trans le⟩,
          (Nat.mul_le_mul_right _ hpq).trans le⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact key
    · rw [← h1, ← h2]
      exact key.symm
  · intro x _ x' _ hne v ⟨h1, h2⟩
    obtain ⟨a, ha, hx, he⟩ := mem_colorE.mp h1
    obtain ⟨a', ha', hx', he'⟩ := mem_colorE.mp h2
    obtain ⟨e1, e2⟩ := diag_row he
    obtain ⟨e1', e2'⟩ := diag_row he'
    have ea := graph_loop ha (e1.trans e2.symm)
    have ea' := graph_loop ha' (e1'.trans e2'.symm)
    rw [e1] at ea
    rw [e1'] at ea'
    apply hne
    rw [← hx, ← hx', ea, ea']

theorem localDegree_eq (x v : ℕ) : localDegree (colorE st R p q x) v =
    (((graphRows R p q).filter (fun a => rsite st p q a = x)).filter (fun a => p a = v)).card +
    (((graphRows R p q).filter (fun a => rsite st p q a = x)).filter (fun a => q a = v)).card := by
  have e1 : ((colorE st R p q x).filter (fun e => v ∈ e)).card =
      (((graphRows R p q).filter (fun a => rsite st p q a = x)).filter
        (fun a => p a = v ∨ q a = v)).card := by
    unfold colorE
    rw [Finset.filter_image, card_image_of_injOn]
    · congr 1
      apply filter_congr
      intro a _
      simp only [Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    · intro a ha a' ha' h
      exact injOn_fiber x (mem_coe.mpr (mem_filter.mp (mem_coe.mp ha)).1)
        (mem_coe.mpr (mem_filter.mp (mem_coe.mp ha')).1) h
  have e2 : (if Sym2.diag v ∈ colorE st R p q x then 1 else 0) =
      (((graphRows R p q).filter (fun a => rsite st p q a = x)).filter
        (fun a => p a = v ∧ q a = v)).card := by
    by_cases hd : Sym2.diag v ∈ colorE st R p q x
    · rw [if_pos hd]
      obtain ⟨a, ha, hx, he⟩ := mem_colorE.mp hd
      have hv := diag_row he
      symm
      rw [Finset.card_eq_one]
      refine ⟨a, ?_⟩
      ext a'
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨ha', h1, h2⟩
        exact rsite_inj (by rw [h1, h2, hv.1, hv.2]) ((mem_filter.mp ha').2.trans hx.symm)
      · rintro rfl
        exact ⟨mem_filter.mpr ⟨ha, hx⟩, hv⟩
    · rw [if_neg hd]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro a ha ⟨h1, h2⟩
      apply hd
      refine mem_colorE.mpr ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, ?_⟩
      rw [h1, h2]
      rfl
  unfold localDegree
  rw [e1, e2, Finset.filter_or, Finset.filter_and]
  exact Finset.card_union_add_card_inter _ _

theorem degree_eq (v : ℕ) : degree (colors st R p q) (colorE st R p q) v =
    ((graphRows R p q).filter (fun a => p a = v)).card +
    ((graphRows R p q).filter (fun a => q a = v)).card := by
  have hf : ∀ f : ℕ → ℕ, ∑ x ∈ colors st R p q,
      (((graphRows R p q).filter (fun a => rsite st p q a = x)).filter (fun a => f a = v)).card =
      ((graphRows R p q).filter (fun a => f a = v)).card := by
    intro f
    rw [Finset.card_eq_sum_card_fiberwise (f := rsite st p q) (t := colors st R p q)
      (s := (graphRows R p q).filter (fun a => f a = v))
      (fun a ha => mem_image_of_mem _ (mem_filter.mp ha).1)]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.filter_comm]
  unfold degree
  simp only [localDegree_eq]
  rw [Finset.sum_add_distrib, hf p, hf q]

/-! ### Upgrade events -/

/-- The site at which a heavy prime is raised to multiplicity two. -/
def ev (st : ℕ) (R : Finset ℕ) (p q : ℕ → ℕ) (v : ℕ) : ℕ :=
  if (∃ a ∈ R, p a = v ∧ q a = v) then Sharp708.top st (v*v) (dmin R p q v)
  else Sharp708.top st (v*v) (v*v)

/-- One event `(site, prime)` for each heavy prime and for each extra loop row. -/
def events (st M : ℕ) (R : Finset ℕ) (p q : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (heavy (colors st R p q) (colorE st R p q) (low M)).image (fun v => (ev st R p q v, v)) ∪
  (extraRows R p q).image (fun a => (rsite st p q a, p a))

def base (st : ℕ) (R : Finset ℕ) (p q : ℕ → ℕ) (x v : ℕ) : ℕ :=
  if v ∈ support (colorE st R p q x) then 1 else 0

/-- The exponent table: two at an event, otherwise one for each prime of the color. -/
def mult (st M : ℕ) (R : Finset ℕ) (p q : ℕ → ℕ) (x v : ℕ) : ℕ :=
  if (x, v) ∈ events st M R p q then 2 else base st R p q x v

theorem base_le (x v : ℕ) : base st R p q x v ≤ 1 := by
  unfold base
  split_ifs <;> omega

theorem support_row {x v : ℕ} (h : v ∈ support (colorE st R p q x)) :
    ∃ a ∈ graphRows R p q, rsite st p q a = x ∧ (v = p a ∨ v = q a) := by
  obtain ⟨e, he, hv⟩ := mem_support.mp h
  obtain ⟨a, ha, hx, rfl⟩ := mem_colorE.mp he
  exact ⟨a, ha, hx, Sym2.mem_iff.mp hv⟩

theorem ev_loop {v : ℕ} (h : ∃ a ∈ R, p a = v ∧ q a = v) :
    ev st R p q v = rsite st p q (dmin R p q v) ∧ dmin R p q v ∈ graphRows R p q ∧
      Sym2.diag v ∈ colorE st R p q (ev st R p q v) := by
  obtain ⟨dR, d1, d2⟩ := dmin_mem h
  have e : ev st R p q v = rsite st p q (dmin R p q v) := by
    unfold ev rsite
    rw [if_pos h, d1, d2]
  have g : dmin R p q v ∈ graphRows R p q := by
    refine mem_filter.mpr ⟨dR, ?_⟩
    rintro ⟨_, hne⟩
    rw [d1] at hne
    exact hne rfl
  refine ⟨e, g, mem_colorE.mpr ⟨_, g, e.symm, ?_⟩⟩
  rw [d1, d2]
  rfl

theorem ev_mem (hr : PairRows M R p q) {v : ℕ} (hv : v ∈ low M) :
    ev st R p q v ∈ Ioc st (st+M) ∧ v*v ∣ ev st R p q v := by
  obtain ⟨hI, hsq⟩ := mem_filter.mp hv
  have v1 : 1 ≤ v := (mem_Icc.mp hI).1
  have vpos : 0 < v*v := Nat.mul_pos v1 v1
  by_cases h : ∃ a ∈ R, p a = v ∧ q a = v
  · obtain ⟨dR, d1, d2⟩ := dmin_mem h
    obtain ⟨a0, aM, _, _, dv⟩ := hr _ dR
    rw [d1, d2] at dv
    unfold ev
    rw [if_pos h]
    exact ⟨Sharp708.top_mem vpos (Nat.le_of_dvd a0 dv) aM, Sharp708.top_dvd dv⟩
  · unfold ev
    rw [if_neg h]
    exact ⟨Sharp708.top_mem vpos le_rfl hsq, Sharp708.top_dvd dvd_rfl⟩

theorem extra_ne_ev {a : ℕ} (ha : a ∈ extraRows R p q) :
    rsite st p q a ≠ ev st R p q (p a) := by
  obtain ⟨aR, hl, hne⟩ := mem_filter.mp ha
  intro h
  have loop : ∃ a' ∈ R, p a' = p a ∧ q a' = p a := ⟨a, aR, rfl, hl.symm⟩
  unfold ev rsite at h
  rw [if_pos loop, ← hl] at h
  exact hne (Sharp708.top_inj h)

theorem event_site (hr : PairRows M R p q) {e : ℕ × ℕ} (he : e ∈ events st M R p q) :
    e.1 ∈ Ioc st (st+M) ∧ e.2 * e.2 ∣ e.1 := by
  rcases mem_union.mp he with h | h
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact ev_mem hr (mem_heavy.mp hv).1
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    obtain ⟨aR, hl, _⟩ := mem_filter.mp ha
    refine ⟨rsite_mem hr aR, ?_⟩
    have := rsite_dvd (st := st) (hr a aR).2.2.2.2
    rwa [← hl] at this

theorem card_events : (events st M R p q).card =
    (heavy (colors st R p q) (colorE st R p q) (low M)).card + (extraRows R p q).card := by
  unfold events
  rw [card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn]
  · intro a ha a' ha' h
    obtain ⟨_, hl, _⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨_, hl', _⟩ := mem_filter.mp (mem_coe.mp ha')
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact rsite_inj (by rw [← hl, ← hl', h2]) h1
  · intro v _ v' _ h
    exact (Prod.mk.inj h).2
  · rw [disjoint_left]
    intro e h1 h2
    obtain ⟨v, _, rfl⟩ := mem_image.mp h1
    obtain ⟨a, ha, h⟩ := mem_image.mp h2
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    rw [← e2] at e1
    exact extra_ne_ev ha e1

theorem heavy_prime {v : ℕ} (hv : v ∈ heavy (colors st R p q) (colorE st R p q) (low M)) :
    v ∈ R.image p ∪ R.image q := by
  rcases (mem_heavy.mp hv).2 with ⟨x, _, hd⟩ | hs
  · obtain ⟨a, ha, _, he⟩ := mem_colorE.mp hd
    exact mem_union_left _ (mem_image.mpr ⟨a, graph_sub ha, (diag_row he).1⟩)
  · have hdeg := degree_eq_surplus_add_incidence (colors st R p q) (colorE st R p q) v
    rw [degree_eq] at hdeg
    by_cases hp0 : 0 < ((graphRows R p q).filter (fun a => p a = v)).card
    · obtain ⟨a, ha⟩ := card_pos.mp hp0
      obtain ⟨hg, rfl⟩ := mem_filter.mp ha
      exact mem_union_left _ (mem_image_of_mem _ (graph_sub hg))
    · have hq0 : 0 < ((graphRows R p q).filter (fun a => q a = v)).card := by omega
      obtain ⟨a, ha⟩ := card_pos.mp hq0
      obtain ⟨hg, rfl⟩ := mem_filter.mp ha
      exact mem_union_right _ (mem_image_of_mem _ (graph_sub hg))

/-! ### Supply -/

theorem supply_split (v : ℕ) : supply R p q v =
    ((graphRows R p q).filter (fun a => p a = v)).card +
    ((graphRows R p q).filter (fun a => q a = v)).card +
    2 * ((extraRows R p q).filter (fun a => p a = v)).card := by
  have hs : ∀ f : ℕ → ℕ, (R.filter (fun a => f a = v)).card =
      ((extraRows R p q).filter (fun a => f a = v)).card +
      ((graphRows R p q).filter (fun a => f a = v)).card := by
    intro f
    rw [← Finset.card_filter_add_card_filter_not (s := R.filter (fun a => f a = v))
      (fun a => p a = q a ∧ a ≠ dmin R p q (p a))]
    unfold extraRows graphRows
    congr 1 <;> rw [Finset.filter_comm]
  have hq : ((extraRows R p q).filter (fun a => q a = v)).card =
      ((extraRows R p q).filter (fun a => p a = v)).card := by
    congr 1
    apply filter_congr
    intro a ha
    rw [(mem_filter.mp ha).2.1]
  unfold supply
  rw [hs p, hs q, hq]
  omega

theorem sum_le_union {X S1 S2 : Finset ℕ} (f : ℕ → ℕ) (sub : X ⊆ S1 ∪ S2) :
    ∑ x ∈ X, f x ≤ ∑ x ∈ S1, f x + ∑ x ∈ S2, f x := by
  have h1 := Finset.sum_le_sum_of_subset (f := f) sub
  have h2 := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := f)
  omega

theorem event_sum (X : Finset ℕ) (v : ℕ) :
    ∑ x ∈ X, (if (x, v) ∈ events st M R p q then 2 - base st R p q x v else 0) ≤
      (if v ∈ heavy (colors st R p q) (colorE st R p q) (low M)
        then 2 - base st R p q (ev st R p q v) v else 0) +
      2 * ((extraRows R p q).filter (fun a => p a = v)).card := by
  rw [← Finset.sum_filter]
  have h4 : ∑ x ∈ ((extraRows R p q).filter (fun a => p a = v)).image (rsite st p q),
      (2 - base st R p q x v) ≤ 2 * ((extraRows R p q).filter (fun a => p a = v)).card := by
    calc _ ≤ (((extraRows R p q).filter (fun a => p a = v)).image (rsite st p q)).card • 2 :=
          Finset.sum_le_card_nsmul _ _ _ (fun x _ => Nat.sub_le _ _)
      _ ≤ _ := by
          rw [smul_eq_mul, mul_comm]
          exact Nat.mul_le_mul_left _ card_image_le
  have mem2 : ∀ x, (x, v) ∈ (extraRows R p q).image (fun a => (rsite st p q a, p a)) →
      x ∈ ((extraRows R p q).filter (fun a => p a = v)).image (rsite st p q) := by
    intro x h
    obtain ⟨a, ha, h'⟩ := mem_image.mp h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h'
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, e2⟩, e1⟩
  by_cases hh : v ∈ heavy (colors st R p q) (colorE st R p q) (low M)
  · rw [if_pos hh]
    have sub : X.filter (fun x => (x, v) ∈ events st M R p q) ⊆
        {ev st R p q v} ∪ ((extraRows R p q).filter (fun a => p a = v)).image (rsite st p q) := by
      intro x hx
      rcases mem_union.mp (mem_filter.mp hx).2 with h | h
      · obtain ⟨v', _, h'⟩ := mem_image.mp h
        obtain ⟨e1, e2⟩ := Prod.mk.inj h'
        rw [e2] at e1
        exact mem_union_left _ (mem_singleton.mpr e1.symm)
      · exact mem_union_right _ (mem2 x h)
    have := sum_le_union (fun x => 2 - base st R p q x v) sub
    rw [Finset.sum_singleton] at this
    beta_reduce at this
    omega
  · rw [if_neg hh]
    have sub : X.filter (fun x => (x, v) ∈ events st M R p q) ⊆
        ∅ ∪ ((extraRows R p q).filter (fun a => p a = v)).image (rsite st p q) := by
      intro x hx
      rcases mem_union.mp (mem_filter.mp hx).2 with h | h
      · obtain ⟨v', hv', h'⟩ := mem_image.mp h
        rw [(Prod.mk.inj h').2] at hv'
        exact (hh hv').elim
      · exact mem_union_right _ (mem2 x h)
    have := sum_le_union (fun x => 2 - base st R p q x v) sub
    rw [Finset.sum_empty] at this
    beta_reduce at this
    omega

theorem heavy_cost (v : ℕ) :
    (if v ∈ heavy (colors st R p q) (colorE st R p q) (low M)
      then 2 - base st R p q (ev st R p q v) v else 0) ≤
    surplus (colors st R p q) (colorE st R p q) v := by
  split_ifs with hh
  · by_cases loop : ∃ a ∈ R, p a = v ∧ q a = v
    · obtain ⟨e, g, hd⟩ := ev_loop (st := st) loop
      have hsup : v ∈ support (colorE st R p q (ev st R p q v)) :=
        mem_support.mpr ⟨_, hd, Sym2.mem_mk_left v v⟩
      have hb : base st R p q (ev st R p q v) v = 1 := by
        unfold base
        rw [if_pos hsup]
      have hcol : ev st R p q v ∈ colors st R p q := by
        rw [e]
        exact mem_image_of_mem _ g
      have hld : 2 ≤ localDegree (colorE st R p q (ev st R p q v)) v := by
        unfold localDegree
        rw [if_pos hd]
        have : 0 < ((colorE st R p q (ev st R p q v)).filter (fun e => v ∈ e)).card :=
          card_pos.mpr ⟨_, mem_filter.mpr ⟨hd, Sym2.mem_mk_left v v⟩⟩
        omega
      have := Finset.single_le_sum (f := fun i => localDegree (colorE st R p q i) v - 1)
        (fun _ _ => Nat.zero_le _) hcol
      dsimp only at this
      unfold surplus
      rw [hb]
      omega
    · have h2 : 2 ≤ surplus (colors st R p q) (colorE st R p q) v := by
        rcases (mem_heavy.mp hh).2 with ⟨x, _, hd⟩ | h
        · obtain ⟨a, ha, _, he⟩ := mem_colorE.mp hd
          exact (loop ⟨a, graph_sub ha, diag_row he⟩).elim
        · exact h
      omega
  · exact Nat.zero_le _

/-- The column sums of the table are within the supply. -/
theorem mult_supply (X : Finset ℕ) (v : ℕ) :
    ∑ x ∈ X, mult st M R p q x v ≤ supply R p q v := by
  have pt : ∀ x, mult st M R p q x v ≤ base st R p q x v +
      (if (x, v) ∈ events st M R p q then 2 - base st R p q x v else 0) := by
    intro x
    have := base_le (st := st) (R := R) (p := p) (q := q) x v
    unfold mult
    split_ifs <;> omega
  have hA : ∑ x ∈ X, base st R p q x v ≤
      (incidentColors (colors st R p q) (colorE st R p q) v).card := by
    unfold base
    rw [← Finset.card_filter]
    apply card_le_card
    intro x hx
    obtain ⟨_, hs⟩ := mem_filter.mp hx
    obtain ⟨a, ha, hxa, _⟩ := support_row hs
    unfold incidentColors
    exact mem_filter.mpr ⟨mem_image.mpr ⟨a, ha, hxa⟩, hs⟩
  have hB := event_sum (st := st) (M := M) (R := R) (p := p) (q := q) X v
  have hC := heavy_cost (st := st) (M := M) (R := R) (p := p) (q := q) v
  have hdeg := degree_eq_surplus_add_incidence (colors st R p q) (colorE st R p q) v
  rw [degree_eq] at hdeg
  have hsp := supply_split (R := R) (p := p) (q := q) v
  have h0 := Finset.sum_le_sum (fun x (_ : x ∈ X) => pt x)
  rw [Finset.sum_add_distrib] at h0
  omega

/-! ### Score -/

theorem support_sub (x : ℕ) : support (colorE st R p q x) ⊆ R.image p ∪ R.image q := by
  intro v hv
  obtain ⟨a, ha, _, h | h⟩ := support_row hv
  · exact mem_union_left _ (mem_image.mpr ⟨a, graph_sub ha, h.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨a, graph_sub ha, h.symm⟩)

theorem sum_base (x : ℕ) : ∑ v ∈ R.image p ∪ R.image q, base st R p q x v =
    (support (colorE st R p q x)).card := by
  unfold base
  rw [← Finset.card_filter]
  congr 1
  ext v
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨support_sub x h, h⟩⟩

theorem score :
    (colors st R p q ∪ (events st M R p q).image Prod.fst).card + (events st M R p q).card +
      ∑ c ∈ colors st R p q, localCredit (colorE st R p q c) ≤
    ∑ x ∈ colors st R p q ∪ (events st M R p q).image Prod.fst,
      ∑ v ∈ R.image p ∪ R.image q, mult st M R p q x v := by
  obtain ⟨X, hX⟩ : ∃ X, X = colors st R p q ∪ (events st M R p q).image Prod.fst := ⟨_, rfl⟩
  obtain ⟨Pr, hPr⟩ : ∃ Pr, Pr = R.image p ∪ R.image q := ⟨_, rfl⟩
  obtain ⟨Ev, hEv⟩ : ∃ Ev, Ev = events st M R p q := ⟨_, rfl⟩
  rw [← hX, ← hPr]
  have sub : Ev ⊆ X ×ˢ Pr := by
    intro e he
    rw [hEv] at he
    rw [mem_product]
    refine ⟨by rw [hX]; exact mem_union_right _ (mem_image_of_mem _ he), ?_⟩
    rw [hPr]
    rcases mem_union.mp he with h | h
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      exact heavy_prime hv
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image_of_mem _ (extra_sub ha))
  have e0 : ∑ x ∈ X, ∑ v ∈ Pr, mult st M R p q x v =
      ∑ e ∈ X ×ˢ Pr, mult st M R p q e.1 e.2 := (Finset.sum_product' ..).symm
  have e1 : ∑ e ∈ X ×ˢ Pr, mult st M R p q e.1 e.2 =
      ∑ e ∈ (X ×ˢ Pr) \ Ev, base st R p q e.1 e.2 + 2 * Ev.card := by
    rw [← Finset.sum_sdiff sub]
    congr 1
    · apply Finset.sum_congr rfl
      rintro ⟨x, v⟩ he
      have : (x, v) ∉ events st M R p q := by
        rw [← hEv]
        exact (mem_sdiff.mp he).2
      show mult st M R p q x v = base st R p q x v
      unfold mult
      rw [if_neg this]
    · have : ∀ e ∈ Ev, mult st M R p q e.1 e.2 = 2 := by
        rintro ⟨x, v⟩ he
        rw [hEv] at he
        show mult st M R p q x v = 2
        unfold mult
        rw [if_pos he]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have e2 : ∑ e ∈ X ×ˢ Pr, base st R p q e.1 e.2 =
      ∑ e ∈ (X ×ˢ Pr) \ Ev, base st R p q e.1 e.2 + ∑ e ∈ Ev, base st R p q e.1 e.2 :=
    (Finset.sum_sdiff sub).symm
  have e3 : ∑ c ∈ colors st R p q, localCredit (colorE st R p q c) + (colors st R p q).card ≤
      ∑ e ∈ X ×ˢ Pr, base st R p q e.1 e.2 := by
    rw [Finset.sum_product' (f := fun x v => base st R p q x v), hPr]
    simp only [sum_base]
    calc _ = ∑ c ∈ colors st R p q, (support (colorE st R p q c)).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro c hc
          have h := localCredit_add_nonempty (colorE st R p q c)
          have ne : (colorE st R p q c).Nonempty := by
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
            exact ⟨_, mem_colorE.mpr ⟨a, ha, rfl, rfl⟩⟩
          rw [if_pos ne] at h
          exact h
      _ ≤ _ := Finset.sum_le_sum_of_subset (by rw [hX]; exact subset_union_left)
  have e4 : ∑ e ∈ Ev, base st R p q e.1 e.2 +
      (Ev.filter (fun e => e.1 ∉ colors st R p q)).card ≤ Ev.card := by
    have h1 : ∑ e ∈ Ev, base st R p q e.1 e.2 ≤
        (Ev.filter (fun e => e.1 ∈ colors st R p q)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro e _
      unfold base
      split_ifs with h1 h2
      · exact le_rfl
      · obtain ⟨a, ha, hx, _⟩ := support_row h1
        exact (h2 (mem_image.mpr ⟨a, ha, hx⟩)).elim
      · exact Nat.zero_le _
      · exact le_rfl
    have h2 := Finset.card_filter_add_card_filter_not (s := Ev)
      (fun e => e.1 ∈ colors st R p q)
    omega
  have e5 : X.card ≤ (colors st R p q).card +
      (Ev.filter (fun e => e.1 ∉ colors st R p q)).card := by
    have : X ⊆ colors st R p q ∪
        (Ev.filter (fun e => e.1 ∉ colors st R p q)).image Prod.fst := by
      rw [hX]
      intro x hx
      by_cases hc : x ∈ colors st R p q
      · exact mem_union_left _ hc
      · rcases mem_union.mp hx with h | h
        · exact (hc h).elim
        · obtain ⟨e, he, rfl⟩ := mem_image.mp h
          exact mem_union_right _ (mem_image.mpr
            ⟨e, mem_filter.mpr ⟨by rw [hEv]; exact he, hc⟩, rfl⟩)
    exact (card_le_card this).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [← hEv]
  omega

/-! ### The pair cover -/

theorem pair_arith {k G l cr σ : ℕ} (hk : k = l + G) (hσ : σ = cr + l) (big : 18 ≤ k)
    (env : 0 < G → 0 < cr ∧ G ≤ H (cr+1)) : 6 * k ≤ (σ+1)*(σ+2) := by
  subst hk hσ
  rcases Nat.eq_zero_or_pos G with g0 | gpos
  · subst g0
    have h1 : 6 * l ≤ (l+1)*(l+2) := by nlinarith
    have h2 : (l+1)*(l+2) ≤ (cr+l+1)*(cr+l+2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · obtain ⟨cpos, cle⟩ := env gpos
    by_cases h8 : 8 ≤ cr + 1
    · rw [H_eq_F h8] at cle
      have hF : 6 * F (cr+1) ≤ (cr+1)*(cr+1+1) := by
        unfold F
        exact Nat.mul_div_le _ _
      have hl : l * 6 ≤ l * (2*cr+3+l) := Nat.mul_le_mul_left l (by omega)
      nlinarith
    · have h7 : H (cr+1) ≤ H 7 := H_mono (by omega) (by omega)
      rw [H_seven] at h7
      have l8 : 8 ≤ l := by omega
      have h1 : 6 * (l + G) ≤ (l+2)*(l+3) := by nlinarith [Nat.mul_le_mul_right l l8]
      have h2 : (l+2)*(l+3) ≤ (cr+l+1)*(cr+l+2) := Nat.mul_le_mul (by omega) (by omega)
      omega

/-- **Pair rows.** The product of the rows `p a * q a` is covered by sites `F` with loads
`load x ∣ x` and a list `L` of single leftover primes, saving `σ` places, where
`6·#rows ≤ (σ+1)(σ+2)` as soon as there are 18 rows. -/
theorem pair_cover (st : ℕ) (hr : PairRows M R p q) :
    ∃ (σ : ℕ) (F : Finset ℕ) (load : ℕ → ℕ) (L : List ℕ),
      F ⊆ Ioc st (st+M) ∧ (∀ x ∈ F, load x ∣ x) ∧
      (∀ x, ∀ v : ℕ, v.Prime → v ∣ load x → v ∈ R.image p ∪ R.image q) ∧
      (∀ d ∈ L, d ∈ R.image p ∪ R.image q) ∧
      ∏ a ∈ R, p a * q a = (∏ x ∈ F, load x) * L.prod ∧
      F.card + L.length + σ ≤ 2 * R.card ∧
      (18 ≤ R.card → 6 * R.card ≤ (σ+1)*(σ+2)) := by
  have hP : ∀ v ∈ R.image p ∪ R.image q, v.Prime := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact (hr a ha).2.2.1
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact (hr a ha).2.2.2.1
  have h1 : ∀ x ∈ colors st R p q ∪ (events st M R p q).image Prod.fst,
      ∀ v ∈ R.image p ∪ R.image q, v ^ mult st M R p q x v ∣ x := by
    intro x _ v _
    unfold mult
    split_ifs with he
    · have := (event_site hr he).2
      rwa [pow_two]
    · unfold base
      split_ifs with hs
      · obtain ⟨a, ha, hx, h⟩ := support_row hs
        rw [pow_one, ← hx]
        have dv := rsite_dvd (st := st) (hr a (graph_sub ha)).2.2.2.2
        rcases h with rfl | rfl
        · exact (Dvd.intro _ rfl).trans dv
        · exact (Dvd.intro_left _ rfl).trans dv
      · simp
  obtain ⟨load, L, l1, l2, l3, l4, l5⟩ := cover_of_mult _ _ (supply R p q) (mult st M R p q)
    hP h1 (fun v _ => mult_supply _ v)
  obtain ⟨s1, s2⟩ := pair_supply R p q (R.image p ∪ R.image q)
    (fun a ha => mem_union_left _ (mem_image_of_mem _ ha))
    (fun a ha => mem_union_right _ (mem_image_of_mem _ ha))
  have sc := score (st := st) (M := M) (R := R) (p := p) (q := q)
  have ce := card_events (st := st) (M := M) (R := R) (p := p) (q := q)
  have cr := card_rows (R := R) (p := p) (q := q)
  refine ⟨∑ c ∈ colors st R p q, localCredit (colorE st R p q c) + (events st M R p q).card,
    colors st R p q ∪ (events st M R p q).image Prod.fst, load, L, ?_, l1, l2, l3, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact rsite_mem hr (graph_sub ha)
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h
      exact (event_site hr he).1
  · rw [s1, l4]
  · omega
  · intro big
    refine pair_arith (G := (graphRows R p q).card) (l := (extraRows R p q).card)
      (cr := credit (colors st R p q) (colorE st R p q) (low M)) cr.symm ?_ big ?_
    · unfold credit
      omega
    · intro gpos
      have env := colored_envelope_any (valid (st := st) hr) (by rw [edgeTotal_eq]; exact gpos)
      rwa [edgeTotal_eq] at env

end

end Eventual708

#print axioms Eventual708.pair_cover

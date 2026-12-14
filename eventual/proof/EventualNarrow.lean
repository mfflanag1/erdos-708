import EventualWide
import SharpNarrowBase

/-!
# Eventual exact value: short intervals, endgame

Manuscript Section 10 ("Deletion") and Section 13, with the pair lemma `pair_cover`.

* `deletion` : at a record, no allocated row `b a` of the minimal divisor for the budget
  `g n` is `1` or a prime.
* `LeastPrime` : at sharp records violating the formula, every prime `t` of the minimal
  divisor has `M < t^3` (Sections 10–12 of the manuscript). A `Prop`, used only as a hypothesis.
* `exactNarrow_of_leastPrime : LeastPrime → ExactNarrow`.
-/

namespace Eventual708
open Finset Filter Erdos708.IntegralBound

/-- Sections 10–12: the least prime of the minimal divisor exceeds `M^{1/3}`. -/
def LeastPrime : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s T : ℕ), Sharp708.SharpRecord n A M s → ¬ Good n →
    Root.Demand A M s (g n) T → ∀ t : ℕ, t.Prime → t ∣ T → M < t^3

theorem g_le_of_instance {n : ℕ} (hn : 0 < n) {A : Finset ℕ} {M s : ℕ} (hA : A.card = n)
    (top : M ∈ A) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) : tau A M s ≤ g n :=
  (g_isGreatest n hn).2 ⟨A, M, s, hA, top, bound, rfl⟩

/-- Deletion: every allocated row has at least two prime factors. -/
theorem deletion {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} (r : Sharp708.SharpRecord n A M s)
    (D : Root.Demand A M s (g n) T) (hb : Root.Allocation A T b) {a : ℕ} (ha : a ∈ A) :
    b a ≠ 1 ∧ ¬ (b a).Prime := by
  classical
  have step := r.step
  have hn := r.big
  have gle := g_le_two_mul_sub_one n (by omega)
  suffices h : ¬ (b a = 1 ∨ (b a).Prime) by tauto
  intro hsmall
  set A' := A.erase a with hA'
  have cA' : A'.card = n - 1 := by rw [card_erase_of_mem ha, r.size]
  have ne : A'.Nonempty := card_pos.mp (by omega)
  set M' := A'.max' ne
  have topA' : M' ∈ A' := max'_mem A' ne
  have bA' : ∀ x ∈ A', 2 ≤ x ∧ x ≤ M' := fun x hx =>
    ⟨(r.bound x (mem_of_mem_erase hx)).1, le_max' A' x hx⟩
  have M'M : M' ≤ M := (r.bound M' (mem_of_mem_erase topA')).2
  have tle := g_le_of_instance (s := s) (by omega) cA' topA' bA'
  have att := tau_attained A' M' s bA'
  obtain ⟨B, hB, cB, dB⟩ := att
  have hBI : B ⊆ Ioc s (s+M) := fun x hx => by
    have := mem_Ioc.mp (hB hx)
    exact mem_Ioc.mpr ⟨this.1, by omega⟩
  have dP : ∏ x ∈ A', b x ∣ ∏ x ∈ B, x :=
    (prod_dvd_prod_of_dvd _ _ (fun x hx => hb.divides x (mem_of_mem_erase hx))).trans dB
  obtain ⟨d, hd⟩ := Root.allocate B _ dP
  have hZ : Listed (2*n) M (b a) 1 := by
    rcases hsmall with h | h
    · rw [h]; exact Listed.one.mono (by omega)
    · exact Listed.prime h
  have eq : T = (∏ x ∈ B, d x) * b a := by
    rw [hd.total, ← hb.total, ← mul_prod_erase A b ha, mul_comm]
  have supply : T ∣ ∏ i ∈ Ioc s (s+M), i := D.divides.trans (full_supply_finset A M s r.bound)
  obtain ⟨C, hC, sz, dv⟩ := place_listed M s (2*n) T (b a) 1 B d hBI (fun x _ => hd.divides x
    (by assumption)) hZ (by omega) eq supply
  have := D.lower C hC dv
  omega

/-- The short-interval endgame: if all primes of `T` exceed `M^{1/3}`, every row is a product
of two primes and the pair cover beats the budget `g n` unless `Good n`. -/
theorem endgame {n M s T : ℕ} {A : Finset ℕ} (r : Sharp708.SharpRecord n A M s)
    (D : Root.Demand A M s (g n) T) (big : 18 ≤ n)
    (hL : ∀ t : ℕ, t.Prime → t ∣ T → M < t^3) : Good n := by
  classical
  obtain ⟨b, hb⟩ := Root.allocate A T D.divides
  have bT : ∀ a ∈ A, b a ∣ T := fun a ha => hb.total ▸ dvd_prod_of_mem b ha
  have bpos : ∀ a ∈ A, 0 < b a := fun a ha =>
    Nat.pos_of_dvd_of_pos (hb.divides a ha) (by have := r.bound a ha; omega)
  have bM : ∀ a ∈ A, b a ≤ M := fun a ha =>
    (Nat.le_of_dvd (by have := r.bound a ha; omega) (hb.divides a ha)).trans (r.bound a ha).2
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun a => (b a).minFac := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℕ, q = fun a => b a / (b a).minFac := ⟨_, rfl⟩
  have pq : ∀ a, p a * q a = b a := by
    intro a
    rw [hp, hq]
    exact Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hr : PairRows M A p q := by
    intro a ha
    obtain ⟨h1, h2⟩ := deletion r D hb ha
    have bp := bpos a ha
    have pp : (p a).Prime := by rw [hp]; exact Nat.minFac_prime h1
    refine ⟨by have := r.bound a ha; omega, (r.bound a ha).2, pp, ?_, (pq a).symm ▸ hb.divides a ha⟩
    have q1 : q a ≠ 1 := by
      intro e
      have := pq a
      rw [e, mul_one] at this
      exact h2 (this ▸ pp)
    have q0 : q a ≠ 0 := by
      intro e
      have := pq a
      rw [e, mul_zero] at this
      omega
    by_contra qn
    obtain ⟨r', hrdef⟩ : ∃ r', r' = (q a).minFac := ⟨_, rfl⟩
    have rp : r'.Prime := hrdef ▸ Nat.minFac_prime q1
    obtain ⟨c, hc⟩ : r' ∣ q a := hrdef ▸ Nat.minFac_dvd (q a)
    have c1 : c ≠ 1 := by
      rintro rfl
      rw [mul_one] at hc
      exact qn (by rw [hc]; exact rp)
    have c0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact q0 hc
    have eb : b a = p a * r' * c := by rw [← pq a, hc, mul_assoc]
    have l1 : (b a).minFac ≤ r' :=
      Nat.minFac_le_of_dvd rp.two_le (by rw [eb]; exact Dvd.intro (p a * c) (by ring))
    have l2 : (b a).minFac ≤ c :=
      Nat.minFac_le_of_dvd (by omega) (by rw [eb]; exact Dvd.intro_left (p a * r') rfl)
    have lp : p a = (b a).minFac := by rw [hp]
    have big3 := hL _ (Nat.minFac_prime h1) ((Nat.minFac_dvd _).trans (bT a ha))
    have hl : (b a).minFac ^ 3 ≤ M := by
      calc (b a).minFac ^ 3 = (b a).minFac * (b a).minFac * (b a).minFac := by ring
        _ ≤ p a * r' * c := Nat.mul_le_mul (Nat.mul_le_mul lp.ge l1) l2
        _ = b a := eb.symm
        _ ≤ M := bM a ha
    omega
  obtain ⟨σ, F, load, L, hF, hl, _, hLm, heq, hcost, henv⟩ := pair_cover s hr
  have ZL : Listed (2*n) M L.prod L.length := Listed.primes L (fun d hd => by
    rcases mem_union.mp (hLm d hd) with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact (hr a ha).2.2.1
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact (hr a ha).2.2.2.1)
  have eq : T = (∏ x ∈ F, load x) * L.prod := by
    rw [← heq, ← hb.total]
    exact prod_congr rfl (fun a _ => (pq a).symm)
  have supply : T ∣ ∏ i ∈ Ioc s (s+M), i := D.divides.trans (full_supply_finset A M s r.bound)
  rw [r.size] at hcost henv
  obtain ⟨C, hC, sz, dv⟩ := place_listed M s (2*n) T L.prod L.length F load hF hl ZL
    (by omega) eq supply
  have low := D.lower C hC dv
  have e6 := henv big
  have gle := g_le_two_mul_sub_one n (by omega)
  have hσ : σ ≤ deficit n := by unfold deficit; omega
  unfold Good
  exact e6.trans (Nat.mul_le_mul (by omega) (by omega))

theorem exactNarrow_of_leastPrime (h : LeastPrime) : ExactNarrow := by
  unfold ExactNarrow
  filter_upwards [h, eventually_ge_atTop 18] with n hn big A M s size top bound att nar flat
  by_contra bad
  have r : Sharp708.SharpRecord n A M s := ⟨by omega, size, top, bound, att, nar, flat⟩
  obtain ⟨T, D⟩ := r.demand
  exact bad (endgame r D big (hn A M s T r bad D))

/-- The eventual formula, conditional only on Sections 10–12 (`LeastPrime`). -/
theorem exactLaw_of_leastPrime (h : LeastPrime) : ExactLaw :=
  exactLaw_of_cases exactWide (exactNarrow_of_leastPrime h)

end Eventual708

#print axioms Eventual708.deletion
#print axioms Eventual708.endgame
#print axioms Eventual708.exactLaw_of_leastPrime

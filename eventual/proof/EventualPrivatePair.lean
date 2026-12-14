import EventualMarked

/-!
# Eventual exact value: deletion cover and private pairs (manuscript Section 10, "Deletion")

* `deletion_cover` : at a record, `∏_{A \ {a}} b` is covered by at most `g n - 2` sites.
* `private_pair` : no allocated row is `q * p` with `q` private (`E_q = 1`) and `p` prime.
-/

namespace Eventual708
open Finset Erdos708.IntegralBound

theorem deletion_cover {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ}
    (r : Sharp708.SharpRecord n A M s) (hb : Root.Allocation A T b) {a : ℕ} (ha : a ∈ A) :
    ∃ B ⊆ Ioc s (s+M), B.card + 2 ≤ g n ∧ ∏ x ∈ A.erase a, b x ∣ ∏ x ∈ B, x := by
  classical
  have step := r.step
  have hn := r.big
  set A' := A.erase a with hA'
  have cA' : A'.card = n - 1 := by rw [card_erase_of_mem ha, r.size]
  have ne : A'.Nonempty := card_pos.mp (by omega)
  set M' := A'.max' ne
  have topA' : M' ∈ A' := max'_mem A' ne
  have bA' : ∀ x ∈ A', 2 ≤ x ∧ x ≤ M' := fun x hx =>
    ⟨(r.bound x (mem_of_mem_erase hx)).1, le_max' A' x hx⟩
  have M'M : M' ≤ M := (r.bound M' (mem_of_mem_erase topA')).2
  have tle := g_le_of_instance (s := s) (by omega) cA' topA' bA'
  obtain ⟨B, hB, cB, dB⟩ := tau_attained A' M' s bA'
  have hBI : B ⊆ Ioc s (s+M) := fun x hx => by
    have := mem_Ioc.mp (hB hx)
    exact mem_Ioc.mpr ⟨this.1, by omega⟩
  refine ⟨B, hBI, by omega, ?_⟩
  exact (prod_dvd_prod_of_dvd _ _ (fun x hx => hb.divides x (mem_of_mem_erase hx))).trans dB

theorem private_pair {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ}
    (r : Sharp708.SharpRecord n A M s) (D : Root.Demand A M s (g n) T)
    (hb : Root.Allocation A T b) {a q p : ℕ} (ha : a ∈ A) (qp : q.Prime) (pp : p.Prime)
    (hq : T.factorization q = 1) (e : b a = q * p) : False := by
  classical
  have hn := r.big
  have gle := g_le_two_mul_sub_one n (by omega)
  obtain ⟨B, hB, cB, dB⟩ := deletion_cover r hb ha
  obtain ⟨Rst, hR⟩ : ∃ R, R = ∏ x ∈ A.erase a, b x := ⟨_, rfl⟩
  rw [← hR] at dB
  have eT : T = q * p * Rst := by rw [hR, ← e, mul_prod_erase A b ha, hb.total]
  have supply : T ∣ ∏ i ∈ Ioc s (s+M), i := D.divides.trans (full_supply_finset A M s r.bound)
  have aM := (r.bound a ha).2
  have a0 : 0 < a := by have := (r.bound a ha).1; omega
  have qpa : q * p ≤ M := (Nat.le_of_dvd a0 (e ▸ hb.divides a ha)).trans aM
  have qp0 : 0 < q * p := Nat.mul_pos qp.pos pp.pos
  -- every multiple of q p in the interval is selected
  have forced : ∀ y ∈ Ioc s (s+M), q * p ∣ y → y ∈ B := by
    intro y hy dy
    by_contra hyB
    have dv : T ∣ ∏ x ∈ insert y B, x := by
      rw [prod_insert hyB, eT]
      exact Nat.mul_dvd_mul dy dB
    have := D.lower _ (insert_subset hy hB) dv
    rw [card_insert_of_notMem hyB] at this
    omega
  obtain ⟨y0, hy0, dy0⟩ : ∃ y ∈ Ioc s (s+M), q * p ∣ y := by
    have := multiples_ge M s (q*p) qp0
    have h1 : 1 ≤ M / (q*p) := (Nat.le_div_iff_mul_le qp0).mpr (by omega)
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((Ioc s (s+M)).filter (fun y => q*p ∣ y)).card)
    exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
  have qB : q ∣ ∏ x ∈ B, x :=
    ((Dvd.intro p rfl).trans dy0).trans (dvd_prod_of_mem (fun x => x) (forced y0 hy0 dy0))
  have Tpos := D.pos
  have Rpos : 0 < Rst := by
    rcases Nat.eq_zero_or_pos Rst with h | h
    · rw [h, mul_zero] at eT; omega
    · exact h
  have qR : ¬ q ∣ Rst := by
    intro hd
    have h1 : 1 ≤ Rst.factorization q := (qp.dvd_iff_one_le_factorization Rpos.ne').mp hd
    have h2 : 1 ≤ (q*p).factorization q :=
      (qp.dvd_iff_one_le_factorization qp0.ne').mp (Dvd.intro p rfl)
    have := congrArg (fun x => x.factorization q) eT
    simp only at this
    rw [Nat.factorization_mul qp0.ne' Rpos.ne', Finsupp.add_apply] at this
    omega
  have both : q * Rst ∣ ∏ x ∈ B, x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (qp.coprime_iff_not_dvd.mpr qR) qB dB
  obtain ⟨d, hd⟩ := Root.allocate B _ both
  obtain ⟨C, hC, sz, dv⟩ := place_listed M s (2*n) T p 1 B d hB hd.divides (Listed.prime pp)
    (by omega) (by rw [hd.total, eT]; ring) supply
  have := D.lower C hC dv
  omega

end Eventual708

#print axioms Eventual708.private_pair

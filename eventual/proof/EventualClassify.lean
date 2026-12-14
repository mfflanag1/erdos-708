import EventualRows
import EventualPrivatePair
import SharpFinal

/-!
# Eventual exact value: classification of allocated rows (manuscript Section 10)

At a record with a minimal divisor `T`, prices `z` and residual shares `σ`, every row `a` is
* `R1`: `V(a) ≥ 1.95`;
* in `lowRows` (`V(a) < 1.95`, `W(a) ≥ 1.98`);
* `R3`: `u(b_a) − σ(b_a) ≥ 1/200`; or
* `R4`: the shape (13), `b_a = q p w` with `q` private, `z_p > 9/10`, `w ≥ 2`.

This deviates from the manuscript in classifying by the source `a` for `R1`/`lowRows` (the
manuscript's "capped powers" step is replaced by Track 1's `low_rows_count`).
-/

namespace Eventual708
open Finset Filter Erdos708.IntegralBound Erdos708.IntegralBound.Root Sharp708

noncomputable section

def R1 (A P : Finset ℕ) (z : ℕ → ℝ) : Finset ℕ := A.filter (fun a => 39/20 ≤ hotCapped P z a)

def rowsR3 (A : Finset ℕ) (T M : ℕ) (D : ℤ) (u b : ℕ → ℕ) (z : ℕ → ℝ) : Finset ℕ :=
  A.filter (fun a => 1/200 ≤ max (2 - mass T.primeFactors z (b a)) 0 -
    mass T.primeFactors (Sharp708.share T M D u) (b a))

open scoped Classical in
def rowsR4 (A : Finset ℕ) (T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ) : Finset ℕ :=
  A.filter (fun a => ∃ q p w, b a = q * p * w ∧ q ∈ T.primeFactors ∧ T.factorization q = 1 ∧
    p ∈ T.primeFactors ∧ 9/10 < z p ∧ 2 ≤ w)

variable {n M s T : ℕ} {A : Finset ℕ} {b : ℕ → ℕ} {z : ℕ → ℝ} {D : ℤ} {u : ℕ → ℕ}

theorem share_resid (posD : 0 < D) (p : ℕ) (hE : 0 < T.factorization p) :
    Sharp708.share T M D u p * (T.factorization p : ℝ) = (resid T M D u p : ℝ) / D := by
  have dp : (0:ℝ) < D := by exact_mod_cast posD
  have ep : (0:ℝ) < T.factorization p := by exact_mod_cast hE
  unfold Sharp708.share resid
  field_simp

theorem classify_at (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (al : Allocation A T b) (pz : Prices T M s (g n) z)
    (posD : 0 < D) (scaleD : ∀ p ∈ T.primeFactors, (D:ℝ) * z p = u p)
    (mg : M^(deficit n + 1) ≤ 2^(g n - 1))
    (tinyH : ∀ y, 0 < y → y ≤ M → (∀ p ∈ y.primeFactors, p^100 ≤ M^26) →
      mass T.primeFactors z y ≤ 1/1000)
    (Y : ℕ) (hY : (Nat.log 2 M : ℝ) ≤ 1/1000 * Y) (hpoly : 16 * Y^8 ≤ M)
    (bigM : 2^25 ≤ M) :
    ∀ a ∈ A, a ∈ R1 A T.primeFactors z ∨ a ∈ Sharp708.lowRows A T.primeFactors z ∨
      a ∈ rowsR3 A T M D u b z ∨ a ∈ rowsR4 A T b z := by
  classical
  intro a ha
  set P := T.primeFactors with hP
  have Tpos := d.pos
  have prP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1 := pz.unit
  have dp : (0:ℝ) < D := by exact_mod_cast posD
  have ep : ∀ p ∈ P, 1 ≤ T.factorization p := fun p hp =>
    (prP p hp).dvd_iff_one_le_factorization Tpos.ne' |>.mp (Nat.dvd_of_mem_primeFactors hp)
  have up : ∀ p ∈ P, (u p : ℤ) ≤ D := by
    intro p hp
    have h : (u p : ℝ) ≤ D := by
      rw [← scaleD p hp]; exact mul_le_of_le_one_right dp.le (hz p hp).2
    exact_mod_cast h
  have s0 : ∀ p ∈ P, 0 ≤ Sharp708.share T M D u p := fun p _ => share_nonneg T M D u posD p
  have sE : ∀ p ∈ P, Sharp708.share T M D u p * (T.factorization p : ℝ) ≤ 1 - z p := fun p hp =>
    share_le posD scaleD (fun q hq => (hz q hq).2) p hp (ep p hp)
  -- shares of primes `p^8 ≤ M^3` are at most `1/Y`
  have EY : ∀ p ∈ P, p^8 ≤ M^3 → Y ≤ T.factorization p := by
    intro p hp p8
    by_contra hcon
    push Not at hcon
    obtain ⟨E, hE⟩ : ∃ E, E = T.factorization p := ⟨_, rfl⟩
    rw [← hE] at hcon
    have rp := r.root_power d mg p hp
    rw [← hE] at rp
    have h1 : M^4 < (2 * (p*E)^2)^4 := Nat.pow_lt_pow_left rp (by norm_num)
    have h2 : (2 * (p*E)^2)^4 = 16 * (p^8 * E^8) := by ring
    have h3 : 16 * (p^8 * E^8) ≤ 16 * (M^3 * Y^8) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul p8 (Nat.pow_le_pow_left hcon.le _))
    have h4 : M^3 * M < M^3 * (16 * Y^8) := by
      calc M^3 * M = M^4 := by ring
        _ < (2 * (p*E)^2)^4 := h1
        _ = 16 * (p^8 * E^8) := h2
        _ ≤ 16 * (M^3 * Y^8) := h3
        _ = M^3 * (16 * Y^8) := by ring
    have := Nat.lt_of_mul_lt_mul_left h4
    omega
  have Y0 : 0 < Y := by
    by_contra h; push Not at h
    have : Y = 0 := by omega
    subst this
    have h0 : (0:ℝ) < Nat.log 2 M := by exact_mod_cast Nat.log_pos (by norm_num) (by omega)
    have : (1/1000 : ℝ) * ((0:ℕ):ℝ) = 0 := by simp
    linarith
  have small : ∀ y, 0 < y → y ≤ M → (∀ p ∈ y.primeFactors, p^8 ≤ M^3) →
      mass P (Sharp708.share T M D u) y ≤ 1/1000 := by
    intro y y0 yM hy
    have h := small_mass' P (Sharp708.share T M D u) (1 / Y) y y0 (by
      intro p hp dv
      have e := EY p hp (hy p (Nat.mem_primeFactors.mpr ⟨prP p hp, dv, y0.ne'⟩))
      have eR : (Y:ℝ) ≤ T.factorization p := by exact_mod_cast e
      have := sE p hp
      have Yp : (0:ℝ) < Y := by exact_mod_cast Y0
      rw [le_div_iff₀ Yp]
      nlinarith [s0 p hp, (hz p hp).1]) (by positivity)
    have lg : (Nat.log 2 y : ℝ) ≤ Nat.log 2 M := by exact_mod_cast Nat.log_mono_right yM
    have Yp : (0:ℝ) < Y := by exact_mod_cast Y0
    calc mass P (Sharp708.share T M D u) y ≤ 1 / Y * (Nat.log 2 y : ℝ) := h
      _ ≤ 1 / Y * (Nat.log 2 M : ℝ) := mul_le_mul_of_nonneg_left lg (by positivity)
      _ ≤ 1 / Y * (1/1000 * Y) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = 1/1000 := by field_simp
  have root : ∀ p ∈ P, T.factorization p = 1 → M < 2 * p^2 := by
    intro p hp e
    have := r.root_power d mg p hp
    rwa [e, mul_one] at this
  -- the row
  have a2 := (r.bound a ha).1
  have apos : 0 < a := by omega
  have aM := (r.bound a ha).2
  have bdv := al.divides a ha
  have bpos : 0 < b a := Nat.pos_of_dvd_of_pos bdv apos
  have bM : b a ≤ M := (Nat.le_of_dvd apos bdv).trans aM
  have bT : b a ∣ T := by rw [← al.total]; exact dvd_prod_of_mem b ha
  have bsub : (b a).primeFactors ⊆ P := Nat.primeFactors_mono bT Tpos.ne'
  have hres : ∀ p ∈ P, p ∣ b a → Sharp708.share T M D u p * (T.factorization p : ℝ) ≤
      max (2 - mass P z (b a)) 0 := by
    intro p hp dv
    rw [share_resid posD p (by have := ep p hp; omega)]
    have h := resid_row posD scaleD up (b a) bpos bM
      (fun q hq => mem_toList.mpr (bsub (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq, bpos.ne'⟩)))
      p ((Nat.mem_primeFactorsList bpos.ne').mpr ⟨prP p hp, dv⟩)
    rw [div_le_iff₀ dp]
    linarith
  by_cases h1 : 39/20 ≤ hotCapped P z a
  · exact Or.inl (mem_filter.mpr ⟨ha, h1⟩)
  push Not at h1
  by_cases h2 : 99/50 ≤ mass P z a
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨ha, h1, h2⟩))
  push Not at h2
  have Wb : mass P z (b a) < 99/50 :=
    lt_of_le_of_lt (mass_mono P z (fun p hp => (hz p hp).1) apos bdv) h2
  right; right
  by_cases hpriv : ∃ q ∈ P, q ∣ b a ∧ T.factorization q = 1
  · obtain ⟨q, hq, qb, Eq⟩ := hpriv
    rcases priv_bound P z (Sharp708.share T M D u) (fun p => T.factorization p) M (1/1000) (1/1000)
        prP hz s0 sE ep small tinyH root bigM (b a) bpos bM bsub q hq qb Eq with h | h | h
    · left
      exact mem_filter.mpr ⟨ha, by linarith⟩
    · right
      obtain ⟨p, w, e, hp, zp, w2⟩ := h
      exact mem_filter.mpr ⟨ha, q, p, w, e, hq, Eq, hp, zp, w2⟩
    · exfalso
      obtain ⟨p, pp, e⟩ := h
      exact Eventual708.private_pair r d al ha (prP q hq) pp Eq e
  · push Not at hpriv
    left
    have np : ∀ p ∈ P, p ∣ b a → 2 ≤ T.factorization p := by
      intro p hp dv
      have := ep p hp
      have := hpriv p hp dv
      omega
    have h := np_bound P z (Sharp708.share T M D u) (fun p => T.factorization p) M (1/1000) (1/1000)
      prP hz s0 sE small tinyH (b a) bpos bM bsub hres np
    have um : 2 - mass P z (b a) ≤ max (2 - mass P z (b a)) 0 := le_max_left _ _
    exact mem_filter.mpr ⟨ha, by linarith⟩

end

end Eventual708

#print axioms Eventual708.classify_at

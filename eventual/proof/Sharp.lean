import IntervalLevelCover
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
Finite lemmas for the second-order term in Erdős 708.
The analytic localization of the sources and the asymptotic theorem are not formalized here.
-/

open Finset
namespace Sharp708

/-- Section 1. A component may include loops at its small vertices. -/
theorem component (a b w e : ℕ) (hv : 2*a+b ≤ w+1)
    (he : 2*e ≤ a*(a+1)+2*a*b) :
    6*e ≤ (w+1)^2+3*a := by
  have sq : (2*a+b)^2 ≤ (w+1)^2 := Nat.pow_le_pow_left hv 2
  zify at *
  nlinarith [sq_nonneg ((a : ℤ) - b)]

/-- The component bounds sum without a factor depending on the number of components. -/
theorem forest {ι : Type*} (s : Finset ι) (a b w e : ι → ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ w i) (ha : ∀ i ∈ s, a i ≤ w i)
    (hv : ∀ i ∈ s, 2*a i+b i ≤ w i+1)
    (he : ∀ i ∈ s, 2*e i ≤ a i*(a i+1)+2*a i*b i) :
    6 * (∑ i ∈ s, e i) ≤ (∑ i ∈ s, w i)^2 + 6 * (∑ i ∈ s, w i) := by
  let W := ∑ i ∈ s, w i
  have h (i) (hi : i ∈ s) : 6 * e i ≤ (W + 6) * w i := by
    have hle : w i ≤ W := single_le_sum (fun _ _ => Nat.zero_le _) hi
    nlinarith [component _ _ _ _ (hv i hi) (he i hi), ha i hi, hpos i hi,
      Nat.mul_le_mul_right (w i) hle]
  rw [mul_sum]
  refine le_trans (sum_le_sum h) ?_
  rw [← mul_sum]
  dsimp [W]
  exact le_of_eq (by ring)

/-- The sharp square root survives the linear error in the component bound. -/
theorem forest_sqrt (N W : ℕ) (h : 6*N ≤ W^2+6*W) :
    Real.sqrt (6*N) ≤ (W : ℝ)+3 := by
  have hr : 6*(N : ℝ) ≤ (W : ℝ)^2+6*W := by exact_mod_cast h
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity, by linarith⟩

/-- Section 7. A site's largest retained cutoff captures all the divisors through it.
The shift need not be bounded. The function L is the truncated product at this site. -/
theorem retained_divisors (D : Finset ℕ) (K L : ℕ → ℕ) (B : ℕ)
    (hne : D.Nonempty) (hdiv : ∀ d ∈ D, d ∣ L (K d))
    (hmono : ∀ i j, i ≤ j → L i ∣ L j)
    (hsize : ∀ d ∈ D, 0 < L (K d) ∧ L (K d) ≤ B) :
    ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ D ⊆ m.divisors := by
  obtain ⟨d, hd, hmax⟩ := exists_max_image D K hne
  obtain ⟨hpos, hle⟩ := hsize d hd
  refine ⟨L (K d), hpos, hle, ?_⟩
  intro e he
  exact Nat.mem_divisors.mpr
    ⟨dvd_trans (hdiv e he) (hmono _ _ (hmax e he)), hpos.ne'⟩

noncomputable def hinge (x : ℝ) := max (x - 1) 0

/-- Section 10. Each removed price can spend at most its own share of the gain.
Here t is the weight of a fixed cofactor and v is the retained weight at the site. -/
theorem site_gain {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) {t v r : ℝ} (ht : t ≤ 1) (htv : t ≤ v)
    (hr : ∑ i ∈ s, z i ≤ r) :
    ∑ i ∈ s, hinge (z i + t) ≤ hinge (v + r) - hinge v := by
  have h : ∑ i ∈ s, hinge (z i + t) ≤ hinge ((∑ i ∈ s, z i) + t) := by
    classical
    clear hr
    induction s using Finset.induction_on with
    | empty => simp [hinge, sub_nonpos.mpr ht]
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      have hs : ∀ i ∈ s, 0 ≤ z i := fun i hi => hz i (mem_insert_of_mem hi)
      have ha0 := hz a (mem_insert_self a s)
      have hs0 := sum_nonneg hs
      specialize ih hs
      refine le_trans (add_le_add le_rfl ih) ?_
      simp only [hinge, max_def]
      split_ifs <;> linarith
  refine le_trans h ?_
  have h0 := sum_nonneg hz
  simp only [hinge, max_def]
  split_ifs <;> linarith

/-- The fixed-cofactor estimate in Section 10. The hypothesis on r is only at
multiples of b. A price counted at the same site as another price is paid just once. -/
theorem fixed_cofactor (L : Finset ℕ) (M s b : ℕ) (hb : 0 < b)
    (z v r : ℕ → ℝ) (t : ℝ) (ht : t ≤ 1)
    (hp : ∀ p ∈ L, 0 < p) (hz : ∀ p ∈ L, 0 ≤ z p)
    (hr : ∀ x ∈ Ioc s (s+M), 0 ≤ r x)
    (hv : ∀ x ∈ Ioc s (s+M), b ∣ x → t ≤ v x)
    (hinc : ∀ x ∈ Ioc s (s+M), b ∣ x →
       (∑ p ∈ L.filter (fun p => p*b ∣ x), z p) ≤ r x) :
    (∑ p ∈ L, ((M / (p*b) : ℕ) : ℝ) * hinge (z p + t)) ≤
      ∑ x ∈ Ioc s (s+M), (hinge (v x + r x) - hinge (v x)) := by
  let I := Ioc s (s+M)
  calc
    _ ≤ ∑ p ∈ L, ∑ x ∈ I, if p*b ∣ x then hinge (z p + t) else 0 := by
      refine sum_le_sum fun p h => ?_
      have hpb := Nat.mul_pos (hp p h) hb
      have count : M / (p*b) ≤ (I.filter (fun x => p*b ∣ x)).card := by
        rw [Erdos708.IntervalLevelCover.countMultiples s M _ hpb]
        have bound : s/(p*b) + M/(p*b) ≤ (s+M)/(p*b) := Nat.div_add_div_le_add_div
        omega
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (le_max_right _ _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun x h => ?_
      rw [← sum_filter]
      by_cases hx : b ∣ x
      · exact site_gain _ z (fun p h => hz p (mem_filter.mp h).1)
          ht (hv x h hx) (hinc x h hx)
      · have empty : L.filter (fun p => p*b ∣ x) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro p h'
          exact hx (dvd_trans (dvd_mul_left b p) (mem_filter.mp h').2)
        rw [empty, sum_empty, sub_nonneg]
        exact max_le_max (by linarith [hr x h]) le_rfl

/-- The coefficient used in Section 11 for a forest on a single site. -/
theorem forest_site (h e : ℕ) (hh : 2 ≤ h) (he : e+1 ≤ h)
    (ε v r : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1/2) (hv : 0 ≤ v)
    (hr : (1-ε)*h ≤ r) :
    (1-2*ε)*e ≤ hinge (v+r) - hinge v := by
  have hh' : 2 ≤ (h : ℝ) := by exact_mod_cast hh
  have he' : (e : ℝ)+1 ≤ h := by exact_mod_cast he
  have bound : (1-2*ε)*e ≤ (1-ε)*h-1 := by
    nlinarith [mul_le_mul_of_nonneg_left he' (show 0 ≤ 1-2*ε by linarith)]
  simp only [hinge, max_def]
  split_ifs <;> linarith

/-- Section 11. The loss for each (q,b) is bounded by J/q, and there are
at most A/q such cofactors per q. The same J may be used in every inner sum. -/
theorem cofactor_sum (Q : Finset ℕ) (B : ℕ → Finset ℕ) (loss : ℕ → ℕ → ℝ)
    (A J : ℝ) (hj : 0 ≤ J) (hq : ∀ q ∈ Q, 0 < q)
    (hc : ∀ q ∈ Q, ((B q).card : ℝ) * q ≤ A)
    (hl : ∀ q ∈ Q, ∀ b ∈ B q, loss q b * q ≤ J) :
    (∑ q ∈ Q, ∑ b ∈ B q, loss q b) ≤ J * A * ∑ q ∈ Q, (1 : ℝ) / q^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro q h
  have qp : 0 < (q : ℝ) := by exact_mod_cast hq q h
  have hsum : (∑ b ∈ B q, loss q b) * q ≤ (B q).card * J := by
    rw [sum_mul]
    simpa using sum_le_sum (s := B q) (fun b hb => hl q h b hb)
  rw [← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity : 0 < (q : ℝ)^2)).2
  nlinarith only [mul_le_mul_of_nonneg_right hsum qp.le,
    mul_le_mul_of_nonneg_left (hc q h) hj]

end Sharp708

#print axioms Sharp708.component
#print axioms Sharp708.forest
#print axioms Sharp708.forest_sqrt
#print axioms Sharp708.retained_divisors
#print axioms Sharp708.site_gain
#print axioms Sharp708.fixed_cofactor
#print axioms Sharp708.forest_site
#print axioms Sharp708.cofactor_sum

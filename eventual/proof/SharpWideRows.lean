import WidePack
import WidePlace

/-!
# Long intervals: classification of rows (manuscript Section 2)

`t = 2n`, `t^5 ≤ M`. A *pair row* is `a = p*q*r` with primes `p,q > √(M/t)` and `r < t`.
The thresholds differ from Paliy's `IsTwin` so that any cofactor `r` can be attached to any
single prime occurrence (`pair_block`). Every other row is ordinary (`ordinary_row`), and the
ordinary rows cost three sites for every two rows (`budget_ordinary`).
The proofs of `large_divisor`, `ordinary_row`, `budget_ordinary` follow Paliy's
`WideOrdinary.lean`, whose versions are private and use different thresholds.
-/

namespace Sharp708
open Finset Erdos708.IntegralBound

/-- Two prime occurrences above `√(M/t)` (possibly equal) and a cofactor below `t`. -/
def IsPair (M t a : ℕ) : Prop :=
  ∃ p q r : ℕ, a = p*q*r ∧ p.Prime ∧ q.Prime ∧ M < t*p^2 ∧ M < t*q^2 ∧ 0 < r ∧ r < t

theorem square_capacity {M t d : ℕ} (wide : t^5 ≤ M) (hd : d ≤ t^2) : t*d^2 ≤ M := by
  calc
    _ ≤ t*(t^2)^2 := Nat.mul_le_mul_left t (Nat.pow_le_pow_left hd _)
    _ = t^5 := by ring
    _ ≤ M := wide

theorem large_divisor {M t a b : ℕ} (ht : 2 ≤ t) (wide : t^5 ≤ M)
    (no : ∀ d, d ∣ a → t ≤ d → M < t*d^2) (dv : b ∣ a) (hb : t ≤ b) :
    ∃ p, p ∣ b ∧ Nat.Prime p ∧ t ≤ p := by
  have ex : ∃ d, d ∣ b ∧ t ≤ d := ⟨b,dvd_refl _,hb⟩
  let p := Nat.find ex
  obtain ⟨div,up⟩ : p ∣ b ∧ t ≤ p := Nat.find_spec ex
  refine ⟨p,div,?_,up⟩
  by_contra np
  obtain ⟨x,dx,hx,lx⟩ := Nat.exists_dvd_of_not_prime2 (ht.trans up) np
  have below (z : ℕ) (hz : z ∣ p) (lt : z < p) : z < t :=
    lt_of_not_ge fun h => lt.not_ge (Nat.find_min' ex ⟨hz.trans div,h⟩)
  have cap : p ≤ t^2 := by
    obtain ⟨y,eq⟩ := dx
    have ly : y < p := by
      have hy : 0 < y := Nat.pos_of_mul_pos_left (eq ▸ (show 0 < p by omega))
      nlinarith
    have bx := below x (by rw [eq]; exact dvd_mul_right _ _) lx
    have by' := below y (by rw [eq]; exact dvd_mul_left _ _) ly
    rw [eq,pow_two]
    exact Nat.mul_le_mul bx.le by'.le
  exact (no p (div.trans dv) up).not_ge (square_capacity wide cap)

theorem ordinary_row {M t a : ℕ} (ht : 2 ≤ t) (wide : t^5 ≤ M)
    (ha : 0 < a) (le : a ≤ M) (single : ¬ IsPair M t a) :
    ∃ d e : ℕ, a = d*e ∧ (0 < d ∧ t*d^2 ≤ M) ∧ 0 < e ∧ (t*e ≤ M ∨ e.Prime) := by
  have small : t ≤ t^2 := by nlinarith
  by_cases mid : ∃ d, d ∣ a ∧ t ≤ d ∧ t*d^2 ≤ M
  · obtain ⟨d,⟨e,eq⟩,up,cap⟩ := mid
    refine ⟨d,e,eq,⟨by omega,cap⟩,Nat.pos_of_mul_pos_left (eq ▸ ha),Or.inl ?_⟩
    exact (Nat.mul_le_mul_right e up).trans (eq ▸ le)
  push Not at mid
  by_cases low : a < t
  · have tm := small.trans ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)).trans wide)
    exact ⟨a,1,(mul_one a).symm,⟨ha,square_capacity wide (low.le.trans small)⟩,
      by decide,Or.inl (by rw [mul_one]; exact tm)⟩
  obtain ⟨p,⟨b,eq⟩,pp,pt⟩ := large_divisor ht wide mid (dvd_refl a) (by omega)
  have pb : 0 < b := Nat.pos_of_mul_pos_left (eq ▸ ha)
  by_cases lowb : b < t
  · exact ⟨b,p,eq.trans (Nat.mul_comm _ _),
      ⟨pb,square_capacity wide (lowb.le.trans small)⟩,pp.pos,Or.inr pp⟩
  have bd : b ∣ a := by rw [eq]; exact dvd_mul_left _ _
  obtain ⟨q,⟨r,eq'⟩,pq,qt⟩ := large_divisor ht wide mid bd (by omega)
  have tot : a = p*q*r := by rw [eq,eq',mul_assoc]
  have hp := mid p (by rw [eq]; exact dvd_mul_right _ _) pt
  have hq := mid q ((show q ∣ b by rw [eq']; exact dvd_mul_right _ _).trans bd) qt
  have big : M < t*(p*q) := by
    rcases le_total p q with h | h
    · exact hp.trans_le (Nat.mul_le_mul_left _ (show p^2 ≤ p*q by nlinarith))
    · exact hq.trans_le (Nat.mul_le_mul_left _ (show q^2 ≤ p*q by nlinarith))
  have lr : r < t := by
    by_contra! h
    have := Nat.mul_le_mul_right (p*q) h
    rw [Nat.mul_comm r, ← tot] at this
    omega
  have rp : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at tot; omega)
  exact (single ⟨p,q,r,tot,pp,pq,hp,hq,rp,lr⟩).elim

theorem ordinary_collect (M t : ℕ) (A : Finset ℕ) (ht : 2 ≤ t)
    (wide : t^5 ≤ M) (rows : ∀ a ∈ A, 0 < a ∧ a ≤ M ∧ ¬ IsPair M t a) :
    ∃ L B D : List ℕ, (∀ d ∈ L, 0 < d ∧ t*d^2 ≤ M) ∧
      (∀ d ∈ B, 0 < d ∧ t*d ≤ M) ∧ (∀ d ∈ D, Nat.Prime d ∧ M < t*d) ∧
      (∏ a ∈ A, a) = L.prod * B.prod * D.prod ∧
      L.length = A.card ∧ B.length + D.length = A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨[],[],[],by simp⟩
  | @insert a A ha ih =>
    obtain ⟨pa,le,no⟩ := rows a (mem_insert_self _ _)
    obtain ⟨d,e,eq,dc,pe,ec⟩ := ordinary_row ht wide pa le no
    obtain ⟨L,B,D,hL,hB,hD,prod,len,cnt⟩ := ih (fun x hx => rows x (mem_insert_of_mem hx))
    have nl : ∀ x ∈ d :: L, 0 < x ∧ t*x^2 ≤ M := by
      simp only [List.forall_mem_cons]
      exact ⟨dc,hL⟩
    rw [prod_insert ha,card_insert_of_notMem ha,prod,eq]
    by_cases cap : t*e ≤ M
    · refine ⟨d::L,e::B,D,nl,?_,hD,?_,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨⟨pe,cap⟩,hB⟩
      · simp only [List.prod_cons]; ring
      · simp [len]
      · simp only [List.length_cons]; omega
    · refine ⟨d::L,B,e::D,nl,hB,?_,?_,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨⟨ec.resolve_left cap,lt_of_not_ge cap⟩,hD⟩
      · simp only [List.prod_cons]; ring
      · simp [len]
      · simp only [List.length_cons]; omega

/-- The ordinary rows cost at most three sites for every two rows, rounded up. -/
theorem budget_ordinary (M t : ℕ) (A : Finset ℕ) (ht : 2 ≤ t)
    (wide : t^5 ≤ M) (rows : ∀ a ∈ A, 0 < a ∧ a ≤ M ∧ ¬ IsPair M t a) :
    ∃ B D : List ℕ, (∀ d ∈ B, 0 < d ∧ t*d ≤ M) ∧
      (∀ d ∈ D, Nat.Prime d ∧ M < t*d) ∧ (∏ a ∈ A, a) = B.prod * D.prod ∧
      2*(B.length + D.length) ≤ 3*A.card + 1 := by
  obtain ⟨L,B,D,hL,hB,hD,prod,len,cnt⟩ := ordinary_collect M t A ht wide rows
  obtain ⟨P,hP,eq,num⟩ := pack_pairs M t L hL
  refine ⟨P ++ B,D,?_,hD,?_,?_⟩
  · intro d h
    exact (List.mem_append.mp h).elim (hP d) (hB d)
  · rw [List.prod_append,eq,prod]
  · rw [List.length_append]
    omega

/-- A cofactor at most `t` fits on a site together with one prime occurrence of a pair row. -/
theorem pair_block {M t p q r : ℕ} (ht : 0 < t) (wide : t^5 ≤ M) (le : p*q ≤ M)
    (hq : M < t*q^2) (hr : r ≤ t) : t*(p*r) ≤ M := by
  by_contra! lt
  have h1 : M < t^2*p := by
    calc M < t*(p*r) := lt
      _ ≤ t*(p*t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
      _ = t^2*p := by ring
  have pp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have h2 : p^2 < t*M := by
    have a : M*p^2 < (t*M)*M := by
      calc M*p^2 < (t*q^2)*p^2 := mul_lt_mul_of_pos_right hq (pow_pos pp 2)
        _ = t*(p*q)^2 := by ring
        _ ≤ t*M^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)
        _ = (t*M)*M := by ring
    by_contra! ge
    have := Nat.mul_le_mul_left M ge
    nlinarith
  have h3 : M^2 < t^5*M := by
    calc M^2 < (t^2*p)^2 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = t^4*p^2 := by ring
      _ < t^4*(t*M) := mul_lt_mul_of_pos_left h2 (pow_pos ht 4)
      _ = t^5*M := by ring
  have := Nat.mul_le_mul_right M wide
  nlinarith

end Sharp708

#print axioms Sharp708.ordinary_row
#print axioms Sharp708.budget_ordinary
#print axioms Sharp708.pair_block

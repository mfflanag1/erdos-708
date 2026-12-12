import Mathlib
import Erdos708.S2Transfer

/-!
# §2: the sampled comparison (1) from the interval lemma (6)

The decomposition (8) is first flattened to one index set `T4 B` of quadruples
`t = ((p, r), (i, j))`. The term of `t` is present at `x` when `r < p` and
`e_t = p^{i+1} r^{j+1}` divides `x`.

At a source `a ≤ M` the transfer loses only terms with `a / e_t` being `r`-smooth.
At most one such term exists (`top_unique`), and (7) pays for it (`top_bound`).
-/

namespace Erdos708

open Finset

noncomputable section

/-- The primes up to `B`. -/
def Pset (B : ℕ) : Finset ℕ := (range (B + 1)).filter Nat.Prime

/-- All quadruples `((p, r), (i, j))` with `p, r ≤ B` prime and `i, j < B`. -/
def T4 (B : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (Pset B ×ˢ Pset B) ×ˢ (range B ×ˢ range B)

/-- `e_t = p^{i+1} r^{j+1}`. -/
def ee (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := t.1.1 ^ (t.2.1 + 1) * t.1.2 ^ (t.2.2 + 1)

/-- The cross term of `t` at `x`, when present. -/
def Phi (z : ℕ → ℝ) (t : (ℕ × ℕ) × (ℕ × ℕ)) (x : ℕ) : ℝ :=
  Ex (plist z (sp t.1.2 x)) (psi z t.1.1 t.1.2 t.2.1 t.2.2)

lemma Phi_nonneg {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) (t : (ℕ × ℕ) × (ℕ × ℕ)) (x : ℕ) :
    0 ≤ Phi z t x :=
  Ex_nonneg _ (plist_nonneg hz _) _ fun _ _ _ => psi_nonneg hz _ _ _ _ _

lemma ee_dvd_iff {p r i j x : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hx : x ≠ 0) :
    ee ((p, r), (i, j)) ∣ x ↔ i < x.factorization p ∧ j < x.factorization r := by
  simp only [ee]
  constructor
  · intro h
    have h1 : p ^ (i + 1) ∣ x := (dvd_mul_right _ _).trans h
    have h2 : r ^ (j + 1) ∣ x := (dvd_mul_left _ _).trans h
    rw [hp.pow_dvd_iff_le_factorization hx] at h1
    rw [hr.pow_dvd_iff_le_factorization hx] at h2
    omega
  · rintro ⟨h1, h2⟩
    exact (Nat.coprime_pow_primes _ _ hp hr hpr).mul_dvd_of_dvd_of_dvd
      ((hp.pow_dvd_iff_le_factorization hx).2 h1) ((hr.pow_dvd_iff_le_factorization hx).2 h2)

lemma sum_range_ite_lt (a b B : ℕ) (ha : a ≤ B) (hb : b ≤ B) (G : ℕ → ℕ → ℝ) :
    ∑ i ∈ range B, ∑ j ∈ range B, (if i < a ∧ j < b then G i j else 0) =
      ∑ i ∈ range a, ∑ j ∈ range b, G i j := by
  have h1 : ∀ i, ∑ j ∈ range B, (if i < a ∧ j < b then G i j else 0) =
      if i < a then ∑ j ∈ range b, G i j else 0 := by
    intro i
    split_ifs with hi
    · rw [← sum_range_add_sum_Ico _ hb]
      have : ∑ j ∈ Ico b B, (if i < a ∧ j < b then G i j else 0) = 0 :=
        sum_eq_zero fun j hj => by rw [if_neg]; have := (mem_Ico.1 hj).1; omega
      rw [this, add_zero]
      exact sum_congr rfl fun j hj => by rw [if_pos ⟨hi, mem_range.1 hj⟩]
    · exact sum_eq_zero fun j _ => by rw [if_neg]; omega
  simp only [h1]
  rw [← sum_range_add_sum_Ico _ ha]
  have : ∑ i ∈ Ico a B, (if i < a then ∑ j ∈ range b, G i j else 0) = 0 :=
    sum_eq_zero fun i hi => by rw [if_neg]; have := (mem_Ico.1 hi).1; omega
  rw [this, add_zero]
  exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.1 hi)]

/-- (8) over the fixed index set `T4 B`, for `1 ≤ x ≤ B`. -/
theorem decomp_flat (z : ℕ → ℝ) {x B : ℕ} (hx : x ≠ 0) (hxB : x ≤ B) :
    Hn z x = ∑ p ∈ Pset B, Hn z (p ^ x.factorization p) +
      ∑ t ∈ T4 B, (if t.1.2 < t.1.1 ∧ ee t ∣ x then Phi z t x else 0) := by
  rw [decomp z hx]
  have hpf : x.primeFactors ⊆ Pset B := fun q hq => by
    simp only [Pset, mem_filter, mem_range]
    exact ⟨by have := Nat.le_of_mem_primeFactors hq; omega, Nat.prime_of_mem_primeFactors hq⟩
  have hzero : ∀ q, q ∉ x.primeFactors → x.factorization q = 0 := fun q hq => by
    rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
  congr 1
  · refine sum_subset hpf fun p _ hp => ?_
    rw [hzero p hp, pow_zero, Hn_one]
  · rw [T4, sum_product]
    simp only [sum_product]
    -- for fixed (p, r), the inner double sum
    have key : ∀ p ∈ Pset B, ∀ r ∈ Pset B,
        ∑ i ∈ range B, ∑ j ∈ range B,
          (if r < p ∧ ee ((p, r), (i, j)) ∣ x then Phi z ((p, r), (i, j)) x else 0) =
        if p ∈ x.primeFactors ∧ r ∈ x.primeFactors ∧ r < p then
          ∑ i ∈ range (x.factorization p), ∑ j ∈ range (x.factorization r),
            Ex (plist z (sp r x)) (psi z p r i j) else 0 := by
      intro p hp r hr
      have hpP := (mem_filter.1 hp).2
      have hrP := (mem_filter.1 hr).2
      split_ifs with h
      · obtain ⟨hpx, hrx, hrp⟩ := h
        have hlt : ∀ q, x.factorization q ≤ B := fun q =>
          ((Nat.factorization_lt q hx).le).trans hxB
        rw [← sum_range_ite_lt _ _ B (hlt p) (hlt r)]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have hiff := ee_dvd_iff (i := i) (j := j) hpP hrP (by omega) hx
        by_cases hc : i < x.factorization p ∧ j < x.factorization r
        · rw [if_pos ⟨hrp, hiff.2 hc⟩, if_pos hc]; rfl
        · rw [if_neg (fun h => hc (hiff.1 h.2)), if_neg hc]
      · refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
        rw [if_neg]
        rintro ⟨hrp, hdvd⟩
        apply h
        refine ⟨?_, ?_, hrp⟩
        · rw [Nat.mem_primeFactors]
          exact ⟨hpP, (dvd_pow_self p (Nat.succ_ne_zero _)).trans
            ((dvd_mul_right _ _).trans hdvd), hx⟩
        · rw [Nat.mem_primeFactors]
          exact ⟨hrP, (dvd_pow_self r (Nat.succ_ne_zero _)).trans
            ((dvd_mul_left _ _).trans hdvd), hx⟩
    rw [sum_congr rfl fun p hp => sum_congr rfl fun r hr => key p hp r hr]
    symm
    rw [← sum_subset hpf (fun p _ hp => sum_eq_zero fun r _ => by rw [if_neg]; tauto)]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_filter]
    congr 1
    ext r
    simp only [mem_filter]
    constructor
    · rintro ⟨_, _, hr, hrp⟩; exact ⟨hr, hrp⟩
    · rintro ⟨hr, hrp⟩; exact ⟨hpf hr, hp, hr, hrp⟩

lemma sp_of_smooth {r m : ℕ} (hm : m ≠ 0) (h : Smooth r m) : sp r m = m := by
  refine Nat.eq_of_factorization_eq (sp_ne_zero r m) hm fun q => ?_
  rw [sp_factorization]
  split_ifs with hq
  · rfl
  · rw [fact_of_smooth h (not_lt.1 hq)]

lemma primeFactors_ee {p r i j : ℕ} (hp : p.Prime) (hr : r.Prime) :
    (ee ((p, r), (i, j))).primeFactors = {p, r} := by
  simp only [ee]
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero),
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hr]
  rfl

lemma ee_ne_zero {p r i j : ℕ} (hp : p.Prime) (hr : r.Prime) : ee ((p, r), (i, j)) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero)

/-- The structure of a lost term: `p`, `r` are the two largest primes of `a`, with full
exponents. -/
lemma top_facts {p r i j a : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r < p) (ha : a ≠ 0)
    (hdvd : ee ((p, r), (i, j)) ∣ a) (hs : Smooth r (a / ee ((p, r), (i, j)))) :
    (∀ q ∈ a.primeFactors, q ≤ p) ∧ p ∈ a.primeFactors ∧
      (∀ q ∈ a.primeFactors, q < p → q ≤ r) ∧ r ∈ a.primeFactors ∧
      a.factorization p = i + 1 ∧ a.factorization r = j + 1 := by
  set e := ee ((p, r), (i, j)) with he
  set m := a / e
  have he0 : e ≠ 0 := ee_ne_zero hp hr
  have hae : e * m = a := Nat.mul_div_cancel' hdvd
  have hm0 : m ≠ 0 := fun h => ha (by rw [← hae, h, mul_zero])
  have hpf : a.primeFactors = {p, r} ∪ m.primeFactors := by
    rw [← hae, Nat.primeFactors_mul he0 hm0, he, primeFactors_ee hp hr]
  have hmp : m.factorization p = 0 := fact_of_smooth hs hrp.le
  have hmr : m.factorization r = 0 := fact_of_smooth hs le_rfl
  have hfac : ∀ q, a.factorization q = (p ^ (i + 1)).factorization q +
      (r ^ (j + 1)).factorization q + m.factorization q := by
    intro q
    rw [← hae, Nat.factorization_mul he0 hm0, he, ee,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero)]
    rfl
  refine ⟨fun q hq => ?_, ?_, fun q hq hqp => ?_, ?_, ?_, ?_⟩
  · rw [hpf] at hq
    rcases mem_union.1 hq with h | h
    · rcases mem_insert.1 h with rfl | h
      · exact le_rfl
      · rw [mem_singleton.1 h]; exact hrp.le
    · exact ((hs q h).trans hrp).le
  · rw [hpf]; exact mem_union_left _ (mem_insert_self _ _)
  · rw [hpf] at hq
    rcases mem_union.1 hq with h | h
    · rcases mem_insert.1 h with rfl | h
      · omega
      · rw [mem_singleton.1 h]
    · exact (hs q h).le
  · rw [hpf]; exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  · rw [hfac, hp.factorization_pow, hr.factorization_pow, hmp]
    simp [hrp.ne]
  · rw [hfac, hp.factorization_pow, hr.factorization_pow, hmr]
    simp [hrp.ne']

/-- At most one term is lost per source. -/
lemma top_unique {a : ℕ} (ha : a ≠ 0) {p r i j p' r' i' j' : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hrp : r < p) (hd : ee ((p, r), (i, j)) ∣ a)
    (hs : Smooth r (a / ee ((p, r), (i, j))))
    (hp' : p'.Prime) (hr' : r'.Prime) (hrp' : r' < p') (hd' : ee ((p', r'), (i', j')) ∣ a)
    (hs' : Smooth r' (a / ee ((p', r'), (i', j')))) :
    ((p, r), (i, j)) = ((p', r'), (i', j')) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := top_facts hp hr hrp ha hd hs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := top_facts hp' hr' hrp' ha hd' hs'
  have hpp : p = p' := le_antisymm (b1 p a2) (a1 p' b2)
  subst hpp
  have hrr : r = r' := le_antisymm (b3 r a4 hrp) (a3 r' b4 hrp')
  subst hrr
  have hi : i = i' := by omega
  have hj : j = j' := by omega
  subst hi hj
  rfl

/-- (7): the source keeps at least `(L(a) − 2)₊ / 2` after losing its top term. -/
lemma top_bound {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) {p r i j a : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hrp : r < p) (ha : a ≠ 0)
    (hdvd : ee ((p, r), (i, j)) ∣ a) (hs : Smooth r (a / ee ((p, r), (i, j)))) :
    max (Ln z a - 2) 0 / 2 ≤ Hn z a - Phi z ((p, r), (i, j)) a := by
  set e := ee ((p, r), (i, j)) with he
  set m := a / e
  have he0 : e ≠ 0 := ee_ne_zero hp hr
  have hae : e * m = a := Nat.mul_div_cancel' hdvd
  have hm0 : m ≠ 0 := fun h => ha (by rw [← hae, h, mul_zero])
  have hpr0 : p ^ i * r ^ j ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero)
  set y := m * (p ^ i * r ^ j) with hy
  have hy0 : y ≠ 0 := mul_ne_zero hm0 hpr0
  have hay : a = y * p * r := by rw [← hae, he, ee, hy]; ring
  have hrough : ∀ q ∈ e.primeFactors, r ≤ q := by
    intro q hq
    rw [he, primeFactors_ee hp hr] at hq
    rcases mem_insert.1 hq with rfl | h
    · exact hrp.le
    · rw [mem_singleton.1 h]
  have hPhi : Phi z ((p, r), (i, j)) a = Hn z (y * p * r) - Hn z (y * p) - Hn z (y * r) + Hn z y := by
    rw [Hn_mixed z hy0 hp hr, hy, Ex_plist_mul z hm0 hpr0, Phi]
    simp only
    rw [← sp_div_rough ha hdvd hrough, sp_of_smooth hm0 hs]
    rfl
  rw [hPhi, ← hay]
  have hyp : Hn z (y * p) = Ex (plist z y) (fun s => (fp s + fp (s + z p)) / 2) := by
    rw [Hn, Ex_plist_mul z hy0 hp.ne_zero, plist_prime z hp]
    simp
  have hyr : Hn z (y * r) = Ex (plist z y) (fun s => (fp s + fp (s + z r)) / 2) := by
    rw [Hn, Ex_plist_mul z hy0 hr.ne_zero, plist_prime z hr]
    simp
  have hcomb : Hn z a - (Hn z a - Hn z (y * p) - Hn z (y * r) + Hn z y) =
      Ex (plist z y) (fun s => (fp (s + z p) + fp (s + z r)) / 2) := by
    rw [hyp, hyr, show Hn z y = Ex (plist z y) fp from rfl]
    have := Ex_lin4 (plist z y) (fun s => (fp s + fp (s + z p)) / 2)
      (fun _ => 0) (fun s => - ((fp s + fp (s + z r)) / 2)) (fun s => - fp s)
    rw [Ex_const] at this
    have e1 : Ex (plist z y) (fun s => - ((fp s + fp (s + z r)) / 2)) =
        - Ex (plist z y) (fun s => (fp s + fp (s + z r)) / 2) := by
      have := Ex_mul_left (plist z y) (-1) (fun s => (fp s + fp (s + z r)) / 2)
      simpa using this
    have e2 : Ex (plist z y) (fun s => - fp s) = - Ex (plist z y) fp := by
      have := Ex_mul_left (plist z y) (-1) fp
      simpa using this
    rw [e1, e2] at this
    have e3 : (fun s => (fp s + fp (s + z p)) / 2 - 0 - -((fp s + fp (s + z r)) / 2) + -fp s) =
        (fun s => (fp (s + z p) + fp (s + z r)) / 2) := by
      funext s; ring
    rw [e3] at this
    linarith
  rw [hcomb]
  have hl := plist_nonneg hz y
  have h0 : 0 ≤ Ex (plist z y) (fun s => (fp (s + z p) + fp (s + z r)) / 2) :=
    Ex_nonneg _ hl _ fun s _ _ => by
      have := fp_nonneg (s + z p); have := fp_nonneg (s + z r); linarith
  have h1 : Ex (plist z y) (fun s => s + (z p + z r - 2) / 2) ≤
      Ex (plist z y) (fun s => (fp (s + z p) + fp (s + z r)) / 2) :=
    Ex_mono _ hl _ _ fun s _ _ => by
      have h1 : s + z p - 1 ≤ fp (s + z p) := le_max_left _ _
      have h2 : s + z r - 1 ≤ fp (s + z r) := le_max_left _ _
      linarith
  rw [Ex_affine] at h1
  have hLa : Ln z a = Ln z y + z p + z r := by
    rw [hay, Ln_mul z (mul_ne_zero hy0 hp.ne_zero) hr.ne_zero, Ln_mul z hy0 hp.ne_zero,
      Ln_prime z hp, Ln_prime z hr]
  rw [hLa]
  rcases le_total (Ln z y + z p + z r - 2) 0 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; simp only [Ln] at *; linarith

/-- The per-source inequality: after the transfer, a source keeps `(L(a) − 2)₊ / 2`. -/
theorem per_source {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q ∧ z q ≤ 1) {a B : ℕ} (ha : a ≠ 0)
    (haB : a ≤ B) :
    max (Ln z a - 2) 0 / 2 ≤ ∑ p ∈ Pset B, Hn z (p ^ a.factorization p) +
      ∑ t ∈ T4 B, (if t.1.2 < t.1.1 ∧ ee t ∣ a ∧ ¬ Smooth t.1.2 (a / ee t)
        then Phi z t a else 0) := by
  have hdec := decomp_flat z ha haB
  have hsplit : ∀ t ∈ T4 B, (if t.1.2 < t.1.1 ∧ ee t ∣ a then Phi z t a else 0) =
      (if t.1.2 < t.1.1 ∧ ee t ∣ a ∧ ¬ Smooth t.1.2 (a / ee t) then Phi z t a else 0) +
      (if t.1.2 < t.1.1 ∧ ee t ∣ a ∧ Smooth t.1.2 (a / ee t) then Phi z t a else 0) := by
    intro t _
    by_cases h1 : t.1.2 < t.1.1 ∧ ee t ∣ a
    · by_cases h2 : Smooth t.1.2 (a / ee t)
      · rw [if_pos h1, if_neg (fun h => h.2.2 h2), if_pos ⟨h1.1, h1.2, h2⟩, zero_add]
      · rw [if_pos h1, if_pos ⟨h1.1, h1.2, h2⟩, if_neg (fun h => h2 h.2.2), add_zero]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩),
        add_zero]
  rw [sum_congr rfl hsplit, sum_add_distrib] at hdec
  set Q := (T4 B).filter (fun t => t.1.2 < t.1.1 ∧ ee t ∣ a ∧ Smooth t.1.2 (a / ee t)) with hQ
  have hQsum : ∑ t ∈ T4 B, (if t.1.2 < t.1.1 ∧ ee t ∣ a ∧ Smooth t.1.2 (a / ee t)
      then Phi z t a else 0) = ∑ t ∈ Q, Phi z t a := (sum_filter _ _).symm
  rw [hQsum] at hdec
  rcases Q.eq_empty_or_nonempty with hQe | ⟨t0, ht0⟩
  · rw [hQe, sum_empty, add_zero] at hdec
    rw [← hdec]
    exact Hn_ge hz a
  · have hprime : ∀ t ∈ T4 B, t.1.1.Prime ∧ t.1.2.Prime := fun t ht => by
      simp only [T4, Pset, mem_product, mem_filter] at ht
      exact ⟨ht.1.1.2, ht.1.2.2⟩
    have hsingle : ∑ t ∈ Q, Phi z t a = Phi z t0 a := by
      refine sum_eq_single_of_mem t0 ht0 fun t ht hne => absurd ?_ hne
      have ht' := ht
      have ht0' := ht0
      simp only [hQ, mem_filter] at ht' ht0'
      obtain ⟨htT, h1, h2, h3⟩ := ht'
      obtain ⟨ht0T, g1, g2, g3⟩ := ht0'
      obtain ⟨⟨p, r⟩, ⟨i, j⟩⟩ := t
      obtain ⟨⟨p', r'⟩, ⟨i', j'⟩⟩ := t0
      exact top_unique ha (hprime _ htT).1 (hprime _ htT).2 h1 h2 h3
        (hprime _ ht0T).1 (hprime _ ht0T).2 g1 g2 g3
    rw [hsingle] at hdec
    have ht0' := ht0
    simp only [hQ, mem_filter] at ht0'
    obtain ⟨ht0T, g1, g2, g3⟩ := ht0'
    obtain ⟨⟨p, r⟩, ⟨i, j⟩⟩ := t0
    have := top_bound hz (hprime _ ht0T).1 (hprime _ ht0T).2 g1 ha g2 g3
    linarith

end

end Erdos708

import EventualFinalAux
import EventualSites
import EventualNarrow
import SharpLow
import SharpTwelve
import SharpThirteen
import SharpTiny
import SharpDensity
import SharpWidth
import SharpResidual
import SharpLowA
import SharpOverlap
import SharpSemiprime
import SharpPrivate
import SharpLedger

/-!
# Eventual exact value: assembly of Sections 10–12

`leastPrime`: eventually, at every sharp record outside the good range, every prime factor of
the minimal divisor `T` exceeds `M^{1/3}`. Combined with `exactLaw_of_leastPrime`
(`EventualNarrow`) this proves the eventual exact formula `g n = 2n + 1 − w(n)`.

Structure (with `t = minFac T`, assuming `t³ ≤ M`):
* upper bound `t Σ_{p∈𝒫} ⌊M/(tpL)⌋ ≤ 15/2 t Ov + K₁ n + tλ(C_low √n λ + 1000 √n) + λ R₄`
  from (15) (`et_split`), (18) (`sites_at`), the classification (`classify_at`), the low-row
  count, the `R3` ledger count and the `R4` count;
* lower bound from the core rows (`sharp_semiprime`) and the vertex/density bounds
  (`density_at`), in the two ranges `M³ ≤ n⁴` (`finalA`, `L = 1`) and `n⁴ < M³`
  (`finalB`, `L = ⌊(2n)^{1/100}⌋`).
-/

namespace Eventual708
open Finset Filter Erdos708.IntegralBound Erdos708.IntegralBound.Root Sharp708

theorem cost_nonneg' (P : Finset ℕ) (z : ℕ → ℝ) (M s : ℕ) : 0 ≤ cost P z M s :=
  sum_nonneg (fun _ _ => le_min zero_le_one (le_max_right _ _))

set_option maxHeartbeats 4000000 in
theorem leastPrime : LeastPrime := by
  obtain ⟨Cv0, hV⟩ := sharp_vertices 4
  obtain ⟨Lr, _, hRem⟩ := sharp_remainders
  obtain ⟨Le, _, hE⟩ := sharp_errorSize
  obtain ⟨H, Lw, hW⟩ := sharp_width_delta
  obtain ⟨c0, hc0⟩ : ∃ c : ℕ, c = 18 + 1203 * Lr * 4 := ⟨_, rfl⟩
  obtain ⟨ce, hce⟩ : ∃ c : ℕ, c = 18 + 1203 * Le * 4 := ⟨_, rfl⟩
  obtain ⟨cw, hcw⟩ : ∃ c : ℕ, c = 18 + 1203 * Lw * 4 := ⟨_, rfl⟩
  obtain ⟨Cv, hCv⟩ : ∃ c : ℕ, c = Cv0 + 1 := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ c : ℕ, c = 10800 * c0^2 := ⟨_, rfl⟩
  obtain ⟨Clow, hClow⟩ : ∃ c : ℕ, c = 4 * ce + 34 * (H + 540000 * cw + ce) := ⟨_, rfl⟩
  obtain ⟨Cw, hCw⟩ : ∃ c : ℕ, c = H + 194400 * cw + 1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ c : ℕ, c = 270000 * c0^2 + 1 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ e : ℝ, e = 1 / (5000 * ((x:ℝ) + 2)) := ⟨_, rfl⟩
  have εpos : 0 < ε := by rw [hε]; positivity
  have εx : ((x:ℝ) + 2) * ε = 1/5000 := by
    rw [hε]; field_simp
  have εs : ε ≤ 1/15000 := by
    have : (3:ℝ) ≤ (x:ℝ) + 2 := by
      have : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
      linarith only [this]
    have h := mul_le_mul_of_nonneg_right this εpos.le
    rw [εx] at h
    linarith only [h]
  filter_upwards [hV, hRem 4, hE 4, hW 4, sharp_overlap 4 260 (by norm_num),
    sharp_semiprime 4 ε (1/100) εpos (by norm_num) (by norm_num), sharp_tiny 4,
    sharp_tiny_mass 4 (1/1000) (by norm_num), sharp_ratio 4 2, sharp_twelve 4 1 one_pos,
    sharp_ledger 4 1 one_pos, margin 4, margin19 4, polylog_small 8 (16 * 5000^8),
    finalA Cv K1 Clow Cw, finalB Cv K1 Clow Cw (by omega), smallA Clow Cw, capB,
    eventually_ge_atTop 40000000]
    with n hVn hRn hEn hWn hOvn hSP hTy hTM hRat hTw hLd hm hm19 hpoly hA hB hsA hcap hn
  intro A M s T r ngood d t tp tT
  by_contra hlt
  push Not at hlt
  -- basic facts at the record
  have hΔ : deficit n ≤ 4 * n.sqrt := delta_le ngood
  have lt := r.lt_top
  have big : 2401 ≤ M := by omega
  obtain ⟨b, al⟩ := allocate A T d.divides
  obtain ⟨z, pz⟩ := d.prices r.bound big
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  have g2 := g_lt_two_mul_unconditional n (by have := r.big; omega)
  have st := r.step
  obtain ⟨mg, _⟩ := hm M (deficit n) (g n - 1) r.narrow hΔ (by unfold deficit; omega)
  obtain ⟨mg19, _⟩ := hm19 M (deficit n) (g n - 1) r.narrow hΔ (by unfold deficit; omega)
  -- the least prime
  have T1 : T ≠ 1 := fun h => by
    rw [h] at tT; exact tp.one_lt.ne' (Nat.dvd_one.mp tT)
  obtain ⟨t0, ht0⟩ : ∃ k, k = T.minFac := ⟨_, rfl⟩
  have t0p : t0.Prime := ht0 ▸ Nat.minFac_prime T1
  have t0T : t0 ∣ T := ht0 ▸ Nat.minFac_dvd T
  have t0le : t0 ≤ t := ht0 ▸ Nat.minFac_le_of_dvd tp.two_le tT
  have t03 : t0^3 ≤ M := (Nat.pow_le_pow_left t0le 3).trans hlt
  have least : ∀ q, q.Prime → q ∣ T → t0 ≤ q := fun q hq h => ht0 ▸ Nat.minFac_le_of_dvd hq.two_le h
  -- real-valued basics
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0:ℝ) ≤ n := by linarith only [n1]
  have rn0 : 0 ≤ √(n:ℝ) := Real.sqrt_nonneg _
  have rn2 : √(n:ℝ) * √(n:ℝ) = n := Real.mul_self_sqrt n0
  have sq : (n.sqrt : ℝ) ≤ √(n:ℝ) := Real.nat_sqrt_le_real_sqrt
  have s1 : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have s1r : (1:ℝ) ≤ n.sqrt := by exact_mod_cast s1
  have ssq : ((n.sqrt : ℝ))^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hΔr : (deficit n : ℝ) ≤ 4 * √(n:ℝ) := by
    have : (deficit n : ℝ) ≤ 4 * n.sqrt := by exact_mod_cast hΔ
    linarith only [this, sq]
  have r64 : 64 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by
    have : (4096:ℝ) ≤ n := by exact_mod_cast (by omega : 4096 ≤ n)
    have e : (64:ℝ)^2 = 4096 := by norm_num
    rw [e]; exact this)
  have small5 : 5 + 2 * (4 * √(n:ℝ)) ≤ (n:ℝ) / 4 := by
    have := mul_le_mul_of_nonneg_right r64 rn0
    linarith only [this, rn2, r64]
  have M2 : 2 ≤ M := by omega
  set lam : ℝ := (Nat.log 2 M : ℝ) with hlam
  have l1 : 1 ≤ lam := by
    have := Nat.log_pos (b := 2) (n := M) (by norm_num) M2
    rw [hlam]; exact_mod_cast this
  have l0 : 0 ≤ lam := by linarith only [l1]
  have lb : lam ≤ 5 * ((Nat.log 2 (2*n) + 1 : ℕ) : ℝ) := by
    have h := log_narrow n M r.narrow
    have h' : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ ((5 * (Nat.log 2 (2*n) + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h' ⊢; rw [hlam]; linarith only [h']
  have t1r : (1:ℝ) ≤ t0 := by exact_mod_cast t0p.one_lt.le
  have t0r : (0:ℝ) ≤ t0 := by linarith only [t1r]
  have t3r : (t0:ℝ)^3 ≤ M := by exact_mod_cast t03
  have nMr : (n:ℝ) ≤ M := by exact_mod_cast lt.le
  have M0r : (0:ℝ) ≤ M := by linarith only [nMr, n0]
  -- small primes have small prices; tiny-mass bounds
  have Qbig : ∀ p ∈ T.primeFactors, 99/100 ≤ z p → M^26 < p^100 := by
    intro p hp hz
    by_contra h
    push Not at h
    have ty := hTy A M s T b z r hΔ d al pz p hp h
    have r3 : 3 ≤ Nat.nthRoot 10 n := (Nat.le_nthRoot_iff (by norm_num)).mpr
      (by have : (3:ℕ)^10 = 59049 := by norm_num
          omega)
    have r3' : (3:ℝ) ≤ (Nat.nthRoot 10 n : ℕ) := by exact_mod_cast r3
    have zp0 : 0 ≤ z p := by linarith only [hz]
    have := mul_le_mul_of_nonneg_left r3' zp0
    linarith only [this, ty, hz]
  have tinyM := hTM A M s T b z r hΔ d al pz
  have tinyH : ∀ y, 0 < y → y ≤ M → (∀ p ∈ y.primeFactors, p^100 ≤ M^26) →
      mass T.primeFactors z y ≤ 1/20 :=
    fun y a b c => (tinyM y a b c).trans (by norm_num)
  -- the ingredients of the upper bound
  have et := et_split r d al pz tinyH t0p t0T
  have hOv := hOvn A M s T b z r hΔ d al pz
  have hcost := (hRn A M s T b z D u r hΔ d al pz posD scaleD).1
  rw [← hc0] at hcost
  have cnn := cost_nonneg' T.primeFactors z M s
  have cost2 : 12 * (5 * cost T.primeFactors z M s)^2 ≤ (K1:ℝ) * n := by
    have h1 : 5 * cost T.primeFactors z M s ≤ 30 * ((c0:ℝ) * n.sqrt) := by linarith only [hcost]
    have h2 : (5 * cost T.primeFactors z M s)^2 ≤ (30 * ((c0:ℝ) * n.sqrt))^2 :=
      pow_le_pow_left₀ (by linarith only [cnn]) h1 2
    have e : 12 * (30 * ((c0:ℝ) * n.sqrt))^2 = (10800 * (c0:ℝ)^2) * (n.sqrt:ℝ)^2 := by ring
    have h3 : (10800 * (c0:ℝ)^2) * (n.sqrt:ℝ)^2 ≤ (10800 * (c0:ℝ)^2) * n :=
      mul_le_mul_of_nonneg_left ssq (by positivity)
    have eK : (K1:ℝ) = 10800 * (c0:ℝ)^2 := by rw [hK1]; push_cast; ring
    rw [eK]; linarith only [h2, e, h3]
  have cost3 : 3 * (5 * cost T.primeFactors z M s)^2 ≤ (x:ℝ) * n / 100 := by
    have ex : (x:ℝ) = 270000 * (c0:ℝ)^2 + 1 := by rw [hx]; push_cast; ring
    have eK : (K1:ℝ) = 10800 * (c0:ℝ)^2 := by rw [hK1]; push_cast; ring
    have : (K1:ℝ) * n / 4 ≤ (x:ℝ) * n / 100 := by
      have e : (270000 * (c0:ℝ)^2 + 1) * n / 100 = 10800 * (c0:ℝ)^2 * n / 4 + n / 100 := by ring
      rw [eK, ex, e]; linarith only [n0]
    linarith only [cost2, this]
  -- classification of the non-`R1` rows
  have hY : (Nat.log 2 M : ℝ) ≤ 1/1000 * ((1000 * Nat.log 2 M : ℕ) : ℝ) := by push_cast; linarith only []
  have hpolyM : 16 * (1000 * Nat.log 2 M)^8 ≤ M := by
    have h := log_narrow n M r.narrow
    have h1 : 1000 * Nat.log 2 M ≤ 5000 * (Nat.log 2 (2*n) + 1) := by omega
    calc 16 * (1000 * Nat.log 2 M)^8 ≤ 16 * (5000 * (Nat.log 2 (2*n) + 1))^8 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 8)
      _ = 16 * 5000^8 * (Nat.log 2 (2*n) + 1)^8 := by ring
      _ ≤ n := hpoly
      _ ≤ M := lt.le
  have cls := classify_at r d al pz posD scaleD mg tinyM (1000 * Nat.log 2 M) hY hpolyM
    (by have : (2:ℕ)^25 = 33554432 := by norm_num
        omega)
  have sub : A.filter (fun a => a ∉ R1 A T.primeFactors z) ⊆
      (lowRows A T.primeFactors z ∪ rowsR3 A T M D u b z) ∪ rowsR4 A T b z := by
    intro a ha
    obtain ⟨haA, hn1⟩ := mem_filter.mp ha
    rcases cls a haA with h | h | h | h
    · exact absurd h hn1
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  have N4le : ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ) ≤
      (lowRows A T.primeFactors z).card + (rowsR3 A T M D u b z).card +
        (rowsR4 A T b z).card := by
    have := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast this
  -- low rows
  have width : ∀ p ∈ T.primeFactors, ∀ j : ℕ, 51/50 < z p * j →
      M / p^j ≤ H + 540000 * cw * n.sqrt := by
    intro p hp j hj
    have w := hWn A M s T b z D u r hΔ d al pz posD scaleD (1/50) (by norm_num)
      (by norm_num) p hp j (by linarith only [hj])
    rw [← hcw] at w
    have e : (180000 + 7200 / (1/50 : ℝ)) = 540000 := by norm_num
    rw [e] at w
    have w' : ((M / p^j : ℕ) : ℝ) ≤ ((H + 540000 * cw * n.sqrt : ℕ) : ℝ) := by
      push_cast; linarith only [w]
    exact_mod_cast w'
  have cnt := r.low_rows_count d al pz mg19 big posD scaleD _ width
  have Ele := hEn A M s T b r hΔ d al
  rw [← hce] at Ele
  have lowB : ((lowRows A T.primeFactors z).card : ℝ) ≤ Clow * √(n:ℝ) * lam := by
    push_cast at cnt
    have sl1 : (1:ℝ) ≤ n.sqrt * lam := one_le_mul_of_one_le_of_one_le s1r l1
    have a0 : 10/3 * errorSize n M T * lam ≤ 10/3 * ((ce:ℝ) * n.sqrt) * lam :=
      mul_le_mul_of_nonneg_right (by linarith only [Ele]) l0
    have a1 : (H:ℝ) ≤ H * (n.sqrt * lam) := le_mul_of_one_le_right (by positivity) sl1
    have a2 : (cw:ℝ) * n.sqrt ≤ cw * n.sqrt * lam :=
      le_mul_of_one_le_right (by positivity) l1
    have a3 : (ce:ℝ) * n.sqrt ≤ ce * n.sqrt * lam :=
      le_mul_of_one_le_right (by positivity) l1
    have a4 : (n.sqrt:ℝ) * lam ≤ √(n:ℝ) * lam := mul_le_mul_of_nonneg_right sq l0
    have eC : (Clow:ℝ) = 4 * ce + 34 * (H + 540000 * cw + ce) := by
      rw [hClow]; push_cast; ring
    have a5 : (Clow:ℝ) * (n.sqrt * lam) ≤ Clow * (√(n:ℝ) * lam) :=
      mul_le_mul_of_nonneg_left a4 (by positivity)
    have a6 : 0 ≤ (ce:ℝ) * n.sqrt * lam := by positivity
    have e1 : (Clow:ℝ) * (n.sqrt * lam) = 4 * (ce * n.sqrt * lam) + 34 * (H * (n.sqrt * lam))
        + 34 * 540000 * (cw * n.sqrt * lam) + 34 * (ce * n.sqrt * lam) := by rw [eC]; ring
    have e2 : (Clow:ℝ) * √(n:ℝ) * lam = Clow * (√(n:ℝ) * lam) := by ring
    rw [e2]
    have hc := cnt
    linarith only [hc, a0, a1, a2, a3, a5, a6, e1, Ele]
  -- `R3` rows through the residual ledger
  have tw := hTw A M s T b z D u r hΔ d al pz posD scaleD ∅ (empty_subset _) (by simp)
  have ld := (hLd A M s T b z D u r hΔ d al pz posD scaleD ∅ (empty_subset _) (by simp)).1
  have sur : 0 ≤ ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q :=
    sum_nonneg (fun q _ => surplus_nonneg _ _ _ _ posD q)
  simp only [sum_empty] at tw
  have r3B : ((rowsR3 A T M D u b z).card : ℝ) ≤ 1000 * √(n:ℝ) := by
    have h1 : (1/200 : ℝ) * (rowsR3 A T M D u b z).card ≤
        ∑ a ∈ A, max (max (2 - mass T.primeFactors z (b a)) 0 -
          mass T.primeFactors (Sharp708.share T M D u) (b a)) 0 := by
      calc (1/200 : ℝ) * (rowsR3 A T M D u b z).card
          = ∑ _a ∈ rowsR3 A T M D u b z, (1/200 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ rowsR3 A T M D u b z, max (max (2 - mass T.primeFactors z (b a)) 0 -
              mass T.primeFactors (Sharp708.share T M D u) (b a)) 0 :=
            sum_le_sum (fun a ha => le_max_of_le_left (mem_filter.mp ha).2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => le_max_right _ _)
    have h2 : (1:ℝ) * n.sqrt ≤ √(n:ℝ) := by linarith only [sq]
    linarith only [h1, tw, ld, sur, hΔr, h2]
  -- `R4` rows
  have width4 : ∀ p ∈ T.primeFactors, 9/10 < z p → M / p^2 ≤ H + 194400 * cw * n.sqrt := by
    intro p hp hz
    have w := hWn A M s T b z D u r hΔ d al pz posD scaleD (1/2) (by norm_num) (by norm_num)
      p hp 2 (by push_cast; linarith only [hz])
    rw [← hcw] at w
    have e : (180000 + 7200 / (1/2 : ℝ)) = 194400 := by norm_num
    rw [e] at w
    have w' : ((M / p^2 : ℕ) : ℝ) ≤ ((H + 194400 * cw * n.sqrt : ℕ) : ℝ) := by
      push_cast; linarith only [w]
    exact_mod_cast w'
  have hb : ∀ a ∈ A, 0 < b a ∧ b a ≤ M := fun a ha => by
    have dv := al.divides a ha
    have a2 := r.bound a ha
    exact ⟨Nat.pos_of_dvd_of_pos dv (by omega), (Nat.le_of_dvd (by omega) dv).trans a2.2⟩
  have root : ∀ q ∈ T.primeFactors, T.factorization q = 1 → M < 2 * q^2 := fun q hq e => by
    have := r.root_power d mg q hq
    rw [e, mul_one] at this; exact this
  have r4 := r4_count al d.pos hb t0p least _ width4 root
  have R4sq : (((t0 * (rowsR4 A T b z).card : ℕ) : ℝ))^2 ≤ Cw * √(n:ℝ) * M := by
    have h1 : (t0 * (rowsR4 A T b z).card)^2 ≤ (H + 194400 * cw * n.sqrt + 1) * M :=
      (Nat.pow_le_pow_left r4 2).trans (Nat.sqrt_le' _)
    have h2 : H + 194400 * cw * n.sqrt + 1 ≤ Cw * n.sqrt := by
      rw [hCw]
      have h1 := Nat.le_mul_of_pos_right H s1
      have e : (H + 194400 * cw + 1) * n.sqrt = H * n.sqrt + 194400 * cw * n.sqrt + n.sqrt := by
        ring
      rw [e]
      exact Nat.add_le_add (Nat.add_le_add_right h1 _) s1
    have h3 : (t0 * (rowsR4 A T b z).card)^2 ≤ Cw * n.sqrt * M :=
      h1.trans (Nat.mul_le_mul_right _ h2)
    have h4 : (((t0 * (rowsR4 A T b z).card : ℕ) : ℝ))^2 ≤ (Cw:ℝ) * n.sqrt * M := by
      exact_mod_cast h3
    have h5 : (Cw:ℝ) * n.sqrt * M ≤ Cw * √(n:ℝ) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by positivity)) M0r
    linarith only [h4, h5]
  have R4nn : (0:ℝ) ≤ ((t0 * (rowsR4 A T b z).card : ℕ) : ℝ) := Nat.cast_nonneg _
  have R4le : ((rowsR4 A T b z).card : ℝ) ≤ ((t0 * (rowsR4 A T b z).card : ℕ) : ℝ) := by
    push_cast
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) t1r
  -- generalize the large sums
  generalize hOvd : (∑ y ∈ Ioc s (s+M), max (hotCapped T.primeFactors z y - 1) 0) = Ov
    at et hOv
  have Ov0 : 0 ≤ Ov := by
    rw [← hOvd]; exact sum_nonneg (fun _ _ => le_max_right _ _)
  rw [show 2 * 260 = 520 from rfl, show 260 + 26 = 286 from rfl] at hOv
  generalize hR4d : (((t0 * (rowsR4 A T b z).card : ℕ) : ℝ)) = R4t at R4sq R4nn R4le
  -- `λ N4 t ≤ tλ(C_low √n λ + 1000 √n) + λ R4t`
  have N4t : lam * ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ) * t0 ≤
      t0 * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) + lam * R4t := by
    have h1 : ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ) ≤
        (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) + (rowsR4 A T b z).card := by
      linarith only [N4le, lowB, r3B]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg l0 t0r)
    have h3 : (t0:ℝ) * (rowsR4 A T b z).card ≤ R4t := by
      rw [← hR4d]; push_cast; exact le_refl _
    have h4 := mul_le_mul_of_nonneg_left h3 l0
    have e1 : lam * ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ) * t0 =
        (lam * t0) * ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ) := by ring
    have e2 : (lam * t0) * ((Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) + (rowsR4 A T b z).card) =
        t0 * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) +
          lam * ((t0:ℝ) * (rowsR4 A T b z).card) := by ring
    linarith only [h2, h4, e1, e2]
  -- `λ N4 ≤ n/100` style bound used by the Ω count (range A)
  have N4l : lam * ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ) ≤
      lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) + lam * R4t := by
    have h1 : ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ) ≤
        (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) + R4t := by
      linarith only [N4le, lowB, r3B, R4le]
    have := mul_le_mul_of_nonneg_left h1 l0
    linarith only [this]
  -- core rows
  have memcore : ∀ a, a ∈ core A T b z ↔ a ∈ A ∧ GoodRow T.primeFactors z b (1/100) a := by
    intro a; simp only [core, Finset.mem_filter]
  have hcoreA : core A T b z ⊆ A := fun a ha => ((memcore a).mp ha).1
  have ncore : (((A \ core A T b z).card : ℕ) : ℝ) ≤ ε * n := by
    have h := hSP A M s T b z r hΔ d al pz
    convert h using 3
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter, memcore]
    tauto
  have ccard : (A \ core A T b z).card + (core A T b z).card = n := by
    rw [card_sdiff_add_card_eq_card hcoreA, r.size]
  have hC : ∀ a ∈ core A T b z, ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ a = p * q ∧
      p ∈ T.primeFactors ∧ q ∈ T.primeFactors ∧ 9/10 ≤ z p ∧ 9/10 ≤ z q ∧ a ≤ M := by
    intro a ha
    obtain ⟨haA, p, q, hp, hq, ne, e, _, zp, zq⟩ := (memcore a).mp ha
    exact ⟨p, q, Nat.prime_of_mem_primeFactors hp, Nat.prime_of_mem_primeFactors hq, ne, e,
      hp, hq, by linarith only [zp], by linarith only [zq], (r.bound a haA).2⟩
  have hv : ∀ (G : Finset ℕ) (pe qe : ℕ → ℕ),
      (∀ a ∈ G, a ≤ M ∧ a = pe a * qe a ∧ pe a ∈ T.primeFactors ∧ qe a ∈ T.primeFactors ∧
        9/10 ≤ z (pe a) ∧ 9/10 ≤ z (qe a)) →
      ((G.image pe ∪ G.image qe).card : ℝ) ≤ Cv * √(n:ℝ) := by
    intro G pe qe hG
    have h := hVn A M s T b z r hΔ d al pz G pe qe hG
    have e : (Cv:ℝ) = Cv0 + 1 := by rw [hCv]; push_cast; ring
    have : (Cv0:ℝ) * n.sqrt ≤ Cv * √(n:ℝ) := by
      rw [e]
      have := mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg Cv0)
      linarith only [this, rn0]
    linarith only [h, this]
  -- the two ranges
  by_cases hM3 : M^3 ≤ n^4
  · -- range A: `L = 1`
    have cap : (2 * n) * (1 * 1) ≤ M := by
      have := hRat A M s T b z r hΔ d al pz; omega
    obtain ⟨W, Bad, hWp, hsum, hcnt, -, hBad⟩ := sites_at r d al pz Qbig t0p t0T 1 cap
    have Bad1 := hBad le_rfl
    have om := omega_split r d al pz tinyH (core A T b z) x
    have M3r : (M:ℝ)^3 ≤ (n:ℝ)^4 := by exact_mod_cast hM3
    obtain ⟨sA1, sA2⟩ := hsA M lam R4t M0r M3r l1 lb R4nn R4sq
    -- `Bad ≤ 0.0202 n`
    have xpos : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have BadB : (Bad : ℝ) ≤ 101/5000 * n := by
      have hB1 : (Bad:ℝ) ≤ ((∑ a ∈ A \ core A T b z,
          ArithmeticFunction.cardFactors (b a) : ℕ) : ℝ) := by exact_mod_cast Bad1
      have q1 : (2 * (x:ℝ) + x * x) * ((A \ core A T b z).card : ℝ) ≤ (x:ℝ) * n / 5000 := by
        have := mul_le_mul_of_nonneg_left ncore (by positivity : (0:ℝ) ≤ 2 * x + x * x)
        have e : (2 * (x:ℝ) + x * x) * (ε * n) = (x:ℝ) * n * (((x:ℝ) + 2) * ε) := by ring
        rw [εx] at e
        linarith only [this, e]
      have q2 : (x:ℝ) * (lam * ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ)) ≤
          (x:ℝ) * n / 100 := by
        have h1 : lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) + lam * R4t ≤ n / 100 := by
          linarith only [sA1, sA2]
        have h2 := le_trans N4l h1
        have h3 := mul_le_mul_of_nonneg_left h2 xpos.le
        linarith only [h3]
      have e3 : (x:ℝ) * lam * ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ) =
          (x:ℝ) * (lam * ((A.filter (fun a => a ∉ R1 A T.primeFactors z)).card : ℝ)) := by ring
      have q3 : (x:ℝ) * ((∑ a ∈ A \ core A T b z,
          ArithmeticFunction.cardFactors (b a) : ℕ) : ℝ) ≤ (x:ℝ) * (101/5000 * n) := by
        have := om
        linarith only [this, q1, q2, e3, cost3]
      have := le_of_mul_le_mul_left q3 xpos
      linarith only [this, hB1]
    -- density
    have dens := density_at T.primeFactors z M (Cv * √(n:ℝ)) (core A T b z) W hC hv
    dsimp only at dens
    obtain ⟨hW'W, hW'p, -, hW'le, hdens⟩ := dens
    have dl := hdens (by omega)
    generalize hG'd : (core A T b z).filter (fun a => a.minFac ∈ W) = G' at dl hW'W hW'p hW'le
    have Gsplit : G'.card + ((core A T b z).filter (fun a => a.minFac ∉ W)).card =
        (core A T b z).card := by
      rw [← hG'd]; exact card_filter_add_card_filter_not _
    have Glow : (n:ℝ)/2 ≤ G'.card := by
      have h1 : (((core A T b z).filter (fun a => a.minFac ∉ W)).card : ℝ) ≤
          1 + (2 * ((A \ core A T b z).card : ℝ) + 2 * deficit n + 4 + 2 * Bad) := by
        exact_mod_cast hcnt
      have h2 : ((G'.card : ℕ) : ℝ) + (((core A T b z).filter (fun a => a.minFac ∉ W)).card : ℝ)
          = ((core A T b z).card : ℝ) := by exact_mod_cast Gsplit
      have h3 : (((A \ core A T b z).card : ℕ) : ℝ) + ((core A T b z).card : ℝ) = n := by
        exact_mod_cast ccard
      have h4 : ε * n ≤ n / 15000 := by
        have := mul_le_mul_of_nonneg_right εs n0
        linarith only [this]
      linarith only [h1, h2, h3, ncore, h4, hΔr, small5, BadB]
    -- `Σ_{W'} M/p ≤ t Σ_W ⌊M/(tp)⌋ + t |W'|`
    generalize hW'd : (G'.image Nat.minFac) = W' at hW'W hW'p hW'le dl
    have fl : ∀ p ∈ W', (M:ℝ) / p ≤ t0 * ((M / (t0 * p * 1) : ℕ) : ℝ) + t0 := by
      intro p hp
      have pp := (hW'p p hp).1
      have kpos : 0 < t0 * p * 1 := Nat.mul_pos (Nat.mul_pos t0p.pos pp.pos) one_pos
      have h := floor_ge M (t0 * p * 1) kpos
      have pr : (0:ℝ) < p := by exact_mod_cast pp.pos
      have e : (M:ℝ) / ((t0 * p * 1 : ℕ) : ℝ) = (M:ℝ) / p / t0 := by
        push_cast; rw [mul_one, div_div, mul_comm]
      rw [e] at h
      have tpos : (0:ℝ) < t0 := by linarith only [t1r]
      rw [div_sub_one tpos.ne', div_le_iff₀ tpos] at h
      linarith only [h]
    have sumfl : ∑ p ∈ W', (M:ℝ) / p ≤
        t0 * ∑ p ∈ W, ((M / (t0 * p * 1) : ℕ) : ℝ) + t0 * W'.card := by
      calc ∑ p ∈ W', (M:ℝ) / p ≤ ∑ p ∈ W', ((t0:ℝ) * ((M / (t0 * p * 1) : ℕ) : ℝ) + t0) :=
            sum_le_sum fl
        _ = t0 * ∑ p ∈ W', ((M / (t0 * p * 1) : ℕ) : ℝ) + t0 * W'.card := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
        _ ≤ t0 * ∑ p ∈ W, ((M / (t0 * p * 1) : ℕ) : ℝ) + t0 * W'.card := by
            have := sum_le_sum_of_subset_of_nonneg hW'W
              (fun p _ _ => (Nat.cast_nonneg (M / (t0 * p * 1)) : (0:ℝ) ≤ _))
            have := mul_le_mul_of_nonneg_left this t0r
            linarith only [this]
    -- the upper bound
    have up : (t0:ℝ) * ∑ p ∈ W, ((M / (t0 * p * 1) : ℕ) : ℝ) ≤
        15/2 * (t0 * Ov) + K1 * n + t0 * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) +
          lam * R4t := by
      rw [hOvd] at hsum
      have h := mul_le_mul_of_nonneg_left hsum t0r
      linarith only [h, et, cost2, N4t, t1r]
    have tW : (t0:ℝ) * W'.card ≤ t0 * (Cv * √(n:ℝ)) := mul_le_mul_of_nonneg_left hW'le t0r
    have main : (G'.card : ℝ) * Real.log M / 20 ≤ t0 * Cv * √(n:ℝ) + 15/2 * (t0 * Ov) +
        K1 * n + t0 * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) + lam * R4t := by
      have e : (t0:ℝ) * Cv * √(n:ℝ) = t0 * (Cv * √(n:ℝ)) := by ring
      linarith only [dl, sumfl, up, tW, e]
    exact hA M t0 Ov lam R4t G'.card t1r t3r nMr M3r Ov0 hOv l1 lb R4nn R4sq Glow main
  · -- range B: `L = ⌊(2n)^{1/100}⌋`
    push Not at hM3
    obtain ⟨L, hL⟩ : ∃ L, L = Nat.nthRoot 100 (2*n) := ⟨_, rfl⟩
    have Lb : L^100 ≤ 2*n := hL ▸ Nat.pow_nthRoot_le (Or.inl (by norm_num))
    have Lt : 2*n < (L+1)^100 := hL ▸ Nat.lt_pow_nthRoot_add_one (by norm_num) _
    have L1 : 1 ≤ L := hL ▸ (Nat.le_nthRoot_iff (by norm_num)).mpr (by omega)
    have cap : (2 * n) * (L * L) ≤ M := hcap M L hM3 Lb
    obtain ⟨W, Bad, hWp, hsum, hcnt, hpow, -⟩ := sites_at r d al pz Qbig t0p t0T L cap
    have BadB := badB (by omega) Lt r.narrow hpow
    have M3r : (n:ℝ)^4 < (M:ℝ)^3 := by exact_mod_cast hM3
    have dens := density_at T.primeFactors z M (Cv * √(n:ℝ)) (core A T b z) W hC hv
    dsimp only at dens
    obtain ⟨hW'W, hW'p, hG'le, -, -⟩ := dens
    generalize hG'd : (core A T b z).filter (fun a => a.minFac ∈ W) = G' at hG'le hW'W hW'p
    have Gsplit : G'.card + ((core A T b z).filter (fun a => a.minFac ∉ W)).card =
        (core A T b z).card := by
      rw [← hG'd]; exact card_filter_add_card_filter_not _
    have Glow : (n:ℝ)/2 ≤ G'.card := by
      have h1 : (((core A T b z).filter (fun a => a.minFac ∉ W)).card : ℝ) ≤
          1 + (2 * ((A \ core A T b z).card : ℝ) + 2 * deficit n + 4 + 2 * Bad) := by
        exact_mod_cast hcnt
      have h2 : ((G'.card : ℕ) : ℝ) + (((core A T b z).filter (fun a => a.minFac ∉ W)).card : ℝ)
          = ((core A T b z).card : ℝ) := by exact_mod_cast Gsplit
      have h3 : (((A \ core A T b z).card : ℕ) : ℝ) + ((core A T b z).card : ℝ) = n := by
        exact_mod_cast ccard
      have h4 : ε * n ≤ n / 15000 := by
        have := mul_le_mul_of_nonneg_right εs n0
        linarith only [this]
      have h5 : (Bad : ℝ) ≤ 500 * ((A \ core A T b z).card : ℝ) := by exact_mod_cast BadB
      linarith only [h1, h2, h3, ncore, h4, hΔr, small5, h5]
    generalize hW'd : (G'.image Nat.minFac) = W' at hW'W hW'p hG'le
    have Lr1 : (1:ℝ) ≤ L := by exact_mod_cast L1
    have Lpos : (0:ℝ) < L := by linarith only [Lr1]
    have tpos : (0:ℝ) < t0 := by linarith only [t1r]
    have fl : ∀ p ∈ W', √(M:ℝ) / L - t0 ≤ t0 * ((M / (t0 * p * L) : ℕ) : ℝ) := by
      intro p hp
      have pp := (hW'p p hp).1
      have ppM := (hW'p p hp).2
      have kpos : 0 < t0 * p * L := Nat.mul_pos (Nat.mul_pos t0p.pos pp.pos) (by omega)
      have h := floor_ge M (t0 * p * L) kpos
      have pr : (0:ℝ) < p := by exact_mod_cast pp.pos
      have ple : (p:ℝ) ≤ √(M:ℝ) := Real.le_sqrt_of_sq_le (by
        have : ((p * p : ℕ) : ℝ) ≤ M := by exact_mod_cast ppM
        push_cast at this; rw [pow_two]; exact this)
      have sM : √(M:ℝ) * √(M:ℝ) = M := Real.mul_self_sqrt M0r
      have Mp : √(M:ℝ) ≤ (M:ℝ) / p := by
        rw [le_div_iff₀ pr]
        have := mul_le_mul_of_nonneg_left ple (Real.sqrt_nonneg (M:ℝ))
        linarith only [this, sM]
      have e : (M:ℝ) / ((t0 * p * L : ℕ) : ℝ) = (M:ℝ) / p / (t0 * L) := by
        push_cast; rw [div_div]; ring_nf
      rw [e] at h
      have tl : (0:ℝ) < t0 * L := mul_pos tpos Lpos
      have h' : √(M:ℝ) / (t0 * L) - 1 ≤ ((M / (t0 * p * L) : ℕ) : ℝ) := by
        have : √(M:ℝ) / (t0 * L) ≤ (M:ℝ) / p / (t0 * L) := div_le_div_of_nonneg_right Mp tl.le
        linarith only [this, h]
      have h'' := mul_le_mul_of_nonneg_left h' t0r
      have e2 : (t0:ℝ) * (√(M:ℝ) / (t0 * L) - 1) = √(M:ℝ) / L - t0 := by
        field_simp
      linarith only [h'', e2]
    have sumfl : (W'.card : ℝ) * (√(M:ℝ) / L - t0) ≤
        t0 * ∑ p ∈ W, ((M / (t0 * p * L) : ℕ) : ℝ) := by
      calc (W'.card : ℝ) * (√(M:ℝ) / L - t0) = ∑ p ∈ W', (√(M:ℝ) / L - t0) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ W', (t0 : ℝ) * ((M / (t0 * p * L) : ℕ) : ℝ) := sum_le_sum fl
        _ = t0 * ∑ p ∈ W', ((M / (t0 * p * L) : ℕ) : ℝ) := by rw [mul_sum]
        _ ≤ t0 * ∑ p ∈ W, ((M / (t0 * p * L) : ℕ) : ℝ) := by
            have := sum_le_sum_of_subset_of_nonneg hW'W
              (fun p _ _ => (Nat.cast_nonneg (M / (t0 * p * L)) : (0:ℝ) ≤ _))
            exact mul_le_mul_of_nonneg_left this t0r
    have up : (t0:ℝ) * ∑ p ∈ W, ((M / (t0 * p * L) : ℕ) : ℝ) ≤
        15/2 * (t0 * Ov) + K1 * n + t0 * lam * (Clow * √(n:ℝ) * lam + 1000 * √(n:ℝ)) +
          lam * R4t := by
      rw [hOvd] at hsum
      have h := mul_le_mul_of_nonneg_left hsum t0r
      linarith only [h, et, cost2, N4t, t1r]
    have Lbr : (L:ℝ)^100 ≤ 2 * n := by exact_mod_cast Lb
    exact hB M t0 Ov lam R4t G'.card W'.card L t1r t3r M3r Ov0 hOv l1 lb R4nn R4sq Lr1 Lbr
      Glow hG'le (by linarith only [sumfl, up])

/-- **The eventual exact formula** for unrestricted Erdős 708:
for all sufficiently large `n`, `g n = 2n + 1 − w(n)`, where `w(n)` is the least `w` with
`6n ≤ w(w+1)`. -/
theorem exactLaw : ExactLaw := exactLaw_of_leastPrime leastPrime

theorem eventual_exact :
    ∀ᶠ n : ℕ in atTop, Erdos708.IntegralBound.g n = 2*n + 1 - w n := exactLaw

end Eventual708

#print axioms Eventual708.leastPrime
#print axioms Eventual708.exactLaw
#print axioms Eventual708.eventual_exact

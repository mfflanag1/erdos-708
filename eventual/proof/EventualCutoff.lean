import EventualTarget
import EventualListed
import RootBudget

/-!
# Eventual exact value: the fifth-power cutoff, Section 1

Source: `../eventual-cutoff/Cutoff.md`, Section 1 (Codex, 13 December 2026). The two arithmetic
lemmas `target_slope` and `large_prime` are copied verbatim from `../eventual-cutoff/Cutoff.lean`
(that file lies outside this project, so it is restated here, not imported).

`demand_primes_large` : for a divisor `T` of the product, minimal for the budget `U+1` with
`U = 2n+1-w n`, every prime of `T` exceeds `2n` once `(2n)^5 ≤ M` and `n ≥ 54`.
In Lean the step "a minimum cover of `T/p` has exactly `U` sites" is proved as: a cover with
fewer sites plus a fresh multiple of `p` would cover `T` with at most `U` sites.
-/

namespace Eventual708
open Finset Erdos708.IntegralBound

/-- (Copied from `Cutoff.lean`.) For w the least positive integer with 6n ≤ w(w+1) and
U = 2n+1-w, the budget satisfies 5n ≤ 3U for n ≥ 54. -/
theorem target_slope (n w U : ℕ) (hn : 54 ≤ n)
    (hmin : (w-1)*w < 6*n) (hU : U+w = 2*n+1) :
    5*n ≤ 3*U := by
  by_contra! h
  have h1 : n ≤ 3*(w-1) := by omega
  have h2 : n ≤ 3*w := by omega
  have h3 := Nat.mul_le_mul h1 h2
  nlinarith [Nat.mul_le_mul_left n hn]

/-- (Copied from `Cutoff.lean`.) Arithmetic of the smallest allocated factor. -/
theorem large_prime (M n U p d : ℕ) (hn : 1 ≤ n) (hu : U ≤ 2*n)
    (hs : 5*n ≤ 3*U) (hM : (2*n)^5 ≤ M)
    (hblocked : M < U*p*d) (hload : d^U ≤ M^n) : 2*n < p := by
  by_contra! hp
  have hU : U ≠ 0 := by omega
  have hbase : 1 ≤ 2*n := by omega
  have hscale : (U*p)^U ≤ M^(U-n) := by
    calc
      (U*p)^U ≤ ((2*n)^2)^U := Nat.pow_le_pow_left (by rw [sq]; exact Nat.mul_le_mul hu hp) _
      _ = (2*n)^(2*U) := (pow_mul _ _ _).symm
      _ ≤ (2*n)^(5*(U-n)) := Nat.pow_le_pow_right hbase (by omega)
      _ = ((2*n)^5)^(U-n) := pow_mul _ _ _
      _ ≤ M^(U-n) := Nat.pow_le_pow_left hM _
  have hlt := Nat.pow_lt_pow_left hblocked hU
  rw [mul_pow] at hlt
  have hbad := hlt.trans_le (Nat.mul_le_mul hscale hload)
  rw [← pow_add, Nat.sub_add_cancel (show n ≤ U by omega)] at hbad
  exact lt_irrefl _ hbad

theorem w_pos {n : ℕ} (hn : 0 < n) : 0 < w n := lt_w (by omega)

theorem w_pred {n : ℕ} (hn : 0 < n) : (w n - 1) * w n < 6*n := by
  by_contra! h
  have h1 : 6*n ≤ (w n - 1) * (w n - 1 + 1) := by
    rwa [Nat.sub_add_cancel (w_pos hn)]
  have := w_le h1
  have := w_pos hn
  omega

/-- Every prime of a minimal divisor for the budget `U+1` exceeds `2n`. -/
theorem demand_primes_large {A : Finset ℕ} {M s n U T : ℕ} (D : Root.Demand A M s (U+1) T)
    (hA : A.card = n) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hn : 1 ≤ n) (hu : U ≤ 2*n)
    (hU : 1 ≤ U) (hs : 5*n ≤ 3*U) (hM : (2*n)^5 ≤ M) {p : ℕ} (pp : p.Prime) (pT : p ∣ T) :
    2*n < p := by
  classical
  by_contra! hp
  have Tpos := D.pos
  obtain ⟨T', hT'⟩ := pT
  have T'pos : 0 < T' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hT'; omega)
  have lt : T' < T := by rw [hT']; nlinarith [pp.two_le]
  obtain ⟨B, hB, dB, cB⟩ := D.minimal T' (Dvd.intro_left p hT'.symm) lt
  have sq : (2*n)^2 ≤ M := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans hM
  have hUp : U*p ≤ M := (Nat.mul_le_mul hu hp).trans (by rw [← pow_two]; exact sq)
  have card : B.card = U := by
    by_contra ne
    obtain ⟨y, hy, py, ny⟩ := fresh_multiple M s U p B pp.pos hUp (by omega)
    have dv : T ∣ ∏ x ∈ insert y B, x := by
      rw [prod_insert ny, hT']
      exact Nat.mul_dvd_mul py dB
    have := D.lower _ (insert_subset hy hB) dv
    rw [card_insert_of_notMem ny] at this
    omega
  obtain ⟨d, hd⟩ := Root.allocate B T' dB
  have ne : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨x0, hx0, hmin⟩ := exists_min_image B d ne
  have cdv : d x0 ∣ T' := hd.total ▸ dvd_prod_of_mem d hx0
  have cpos : 0 < d x0 := Nat.pos_of_dvd_of_pos cdv T'pos
  have hload : d x0 ^ U ≤ M^n := by
    have h1 : d x0 ^ B.card ≤ ∏ x ∈ B, d x := pow_card_le_prod B d (d x0) hmin
    have h2 : ∏ a ∈ A, a ≤ M^n := hA ▸ prod_le_pow_card A id M (fun a ha => (bound a ha).2)
    have pp' : 0 < ∏ a ∈ A, a :=
      prod_pos fun a h => (show 0 < 2 by decide).trans_le (bound a h).1
    have h3 : T ≤ ∏ a ∈ A, a := Nat.le_of_dvd pp' D.divides
    rw [card, hd.total] at h1
    omega
  have sub : (Ioc s (s+M)).filter (fun y => p * d x0 ∣ y) ⊆ B.erase x0 := by
    intro y hy
    obtain ⟨yI, ydv⟩ := mem_filter.mp hy
    by_contra hyn
    have dv : T ∣ ∏ x ∈ insert y (B.erase x0), x := by
      rw [prod_insert hyn, hT', ← hd.total, ← mul_prod_erase B d hx0, ← mul_assoc]
      exact Nat.mul_dvd_mul ydv (prod_dvd_prod_of_dvd _ _
        (fun x hx => hd.divides x (mem_of_mem_erase hx)))
    have := D.lower _ (insert_subset yI ((erase_subset _ _).trans hB)) dv
    rw [card_insert_of_notMem hyn, card_erase_of_mem hx0] at this
    omega
  have cnt := card_le_card sub
  rw [Erdos708.IntervalLevelCover.countMultiples s M _ (Nat.mul_pos pp.pos cpos),
    card_erase_of_mem hx0, card] at cnt
  have add : s/(p * d x0) + M/(p * d x0) ≤ (s+M)/(p * d x0) := Nat.div_add_div_le_add_div
  have hdiv : M / (p * d x0) < U := by omega
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos pp.pos cpos), ← mul_assoc] at hdiv
  exact absurd (large_prime M n U p (d x0) hn hu hs hM hdiv hload) (by omega)

end Eventual708

#print axioms Eventual708.demand_primes_large

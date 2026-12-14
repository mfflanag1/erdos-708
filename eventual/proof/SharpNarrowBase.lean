import SharpTop
import RootMultiplicity
import RootPrivate

/-!
# Short intervals: sharp records and the inputs through the balance (5)

A sharp record is an attaining instance on a short interval at an index where the deficit
does not increase. Unlike Paliy's `Root.Record` it carries no hypothesis `Δ = o(√n)`.
The statements below are the Record-free forms of manuscript Sections 3 and 4:

* `SharpRecord.step`     : `g(n-1) + 2 ≤ g(n)`.
* `SharpRecord.demand`   : the minimal divisor `T`.
* `SharpRecord.power`    : inequality (2), `M^m₀ < (p E_p)^m₀ M^n`, `m₀ = g(n) - 1`.
* `SharpRecord.private_le` : private primes are at most `2n`.
* `SharpRecord.balance`  : the balance (5) and the comparison (4), in Paliy's notation
  `gap = F`, `stock = Σ H`, `shortfall = U`, `fees = Σ (1 - z_p)`, `cost = S`.
* `narrowSharp_of_records` : `NarrowSharp` follows from the bound on sharp records.

The proofs of `demand`, `power`, `private_bound`, `private_le` follow Paliy's
`Record.demand`, `Demand.power`, `Record.private_bound`, `Data.private_le`.
-/

namespace Sharp708
open Finset Filter Erdos708.IntegralBound Erdos708.IntegralBound.Root Erdos708.ForcedMultiples

structure SharpRecord (n : ℕ) (A : Finset ℕ) (M s : ℕ) : Prop where
  big : 1 < n
  size : A.card = n
  top : M ∈ A
  bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M
  attains : tau A M s = g n
  narrow : M < (2*n)^5
  flat : deficit n ≤ deficit (n-1)

variable {n M s T : ℕ} {A : Finset ℕ}

theorem SharpRecord.step (r : SharpRecord n A M s) : g (n-1) + 2 ≤ g n := by
  have e := r.flat
  have b := r.big
  unfold deficit at e
  have h1 := g_lt_two_mul_unconditional n (by omega)
  have h2 := g_lt_two_mul_unconditional (n-1) (by omega)
  omega

theorem SharpRecord.sub (r : SharpRecord n A M s) : A ⊆ Ioc 0 M := fun i h =>
  mem_Ioc.mpr ⟨(show 0 < 2 by decide).trans_le (r.bound i h).1, (r.bound i h).2⟩

theorem SharpRecord.lt_top (r : SharpRecord n A M s) : n < M := by
  have sub : A ⊆ Ioc 1 M := fun i h => mem_Ioc.mpr ⟨(r.bound i h).1, (r.bound i h).2⟩
  have c := card_le_card sub
  rw [Nat.card_Ioc, r.size] at c
  have := (r.bound M r.top).1
  omega

theorem SharpRecord.demand (r : SharpRecord n A M s) : ∃ T, Demand A M s (g n) T := by
  classical
  have pp : 0 < ∏ a ∈ A, a :=
    prod_pos fun a h => (show 0 < 2 by decide).trans_le (r.bound a h).1
  have ex : ∃ t, t ∣ ∏ a ∈ A, a ∧ Requires t M s (g n) := by
    refine ⟨_, dvd_refl _, fun B i d => ?_⟩
    rw [← r.attains]
    exact Nat.sInf_le (s := coverSizes A M s) ⟨B, i, rfl, d⟩
  obtain ⟨d, h⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, Nat.pos_of_dvd_of_pos d pp, d, h, ?_⟩
  intro t dt lt
  by_contra! no
  exact Nat.find_min ex lt ⟨dt.trans d, no⟩

/-- Inequality (2) in integer form. -/
theorem SharpRecord.power (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (p : ℕ) (m : p ∈ T.primeFactors) :
    M^(g n-1) < (p*T.factorization p)^(g n-1) * M^n := by
  have st := r.step
  obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp m
  obtain ⟨B, i, h, sz⟩ := d.minimal (T/p) (Nat.div_dvd_of_dvd dv)
    (Nat.div_lt_self d.pos pr.one_lt)
  apply variable_budget A B M s T p n (g n-1) (by omega) pr r.bound r.size d.divides dv i
    (by omega) h
  intro X sub small div
  have := d.lower X sub div
  omega

/-- Inequality (2) with the common power of `M` cancelled. -/
theorem SharpRecord.power_cancel (r : SharpRecord n A M s) (d : Demand A M s (g n) T)
    (p : ℕ) (m : p ∈ T.primeFactors) (hn : n ≤ g n - 1) :
    M^(g n-1-n) < (p*T.factorization p)^(g n-1) := by
  have h := r.power d p m
  have mp : 0 < M := lt_of_le_of_lt (Nat.zero_le _) r.lt_top
  have e : M^(g n-1) = M^(g n-1-n) * M^n := by rw [← pow_add]; congr 1; omega
  rw [e] at h
  exact lt_of_mul_lt_mul_right h (Nat.zero_le _)

/-- A private prime in an allocated factor of any failing divisor is at most `2n`. -/
theorem SharpRecord.private_bound (r : SharpRecord n A M s)
    (a q d T : ℕ) (ha : a ∈ A) (pr : q.Prime) (da : q*d ∣ a)
    (rest : T ∣ ∏ x ∈ A.erase a, x) (priv : ¬ q ∣ T)
    (fails : ∀ X ⊆ Ioc s (s+M), X.card < g n → ¬ q*d*T ∣ ∏ x ∈ X, x) :
    q ≤ 2*n := by
  classical
  by_contra! large
  have hn : 1 < n := r.big
  let U := A.erase a
  have sub : U ⊆ A := erase_subset _ _
  have size : U.card + 1 = n := (card_erase_add_one ha).trans r.size
  have ne : U.Nonempty := card_pos.mp (by omega)
  let m := U.max' ne
  have top : m ∈ U := U.max'_mem ne
  have small := (r.bound m (sub top)).2
  have src : ∀ x ∈ U, 2 ≤ x ∧ x ≤ m := fun x h =>
    ⟨(r.bound x (sub h)).1, U.le_max' x h⟩
  obtain ⟨B, bi, bs, bd⟩ := tau_attained U m s src
  have wide : B ⊆ Ioc s (s+M) := bi.trans (Ioc_subset_Ioc_right (Nat.add_le_add_left small _))
  have l : tau U m s ≤ g (n-1) := (g_isGreatest _ (by omega : 0 < n-1)).2
    ⟨U, m, s, by omega, top, src, rfl⟩
  have b : B.card + 1 < g n := by have := r.step; omega
  have t := rest.trans bd
  obtain ⟨lo, hi⟩ := r.bound a ha
  have fit := (Nat.le_of_dvd (by omega : 0 < a) da).trans hi
  have pos : 0 < q*d := Nat.pos_of_dvd_of_pos da (by omega)
  have forced (x) (h : x ∈ Ioc s (s+M)) (v : q*d ∣ x) : x ∈ B := by
    by_contra miss
    apply fails (insert x B) (insert_subset h wide) (by rwa [card_insert_of_notMem miss])
    rw [prod_insert miss]
    exact Nat.mul_dvd_mul v t
  have ex : ∃ x ∈ Ioc s (s+M), q*d ∣ x := by
    by_contra! no
    have := forced_divisor_count s M _ pos ∅ (fun x hx dx => (no x hx dx).elim)
    simp only [card_empty] at this
    exact (Nat.div_pos fit pos).not_ge this
  obtain ⟨x, hx, dx⟩ := ex
  have dv : q ∣ ∏ y ∈ B, y := (dvd_mul_right q d).trans
    (dx.trans (dvd_prod_of_mem (fun y => y) (forced x hx dx)))
  have both := (pr.coprime_iff_not_dvd.mpr priv).mul_dvd_of_dvd_of_dvd dv t
  have dp : 0 < d := Nat.pos_of_mul_pos_left pos
  have cnt := forced_divisor_count s M d dp B (by
    intro y hy dy
    by_contra miss
    apply fails (insert y B) (insert_subset hy wide) (by rwa [card_insert_of_notMem miss])
    rw [prod_insert miss, show q*d*T = d*(q*T) by ring]
    exact Nat.mul_dvd_mul dy both)
  have := (Nat.le_div_iff_mul_le dp).mpr fit
  have := g_lt_two_mul_unconditional n (by omega)
  omega

/-- Private primes of the minimal divisor are at most `2n`. -/
theorem SharpRecord.private_le (r : SharpRecord n A M s) {b : ℕ → ℕ}
    (d : Demand A M s (g n) T) (al : Allocation A T b)
    (p : ℕ) (hp : p ∈ T.primeFactors) (e : T.factorization p = 1) : p ≤ 2*n := by
  classical
  obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hp
  have pos (x) (m : x ∈ A) := Nat.pos_of_dvd_of_pos (al.divides x m)
    ((show 0 < 2 by decide).trans_le (r.bound x m).1)
  have ex : ∃ x ∈ A, p ∣ b x := by
    by_contra! no
    have eq := e
    rw [← al.total, Nat.factorization_prod (fun x h => (pos x h).ne'),
      Finsupp.finsetSum_apply,
      sum_eq_zero (fun x m => Nat.factorization_eq_zero_of_not_dvd (no x m))] at eq
    omega
  obtain ⟨x, m, dd⟩ := ex
  obtain ⟨c, eq⟩ := dd
  let R := ∏ i ∈ A.erase x, b i
  have prod : p*c*R = T := by rw [← eq]; exact (mul_prod_erase A b m).trans al.total
  have rest : R ∣ ∏ i ∈ A.erase x, i :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => al.divides i (mem_erase.mp hi).2)
  have rp : 0 < R := prod_pos fun i hi => pos i (mem_erase.mp hi).2
  have priv : ¬ p ∣ R := by
    intro v
    have pd : 0 < p*c := eq ▸ pos x m
    have l : 1 ≤ R.factorization p := (pr.pow_dvd_iff_le_factorization rp.ne').mp
      (by simpa using v : p^1 ∣ R)
    have l' : 1 ≤ (p*c).factorization p := (pr.pow_dvd_iff_le_factorization pd.ne').mp
      (by simp : p^1 ∣ p*c)
    rw [← prod, Nat.factorization_mul pd.ne' rp.ne', Finsupp.add_apply] at e
    omega
  apply r.private_bound x p c R m pr (by rw [← eq]; exact al.divides x m) rest priv
  intro X i l h
  rw [prod] at h
  exact l.not_ge (d.lower _ i h)

/-- Minimal divisor, allocation and rational prices for a sharp record. -/
theorem SharpRecord.setup (r : SharpRecord n A M s) (hm : 2401 ≤ M) :
    ∃ (T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ), Demand A M s (g n) T ∧ Allocation A T b ∧
      Prices T M s (g n) z := by
  obtain ⟨T, d⟩ := r.demand
  obtain ⟨b, al⟩ := allocate A T d.divides
  obtain ⟨z, pz⟩ := d.prices r.bound hm
  exact ⟨T, b, z, d, al, pz⟩

/-- The balance (5), `F + Σ H + U ≤ Δ + Σ (1 - z_p)`, and the comparison (4), `S ≤ 2F`. -/
theorem SharpRecord.balance (r : SharpRecord n A M s) (hm : 2401 ≤ M) {b : ℕ → ℕ}
    {z : ℕ → ℝ} (d : Demand A M s (g n) T) (al : Allocation A T b)
    (pz : Prices T M s (g n) z) :
    gap T.primeFactors z M s + stock T.primeFactors z M + shortfall A T.primeFactors z b ≤
        (deficit n:ℝ) + fees T.primeFactors z ∧
      cost T.primeFactors z M s ≤ 2 * gap T.primeFactors z M s := by
  have p : ∀ q ∈ T.primeFactors, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hi := fun q h => (pz.unit q h).2
  exact ⟨pz.budget al r.size r.sub,
    comparison _ z M s hm p (d.bound r.bound) hi pz.scaled⟩

/-- `NarrowSharp` is the statement that sharp records have deficit at least `(√6 - ε)√n`. -/
theorem narrowSharp_of_records
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ),
      SharpRecord n A M s → (√6 - ε) * √(n:ℝ) ≤ (deficit n : ℝ)) : NarrowSharp := by
  intro ε hε
  filter_upwards [h ε hε, eventually_gt_atTop 1] with n hn n1 A M s size top bound att nar flat
  exact hn A M s ⟨n1, size, top, bound, att, nar, flat⟩

end Sharp708

#print axioms Sharp708.SharpRecord.power
#print axioms Sharp708.SharpRecord.private_le
#print axioms Sharp708.SharpRecord.balance
#print axioms Sharp708.narrowSharp_of_records

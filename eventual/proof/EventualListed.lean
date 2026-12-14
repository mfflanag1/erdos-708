import WidePlace
import RootDemand
import SharpSites

/-!
# Eventual exact value: placement lists

Paliy's `budget_place` takes a reserved set of sites, a list of blocks `d` with `t d ≤ M` and a
list of deferred primes `d` with `M < t d`. The predicate `Listed t M Z c` says that `Z` is a
product of at most `c` such items. It is closed under products, so costs of independent pieces
simply add.

* `Listed.pool` : factors `d` with `t d² ≤ M` are pooled in twos.
* `place_listed` : sites with loads plus a listed part give a cover.
* `fresh_multiple` : a multiple of `d` outside a set of fewer than `t` sites when `t d ≤ M`.
* `demand_of_le` : a minimal divisor for any budget `k ≤ tau`.
* `lcm_gcd_row` : one further row `b` costs one place when `b` divides no load
  (`../eventual-cutoff/Cutoff.md`, Section 3).
-/

namespace Eventual708
open Finset Erdos708.IntegralBound

/-- `Z` is a product of at most `c` blocks and deferred primes. -/
def Listed (t M Z c : ℕ) : Prop :=
  ∃ B D : List ℕ, (∀ d ∈ B, 0 < d ∧ t*d ≤ M) ∧ (∀ d ∈ D, d.Prime ∧ M < t*d) ∧
    Z = B.prod * D.prod ∧ B.length + D.length ≤ c

variable {t M Z Z1 Z2 c c' c1 c2 d e : ℕ}

theorem Listed.one : Listed t M 1 0 := ⟨[], [], by simp, by simp, by simp, by simp⟩

theorem Listed.mono (h : Listed t M Z c) (le : c ≤ c') : Listed t M Z c' := by
  obtain ⟨B, D, hb, hd, e, l⟩ := h
  exact ⟨B, D, hb, hd, e, l.trans le⟩

theorem Listed.mul (h1 : Listed t M Z1 c1) (h2 : Listed t M Z2 c2) :
    Listed t M (Z1*Z2) (c1+c2) := by
  obtain ⟨B1, D1, hb1, hd1, e1, l1⟩ := h1
  obtain ⟨B2, D2, hb2, hd2, e2, l2⟩ := h2
  refine ⟨B1 ++ B2, D1 ++ D2, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact hb1 d h
    · exact hb2 d h
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact hd1 d h
    · exact hd2 d h
  · rw [List.prod_append, List.prod_append, e1, e2]
    ring
  · rw [List.length_append, List.length_append]
    omega

theorem Listed.block (hd : 0 < d) (h : t*d ≤ M) : Listed t M d 1 :=
  ⟨[d], [], by simpa using ⟨hd, h⟩, by simp, by simp, by simp⟩

theorem Listed.prime (hp : d.Prime) : Listed t M d 1 := by
  by_cases h : t*d ≤ M
  · exact Listed.block hp.pos h
  · exact ⟨[], [d], by simp, by simpa using ⟨hp, lt_of_not_ge h⟩, by simp, by simp⟩

theorem Listed.prod {ι : Type*} (S : Finset ι) (z c : ι → ℕ)
    (h : ∀ a ∈ S, Listed t M (z a) (c a)) : Listed t M (∏ a ∈ S, z a) (∑ a ∈ S, c a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Listed.one
  | @insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun b hb => h b (mem_insert_of_mem hb))

theorem Listed.primes (L : List ℕ) (h : ∀ d ∈ L, d.Prime) : Listed t M L.prod L.length := by
  induction L with
  | nil => simpa using Listed.one
  | cons d L ih =>
    rw [List.prod_cons, List.length_cons, add_comm]
    exact (Listed.prime (h d (by simp))).mul (ih fun e he => h e (List.mem_cons_of_mem _ he))

theorem pool_le (h1 : t*(d*d) ≤ M) (h2 : t*(e*e) ≤ M) : t*(d*e) ≤ M := by
  by_contra! lt
  have a := Nat.mul_le_mul h1 h2
  have b := Nat.mul_lt_mul'' lt lt
  have c : t*(d*d) * (t*(e*e)) = t*(d*e) * (t*(d*e)) := by ring
  omega

/-- Factors whose squares fit are pooled in twos. -/
theorem Listed.pool : ∀ L : List ℕ, (∀ d ∈ L, 0 < d ∧ t*(d*d) ≤ M) →
    Listed t M L.prod ((L.length+1)/2)
  | [], _ => by simpa using Listed.one
  | [d], h => by
    obtain ⟨hd, hc⟩ := h d (by simp)
    simpa using Listed.block hd ((Nat.mul_le_mul_left t (Nat.le_mul_self d)).trans hc)
  | d :: e :: L, h => by
    obtain ⟨hd, hc⟩ := h d (by simp)
    obtain ⟨he, hc'⟩ := h e (by simp)
    have ih := Listed.pool L (fun x hx => h x (by simp [hx]))
    have := (Listed.block (Nat.mul_pos hd he) (pool_le hc hc')).mul ih
    rw [List.prod_cons, List.prod_cons, ← mul_assoc]
    refine this.mono ?_
    simp only [List.length_cons]
    omega

/-- Sites with loads, followed by a listed part. -/
theorem place_listed (M s t T Z c : ℕ) (F : Finset ℕ) (load : ℕ → ℕ)
    (hf : F ⊆ Ioc s (s+M)) (hl : ∀ x ∈ F, load x ∣ x) (hz : Listed t M Z c)
    (cost : F.card + c ≤ t) (eq : T = (∏ x ∈ F, load x) * Z)
    (supply : T ∣ ∏ i ∈ Ioc s (s+M), i) :
    ∃ C ⊆ Ioc s (s+M), C.card ≤ F.card + c ∧ T ∣ ∏ i ∈ C, i := by
  obtain ⟨B, D, hb, hd, e, l⟩ := hz
  obtain ⟨C, hC, sz, dv⟩ := budget_place M s t T ((∏ x ∈ F, load x) * B.prod) F B D hf hb hd
    (by omega) (by rw [eq, e, mul_assoc])
    (Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_dvd _ _ hl) dvd_rfl) supply
  exact ⟨C, hC, by omega, dv⟩

/-- A multiple of `d` outside a set of fewer than `t` sites. -/
theorem fresh_multiple (M s t d : ℕ) (F : Finset ℕ) (hd : 0 < d) (cap : t*d ≤ M)
    (hF : F.card < t) : ∃ x ∈ Ioc s (s+M), d ∣ x ∧ x ∉ F := by
  have enough : F.card < ((Ioc s (s+M)).filter (fun i => d ∣ i)).card := by
    rw [Erdos708.IntervalLevelCover.countMultiples s M d hd]
    have lo := (Nat.le_div_iff_mul_le hd).mpr cap
    have add : s/d + M/d ≤ (s+M)/d := Nat.div_add_div_le_add_div
    omega
  obtain ⟨x, hx, fresh⟩ := exists_mem_notMem_of_card_lt_card enough
  obtain ⟨inside, dv⟩ := mem_filter.mp hx
  exact ⟨x, inside, dv, fresh⟩

/-- A divisor of the product minimal for the budget `k`, for any `k ≤ tau`. -/
theorem demand_of_le (A : Finset ℕ) (M s k : ℕ) (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M)
    (hk : k ≤ tau A M s) : ∃ T, Root.Demand A M s k T := by
  classical
  have pp : 0 < ∏ a ∈ A, a := prod_pos fun a h => (show 0 < 2 by decide).trans_le (bound a h).1
  have ex : ∃ t, t ∣ ∏ a ∈ A, a ∧ Root.Requires t M s k := by
    refine ⟨_, dvd_refl _, fun B i d => hk.trans ?_⟩
    exact Nat.sInf_le (s := coverSizes A M s) ⟨B, i, rfl, d⟩
  obtain ⟨d, h⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, Nat.pos_of_dvd_of_pos d pp, d, h, ?_⟩
  intro t dt lt
  by_contra! no
  exact Nat.find_min ex lt ⟨dt.trans d, no⟩

/-- One further row `b` at the cost of one place, when `b` divides no load: at a multiple
`x` of `b` the load `C` becomes `lcm C b` and `gcd C b`, a proper divisor of `b`, is a block. -/
theorem lcm_gcd_row {s b : ℕ} {F : Finset ℕ} {load : ℕ → ℕ}
    (hF : F ⊆ Ioc s (s+M)) (hl : ∀ x ∈ F, load x ∣ x) (hb0 : 0 < b) (hbM : b ≤ M)
    (hprop : ∀ e, e ∣ b → e ≠ b → t*e ≤ M) (hnd : ∀ x ∈ F, ¬ b ∣ load x) :
    ∃ (F' : Finset ℕ) (load' : ℕ → ℕ) (g c : ℕ), F' ⊆ Ioc s (s+M) ∧ (∀ x ∈ F', load' x ∣ x) ∧
      Listed t M g c ∧ (∏ x ∈ F', load' x) * g = (∏ x ∈ F, load x) * b ∧
      F'.card + c ≤ F.card + 1 := by
  classical
  have hx : Sharp708.top s b b ∈ Ioc s (s+M) := Sharp708.top_mem hb0 le_rfl hbM
  have bx : b ∣ Sharp708.top s b b := Sharp708.top_dvd dvd_rfl
  obtain ⟨x, hxe⟩ : ∃ x, x = Sharp708.top s b b := ⟨_, rfl⟩
  rw [← hxe] at hx bx
  by_cases hxF : x ∈ F
  · refine ⟨F, Function.update load x (Nat.lcm (load x) b), Nat.gcd (load x) b, 1, hF, ?_, ?_,
      ?_, le_rfl⟩
    · intro y hy
      by_cases e : y = x
      · rw [e, Function.update_self]
        exact Nat.lcm_dvd (hl x hxF) bx
      · rw [Function.update_of_ne e]
        exact hl y hy
    · refine Listed.block (Nat.gcd_pos_of_pos_right _ hb0)
        (hprop _ (Nat.gcd_dvd_right _ _) ?_)
      intro e
      apply hnd x hxF
      rw [← e]
      exact Nat.gcd_dvd_left _ _
    · rw [Finset.prod_update_of_mem hxF, Finset.sdiff_singleton_eq_erase,
        ← Finset.mul_prod_erase F load hxF]
      have := Nat.gcd_mul_lcm (load x) b
      calc Nat.lcm (load x) b * (∏ y ∈ F.erase x, load y) * Nat.gcd (load x) b
          = (Nat.gcd (load x) b * Nat.lcm (load x) b) * ∏ y ∈ F.erase x, load y := by ring
        _ = load x * (∏ y ∈ F.erase x, load y) * b := by rw [this]; ring
  · refine ⟨insert x F, Function.update load x b, 1, 0, insert_subset hx hF, ?_, Listed.one,
      ?_, ?_⟩
    · intro y hy
      by_cases e : y = x
      · rw [e, Function.update_self]
        exact bx
      · rw [Function.update_of_ne e]
        exact hl y ((mem_insert.mp hy).resolve_left e)
    · rw [Finset.prod_insert hxF, Function.update_self, mul_one, mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro y hy
      rw [Function.update_of_ne]
      rintro rfl
      exact hxF hy
    · rw [card_insert_of_notMem hxF]

end Eventual708

#print axioms Eventual708.Listed.pool
#print axioms Eventual708.place_listed
#print axioms Eventual708.demand_of_le
#print axioms Eventual708.lcm_gcd_row

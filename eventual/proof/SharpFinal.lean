import SharpVertex
import SharpMain

/-!
# Section 11: the final count

* `sharp_vertices` : the priced graph of good rows has `O(√n)` vertices.
* `sharp_final`    : for sharp records with `Δ ≤ K√n`, eventually `(√6 − ε)√n ≤ Δ`.
* **`sharpCore`**  : `SharpCore`.
* **`sharpLaw`**   : `SharpLaw`, i.e. `(2n − g(n))/√n → √6`.
-/

namespace Sharp708
open Finset Filter Erdos708 Erdos708.IntegralBound Erdos708.IntegralBound.Root
noncomputable section

theorem final_arith (ε δ Δ t x gp J f dd X sur r6 : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1/10) (hδε : 36 * δ ≤ ε) (r60 : 0 ≤ r6) (r63 : r6 ≤ 3)
    (t0 : 0 ≤ t) (tx : t ≤ x) (f0 : 0 ≤ f)
    (h1 : gp + sur ≤ Δ + ε/4 * t) (h2 : (1 - δ) * J ≤ gp) (h3 : (1 - 2*δ) * f ≤ J)
    (h4 : (1 - 3*δ) * dd ≤ sur) (h5 : X ≤ f + dd + 3) (h6 : r6 * (1 - 2*δ) * x ≤ X)
    (h8 : 9 ≤ ε * x) : (r6 - ε) * x ≤ Δ := by
  have x0 : 0 ≤ x := t0.trans tx
  have p1 : (1 - δ) * ((1 - 2*δ) * f) ≤ (1 - δ) * J :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have p2 : (1 - 3*δ) * f ≤ (1 - δ) * ((1 - 2*δ) * f) := by
    have e : (1 - δ) * ((1 - 2*δ) * f) = (1 - 3*δ) * f + 2 * (δ^2 * f) := by ring
    have := mul_nonneg (sq_nonneg δ) f0
    linarith
  have p3 : (1 - 3*δ) * (X - 3) ≤ (1 - 3*δ) * (f + dd) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have p4 : (1 - 3*δ) * (r6 * (1 - 2*δ) * x) ≤ (1 - 3*δ) * X :=
    mul_le_mul_of_nonneg_left h6 (by linarith)
  have p5 : (1 - 3*δ) * (r6 * (1 - 2*δ) * x) =
      r6 * x - 5 * (δ * (r6 * x)) + 6 * (δ^2 * (r6 * x)) := by ring
  have p6 : 0 ≤ δ^2 * (r6 * x) := mul_nonneg (sq_nonneg δ) (mul_nonneg r60 x0)
  have p7 : δ * (r6 * x) ≤ δ * (3 * x) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r63 x0) hδ.le
  have p8 : 36 * δ * x ≤ ε * x := mul_le_mul_of_nonneg_right hδε x0
  have p9 : ε * t ≤ ε * x := mul_le_mul_of_nonneg_left tx hε.le
  have q1 : (1 - 3*δ) * (X - 3) = (1 - 3*δ) * X - 3 + 9 * δ := by ring
  have q2 : (1 - 3*δ) * (f + dd) = (1 - 3*δ) * f + (1 - 3*δ) * dd := by ring
  have q3 : (r6 - ε) * x = r6 * x - ε * x := by ring
  have q4 : δ * (3 * x) = 3 * (δ * x) := by ring
  have q5 : 36 * δ * x = 36 * (δ * x) := by ring
  rw [q3]
  linarith

/-- The priced graph has `O(√n)` vertices. -/
theorem sharp_vertices (K : ℕ) : ∃ Cv : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      ∀ (G : Finset ℕ) (pe qe : ℕ → ℕ),
        (∀ a ∈ G, a ≤ M ∧ a = pe a * qe a ∧ pe a ∈ T.primeFactors ∧ qe a ∈ T.primeFactors ∧
          9/10 ≤ z (pe a) ∧ 9/10 ≤ z (qe a)) →
        ((G.image pe ∪ G.image qe).card : ℝ) ≤ Cv * (n.sqrt : ℝ) := by
  obtain ⟨C13, h13⟩ := sharp_thirteen K
  refine ⟨C13 + 3 * (K + 1), ?_⟩
  filter_upwards [h13, sharp_fifteen K 1 le_rfl (1/2) (by norm_num),
    sharp_ledger K 1 one_pos, eventually_ge_atTop 2401] with n h13n h15 hled hn
  intro A M s T b z r hΔ d al pz G pe qe hG
  classical
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  have pr : ∀ q ∈ T.primeFactors, q.Prime := fun q hq => (Nat.mem_primeFactors.mp hq).1
  have hz := pz.unit
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  rw [← ht]
  have hΔR : (deficit n : ℝ) ≤ K * t := by rw [ht]; exact_mod_cast hΔ
  obtain ⟨Vx, hVx⟩ : ∃ Vx, Vx = G.image pe ∪ G.image qe := ⟨_, rfl⟩
  rw [← hVx]
  have memV : ∀ v ∈ Vx, v ∈ T.primeFactors ∧ 9/10 ≤ z v ∧
      ∃ w, w ∈ T.primeFactors ∧ 9/10 ≤ z w ∧ v * w ≤ M := by
    intro v hv
    rw [hVx] at hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      obtain ⟨aM, e, pP, qP, zp, zq⟩ := hG a ha
      exact ⟨pP, zp, qe a, qP, zq, e.symm.le.trans aM⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      obtain ⟨aM, e, pP, qP, zp, zq⟩ := hG a ha
      exact ⟨qP, zq, pe a, pP, zp, (mul_comm _ _).le.trans (e.symm.le.trans aM)⟩
  -- small vertices
  obtain ⟨Br, hBr⟩ : ∃ Br, Br = T.primeFactors.filter (fun q => q * q ≤ M ∧ 9/10 ≤ z q) :=
    ⟨_, rfl⟩
  have s13 := h13n A M s T b z r hΔ d al pz
  rw [← hBr, ← ht] at s13
  have brc : (Br.card : ℝ) ≤ C13 * t := by
    calc (Br.card : ℝ) = ∑ _q ∈ Br, (1:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ q ∈ Br, ((M/(q*q) : ℕ) : ℝ) := by
          apply sum_le_sum
          intro q hq
          rw [hBr] at hq
          obtain ⟨qP, qsq, _⟩ := mem_filter.mp hq
          have : 1 ≤ M/(q*q) :=
            (Nat.one_le_div_iff (Nat.mul_pos (pr q qP).pos (pr q qP).pos)).mpr qsq
          exact_mod_cast this
      _ ≤ C13 * t := s13
  have smc : ((Vx.filter (fun v => v * v ≤ M)).card : ℝ) ≤ Br.card := by
    have sub : Vx.filter (fun v => v * v ≤ M) ⊆ Br := by
      intro v hv
      obtain ⟨vV, vsq⟩ := mem_filter.mp hv
      obtain ⟨vP, zv, _⟩ := memV v vV
      rw [hBr]; exact mem_filter.mpr ⟨vP, vsq, zv⟩
    exact_mod_cast card_le_card sub
  -- large vertices
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = Vx.filter (fun v => ¬ v * v ≤ M) := ⟨_, rfl⟩
  have ex : ∀ v ∈ Lg, ∃ w, w ∈ T.primeFactors ∧ 9/10 ≤ z w ∧ v * w ≤ M := by
    intro v hv
    rw [hLg] at hv
    exact (memV v (mem_filter.mp hv).1).2.2
  choose! w hw using ex
  have lg := large_gain T.primeFactors (removed T.primeFactors z M 1) z
    (removed_subset _ _ _ _) pr hz M s (1/10) (by norm_num) Lg w (by
      intro v hv
      obtain ⟨wP, zw, le⟩ := hw v hv
      rw [hLg] at hv
      obtain ⟨vV, vbig⟩ := mem_filter.mp hv
      obtain ⟨vP, zv, _⟩ := memV v vV
      have wv : w v < v := by
        by_contra h
        have : v * v ≤ v * w v := Nat.mul_le_mul_left v (not_lt.mp h)
        omega
      have wsq : w v * w v ≤ M := (Nat.mul_le_mul_right (w v) wv.le).trans le
      refine ⟨(mem_removed _ _ _ _ _).mpr ⟨vP, zv, by omega⟩, by linarith, ?_, by linarith, le⟩
      refine mem_sdiff.mpr ⟨wP, fun h => ?_⟩
      have := ((mem_removed _ _ _ _ _).mp h).2.2
      omega)
  have f15 := h15 A M s T b z r hΔ d al pz
  obtain ⟨g0, led⟩ := hled A M s T b z D u r hΔ d al pz posD scaleD ∅ (empty_subset _)
    (by simp)
  rw [← ht, one_mul, sum_empty, add_zero] at led
  have sur0 : 0 ≤ ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q :=
    sum_nonneg fun q _ => surplus_nonneg _ _ _ _ posD q
  obtain ⟨J, hJ⟩ : ∃ J, J = ∑ x ∈ Ioc s (s+M),
      gainAt T.primeFactors (removed T.primeFactors z M 1) z x := ⟨_, rfl⟩
  rw [← hJ] at f15 lg
  have split := card_filter_add_card_filter_not (s := Vx) (fun v => v * v ≤ M)
  rw [← hLg] at split
  have splitR : (Vx.card : ℝ) = ((Vx.filter (fun v => v * v ≤ M)).card : ℝ) + Lg.card := by
    rw [← split]; push_cast; ring
  rw [splitR]
  push_cast
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have Kt : (0:ℝ) ≤ K * t := mul_nonneg (Nat.cast_nonneg _) t0
  linarith

/-- The final count of Section 11 for sharp records with `Δ ≤ K√n`. -/
theorem sharp_final (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (M s T : ℕ) (b : ℕ → ℕ) (z : ℕ → ℝ),
      SharpRecord n A M s → deficit n ≤ K * n.sqrt →
      Demand A M s (g n) T → Allocation A T b → Prices T M s (g n) z →
      (√6 - ε) * √(n:ℝ) ≤ (deficit n : ℝ) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (ε/36) (1/10) := ⟨_, rfl⟩
  have δpos : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by norm_num)
  have δ10 : δ ≤ 1/10 := by rw [hδ]; exact min_le_right _ _
  have δε : 36 * δ ≤ ε := by
    have : δ ≤ ε/36 := by rw [hδ]; exact min_le_left _ _
    linarith
  obtain ⟨C13, h13⟩ := sharp_thirteen K
  obtain ⟨Cv, hCv⟩ := sharp_vertices K
  obtain ⟨c, hcb, cpos⟩ : ∃ c : ℕ, (C13:ℝ) * Cv ≤ δ * c ∧ 1 ≤ c := by
    refine ⟨⌈(C13:ℝ) * Cv / δ⌉₊ + 1, ?_, Nat.succ_le_succ (Nat.zero_le _)⟩
    have := Nat.le_ceil ((C13:ℝ) * Cv / δ)
    rw [div_le_iff₀ δpos] at this
    push_cast
    nlinarith
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, (9/ε)^2 ≤ (N0:ℝ) := ⟨⌈(9/ε)^2⌉₊, Nat.le_ceil _⟩
  filter_upwards [sharp_semiprime K δ δ δpos δpos (by linarith), h13, hCv,
    sharp_fifteen K c cpos δ δpos, sharp_ledger K (ε/4) (by positivity),
    eventually_ge_atTop 2401, eventually_ge_atTop N0] with n hsemi h13n hCvn h15 hled hn hnN
  intro A M s T b z r hΔ d al pz
  classical
  obtain ⟨D, u, posD, scaleD⟩ := pz.scaled
  have pr : ∀ q ∈ T.primeFactors, q.Prime := fun q hq => (Nat.mem_primeFactors.mp hq).1
  have hz := pz.unit
  obtain ⟨t, ht⟩ : ∃ t, t = n.sqrt := ⟨_, rfl⟩
  have tt : t * t ≤ n := by rw [ht]; exact Nat.sqrt_le n
  have ttR : (t:ℝ) * t ≤ n := by exact_mod_cast tt
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = √(n:ℝ) := ⟨_, rfl⟩
  rw [← hx]
  have x0 : 0 ≤ x := by rw [hx]; exact Real.sqrt_nonneg _
  have tx : (t:ℝ) ≤ x := by rw [ht, hx]; exact Real.nat_sqrt_le_real_sqrt
  have x9 : 9 ≤ ε * x := by
    have h1 : (9/ε)^2 ≤ (n:ℝ) := hN0.trans (by exact_mod_cast hnN)
    have h2 : 9/ε ≤ x := by
      rw [hx, ← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 9/ε)]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ hε] at h2
    linarith
  -- good rows
  have bad := hsemi A M s T b z r hΔ d al pz
  have bad' : ((A.filter (fun a => ¬ GoodRow T.primeFactors z b δ a)).card : ℝ) ≤ δ * n := by
    convert bad using 4
  obtain ⟨G, hGdef⟩ : ∃ G, G = A.filter (fun a => GoodRow T.primeFactors z b δ a) := ⟨_, rfl⟩
  have splitA := card_filter_add_card_filter_not (s := A)
    (fun a => GoodRow T.primeFactors z b δ a)
  rw [← hGdef, r.size] at splitA
  have ex : ∀ a ∈ G, ∃ p q, p ∈ T.primeFactors ∧ q ∈ T.primeFactors ∧ p ≠ q ∧ a = p * q ∧
      b a = a ∧ 1 - δ ≤ z p ∧ 1 - δ ≤ z q := by
    intro a ha
    rw [hGdef] at ha
    exact (mem_filter.mp ha).2
  choose! pe qe hG using ex
  have GA : ∀ a ∈ G, a ∈ A := fun a ha => by rw [hGdef] at ha; exact (mem_filter.mp ha).1
  -- vertex count
  obtain ⟨Vx, hVx⟩ : ∃ Vx, Vx = G.image pe ∪ G.image qe := ⟨_, rfl⟩
  have vx := hCvn A M s T b z r hΔ d al pz G pe qe (by
    intro a ha
    obtain ⟨pP, qP, _, e, _, zp, zq⟩ := hG a ha
    exact ⟨(r.bound a (GA a ha)).2, e, pP, qP, by linarith, by linarith⟩)
  rw [← hVx, ← ht] at vx
  have memV : ∀ v ∈ Vx, v ∈ T.primeFactors ∧ 1 - δ ≤ z v := by
    intro v hv
    rw [hVx] at hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact ⟨(hG a ha).1, (hG a ha).2.2.2.2.2.1⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact ⟨(hG a ha).2.1, (hG a ha).2.2.2.2.2.2⟩
  -- removed rows
  obtain ⟨Gbad, hGbad⟩ : ∃ Gbad, Gbad = G.filter
      (fun a => c * (pe a * pe a) ≤ M ∨ c * (qe a * qe a) ≤ M) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = G.filter
      (fun a => ¬ (c * (pe a * pe a) ≤ M ∨ c * (qe a * qe a) ≤ M)) := ⟨_, rfl⟩
  have splitG := card_filter_add_card_filter_not (s := G)
    (fun a => c * (pe a * pe a) ≤ M ∨ c * (qe a * qe a) ≤ M)
  rw [← hGbad, ← hE] at splitG
  have br := bad_rows M c G pe qe (fun a ha => (hG a ha).2.2.2.1)
  rw [← hGbad, ← hVx] at br
  obtain ⟨Smc, hSmc⟩ : ∃ Smc, Smc = Vx.filter (fun v => c * (v * v) ≤ M) := ⟨_, rfl⟩
  rw [← hSmc] at br
  have s13 := h13n A M s T b z r hΔ d al pz
  rw [← ht] at s13
  have smc : (Smc.card : ℝ) * c ≤ C13 * t := by
    calc (Smc.card : ℝ) * c = ∑ _v ∈ Smc, (c:ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Smc, ((M/(v*v) : ℕ) : ℝ) := by
          apply sum_le_sum
          intro v hv
          rw [hSmc] at hv
          obtain ⟨vV, le⟩ := mem_filter.mp hv
          have vpos := (pr v (memV v vV).1).pos
          have : c ≤ M/(v*v) := (Nat.le_div_iff_mul_le (Nat.mul_pos vpos vpos)).mpr le
          exact_mod_cast this
      _ ≤ ∑ q ∈ T.primeFactors.filter (fun q => q * q ≤ M ∧ 9/10 ≤ z q),
            ((M/(q*q) : ℕ) : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro v hv
            rw [hSmc] at hv
            obtain ⟨vV, le⟩ := mem_filter.mp hv
            obtain ⟨vP, zv⟩ := memV v vV
            exact mem_filter.mpr ⟨vP, (Nat.le_mul_of_pos_left _ cpos).trans le, by linarith⟩
          · intro q _ _; exact Nat.cast_nonneg _
      _ ≤ C13 * t := s13
  have gbadR : (Gbad.card : ℝ) ≤ δ * n := by
    have h_c : (Gbad.card : ℝ) ≤ (Smc.card : ℝ) * Vx.card := by exact_mod_cast br
    have cR : (0:ℝ) < c := by exact_mod_cast cpos
    have e1 : (c:ℝ) * Gbad.card ≤ ((Smc.card : ℝ) * c) * Vx.card := by
      have := mul_le_mul_of_nonneg_left h_c cR.le
      linarith
    have e2 : ((Smc.card : ℝ) * c) * Vx.card ≤ ((C13:ℝ) * t) * (Cv * t) :=
      mul_le_mul smc vx (Nat.cast_nonneg _) (by positivity)
    have e3 : ((C13:ℝ) * t) * (Cv * t) = ((C13:ℝ) * Cv) * ((t:ℝ) * t) := by ring
    have e4 : ((C13:ℝ) * Cv) * ((t:ℝ) * t) ≤ ((C13:ℝ) * Cv) * n :=
      mul_le_mul_of_nonneg_left ttR (by positivity)
    have e5 : ((C13:ℝ) * Cv) * n ≤ (δ * c) * n :=
      mul_le_mul_of_nonneg_right hcb (Nat.cast_nonneg n)
    have e6 : (c:ℝ) * Gbad.card ≤ (c:ℝ) * (δ * n) := by
      have e7 : (c:ℝ) * (δ * n) = (δ * c) * n := by ring
      rw [e7]
      exact e1.trans (e2.trans (e3.le.trans (e4.trans e5)))
    exact le_of_mul_le_mul_left e6 cR
  have ER : (1 - 2*δ) * (n:ℝ) ≤ E.card := by
    have h1 : (G.card : ℝ) +
        ((A.filter (fun a => ¬ GoodRow T.primeFactors z b δ a)).card : ℝ) = n := by
      exact_mod_cast splitA
    have h2 : (Gbad.card : ℝ) + E.card = G.card := by exact_mod_cast splitG
    linarith
  -- the retained graph
  obtain ⟨Dv, hDv⟩ : ∃ Dv, Dv = (E.image pe ∪ E.image qe).filter (fun v => v * v ≤ M) :=
    ⟨_, rfl⟩
  have EG : ∀ a ∈ E, a ∈ G ∧ M < c * (pe a * pe a) ∧ M < c * (qe a * qe a) := by
    intro a ha
    rw [hE] at ha
    obtain ⟨aG, h⟩ := mem_filter.mp ha
    push Not at h
    exact ⟨aG, h.1, h.2⟩
  obtain ⟨F, FE, forest, gs⟩ := graph_sqrt M E Dv pe qe
    (fun a ha => ⟨(r.bound a (GA a (EG a ha).1)).2, (hG a (EG a ha).1).2.2.2.1⟩)
    (fun v hv => by rw [hDv] at hv; exact mem_filter.mp hv)
    (fun a ha e => absurd e (hG a (EG a ha).1).2.2.1)
    (fun a ha => by
      have pV : pe a ∈ E.image pe ∪ E.image qe := mem_union_left _ (mem_image_of_mem pe ha)
      have qV : qe a ∈ E.image pe ∪ E.image qe := mem_union_right _ (mem_image_of_mem qe ha)
      constructor
      · by_cases h : pe a * pe a ≤ M
        · left; rw [hDv]; exact mem_filter.mpr ⟨pV, h⟩
        · right; exact not_le.mp h
      · by_cases h : qe a * qe a ≤ M
        · left; rw [hDv]; exact mem_filter.mpr ⟨qV, h⟩
        · right; exact not_le.mp h)
  have fg := forest_gain T.primeFactors (removed T.primeFactors z M c) z
    (removed_subset _ _ _ _) pr hz M s δ δpos.le (by linarith) F pe qe (by
      intro a ha
      obtain ⟨aG, bp, bq⟩ := EG a (FE ha)
      obtain ⟨pP, qP, _, e, _, zp, zq⟩ := hG a aG
      have ab := r.bound a (GA a aG)
      exact ⟨e, by omega, ab.2, (mem_removed _ _ _ _ _).mpr ⟨pP, by linarith, bp⟩,
        (mem_removed _ _ _ _ _).mpr ⟨qP, by linarith, bq⟩, zp, zq⟩) forest
  have f15 := h15 A M s T b z r hΔ d al pz
  obtain ⟨J, hJ⟩ : ∃ J, J = ∑ x ∈ Ioc s (s+M),
      gainAt T.primeFactors (removed T.primeFactors z M c) z x := ⟨_, rfl⟩
  rw [← hJ] at fg f15
  obtain ⟨g0, led⟩ := hled A M s T b z D u r hΔ d al pz posD scaleD ∅ (empty_subset _)
    (by simp)
  rw [← ht, sum_empty, add_zero] at led
  have sur : (1 - 3*δ) * (Dv.card : ℝ) ≤
      ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q := by
    have DP : ∀ v ∈ Dv, v ∈ T.primeFactors ∧ 1 - δ ≤ z v ∧ v * v ≤ M := by
      intro v hv
      rw [hDv] at hv
      obtain ⟨vV, vsq⟩ := mem_filter.mp hv
      rcases mem_union.mp vV with h | h
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
        have := hG a (EG a ha).1
        exact ⟨this.1, this.2.2.2.2.2.1, vsq⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
        have := hG a (EG a ha).1
        exact ⟨this.2.1, this.2.2.2.2.2.2, vsq⟩
    calc (1 - 3*δ) * (Dv.card : ℝ) = ∑ _v ∈ Dv, (1 - 3*δ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Dv, surplus T.primeFactors M D u v := by
          apply sum_le_sum
          intro v hv
          obtain ⟨vP, zv, vsq⟩ := DP v hv
          have := surplus_sq T.primeFactors z M D u posD scaleD pr hz v vP vsq (by linarith)
          linarith
      _ ≤ ∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q :=
          sum_le_sum_of_subset_of_nonneg (fun v hv => (DP v hv).1)
            (fun q _ _ => surplus_nonneg _ _ _ _ posD q)
  have r60 : (0:ℝ) ≤ √6 := Real.sqrt_nonneg _
  have r63 : √(6:ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hX : √6 * (1 - 2*δ) * x ≤ √(6 * (E.card : ℝ)) := by
    have h0 : 0 ≤ √6 * (1 - 2*δ) * x := mul_nonneg (mul_nonneg r60 (by linarith)) x0
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    have s6 : √(6:ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have sx : x ^ 2 = n := by rw [hx]; exact Real.sq_sqrt (Nat.cast_nonneg n)
    have h1 : (1 - 2*δ)^2 ≤ 1 - 2*δ := by nlinarith
    calc (√6 * (1 - 2*δ) * x)^2 = 6 * ((1 - 2*δ)^2 * n) := by
          rw [mul_pow, mul_pow, s6, sx]; ring
      _ ≤ 6 * ((1 - 2*δ) * n) := by
          have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
          linarith
      _ ≤ 6 * (E.card : ℝ) := by linarith
  have gsR : √(6 * (E.card : ℝ)) ≤ (F.card : ℝ) + Dv.card + 3 := by
    have h := gs
    push_cast at h
    exact h
  exact final_arith ε δ (deficit n : ℝ) (t : ℝ) x (gap T.primeFactors z M s) J
    (F.card : ℝ) (Dv.card : ℝ) (√(6 * (E.card : ℝ)))
    (∑ q ∈ T.primeFactors, surplus T.primeFactors M D u q) (√6) hε δpos δ10 δε r60 r63 t0 tx
    (Nat.cast_nonneg _) led f15 fg sur gsR hX x9

/-- The short-interval case: `SharpCore`. -/
theorem sharpCore : SharpCore := by
  intro ε hε
  filter_upwards [sharp_final 4 ε hε, eventually_ge_atTop 2401] with n h hn
  intro A M s r hΔ
  have big : 2401 ≤ M := by have := r.lt_top; omega
  obtain ⟨T, b, z, d, al, pz⟩ := r.setup big
  exact h A M s T b z r hΔ d al pz

/-- **The sharp asymptotic for Erdős problem 708**: `(2n − g(n))/√n → √6`, i.e.
`g(n) = 2n − √(6n) + o(√n)`, for Paliy's `g`. -/
theorem sharpLaw : SharpLaw := sharpLaw_of_core sharpCore

/-- The same statement with `SharpLaw` unfolded. -/
theorem erdos708_sharp :
    Tendsto (fun n : ℕ => (2*(n:ℝ) - (g n:ℝ)) / √(n:ℝ)) atTop (nhds (√6)) := sharpLaw

end
end Sharp708

#print axioms Sharp708.final_arith
#print axioms Sharp708.sharp_vertices
#print axioms Sharp708.sharp_final
#print axioms Sharp708.sharpCore
#print axioms Sharp708.sharpLaw
#print axioms Sharp708.erdos708_sharp

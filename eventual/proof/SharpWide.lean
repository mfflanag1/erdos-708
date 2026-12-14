import SharpTop
import SharpEdge
import SharpCount

/-!
# Long intervals: `Sharp708.WideSharp` (manuscript Sections 2 and 3, first half)

* `wide_core` : for `M ≥ (2n)^5`, with `u` ordinary rows and `k = l + m2 + m3` pair rows
  (`l` semiprime, `m2` square with cofactor, `m3` nonsquare with cofactor), any `h ≤ k/2`
  that is at most one of the three scores `m2`, `S3`, `w` is saved in addition to `u/2`.
* `wide_real` : these inequalities force a saving `(√6 - ε)√n` for large `n`.
* `wideSharp` : the long-interval case, with no hypotheses.
-/

namespace Sharp708
open Finset Filter Erdos708.IntegralBound

theorem wide_core (M s : ℕ) (A : Finset ℕ) (hn : 0 < A.card)
    (bound : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (wide : (2*A.card)^5 ≤ M) :
    ∃ u k l m2 m3 S3 w : ℕ, A.card = u + k ∧ k = l + m2 + m3 ∧ m3^3 ≤ 32 * S3^4 ∧
      6 * l ≤ w^2 + 24*w ∧
      ∀ h, 2*h ≤ k → (h ≤ m2 ∨ h ≤ S3 ∨ h ≤ w) →
        2 * tau A M s + 2*h + u ≤ 4 * A.card + 1 := by
  classical
  let t := 2*A.card
  have ht : 2 ≤ t := by show 2 ≤ 2*A.card; omega
  let T := A.filter (IsPair M t)
  let Ord := A \ T
  have subT : T ⊆ A := filter_subset _ _
  have count : A.card = Ord.card + T.card := (card_sdiff_add_card_eq_card subT).symm
  have ex : ∀ a, ∃ p q r : ℕ, a ∈ T → (a = p*q*r ∧ p.Prime ∧ q.Prime ∧ M < t*p^2 ∧
      M < t*q^2 ∧ 0 < r ∧ r < t) := by
    intro a
    by_cases ha : a ∈ T
    · obtain ⟨p, q, r, h⟩ := (mem_filter.mp ha).2
      exact ⟨p, q, r, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => (ha h).elim⟩
  choose p q r hpqr using ex
  have rowsT : ∀ a ∈ T, a ≤ M ∧ a = p a * q a * r a ∧ M < t*(p a)^2 ∧ M < t*(q a)^2 ∧
      0 < r a ∧ r a < t := by
    intro a ha
    obtain ⟨e, _, _, hp, hq, r0, rt⟩ := hpqr a ha
    exact ⟨(bound a (subT ha)).2, e, hp, hq, r0, rt⟩
  let T1 := T.filter (fun a => r a = 1)
  let T2 := T.filter (fun a => ¬ r a = 1 ∧ p a = q a)
  let T3 := T.filter (fun a => ¬ r a = 1 ∧ ¬ p a = q a)
  have e1 : T1.card + (T.filter (fun a => ¬ r a = 1)).card = T.card :=
    card_filter_add_card_filter_not (s := T) (fun a => r a = 1)
  have e2 : T2.card + T3.card = (T.filter (fun a => ¬ r a = 1)).card := by
    have h := card_filter_add_card_filter_not (s := T.filter (fun a => ¬ r a = 1))
      (fun a => p a = q a)
    have f2 : (T.filter (fun a => ¬ r a = 1)).filter (fun a => p a = q a) = T2 :=
      filter_filter ..
    have f3 : (T.filter (fun a => ¬ r a = 1)).filter (fun a => ¬ p a = q a) = T3 :=
      filter_filter ..
    rw [f2, f3] at h
    exact h
  have rows1 : ∀ a ∈ T1, a ≤ M ∧ a = p a * q a ∧ (p a).Prime ∧ (q a).Prime := by
    intro a ha
    obtain ⟨aT, r1⟩ := mem_filter.mp ha
    obtain ⟨e, pp, pq, _⟩ := hpqr a aT
    rw [r1, mul_one] at e
    exact ⟨(bound a (subT aT)).2, e, pp, pq⟩
  have rows2 : ∀ a ∈ T2, a ≤ M ∧ a = p a * q a * r a ∧ (p a).Prime ∧ p a = q a ∧ 0 < r a := by
    intro a ha
    obtain ⟨aT, _, pq⟩ := mem_filter.mp ha
    obtain ⟨e, pp, _, _, _, r0, _⟩ := hpqr a aT
    exact ⟨(bound a (subT aT)).2, e, pp, pq, r0⟩
  have rows3 : ∀ a ∈ T3, a ≤ M ∧ a = p a * q a * r a ∧ (p a).Prime ∧ (q a).Prime ∧
      p a ≠ q a ∧ 2 ≤ r a := by
    intro a ha
    obtain ⟨aT, r1, pq⟩ := mem_filter.mp ha
    obtain ⟨e, pp, pq', _, _, r0, _⟩ := hpqr a aT
    exact ⟨(bound a (subT aT)).2, e, pp, pq', pq, by omega⟩
  obtain ⟨U1, site1, a1, b1, c1, d1, w, sc1, cnt1⟩ := semiprime_config M s T1 p q rows1
  obtain ⟨U2, site2, a2, b2, c2, d2, sc2⟩ := square_config M s T2 p q r rows2
  obtain ⟨U3, site3, a3, b3, c3, d3, S3, sc3, cnt3⟩ := edge_config M s T3 p q r rows3
  obtain ⟨P, Dl, hP, hDl, eqO, lenO⟩ := budget_ordinary M t Ord ht wide (by
    intro a ha
    obtain ⟨ha', hy⟩ := mem_sdiff.mp ha
    obtain ⟨lo, up⟩ := bound a ha'
    exact ⟨by omega, up, fun e => hy (mem_filter.mpr ⟨ha', e⟩)⟩)
  refine ⟨Ord.card, T.card, T1.card, T2.card, T3.card, S3, w, count, by omega, cnt3, cnt1, ?_⟩
  intro h hk hh
  have sav : ∃ F ⊆ Ioc s (s+M), ∃ B : List ℕ, (∀ d ∈ B, 0 < d ∧ t*d ≤ M) ∧
      (∏ a ∈ T, a) ∣ (∏ i ∈ F, i) * B.prod ∧ F.card + B.length + h = 2*T.card := by
    rcases hh with h2 | h3 | h1
    · exact group_saving M s t T p q r ht wide rowsT U2 site2
        (fun o ho => (mem_filter.mp (a2 o ho)).1) b2 c2 d2 h (by omega) hk
    · exact group_saving M s t T p q r ht wide rowsT U3 site3
        (fun o ho => (mem_filter.mp (a3 o ho)).1) b3 c3 d3 h (by omega) hk
    · exact group_saving M s t T p q r ht wide rowsT U1 site1
        (fun o ho => (mem_filter.mp (a1 o ho)).1) b1 c1 d1 h (by omega) hk
  obtain ⟨F, hF, B, hB, div, cost⟩ := sav
  let W := (∏ a ∈ T, a) * P.prod
  have product_eq : (∏ a ∈ A, a) = W * Dl.prod := by
    rw [← prod_sdiff (f := fun a => a) subT]
    change (∏ a ∈ Ord, a) * (∏ a ∈ T, a) = (∏ a ∈ T, a) * P.prod * Dl.prod
    rw [eqO, mul_comm (P.prod * Dl.prod), mul_assoc]
  have fit : W ∣ (∏ i ∈ F, i) * (B ++ P).prod := by
    rw [List.prod_append, ← mul_assoc]
    exact mul_dvd_mul_right div _
  have final_cost : F.card + (B ++ P).length + Dl.length ≤ t := by
    rw [List.length_append]
    show _ ≤ 2*A.card
    omega
  obtain ⟨C, hc, sz, dvd⟩ := budget_place M s t _ W F (B ++ P) Dl hF
    (fun d he => (List.mem_append.mp he).elim (hB d) (hP d)) hDl
    final_cost product_eq fit (full_supply_finset A M s bound)
  have inf := Nat.sInf_le (s := coverSizes A M s) (m := C.card) ⟨C, hc, rfl, dvd⟩
  rw [List.length_append] at sz
  unfold tau
  omega

theorem c_sq {ε : ℝ} (hε : 0 < ε) (cp : 0 < √6 - ε) : (√6 - ε)^2 ≤ 6 - 2*ε := by
  have s6 : √6^2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
  have s62 : (2:ℝ) ≤ √6 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
  nlinarith [mul_pos hε cp, mul_nonneg hε.le (sub_nonneg.mpr s62), s6]

theorem m3_small {ε n m3 : ℝ} (hε : 0 < ε) (npos : 0 < n) (hm : m3^3 ≤ 8192 * n^2)
    (big : 1769472/ε^3 ≤ n) : m3 ≤ ε/6 * n := by
  by_contra hcon
  have hcon' : ε/6 * n < m3 := not_le.mp hcon
  have h1 : (ε/6 * n)^3 < m3^3 := pow_lt_pow_left₀ hcon' (by positivity) (by norm_num)
  have h2 : (ε/6 * n)^3 = (ε^3 * n / 216) * n^2 := by ring
  have h3 : (ε^3 * n / 216) * n^2 < 8192 * n^2 := by linarith
  have h4 : ε^3 * n / 216 < 8192 := lt_of_mul_lt_mul_right h3 (by positivity)
  have h5 : n < 1769472/ε^3 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  linarith

theorem real_endgame {ε c x n l w : ℝ} (c3 : c < 3)
    (csq : c^2 ≤ 6 - 2*ε) (x13 : 13 ≤ x) (xε : 282 ≤ x * ε) (xsq : x^2 = n)
    (llow : n - 3*(c*x) - 2 - ε/6 * n ≤ l) (wreal : 6 * l ≤ w^2 + 24 * w) (w0 : 0 ≤ w) :
    c * x ≤ w := by
  have hcx : c * x ≤ 3 * x := by nlinarith
  have npos : 0 ≤ n := by rw [← xsq]; positivity
  have e1 : (c*x+12)^2 = c^2 * n + 24*(c*x) + 144 := by rw [← xsq]; ring
  have e2 : 282 * x ≤ ε * n := by
    rw [← xsq]
    calc 282 * x ≤ (x * ε) * x := mul_le_mul_of_nonneg_right xε (by linarith)
      _ = ε * x^2 := by ring
  have ha : c^2 * n ≤ (6 - 2*ε) * n := mul_le_mul_of_nonneg_right csq npos
  have key : (c*x + 12)^2 ≤ 6 * l := by
    rw [e1]; linarith
  by_contra hcon
  have hcon' : w < c * x := not_le.mp hcon
  nlinarith [mul_pos (sub_pos.mpr hcon') (by linarith : (0:ℝ) < c*x + w + 24)]

theorem S3_cube {x n S3 m3 : ℝ} (xsq : x^2 = n) (S0 : 0 ≤ S3) (S3le : S3 ≤ 4*x)
    (h1 : m3^3 ≤ 32 * S3^4) : m3^3 ≤ 8192 * n^2 := by
  have h2 : S3^4 ≤ (4*x)^4 := pow_le_pow_left₀ S0 S3le 4
  have h3 : (4*x)^4 = 256 * n^2 := by rw [← xsq]; ring
  rw [h3] at h2
  linarith

theorem wide_real (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n u k l m2 m3 S3 w τ : ℕ, N ≤ n →
    n = u + k → k = l + m2 + m3 → m3^3 ≤ 32 * S3^4 → 6*l ≤ w^2 + 24*w →
    (∀ h, 2*h ≤ k → (h ≤ m2 ∨ h ≤ S3 ∨ h ≤ w) → 2*τ + 2*h + u ≤ 4*n + 1) →
    (τ:ℝ) + (√6 - ε) * √(n:ℝ) ≤ 2*(n:ℝ) := by
  obtain ⟨N1, hN1⟩ := exists_nat_gt (1769472/ε^3)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((282/ε)^2)
  refine ⟨max 169 (max N1 N2), ?_⟩
  intro n u k l m2 m3 S3 w τ hn hnu hk hm3 hl hsave
  have n169 : 169 ≤ n := le_trans (le_max_left _ _) hn
  have nN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have nN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have h169 : (169:ℝ) ≤ n := by exact_mod_cast n169
  have hN1' : 1769472/ε^3 ≤ (n:ℝ) := by
    have h6 : (N1:ℝ) ≤ n := by exact_mod_cast nN1
    linarith only [h6, hN1]
  have hN2' : (282/ε)^2 ≤ (n:ℝ) := by
    have h6 : (N2:ℝ) ≤ n := by exact_mod_cast nN2
    linarith only [h6, hN2]
  have npos : (0:ℝ) < n := by linarith only [h169]
  clear hN1 hN2 nN1 nN2 hn
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = √(n:ℝ) := ⟨_, rfl⟩
  rw [← hx]
  have xsq : x^2 = n := by rw [hx]; exact Real.sq_sqrt (Nat.cast_nonneg n)
  have x13 : 13 ≤ x := by
    have e : (13:ℝ)^2 = 169 := by norm_num
    rw [hx]; exact (Real.le_sqrt' (by norm_num)).mpr (by rw [e]; exact h169)
  have xbig : 282/ε ≤ x := by
    rw [hx]; exact (Real.le_sqrt' (div_pos (by norm_num) hε)).mpr hN2'
  have xε : 282 ≤ x * ε := (div_le_iff₀ hε).mp xbig
  have s6lt : √6 < (3:ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √6 - ε := ⟨_, rfl⟩
  rw [← hc]
  have h0 := hsave 0 (by omega) (Or.inl (Nat.zero_le _))
  by_cases cneg : c ≤ 0
  · have τle : (τ:ℝ) ≤ 2*n := by
      have : τ ≤ 2*n := by omega
      exact_mod_cast this
    have : c * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg cneg (by linarith only [x13])
    linarith only [τle, this]
  have cpos : 0 < c := not_le.mp cneg
  have c3 : c < 3 := by linarith only [hc, s6lt, hε]
  have csq : c^2 ≤ 6 - 2*ε := by rw [hc]; exact c_sq hε (hc ▸ cpos)
  have hcx : c * x ≤ 3 * x := by nlinarith only [c3, x13]
  have cx0 : 0 ≤ c * x := by nlinarith only [cpos, x13]
  have nx : 13 * x ≤ (n:ℝ) := by nlinarith only [xsq, x13]
  have nreal : (n:ℝ) = u + k := by exact_mod_cast hnu
  by_cases hu : 2*(c*x) + 1 ≤ (u:ℝ)
  · have h0' : 2*(τ:ℝ) + 2*(0:ℕ) + u ≤ 4*n + 1 := by exact_mod_cast h0
    push_cast at h0'
    linarith only [h0', hu]
  have hu' : (u:ℝ) < 2*(c*x) + 1 := not_le.mp hu
  have Hge : c*x ≤ (⌈c * x⌉₊ : ℝ) := Nat.le_ceil _
  have Hlt : (⌈c * x⌉₊ : ℝ) < c*x + 1 := Nat.ceil_lt_add_one cx0
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = ⌈c * x⌉₊ := ⟨_, rfl⟩
  rw [← hH] at Hge Hlt
  have H2k : 2*H ≤ k := by
    have : 2*(H:ℝ) ≤ k := by linarith only [Hlt, hcx, nx, nreal, hu', x13]
    exact_mod_cast this
  have fin : (H ≤ m2 ∨ H ≤ S3 ∨ H ≤ w) → (τ:ℝ) + c * x ≤ 2*n := by
    intro hv
    have h1 := hsave H H2k hv
    have h2 : τ + H ≤ 2*n := by omega
    have h3 : (τ:ℝ) + H ≤ 2*n := by exact_mod_cast h2
    linarith only [h3, Hge]
  by_cases v2 : H ≤ m2
  · exact fin (Or.inl v2)
  by_cases v3 : H ≤ S3
  · exact fin (Or.inr (Or.inl v3))
  apply fin
  right; right
  rw [hH]
  apply Nat.ceil_le.mpr
  have m2le : (m2:ℝ) ≤ c*x + 1 := by
    have : (m2:ℝ) < H := by exact_mod_cast not_le.mp v2
    linarith only [this, Hlt]
  have S3le : (S3:ℝ) ≤ 4*x := by
    have : (S3:ℝ) < H := by exact_mod_cast not_le.mp v3
    linarith only [this, Hlt, hcx, x13]
  have m3cube : (m3:ℝ)^3 ≤ 8192 * (n:ℝ)^2 :=
    S3_cube xsq (Nat.cast_nonneg _) S3le (by exact_mod_cast hm3)
  have m3le : (m3:ℝ) ≤ ε/6 * n := m3_small hε npos m3cube hN1'
  have kreal : (k:ℝ) = l + m2 + m3 := by exact_mod_cast hk
  have llow : (n:ℝ) - 3*(c*x) - 2 - ε/6 * n ≤ l := by
    linarith only [nreal, kreal, hu', m2le, m3le]
  have wreal : 6 * (l:ℝ) ≤ (w:ℝ)^2 + 24 * w := by exact_mod_cast hl
  exact real_endgame c3 csq x13 xε xsq llow wreal (Nat.cast_nonneg w)

/-- **The long-interval case of the sharp asymptotic, unconditionally.** -/
theorem wideSharp : WideSharp := by
  intro ε hε
  obtain ⟨N, hN⟩ := wide_real ε hε
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn A M s hcard bound wide
  have n1 : 0 < A.card := by
    rw [hcard]; exact lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn)
  obtain ⟨u, k, l, m2, m3, S3, w, e1, e2, e3, e4, e5⟩ :=
    wide_core M s A n1 bound (by rw [hcard]; exact wide)
  have fin := hN A.card u k l m2 m3 S3 w (tau A M s)
    (by rw [hcard]; exact le_trans (le_max_left _ _) hn) e1 e2 e3 e4 e5
  rw [hcard] at fin
  exact fin

end Sharp708

#print axioms Sharp708.wide_core
#print axioms Sharp708.wide_real
#print axioms Sharp708.wideSharp

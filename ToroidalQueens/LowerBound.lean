/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ToroidalQueens.Basic

/-!
# A lower bound for prime sides `p ≡ 1 (mod 4)`

At least `(p + 1) / 2` queens are needed. In particular the 29 × 29 and 41 × 41 boards need exactly
15 and 21 queens. If `h = (p - 1) / 2` queens were enough, the product of the `4h` linear forms given by
their rows, columns and diagonals would vanish on the whole plane over `ZMod p`, whereas its coefficient of
`x^(p-1) y^(p-1)` is `± (h choose h/2)`, which is not zero modulo `p`.
-/

@[expose] public section

namespace ToroidalQueens

open MvPolynomial Finset

variable {p : ℕ} [Fact p.Prime]

/-- `P` and `Q` have total degree at most `n` and the same part of degree `n`. -/
def SameTop (n : ℕ) (P Q : MvPolynomial (Fin 2) (ZMod p)) : Prop :=
  P.totalDegree ≤ n ∧ Q.totalDegree ≤ n ∧ ∀ d : Fin 2 →₀ ℕ, d.degree = n → P.coeff d = Q.coeff d

theorem coeff_eq_zero_of_degree {n : ℕ} {P : MvPolynomial (Fin 2) (ZMod p)} (hP : P.totalDegree ≤ n)
    {d : Fin 2 →₀ ℕ} (hd : n < d.degree) : P.coeff d = 0 := by
  by_contra h
  have := le_totalDegree (mem_support_iff.mpr h)
  rw [Finsupp.degree_apply] at hd
  simp only [Finsupp.sum] at this
  omega

theorem SameTop.mul {n m : ℕ} {P Q P' Q' : MvPolynomial (Fin 2) (ZMod p)}
    (h : SameTop n P Q) (h' : SameTop m P' Q') : SameTop (n + m) (P * P') (Q * Q') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨(totalDegree_mul _ _).trans (by omega), (totalDegree_mul _ _).trans (by omega), ?_⟩
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x.1.degree + x.2.degree = n + m := by
    rw [← map_add, mem_antidiagonal.mp hx, hd]
  rcases lt_trichotomy x.1.degree n with hl | he | hg
  · rw [coeff_eq_zero_of_degree h1' (by omega), coeff_eq_zero_of_degree h2' (by omega), mul_zero, mul_zero]
  · rw [h3 _ he, h3' _ (by omega)]
  · rw [coeff_eq_zero_of_degree h1 hg, coeff_eq_zero_of_degree h2 hg, zero_mul, zero_mul]

theorem sameTop_factor (L : MvPolynomial (Fin 2) (ZMod p)) (hL : L.totalDegree ≤ 1)
    (s : ZMod p) : SameTop 1 (L - C s) L := by
  refine ⟨(totalDegree_sub_C_le _ _).trans hL, hL, fun d hd => ?_⟩
  have : (0 : Fin 2 →₀ ℕ) ≠ d := by rintro rfl; simp at hd
  rw [coeff_sub, coeff_C, ite_eq_right this, sub_zero]

theorem sameTop_prod (L : MvPolynomial (Fin 2) (ZMod p)) (hL : L.totalDegree ≤ 1)
    (S : Finset (ZMod p)) : SameTop S.card (∏ s ∈ S, (L - C s)) (L ^ S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [SameTop]
  | insert a S ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ, mul_comm]
    exact ih.mul (sameTop_factor L hL a)

/-- The coefficient of `x^(2h) y^(2h)` in `x^h y^h (x - y)^h (x + y)^h`, for `h = 2k`. -/
theorem coeff_top (k : ℕ) (t : Fin 2 →₀ ℕ) (h0 : t 0 = 4 * k) (h1 : t 1 = 4 * k) :
    ((X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ (2 * k) * X 1 ^ (2 * k) *
      (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k)).coeff t = (-1) ^ k * ((2 * k).choose k : ZMod p) := by
  have e : (X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ (2 * k) * X 1 ^ (2 * k) *
      (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k) =
      ∑ i ∈ range (2 * k + 1), monomial
        (Finsupp.single 0 (2 * k + 2 * i) + Finsupp.single 1 (2 * k + 2 * (2 * k - i)))
        ((-1) ^ (2 * k - i) * ((2 * k).choose i : ZMod p)) := by
    have : (X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ (2 * k) * X 1 ^ (2 * k) *
      (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k) =
      X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 ^ 2 + -(X 1 ^ 2)) ^ (2 * k) := by
      rw [mul_assoc (X 0 ^ (2 * k) * X 1 ^ (2 * k)), ← mul_pow (X 0 - X 1)]
      rw [show ((X 0 : MvPolynomial (Fin 2) (ZMod p)) - X 1) * (X 0 + X 1) = X 0 ^ 2 + -(X 1 ^ 2) by ring]
    rw [this, add_pow, mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : (monomial (Finsupp.single (0 : Fin 2) (2 * k + 2 * i) +
        Finsupp.single 1 (2 * k + 2 * (2 * k - i)))
        ((-1) ^ (2 * k - i) * ((2 * k).choose i : ZMod p)) : MvPolynomial (Fin 2) (ZMod p)) =
        C ((-1) ^ (2 * k - i) * ((2 * k).choose i : ZMod p)) *
          (X 0 ^ (2 * k + 2 * i) * X 1 ^ (2 * k + 2 * (2 * k - i))) := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial]; simp
    rw [hm, neg_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [e, coeff_sum, Finset.sum_eq_single k]
  · rw [coeff_monomial, ite_eq_left]
    · congr 2; omega
    · ext j; fin_cases j <;> simp [h0, h1] <;> omega
  · intro i _ hik
    rw [coeff_monomial, ite_eq_right]
    intro h
    have := DFunLike.congr_fun h 0
    simp [h0] at this
    omega
  · intro h; exact absurd (mem_range.mpr (by omega)) h

/-- **Lower bound.** If `p` is prime and `p ≡ 1 (mod 4)`, at least `(p + 1) / 2` queens are needed. -/
theorem lower_bound (hp : p % 4 = 1) (D : Finset (ZMod p × ZMod p)) (hD : IsDominating p D) :
    (p + 1) / 2 ≤ D.card := by
  classical
  by_contra hlt
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
  have hcard : D.card ≤ 2 * k := by omega
  have agr (f : ZMod p × ZMod p → ZMod p) :
      ∃ S : Finset (ZMod p), (∀ q ∈ D, f q ∈ S) ∧ S.card = 2 * k := by
    obtain ⟨S, h1, h2⟩ := Finset.exists_superset_card_eq (s := D.image f) (n := 2 * k)
      (card_image_le.trans hcard) (by rw [ZMod.card]; omega)
    exact ⟨S, fun q hq => h1 (mem_image_of_mem f hq), h2⟩
  obtain ⟨R, hR, cR⟩ := agr (fun q => q.1)
  obtain ⟨K, hK, cK⟩ := agr (fun q => q.2)
  obtain ⟨A, hA, cA⟩ := agr (fun q => q.1 - q.2)
  obtain ⟨B, hB, cB⟩ := agr (fun q => q.1 + q.2)
  have dX (i : Fin 2) : (X i : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
    rw [totalDegree_X]
  let F : MvPolynomial (Fin 2) (ZMod p) := (∏ s ∈ R, (X 0 - C s)) * (∏ s ∈ K, (X 1 - C s)) *
    (∏ s ∈ A, (X 0 - X 1 - C s)) * (∏ s ∈ B, (X 0 + X 1 - C s))
  have top : SameTop (2 * k + 2 * k + 2 * k + 2 * k) F
      (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k)) := by
    have h1 := sameTop_prod (p := p) (X 0) (dX 0) R
    have h2 := sameTop_prod (p := p) (X 1) (dX 1) K
    have h3 := sameTop_prod (p := p) (X 0 - X 1)
      ((totalDegree_sub _ _).trans (max_le (dX 0) (dX 1))) A
    have h4 := sameTop_prod (p := p) (X 0 + X 1)
      ((totalDegree_add _ _).trans (max_le (dX 0) (dX 1))) B
    rw [cR] at h1; rw [cK] at h2; rw [cA] at h3; rw [cB] at h4
    exact ((h1.mul h2).mul h3).mul h4
  let t : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 4 * k)
  have ht (i : Fin 2) : t i = 4 * k := rfl
  have htd : t.degree = 2 * k + 2 * k + 2 * k + 2 * k := by
    rw [Finsupp.degree_eq_sum]; simp [ht]; omega
  have hcoef : F.coeff t ≠ 0 := by
    rw [top.2.2 t htd, coeff_top k t (ht 0) (ht 1)]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdiv
    have h5 : p ∣ (2 * k).factorial :=
      hdiv.trans ⟨k.factorial * (2 * k - k).factorial, by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)]⟩
    have := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp h5
    omega
  have hdeg : F.totalDegree = t.degree := by
    refine le_antisymm (htd ▸ top.1) ?_
    have := le_totalDegree (mem_support_iff.mpr hcoef)
    rwa [Finsupp.degree_apply]
  obtain ⟨s, -, hs⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero F t hcoef hdeg
    (fun _ => univ) (fun i => by rw [ht, card_univ, ZMod.card]; omega)
  apply hs
  obtain ⟨q, hq, hatt⟩ := hD (s 0, s 1)
  simp only [F, map_mul, map_prod, map_sub, map_add, eval_X, eval_C]
  rcases hatt with h | h | h | h
  · rw [prod_eq_zero (hR q hq) (by simp [h])]; ring
  · rw [prod_eq_zero (hK q hq) (by simp [h])]; ring
  · rw [prod_eq_zero (hA q hq) (by simp [h])]; ring
  · rw [prod_eq_zero (hB q hq) (by simp [h])]; ring

/-! ### Explicit placements -/

/-- Check on integers: every square shares a row, a column or a diagonal with a queen. -/
def covers (n : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (List.range n).all fun x => (List.range n).all fun y => L.any fun q =>
    q.1 % n == x || q.2 % n == y || (q.1 + y) % n == (x + q.2) % n ||
      (q.1 + q.2) % n == (x + y) % n

theorem dominating_of_covers {n : ℕ} [NeZero n] {L : List (ℕ × ℕ)} (h : covers n L = true) :
    IsDominating n (L.map fun q => ((q.1 : ZMod n), (q.2 : ZMod n))).toFinset := by
  intro ⟨x, y⟩
  simp only [covers, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨q, hq, hatt⟩ := h x.val x.val_lt y.val y.val_lt
  refine ⟨((q.1 : ZMod n), (q.2 : ZMod n)), by simpa using ⟨q.1, q.2, hq, rfl, rfl⟩, ?_⟩
  have hx : (x.val : ZMod n) = x := ZMod.natCast_zmod_val x
  have hy : (y.val : ZMod n) = y := ZMod.natCast_zmod_val y
  have cast {a b : ℕ} (hab : a % n = b % n) : (a : ZMod n) = (b : ZMod n) := by
    rw [← ZMod.natCast_mod a n, ← ZMod.natCast_mod b n, hab]
  rcases hatt with ((h1 | h2) | h3) | h4
  · left; simpa [hx] using cast (h1.trans (Nat.mod_eq_of_lt x.val_lt).symm)
  · right; left; simpa [hy] using cast (h2.trans (Nat.mod_eq_of_lt y.val_lt).symm)
  · right; right; left
    have h := cast h3
    rw [Nat.cast_add, Nat.cast_add, hx, hy] at h
    show (q.1 : ZMod n) - q.2 = x - y
    linear_combination h
  · right; right; right
    have h := cast h4
    rw [Nat.cast_add, Nat.cast_add, hx, hy] at h
    exact h

theorem gamma_eq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (L : List (ℕ × ℕ))
    (hL : covers p L = true) (hn : L.length ≤ (p + 1) / 2) : gamma p = (p + 1) / 2 := by
  have hdom := dominating_of_covers hL
  have hcard : (L.map fun q => ((q.1 : ZMod p), (q.2 : ZMod p))).toFinset.card ≤ (p + 1) / 2 :=
    (List.toFinset_card_le _).trans (by simpa using hn)
  have hmem : (L.map fun q => ((q.1 : ZMod p), (q.2 : ZMod p))).toFinset.card ∈
      {k : ℕ | ∃ D : Finset (ZMod p × ZMod p), D.card = k ∧ IsDominating p D} := ⟨_, rfl, hdom⟩
  unfold gamma
  apply le_antisymm
  · exact (Nat.sInf_le hmem).trans hcard
  · refine le_csInf ⟨_, hmem⟩ ?_
    rintro k ⟨D, rfl, hD⟩
    exact lower_bound hp D hD

/-- A placement of 15 queens on the 29 × 29 torus. -/
def queens29 : List (ℕ × ℕ) :=
  [(14, 12), (15, 17), (12, 26), (17, 3), (6, 15), (23, 14),
    (9, 6), (20, 23), (5, 22), (24, 7), (3, 9), (26, 20), (7, 28), (22, 1), (0, 0)]

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- The 29 × 29 torus needs exactly 15 queens. -/
theorem gamma_29 : gamma 29 = 15 :=
  gamma_eq (by norm_num) queens29
    (by decide +kernel) (by decide)

/-- A placement of 21 queens on the 41 × 41 torus. -/
def queens41 : List (ℕ × ℕ) :=
  [(7, 11), (11, 34), (30, 7), (34, 30), (2, 17), (17, 39), (24, 2), (39, 24), (15, 23), (18, 15), (23, 26), (26, 18),
    (0, 0), (3, 37), (4, 3), (37, 38), (38, 4), (8, 19), (19, 33), (22, 8), (33, 22)]

local instance : Fact (Nat.Prime 41) := ⟨by norm_num⟩

/-- The 41 × 41 torus needs exactly 21 queens. -/
theorem gamma_41 : gamma 41 = 21 :=
  gamma_eq (by norm_num) queens41
    (by decide +kernel) (by decide)

end ToroidalQueens

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import PDE.FDeriv.PartialDeriv.WithinExtension

public import BoussinesqBlowup.Layer.Phase.Coefficients

/-!
# The transported phase of a layer, Lemma 4.3

The truncation remainder `R.RX`, the part of the transport term above degree `M`, is an odd
polynomial with no homogeneous part of degree at most `M` (`RX_odd_poly`) and is of size
`ℓ' ^ (M + 1 - i)` in `C^i` on the ball of radius `2ℓ'` (`exists_cnormOn_RX_le`). The couplings
`pCoef` and `qCoef` of a harmonic come last. The oddness, the wave vector and the coefficient bounds
of the phase are in `BoussinesqBlowup.Layer.Phase.Coefficients`. The book explains the phase in the
chapter "A layer on a background".
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Layer

/-- The derivative at the origin of a polynomial in the direction `eᵢ` is its linear coefficient
`linVec G i`. -/
theorem fderiv_poly_eval_zero_e {M : ℕ} (G : Analysis.Poly M) :
    fderiv ℝ (Analysis.Poly.eval G) 0 (e 0) = Analysis.Poly.linVec G 0 ∧
      fderiv ℝ (Analysis.Poly.eval G) 0 (e 1) = Analysis.Poly.linVec G 1 := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have hc : Analysis.Poly.eval G = fun _ ↦ Analysis.Poly.eval G 0 := by rfl
    rw [hc, fderiv_fun_const]
    simp [Analysis.Poly.linVec, Analysis.Poly.coeff]
  · have hM1 : 1 ≤ M := hM
    have hj := Analysis.D3_1_jet_eval M G
    have h10 := congrFun hj ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simpa using hM1⟩
    have h01 := congrFun hj ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simpa using hM1⟩
    simp only [Analysis.jet] at h10 h01
    constructor
    · have h : fderiv ℝ (Analysis.Poly.eval G) 0 (e 0) =
          Analysis.mixedPartial 1 0 (Analysis.Poly.eval G) 0 := rfl
      rw [h, h10]
      simp [Analysis.Poly.linVec, Analysis.Poly.coeff, hM1]
    · have h : fderiv ℝ (Analysis.Poly.eval G) 0 (e 1) =
          Analysis.mixedPartial 0 1 (Analysis.Poly.eval G) 0 := rfl
      rw [h, h01]
      simp [Analysis.Poly.linVec, Analysis.Poly.coeff, hM1]

/-- The derivative at the origin of a polynomial is the linear form dual to its linear coefficient
vector. -/
theorem fderiv_poly_eval_zero {M : ℕ} (G : Analysis.Poly M) :
    fderiv ℝ (Analysis.Poly.eval G) 0 = InnerProductSpace.toDual ℝ R2 (Analysis.Poly.linVec G) := by
  ext v
  have hv : v = v 0 • e 0 + v 1 • e 1 := by
    ext j; fin_cases j <;> simp [e]
  rw [InnerProductSpace.toDual_apply_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, (fderiv_poly_eval_zero_e G).1, (fderiv_poly_eval_zero_e G).2]
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- The gradient size of the phase at the origin is the norm of the wave vector `R.xiN t`. -/
theorem gradSize_X_zero {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (t : ℝ) :
    gradSize (R.X t) 0 = ‖R.xiN t‖ := by
  unfold gradSize
  have h : R.X t = Analysis.Poly.eval (R.Xt t) := rfl
  rw [h, fderiv_poly_eval_zero, LinearIsometryEquiv.norm_map]
  rfl

/-- The product of two monomials is the monomial of the summed exponents. -/
private theorem monom_mul_monom (p q p' q' : ℕ) (x : R2) :
    Analysis.monom p q x * Analysis.monom p' q' x = Analysis.monom (p + p') (q + q') x := by
  unfold Analysis.monom; rw [pow_add, pow_add]; ring

/-- The degree `M` Taylor polynomial at the origin written as a sum of monomials over the square
index set `Fin (M + 1) × Fin (M + 1)`. -/
private theorem taylorTrunc_eq_sum_monom_square (M : ℕ) (g : R2 → ℝ) (x : R2) :
    Analysis.taylorTrunc M g x = ∑ ij : Fin (M + 1) × Fin (M + 1),
      (if ((ij.2 : ℕ) ≤ (ij.1 : ℕ)) then Analysis.mixedPartial ij.2 ((ij.1 : ℕ) - ij.2) g 0 /
        ((Nat.factorial (ij.2 : ℕ) : ℝ) * (Nat.factorial ((ij.1 : ℕ) - ij.2) : ℝ)) else 0) *
        Analysis.monom ij.2 ((ij.1 : ℕ) - ij.2) x := by
  rw [Analysis.taylorTrunc_eq_sum_monom, Fintype.sum_prod_type]
  simp only
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiM : (i : ℕ) ≤ M := Nat.lt_succ_iff.mp i.isLt
  have hf : (Finset.range (M + 1)).filter (fun j ↦ j ≤ (i : ℕ)) = Finset.range ((i : ℕ) + 1) := by
    grind
  rw [← hf, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- A partial derivative of a polynomial written as a sum of monomials, with the exponent lowered in
the differentiated variable. -/
private theorem pd_poly_eval_eq_sum {M : ℕ} (G : Analysis.Poly M) (m : Fin 2) (x : R2) :
    pd m (Analysis.Poly.eval G) x = ∑ ab : Analysis.Idx M,
      (G ab / ((Nat.factorial (ab.val.1 : ℕ) : ℝ) * (Nat.factorial (ab.val.2 : ℕ) : ℝ))) *
        (if m = 0 then ((ab.val.1 : ℕ) : ℝ) else ((ab.val.2 : ℕ) : ℝ)) *
        Analysis.monom (if m = 0 then (ab.val.1 : ℕ) - 1 else ab.val.1) (if m =
          0 then (ab.val.2 : ℕ) else ab.val.2 - 1) x := by
  have he : Analysis.Poly.eval G = fun y ↦ ∑ ab : Analysis.Idx M,
      (G ab / ((Nat.factorial (ab.val.1 : ℕ) : ℝ) * (Nat.factorial (ab.val.2 : ℕ) : ℝ))) *
        Analysis.monom ab.val.1 ab.val.2 y := by
    funext y; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change ∂[m] (Analysis.Poly.eval G) x = _
  rw [he, Analysis.partialDeriv_finset_sum _ _ (fun _ _ ↦
      (Analysis.monom_differentiable _ _).const_mul _)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [Analysis.partialDeriv_const_mul]
  have hm : m = 0 ∨ m = 1 := by fin_cases m <;> simp
  rcases hm with rfl | rfl
  · simp only [Analysis.partialDeriv_zero_monom, Fin.isValue, ite_true]; ring
  · simp only [Analysis.partialDeriv_one_monom, Fin.isValue, show ((1 : Fin 2) = 0) =
        False by decide,
      ite_false]; ring

/-- The transport term `(jet_M V) · ∇ (eval G)` expanded as one finite sum of monomials, one term
for each component, each Taylor coefficient of `V` and each coefficient of `G`. -/
theorem advect_taylorTruncVec_eq_sum (M : ℕ) (V : R2 → R2) (G : Analysis.Poly M) (x : R2) :
    advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G) x =
      ∑ k : Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M,
        ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
          Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) /
              ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
            (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
        (G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) *
          (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ))) *
        (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))) *
              Analysis.monom (if k.1 =
        0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1) else (k.2.1.2 : ℕ) + (k.2.2.val.1 : ℕ))
        (if k.1 =
        0 then
        ((k.2.1.1 : ℕ) - k.2.1.2) +
         (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1)) x := by
  have hcomp : ∀ m : Fin 2, Analysis.taylorTruncVec M V x m =
      Analysis.taylorTrunc M (fun y ↦ V y m) x := by
    intro m; fin_cases m <;> simp [Analysis.taylorTruncVec]
  unfold advect
  rw [hcomp 0, hcomp 1, taylorTrunc_eq_sum_monom_square, taylorTrunc_eq_sum_monom_square,
      pd_poly_eval_eq_sum,
    pd_poly_eval_eq_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true,
    show ((1 : Fin 2) = 0) = False by decide, ite_false]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun ab _ ↦ ?_
    simp only [Analysis.vjet]
    rw [mul_mul_mul_comm, monom_mul_monom]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun ab _ ↦ ?_
    simp only [Analysis.vjet]
    rw [mul_mul_mul_comm, monom_mul_monom]
    ring

/-- For an odd field `V` and an odd polynomial `G`, every nonzero term of the expansion
`advect_taylorTruncVec_eq_sum` comes from a Taylor coefficient of `V` of odd degree and a
coefficient of `G` of odd degree that the derivative does not kill. -/
private theorem odd_degrees_of_advect_term_ne_zero (M : ℕ) (V : R2 → R2) (G : Analysis.Poly M)
    (hVodd : ∀ m : Fin 2, Analysis.IsOdd (fun x ↦ V x m))
    (hVs : ∀ m : Fin 2, ContDiff ℝ M (fun x ↦ V x m))
    (hGe : ∀ ab : Analysis.Idx M, Even ((ab.val.1 : ℕ) + ab.val.2) → G ab = 0)
    (k : Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M)
    (hk : ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
      Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) / ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
        (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
    (G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) * (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ))) *
    (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))) ≠ 0) :
    Odd (k.2.1.1 : ℕ) ∧ Odd ((k.2.2.val.1 : ℕ) + k.2.2.val.2) ∧ (k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ) ∧
      (k.1 = 0 → 1 ≤ (k.2.2.val.1 : ℕ)) ∧ (k.1 ≠ 0 → 1 ≤ (k.2.2.val.2 : ℕ)) := by
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hk)
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hk)
  have h3 := right_ne_zero_of_mul hk
  have hiM : (k.2.1.1 : ℕ) ≤ M := Nat.lt_succ_iff.mp k.2.1.1.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hno
    rw [Nat.not_odd_iff_even] at hno
    apply h1
    split_ifs with hji
    · have hz : Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) = 0 := by
        unfold Analysis.vjet
        exact Analysis.mixedPartial_zero_of_isOdd (hVs k.1) (hVodd k.1) _ _ (by omega)
          (by rwa [show (k.2.1.2 : ℕ) + ((k.2.1.1 : ℕ) - k.2.1.2) = k.2.1.1 by omega])
      rw [hz, zero_div]
    · rfl
  · by_contra hno
    rw [Nat.not_odd_iff_even] at hno
    exact h2 (by rw [hGe _ hno, zero_div])
  · by_contra hji
    exact h1 (by rw [ite_eq_right hji])
  · intro hm
    by_contra ha
    apply h3
    rw [ite_eq_left hm]
    have : (k.2.2.val.1 : ℕ) = 0 := by omega
    simp [this]
  · intro hm
    by_contra hb
    apply h3
    rw [ite_eq_right hm]
    have : (k.2.2.val.2 : ℕ) = 0 := by omega
    simp [this]

/-- Every nonzero term of the expansion `advect_taylorTruncVec_eq_sum` is a monomial of odd degree
at most `2M - 1`, and its degree plus 1 is the sum of the two degrees it comes from. -/
theorem advect_term_odd_degree (M : ℕ) (V : R2 → R2) (G : Analysis.Poly M)
    (hVodd : ∀ m : Fin 2, Analysis.IsOdd (fun x ↦ V x m))
    (hVs : ∀ m : Fin 2, ContDiff ℝ M (fun x ↦ V x m))
    (hGe : ∀ ab : Analysis.Idx M, Even ((ab.val.1 : ℕ) + ab.val.2) → G ab = 0)
    (k : Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M)
    (hk : ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
      Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) / ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
        (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
    (G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) * (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ))) *
    (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))) ≠ 0) :
    Odd
      ((if k.1 =
        0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1) else (k.2.1.2 : ℕ) + (k.2.2.val.1 : ℕ)) +
      (if k.1 =
        0 then
        ((k.2.1.1 : ℕ) - k.2.1.2) +
         (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1))) ∧
      (if k.1 = 0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1)
        else (k.2.1.2 : ℕ) + (k.2.2.val.1 : ℕ)) +
      (if k.1 =
        0 then
        ((k.2.1.1 : ℕ) - k.2.1.2) +
         (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1)) ≤ 2 * M - 1 ∧
      (if k.1 = 0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1)
        else (k.2.1.2 : ℕ) + (k.2.2.val.1 : ℕ)) +
        (if k.1 =
          0 then
          ((k.2.1.1 : ℕ) - k.2.1.2) +
           (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1)) + 1 =
        (k.2.1.1 : ℕ) + ((k.2.2.val.1 : ℕ) + k.2.2.val.2) := by
  obtain ⟨hi, hab, hji, ha, hb⟩ := odd_degrees_of_advect_term_ne_zero M V G hVodd hVs hGe k hk
  have habM : (k.2.2.val.1 : ℕ) + k.2.2.val.2 ≤ M := k.2.2.property
  obtain ⟨r, hr⟩ := hi
  obtain ⟨s, hs⟩ := hab
  by_cases hm : k.1 = 0
  · have ha1 := ha hm
    simp only [hm, ite_true]
    refine ⟨⟨r + s, by omega⟩, by omega, by omega⟩
  · have hb1 := hb hm
    simp only [hm, ite_false]
    refine ⟨⟨r + s, by omega⟩, by omega, by omega⟩

/-- Structure of the truncation remainder: `R.RX t` is odd and is a polynomial of degree at most
`2M - 1` with no homogeneous part of degree `n ≤ M`. It vanishes to order `M + 1` at the origin. -/
theorem RX_odd_poly {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (hB : B.WellFormed) :
    ∀ t ∈ Icc B.tIn B.τ,
      (∀ x : R2, R.RX t (-x) = -R.RX t x) ∧
      ∃ G : Analysis.Poly (2 * M - 1), (∀ n ≤ M, G.homog n = 0) ∧
      ∀ x, R.RX t x = Analysis.Poly.eval G x := by
  intro t ht
  set V := B.U t
  set G := R.Xt t
  have hVodd : ∀ m : Fin 2, Analysis.IsOdd (fun x ↦ V x m) := by
    intro m x; change B.U t (-x) m = -(B.U t x m); rw [hB.oddU t ht x, PiLp.neg_apply]
  have hVs : ∀ m : Fin 2, ContDiff ℝ M (fun x ↦ V x m) :=
    fun m ↦ contDiff_U_component B hB t ht m M
  have hGe : ∀ ab : Analysis.Idx M, Even ((ab.val.1 : ℕ) + ab.val.2) → G ab = 0 := by
    intro ab he
    have := congrFun (Xt_homog_even_eq_zero R hB t ht _ he) ab
    simpa [Analysis.Poly.homog] using this
  set C : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ :=
    fun k ↦
        ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
          Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) /
              ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
            (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
        (G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) *
          (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ))) *
        (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ)))
  set Pf : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℕ :=
    fun k ↦
        (if k.1 = 0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1)
          else (k.2.1.2 : ℕ) + (k.2.2.val.1 : ℕ))
  set Qf : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℕ :=
    fun k ↦
        (if k.1 =
          0 then
          ((k.2.1.1 : ℕ) - k.2.1.2) +
           (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1))
  have hfacts : ∀ k, C k ≠ 0 → Odd (Pf k + Qf k) ∧ Pf k + Qf k ≤ 2 * M - 1 := by
    intro k hk
    have := advect_term_odd_degree M V G hVodd hVs hGe k hk
    exact ⟨this.1, this.2.1⟩
  have hF : advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G) =
      fun x ↦ ∑ k, C k * Analysis.monom (Pf k) (Qf k) x := by
    funext x
    exact advect_taylorTruncVec_eq_sum M V G x
  set C' : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ :=
    fun k ↦ if Pf k + Qf k ≤ M then 0 else C k with hC'
  have hRX : ∀ x, R.RX t x = ∑ k, C' k * Analysis.monom (Pf k) (Qf k) x := by
    intro x
    change advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G) x -
      Analysis.taylorTrunc M (advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G)) x = _
    rw [hF, Analysis.LA8_aux1 M _ _ (fun _ _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
    simp only [Analysis.LA8_aux2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hC']
    split_ifs <;> ring
  have hC'z : ∀ k, C' k ≠ 0 → C k ≠ 0 ∧ M < Pf k + Qf k := by
    intro k hk
    simp only [hC'] at hk
    split_ifs at hk with h
    · exact absurd rfl hk
    · exact ⟨hk, by omega⟩
  constructor
  · intro x
    rw [hRX, hRX, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Analysis.monom_neg]
    by_cases hk : C' k = 0
    · simp [hk]
    · obtain ⟨hC0, _⟩ := hC'z k hk
      rw [(hfacts k hC0).1.neg_one_pow]
      ring
  · refine ⟨Analysis.jet (2 * M - 1) (R.RX t), ?_, ?_⟩
    · intro n hn
      funext idx
      simp only [Analysis.Poly.homog, Pi.zero_apply]
      split_ifs with hidx
      swap
      · rfl
      simp only [Analysis.jet]
      have hfun : R.RX t = fun x ↦ ∑ k, C' k * Analysis.monom (Pf k) (Qf k) x := funext hRX
      rw [hfun, Analysis.mixedPartial_finset_sum _ _ (fun _ _ ↦
          Analysis.const_mul_monom_contDiff _ _ _)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Analysis.mixedPartial_const_mul_monom_zero]
      split_ifs with heq
      · have : C' k = 0 := by
          by_contra hne
          have := (hC'z k hne).2
          omega
        rw [this]; ring
      · rfl
    · intro x
      rw [Analysis.D3_1_eval_jet]
      have hfun : R.RX t = fun x ↦ ∑ k, C' k * Analysis.monom (Pf k) (Qf k) x := funext hRX
      rw [hfun, Analysis.taylorTrunc_sum_monom (2 * M - 1) _ _ _ _ (fun k _ ↦ ?_)]
      by_cases hk : C' k = 0
      · exact Or.inr hk
      · exact Or.inl (hfacts k (hC'z k hk).1).2

/-- A falling factorial `P (P - 1) ⋯` with `P ≤ N` is at most `(N + 1) ^ N`. -/
private theorem descFactorial_le_succ_pow_self (N P p : ℕ) (hP : P ≤ N) :
    ((P.descFactorial p : ℕ) : ℝ) ≤ ((N : ℝ) + 1) ^ N := by
  rcases Nat.lt_or_ge P p with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp only [CharP.cast_eq_zero]; positivity
  · have h1 : P.descFactorial p ≤ (N + 1) ^ N :=
      calc P.descFactorial p ≤ P ^ p := Nat.descFactorial_le_pow _ _
        _ ≤ (N + 1) ^ p := Nat.pow_le_pow_left (by omega) _
        _ ≤ (N + 1) ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h1

/-- A finite sum of monomials of degrees between `M + 1` and `2M` with bounded coefficients has
every mixed partial derivative of order `p + q` at most an explicit constant times
`ℓ' ^ (M + 1 - (p + q))` on the ball of radius `2ℓ'`, `ℓ' ≤ 1`. -/
theorem abs_mixedPartial_sum_monom_le {ι : Type*} [Fintype ι] (c : ι → ℝ) (Pf Qf : ι → ℕ) (M : ℕ)
    (Kc ℓ' : ℝ) (hKc : 0 ≤ Kc) (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1)
    (hc : ∀ k, c k ≠ 0 → |c k| ≤ Kc ∧ M < Pf k + Qf k ∧ Pf k + Qf k ≤ 2 * M)
    (p q : ℕ) (x : R2) (hx : ‖x‖ ≤ 2 * ℓ') :
    |Analysis.mixedPartial p q (fun y ↦ ∑ k, c k * Analysis.monom (Pf k) (Qf k) y) x| ≤
      Fintype.card ι * (Kc * ((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^
        (2 * M) * 2 ^ (2 * M)) *
        ℓ' ^ ((M : ℤ) + 1 - (p + q : ℕ)) := by
  rw [mixedPartial_sum_monom]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set K : ℝ := Kc * ((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^ (2 * M) * 2 ^
      (2 * M) with hK
  have hterm : ∀ k, |c k * (((Pf k).descFactorial p : ℝ) * ((Qf k).descFactorial q : ℝ)) *
      Analysis.monom (Pf k - p) (Qf k - q) x| ≤ K * ℓ' ^ ((M : ℤ) + 1 - (p + q : ℕ)) := by
    intro k
    have hnn : 0 ≤ K * ℓ' ^ ((M : ℤ) + 1 - (p + q : ℕ)) := by positivity
    by_cases hck : c k = 0
    · rw [hck]; simpa using hnn
    obtain ⟨hcb, hdeg, hdeg2⟩ := hc k hck
    rcases Nat.lt_or_ge (Pf k) p with hp | hp
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hp]; simpa using hnn
    rcases Nat.lt_or_ge (Qf k) q with hq | hq
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hq]; simpa using hnn
    have hd1 := descFactorial_le_succ_pow_self (2 * M) (Pf k) p (by omega)
    have hd2 := descFactorial_le_succ_pow_self (2 * M) (Qf k) q (by omega)
    set d : ℕ := (Pf k - p) + (Qf k - q) with hd
    have hdM : d ≤ 2 * M := by omega
    have hdz : ((M : ℤ) + 1 - (p + q : ℕ)) ≤ (d : ℤ) := by push_cast; omega
    have hmon : |Analysis.monom (Pf k - p) (Qf k - q) x| ≤
        2 ^ (2 * M) * ℓ' ^ ((M : ℤ) + 1 - (p + q : ℕ)) := by
      refine (abs_monom_le_norm_pow _ _ x).trans ?_
      rw [← hd]
      calc ‖x‖ ^ d ≤ (2 * ℓ') ^ d := pow_le_pow_left₀ (norm_nonneg _) hx d
        _ = 2 ^ d * ℓ' ^ (d : ℤ) := by rw [mul_pow, zpow_natCast]
        _ ≤ 2 ^ (2 * M) * ℓ' ^ ((M : ℤ) + 1 - (p + q : ℕ)) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hdM)
              (zpow_le_zpow_right_of_le_one₀ hℓ hℓ1 hdz) (by positivity) (by positivity)
    have h2M : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    rw [h2M] at hd1 hd2
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    calc |c k| * ((((Pf k).descFactorial p : ℕ) : ℝ) * (((Qf k).descFactorial q : ℕ) : ℝ)) *
          |Analysis.monom (Pf k - p) (Qf k - q) x|
        ≤ Kc * (((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^ (2 * M)) *
          (2 ^ (2 * M) * ℓ' ^ ((M : ℤ) + 1 - (p + q : ℕ))) := by gcongr
      _ = K * ℓ' ^ ((M : ℤ) + 1 - (p + q : ℕ)) := by rw [hK]; ring
  calc ∑ k, |c k * (((Pf k).descFactorial p : ℝ) * ((Qf k).descFactorial q : ℝ)) *
        Analysis.monom (Pf k - p) (Qf k - q) x|
      ≤ ∑ _k : ι, K * ℓ' ^ ((M : ℤ) + 1 - (p + q : ℕ)) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = Fintype.card ι * (K * ℓ' ^ ((M : ℤ) + 1 - (p + q : ℕ))) := by simp
    _ = Fintype.card ι * K * ℓ' ^ ((M : ℤ) + 1 - (p + q : ℕ)) := by ring

/-- Size of the truncation remainder. Under `KinBoundsHyp`, on the ball of radius `2ℓ'` with
`0 < ℓ' ≤ 1`, the `C^i` norm of `R.RX t` is at most `C (γ (1 + T) P) ^ e ℓ' ^ (M + 1 - i)` for every
`i`, with `C ≥ 1` and `e` depending only on `M`. This error term is what the truncation of the
transport equation costs. -/
theorem exists_cnormOn_RX_le : ∀ M : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ e : ℕ,
    ∀ (κ : ℝ) (B : Background) (R : RecipeKin κ M B) (γ P T : ℝ), KinBoundsHyp R γ P T →
    ∀ t ∈ Icc B.tIn B.τ, ∀ ℓ' : ℝ, 0 < ℓ' → ℓ' ≤ 1 → ∀ i : ℕ,
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i (R.RX t) ≤
        ENNReal.ofReal (C * (γ * (1 + T) * P) ^ e * ℓ' ^ ((M : ℤ) + 1 - i)) := by
  intro M
  obtain ⟨Cg, hCg⟩ := exists_abs_Xt_coeff_le M
  set Cmax : ℝ := (∑ n ∈ Finset.range (M + 1), |Cg n|) + 1
  have hCmax1 : 1 ≤ Cmax := by
    have := Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (M + 1)) ↦ abs_nonneg (Cg n)); linarith
  set Nι : ℝ := (Fintype.card (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) : ℝ) with hNι
  set K1 : ℝ := ((M : ℝ) + 1) * ((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^
      (2 * M) * 2 ^ (2 * M)
    with hK1
  have hK1_1 : 1 ≤ K1 := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have h2 : (1 : ℝ) ≤ ((2 * (M : ℝ)) + 1) ^ (2 * M) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
    have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * M) := one_le_pow₀ (by norm_num)
    rw [hK1]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 h2) h2) h4
  have : Nonempty (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) :=
    ⟨(0, (0, 0), ⟨(0, 0), by simp⟩)⟩
  have hNι1 : 1 ≤ Nι := by
    rw [hNι]
    have : 0 < Fintype.card (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) :=
      Fintype.card_pos
    exact_mod_cast this
  refine ⟨Nι * K1 * Cmax, ?_, 3 * M + 1, ?_⟩
  · nlinarith [one_le_mul_of_one_le_of_one_le hNι1 hK1_1]
  intro κ B R γ P T hL t ht ℓ' hℓ hℓ1 i
  have hB := hL.wf
  have hγ1 := hL.one_le_γ
  have hP1 := hL.one_le_P
  have hT0 : 0 ≤ T := by linarith [hL.era, hB.tIn_lt]
  set V := B.U t
  set G := R.Xt t
  have hVodd : ∀ m : Fin 2, Analysis.IsOdd (fun x ↦ V x m) := by
    intro m x; change B.U t (-x) m = -(B.U t x m); rw [hB.oddU t ht x, PiLp.neg_apply]
  have hVs : ∀ m : Fin 2, ContDiff ℝ M (fun x ↦ V x m) :=
    fun m ↦ contDiff_U_component B hB t ht m M
  have hGe : ∀ ab : Analysis.Idx M, Even ((ab.val.1 : ℕ) + ab.val.2) → G ab = 0 := by
    intro ab he
    have := congrFun (Xt_homog_even_eq_zero R hB t ht _ he) ab
    simpa [Analysis.Poly.homog] using this
  set A : ℝ := Cmax * (γ * (1 + T) * P) ^ (3 * M) with hA
  have hA0 : 0 ≤ A := by positivity
  have hts : |B.tIn - t| ≤ T := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, hL.era]
  have hcoef : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ A := by
    intro ij h1
    refine (hCg κ B R γ P T hL t ht ij h1).trans ?_
    set n : ℕ := (ij.val.1 : ℕ) + ij.val.2
    have hc1 : |Cg n| ≤ Cmax := by
      have hsingle : |Cg n| ≤ ∑ m ∈ Finset.range (M + 1), |Cg m| :=
        Finset.single_le_sum (f := fun m ↦ |Cg m|) (fun m _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (by omega : n < M + 1))
      linarith
    have h2 : γ ^ (3 * n - 2) ≤ γ ^ (3 * M) := pow_le_pow_right₀ hγ1 (by omega)
    have h3 : (1 + |B.tIn - t|) ^ (n - 1) ≤ (1 + T) ^ (3 * M) :=
      (pow_le_pow_left₀ (by positivity) (by linarith) (n - 1)).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have h4 : max 1 P ^ (n - 1) ≤ P ^ (3 * M) := by
      rw [max_eq_right hP1]; exact pow_le_pow_right₀ hP1 (by omega)
    have hg0 : 0 ≤ γ ^ (3 * n - 2) := by positivity
    have ht0' : 0 ≤ (1 + |B.tIn - t|) ^ (n - 1) := by positivity
    have hm0 : 0 ≤ max 1 P ^ (n - 1) := by positivity
    calc Cg n * γ ^ (3 * n - 2) * (1 + |B.tIn - t|) ^ (n - 1) * max 1 P ^ (n - 1)
        ≤ |Cg n| * γ ^ (3 * n - 2) * (1 + |B.tIn - t|) ^ (n - 1) * max 1 P ^ (n - 1) := by
          apply mul_le_mul_of_nonneg_right _ hm0
          apply mul_le_mul_of_nonneg_right _ ht0'
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hg0
      _ ≤ Cmax * γ ^ (3 * M) * (1 + T) ^ (3 * M) * P ^ (3 * M) := by gcongr
      _ = A := by rw [hA, mul_pow, mul_pow]; ring
  set C : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ :=
    fun k ↦
        ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
          Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) /
              ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
            (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
        (G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) *
          (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ))) *
        (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))) with hC
  set Pf : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℕ :=
    fun k ↦
        (if k.1 = 0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1)
          else (k.2.1.2 : ℕ) + (k.2.2.val.1 : ℕ))
  set Qf : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℕ :=
    fun k ↦
        (if k.1 =
          0 then
          ((k.2.1.1 : ℕ) - k.2.1.2) +
           (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1))
  have hF : advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G) =
      fun x ↦ ∑ k, C k * Analysis.monom (Pf k) (Qf k) x := by
    funext x
    exact advect_taylorTruncVec_eq_sum M V G x
  set C' : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ :=
    fun k ↦ if Pf k + Qf k ≤ M then 0 else C k with hC'
  have hRX : R.RX t = fun x ↦ ∑ k, C' k * Analysis.monom (Pf k) (Qf k) x := by
    funext x
    change advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G) x -
      Analysis.taylorTrunc M (advect (Analysis.taylorTruncVec M V) (Analysis.Poly.eval G)) x = _
    rw [hF, Analysis.LA8_aux1 M _ _ (fun _ _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
    simp only [Analysis.LA8_aux2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hC']
    split_ifs <;> ring
  have hc : ∀ k, C' k ≠ 0 → |C' k| ≤ P * A * ((M : ℝ) + 1) ∧ M < Pf k + Qf k ∧
      Pf k + Qf k ≤ 2 * M := by
    intro k hk
    have hk' : C k ≠ 0 ∧ M < Pf k + Qf k := by grind
    obtain ⟨hCk, hdeg⟩ := hk'
    obtain ⟨_, _, hsum⟩ := advect_term_odd_degree M V G hVodd hVs hGe k hCk
    have hsum' : Pf k + Qf k + 1 = (k.2.1.1 : ℕ) + ((k.2.2.val.1 : ℕ) + k.2.2.val.2) := hsum
    obtain ⟨_, hab, hji, _, _⟩ := odd_degrees_of_advect_term_ne_zero M V G hVodd hVs hGe k hCk
    have habM : (k.2.2.val.1 : ℕ) + k.2.2.val.2 ≤ M := k.2.2.property
    have hval : C' k = C k := by simp only [hC']; rw [ite_eq_right (by omega)]
    refine ⟨?_, hdeg, by omega⟩
    rw [hval]
    have hi2 : 2 ≤ (k.2.1.1 : ℕ) := by omega
    have hU : |(if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
        Analysis.vjet V k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) / ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
          (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0)| ≤ P := by
      rw [ite_eq_left hji, abs_div]
      have hfac : (1 : ℝ) ≤ (Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
          (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ) := by
        have h1 : (1 : ℝ) ≤ Nat.factorial (k.2.1.2 : ℕ) := by exact_mod_cast Nat.factorial_pos _
        have h2 : (1 : ℝ) ≤ Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) := by
          exact_mod_cast Nat.factorial_pos _
        nlinarith
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hfac)]
      refine (div_le_self (abs_nonneg _) hfac).trans ?_
      exact hL.gaugeJet t ht k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) (by omega) (by omega)
    have hGb : |(G k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) *
        (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ)))| ≤ A := by
      rw [abs_div]
      have hfac : (1 : ℝ) ≤ (Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) *
          (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ Nat.factorial (k.2.2.val.1 : ℕ) := by exact_mod_cast Nat.factorial_pos _
        have h2 : (1 : ℝ) ≤ Nat.factorial (k.2.2.val.2 : ℕ) := by exact_mod_cast Nat.factorial_pos _
        nlinarith
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hfac)]
      refine (div_le_self (abs_nonneg _) hfac).trans ?_
      obtain ⟨s, hs⟩ := hab
      exact hcoef k.2.2 (by omega)
    have hfacb : |(if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))| ≤
        (M : ℝ) + 1 := by
      split_ifs
      · rw [Nat.abs_cast]
        have : ((k.2.2.val.1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : (k.2.2.val.1 : ℕ) ≤ M)
        linarith
      · rw [Nat.abs_cast]
        have : ((k.2.2.val.2 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : (k.2.2.val.2 : ℕ) ≤ M)
        linarith
    simp only [hC]
    rw [abs_mul, abs_mul]
    have hP0 : 0 ≤ P := by linarith
    exact mul_le_mul (mul_le_mul hU hGb (abs_nonneg _) hP0) hfacb (abs_nonneg _) (by positivity)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ k, C' k * Analysis.monom (Pf k) (Qf k) x) :=
    ContDiff.sum fun k _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  rw [hRX]
  apply Analysis.cnormOn_le_of_forall
  intro w hw x hx
  have hxn : ‖x‖ ≤ 2 * ℓ' := by
    have : dist x 0 < 2 * ℓ' := hx
    rw [dist_zero_right] at this
    exact this.le
  have hk : ContDiff ℝ (w.length : ℕ) (fun y ↦ ∑ k, C' k * Analysis.monom (Pf k) (Qf k) y) :=
    hsmooth.of_le (by exact_mod_cast le_top)
  rw [Analysis.iterPartial_eq_mixedPartial hk w le_rfl]
  have hcnt := PDE.count_zero_add_count_one w
  have hKc : 0 ≤ P * A * ((M : ℝ) + 1) := by positivity
  refine (abs_mixedPartial_sum_monom_le C' Pf Qf M (P * A * ((M : ℝ) + 1)) ℓ' hKc hℓ hℓ1 hc
    (w.count 0) (w.count 1) x hxn).trans ?_
  have hexp : ℓ' ^ ((M : ℤ) + 1 - (w.length : ℕ)) ≤ ℓ' ^ ((M : ℤ) + 1 - i) :=
    zpow_le_zpow_right_of_le_one₀ hℓ hℓ1 (by omega)
  have hPA : P * A ≤ Cmax * (γ * (1 + T) * P) ^ (3 * M + 1) := by
    rw [hA, pow_succ]
    have h1 : P ≤ γ * (1 + T) * P := by
      have : 1 ≤ γ * (1 + T) := one_le_mul_of_one_le_of_one_le hγ1 (by linarith)
      nlinarith
    have : 0 ≤ Cmax * (γ * (1 + T) * P) ^ (3 * M) := by positivity
    nlinarith
  calc (Fintype.card (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) : ℝ) *
        (P * A * ((M : ℝ) + 1) * ((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^
          (2 * M) * 2 ^ (2 * M)) *
        ℓ' ^ ((M : ℤ) + 1 - (w.count 0 + w.count 1 : ℕ))
      = Nι * K1 * (P * A) * ℓ' ^ ((M : ℤ) + 1 - (w.length : ℕ)) := by rw [hNι, hK1, ← hcnt]; ring
    _ ≤ Nι * K1 * (Cmax * (γ * (1 + T) * P) ^ (3 * M + 1)) * ℓ' ^ ((M : ℤ) + 1 - i) := by
        have : 0 ≤ Nι * K1 := by positivity
        have : 0 ≤ ℓ' ^ ((M : ℤ) + 1 - (w.length : ℕ)) := (zpow_pos hℓ _).le
        gcongr
    _ = Nι * K1 * Cmax * (γ * (1 + T) * P) ^ (3 * M + 1) * ℓ' ^ ((M : ℤ) + 1 - i) := by ring

/-- The coupling of harmonic `l` that drives the temperature amplitude: `-⟨(lξ)^⊥, G⟩ / |lξ|²`, with
`ξ` the wave vector and `G` the background temperature gradient. -/
@[expose] def pCoef (l : ℕ) (ξ G : R2) : ℝ := -(inner ℝ (perp ((l : ℝ) • ξ)) G) / ‖(l : ℝ) • ξ‖ ^ 2

/-- The coupling of harmonic `l` that drives the vorticity amplitude: `κ` times the horizontal
component of `lξ`. -/
@[expose] def qCoef (κ : ℝ) (l : ℕ) (ξ : R2) : ℝ := κ * (((l : ℝ) • ξ) 0)

end Layer
end BoussinesqBlowup

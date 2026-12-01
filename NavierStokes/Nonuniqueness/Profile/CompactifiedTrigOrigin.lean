/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrigFrame
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2CosineQuotient

/-!
# Operator tables of fields that do not vanish at the origin

The tables of `CompactifiedTrig` divide each velocity table by `sin β`, which needs tables of
sines in `β`, so fields vanishing at the origin. Velocity tables of cosines in `β` whose values
at `β = 0` and `β = π` are those of a constant axial field, `U₀ = a cos θ`, `U₁ = -a sin θ`,
`U₂ = 0` (`OriginSupported`), describe fields with a nonzero value `a e₃` at the origin, such as
the odd finite-rank fields. For them each combination that the vector Laplacian and the
derivative divide by `sin β` vanishes at both ends, so it is divisible by the cosine quotient
`TrigPoly2.divSinβOfCos`: the numerators `angularLaplacianNumerator` of the angular Laplacian and
the entries `∂_θ U₀ - U₁`, `U₂`, `∂_θ U₁ + U₀`, `∂_θ U₂`, `sin θ U₀ + cos θ U₁` of the derivative.
The tables `originAngularLaplacian` and `originGradient` are the weighted frame components of
the angular Laplacian and of the derivative at every point of radius `s tan β`,
`β ∈ (0, π/2)`, and polar angle `θ ∈ (0, π)` (`inner_frame_laplacian_origin`,
`inner_frame_fderiv_field_origin`); the radial Laplacian and the first column of the derivative
are the quotient-free tables `radialLaplacian` and `gradient`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open scoped RealInnerProductSpace

variable {Mβ Mθ Nβ Nθ : ℕ} {R : Type} [Field R]

/-! ### Tables of cosines in `β` -/

/-- A table without sines in `β`. -/
def CosβOnly (p : TrigPoly2 Mβ Mθ R) : Prop := ∀ j k l, p.coeff 1 j k l = 0

namespace CosβOnly

variable {p q : TrigPoly2 Mβ Mθ R}

/-- Adding two tables without β sine coefficients introduces no β sine coefficients. -/
theorem add (hp : CosβOnly p) (hq : CosβOnly q) : CosβOnly (p + q) := fun j k l ↦ by
  simp [hp j k l, hq j k l]

/-- Subtracting two tables without β sine coefficients introduces no β sine coefficients. -/
theorem sub (hp : CosβOnly p) (hq : CosβOnly q) : CosβOnly (p - q) := fun j k l ↦ by
  simp [hp j k l, hq j k l]

/-- Scalar multiplication preserves the absence of β sine coefficients. -/
theorem smul (c : R) (hp : CosβOnly p) : CosβOnly (c • p) := fun j k l ↦ by
  simp [hp j k l]

/-- Differentiation in θ preserves the absence of β sine coefficients. -/
theorem dθ (hp : CosβOnly p) : CosβOnly p.dθ := fun j k l ↦ by
  simp only [TrigPoly2.dθ]
  split_ifs <;> simp [hp _ k l]

/-- Resizing a table preserves the absence of β sine coefficients. -/
theorem resize (hp : CosβOnly p) : CosβOnly (p.resize : TrigPoly2 Nβ Nθ R) := fun j k l ↦ by
  change p.coeffN 1 j k l = 0
  unfold coeffN
  split_ifs
  · exact hp j _ _
  · rfl

/-- The algebraic sine-θ quotient preserves the absence of β sine coefficients. -/
theorem divSinθ (hp : CosβOnly p) : CosβOnly (TrigPoly2.divSinθ p) := fun j k n ↦ by
  simp only [TrigPoly2.divSinθ]
  split_ifs
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    have : p.coeffN 1 1 k l = 0 := by
      unfold coeffN
      split_ifs
      · exact hp 1 _ _
      · rfl
    rw [this, mul_zero]
  · rfl

/-- Multiplying two tables without β sine coefficients introduces no β sine coefficients. -/
theorem mul {q : TrigPoly2 Nβ Nθ R} (hp : CosβOnly p) (hq : CosβOnly q) : CosβOnly (p.mul q) :=
  fun j k l ↦ coeff_mul_eq_zero_of_βblock (i₀ := 0) (i₁ := 0)
    (fun i j k l hi ↦ by rw [show i = 1 by omega]; exact hp j k l)
    (fun i j k l hi ↦ by rw [show i = 1 by omega]; exact hq j k l) (by decide) j k l

/-- The sine-θ table has no β sine coefficients. -/
theorem sinθ : CosβOnly (TrigPoly2.sinθ : TrigPoly2 0 1 R) := fun j k l ↦ by
  simp [TrigPoly2.sinθ, monomial]

/-- The cosine-θ table has no β sine coefficients. -/
theorem cosθ : CosβOnly (TrigPoly2.cosθ : TrigPoly2 0 1 R) := fun j k l ↦ by
  simp [TrigPoly2.cosθ, monomial]

end CosβOnly

/-! ### Operator tables of tables that need not vanish at `β = 0` -/

/-- `∂_θ U₀ / sin θ`. -/
def radialDθDivSinθ (U : Fin 3 → TrigPoly2 Mβ Mθ R) : TrigPoly2 Mβ (Mθ - 1) R :=
  TrigPoly2.divSinθ (U 0).dθ

/-- `U₁ / sin θ`. -/
def polarDivSinθ (U : Fin 3 → TrigPoly2 Mβ Mθ R) : TrigPoly2 Mβ (Mθ - 1) R :=
  TrigPoly2.divSinθ (U 1)

/-- The numerators of the weighted angular Laplacian, before the quotient by `sin β`. -/
def angularLaplacianNumerator (U : Fin 3 → TrigPoly2 Mβ Mθ R) :
    Fin 3 → TrigPoly2 Mβ (Mθ + 1) R :=
  ![((2 : R) • cosθ.mul (radialDθDivSinθ U) + sinθ.mul (radialDθDivSinθ U).dθ -
        (4 : R) • cosθ.mul (polarDivSinθ U) - (2 : R) • sinθ.mul (polarDivSinθ U).dθ).resize -
      (2 : R) • (U 0).resize,
    ((-2 : R) • sinθ.mul (polarDivSinθ U) + (3 : R) • cosθ.mul (polarDivSinθ U).dθ +
        sinθ.mul (polarDivSinθ U).dθ.dθ).resize + (2 : R) • (U 0).dθ.resize,
    ((-2 : R) • sinθ.mul (swirlDivSinθ U) + (3 : R) • cosθ.mul (swirlDivSinθ U).dθ +
        sinθ.mul (swirlDivSinθ U).dθ.dθ).resize]

/-- The weighted angular part of the vector Laplacian, the quotient by `sin β` being taken after
the angular combination. -/
def originAngularLaplacian (s : R) (U : Fin 3 → TrigPoly2 Mβ Mθ R) (k : Fin 3) :
    TrigPoly2 Nβ Nθ R :=
  (1 / s ^ 2) • (cosβ.mul (divSinβOfCos (angularLaplacianNumerator U k))).resize

/-- `sin θ · U₀ + cos θ · U₁`, the numerator of the azimuthal-azimuthal derivative entry. -/
def polarFluxNumerator (U : Fin 3 → TrigPoly2 Mβ Mθ R) : TrigPoly2 Mβ (Mθ + 1) R :=
  (sinθ.mul (U 0)).resize + (cosθ.mul (U 1)).resize

/-- The frame matrix `⟪e_i, (Du) e_j⟫` of the velocity derivative, every quotient by `sin β` being
taken after the combination that vanishes at `β = 0`. -/
def originGradient (s : R) (U : Fin 3 → TrigPoly2 Mβ Mθ R) : Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ R :=
  ![![gradient s U 0 0,
      (1 / s) • (cosβ.mul (cosβ.mul (divSinβOfCos ((U 0).dθ - U 1)))).resize,
      -(1 / s) • (cosβ.mul (cosβ.mul (divSinβOfCos (U 2)))).resize],
    ![gradient s U 1 0,
      (1 / s) • (cosβ.mul (cosβ.mul (divSinβOfCos ((U 1).dθ + U 0)))).resize,
      -(1 / s) • (cosβ.mul (cosβ.mul (cosθ.mul (TrigPoly2.divSinθ (divSinβOfCos (U 2)))))).resize],
    ![gradient s U 2 0,
      (1 / s) • (cosβ.mul (cosβ.mul (divSinβOfCos (U 2).dθ))).resize,
      (1 / s) • (cosβ.mul (cosβ.mul
        (TrigPoly2.divSinθ (divSinβOfCos (polarFluxNumerator U))))).resize]]

/-! ### Tables with the values of a constant axial field at `β = 0` and `β = π` -/

section Supported

variable [Algebra R ℝ]

/-- Velocity tables of cosines in `β`, with the angular modes of the quotients by `sin θ`, whose
values at `β = 0` and at `β = π` are those of a constant axial field: `U₀ = a cos θ`,
`U₁ = -a sin θ`, `U₂ = 0`. Every combination divided by `sin β` in `originAngularLaplacian` and
`originGradient` then vanishes at both ends. -/
structure OriginSupported (U : Fin 3 → TrigPoly2 Mβ Mθ R) : Prop where
  /-- The allowed β degree Mβ is at least one. -/
  one_le : 1 ≤ Mβ
  /-- All three velocity tables have only cosine modes in β. -/
  cosβOnly : ∀ c, CosβOnly (U c)
  /-- The radial velocity table has no sine coefficients in θ. -/
  radial_coeff_sin_θ : ∀ i k l, (U 0).coeff i 1 k l = 0
  /-- The polar velocity table has no cosine coefficients in θ. -/
  polar_coeff_cos_θ : ∀ i k l, (U 1).coeff i 0 k l = 0
  /-- The azimuthal velocity table has no cosine coefficients in θ. -/
  swirl_coeff_cos_θ : ∀ i k l, (U 2).coeff i 0 k l = 0
  /-- At β = 0 the three tables have the axial form (a cos θ, -a sin θ, 0) for some amplitude a. -/
  endpoint_zero : ∃ a : ℝ, ∀ θ, (U 0).eval 0 θ = a * Real.cos θ ∧
    (U 1).eval 0 θ = -(a * Real.sin θ) ∧ (U 2).eval 0 θ = 0
  /-- At β = π the tables have the axial form (a cos θ, -a sin θ, 0), with an independently
  chosen amplitude. -/
  endpoint_pi : ∃ a : ℝ, ∀ θ, (U 0).eval Real.pi θ = a * Real.cos θ ∧
    (U 1).eval Real.pi θ = -(a * Real.sin θ) ∧ (U 2).eval Real.pi θ = 0

/-- A quotient by `sin θ` of a multiple of `sin θ` is the constant multiplier. -/
theorem eval_eq_of_mul_sin_θ {q : TrigPoly2 Nβ Nθ R} {p : TrigPoly2 Mβ Mθ R}
    (hq : ∀ β θ, q.eval β θ * Real.sin θ = p.eval β θ) {β c : ℝ}
    (hp : ∀ θ, p.eval β θ = c * Real.sin θ) (θ : ℝ) : q.eval β θ = c := by
  have h := Continuous.ext_on dense_sin_ne_zero
    ((contDiff_eval q (n := 0)).continuous.comp (Continuous.prodMk_right β))
    (continuous_const (y := c)) fun t (ht : Real.sin t ≠ 0) ↦ by
      have := hq β t
      rw [hp t] at this
      exact mul_right_cancel₀ ht this
  exact congrFun h θ

/-- A table constant in `θ` at some `β` has zero `θ`-derivative there. -/
theorem eval_dθ_eq_zero_of_const {q : TrigPoly2 Mβ Mθ R} {β c : ℝ}
    (h : ∀ θ, q.eval β θ = c) (θ : ℝ) : q.dθ.eval β θ = 0 := by
  have hd := hasDerivAt_eval_θ q β θ
  rw [show q.eval β = fun _ ↦ c from funext h] at hd
  exact hd.unique (hasDerivAt_const θ c)

namespace OriginSupported

variable {U : Fin 3 → TrigPoly2 Mβ Mθ R} (hU : OriginSupported U)

include hU

/-- Multiplying the division-free radial θ-derivative quotient by `sin θ` recovers the radial θ
derivative, including at the angular endpoints. -/
theorem eval_radialDθDivSinθ_mul_sin (β θ : ℝ) :
    (radialDθDivSinθ U).eval β θ * Real.sin θ = (U 0).dθ.eval β θ :=
  TrigPoly2.eval_divSinθ_mul_sin _ (coeff_dθ_zero_of_coeff_one hU.radial_coeff_sin_θ) β θ

/-- Multiplying the division-free polar quotient by `sin θ` recovers polar velocity at every
coordinate pair. -/
theorem eval_polarDivSinθ_mul_sin (β θ : ℝ) :
    (polarDivSinθ U).eval β θ * Real.sin θ = (U 1).eval β θ :=
  TrigPoly2.eval_divSinθ_mul_sin _ hU.polar_coeff_cos_θ β θ

/-- Multiplying the division-free swirl quotient by `sin θ` recovers swirl velocity at every
coordinate pair. -/
theorem eval_swirlDivSinθ_mul_sin (β θ : ℝ) :
    (swirlDivSinθ U).eval β θ * Real.sin θ = (U 2).eval β θ :=
  TrigPoly2.eval_divSinθ_mul_sin _ hU.swirl_coeff_cos_θ β θ

/-- At an endpoint with the values of `a e₃`, every combination divided by `sin β` vanishes. -/
theorem numerators_eq_zero_of_endpoint {β a : ℝ} (ha : ∀ θ, (U 0).eval β θ = a * Real.cos θ ∧
    (U 1).eval β θ = -(a * Real.sin θ) ∧ (U 2).eval β θ = 0) (θ : ℝ) :
    (∀ k, (angularLaplacianNumerator U k).eval β θ = 0) ∧
    ((U 0).dθ - U 1).eval β θ = 0 ∧ (U 2).eval β θ = 0 ∧ ((U 1).dθ + U 0).eval β θ = 0 ∧
    (U 2).dθ.eval β θ = 0 ∧ (polarFluxNumerator U).eval β θ = 0 := by
  have h0 (t : ℝ) : (U 0).dθ.eval β t = -a * Real.sin t := by
    have hd := hasDerivAt_eval_θ (U 0) β t
    rw [show (U 0).eval β = fun t ↦ a * Real.cos t from funext fun t ↦ (ha t).1] at hd
    exact hd.unique ((Real.hasDerivAt_cos t).const_mul a |>.congr_deriv (by ring))
  have h1 (t : ℝ) : (U 1).dθ.eval β t = -a * Real.cos t := by
    have hd := hasDerivAt_eval_θ (U 1) β t
    rw [show (U 1).eval β = fun t ↦ -(a * Real.sin t) from funext fun t ↦ (ha t).2.1] at hd
    exact hd.unique (((Real.hasDerivAt_sin t).const_mul a).neg |>.congr_deriv (by ring))
  have h2 (t : ℝ) : (U 2).dθ.eval β t = 0 :=
    eval_dθ_eq_zero_of_const (fun t ↦ (ha t).2.2) t
  have hP (t : ℝ) : (radialDθDivSinθ U).eval β t = -a :=
    eval_eq_of_mul_sin_θ hU.eval_radialDθDivSinθ_mul_sin h0 t
  have hW1 (t : ℝ) : (polarDivSinθ U).eval β t = -a :=
    eval_eq_of_mul_sin_θ hU.eval_polarDivSinθ_mul_sin (fun t ↦ by rw [(ha t).2.1]; ring) t
  have hW2 (t : ℝ) : (swirlDivSinθ U).eval β t = 0 :=
    eval_eq_of_mul_sin_θ hU.eval_swirlDivSinθ_mul_sin (fun t ↦ by rw [(ha t).2.2]; ring) t
  have hPθ := eval_dθ_eq_zero_of_const hP
  have hW1θ := eval_dθ_eq_zero_of_const hW1
  have hW1θθ := eval_dθ_eq_zero_of_const (eval_dθ_eq_zero_of_const hW1)
  have hW2θ := eval_dθ_eq_zero_of_const hW2
  have hW2θθ := eval_dθ_eq_zero_of_const (eval_dθ_eq_zero_of_const hW2)
  refine ⟨fun k ↦ ?_, ?_, (ha θ).2.2, ?_, h2 θ, ?_⟩
  · fin_cases k <;>
      simp (disch := omega) only [angularLaplacianNumerator, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, eval_sub, eval_add, eval_smul, eval_resize, eval_mul,
        eval_cosθ, eval_sinθ, hP, hPθ, hW1, hW1θ, hW1θθ, hW2, hW2θ, hW2θθ, (ha θ).1, h0,
        map_ofNat, _root_.map_neg] <;>
      ring
  · rw [eval_sub, h0, (ha θ).2.1]
    ring
  · rw [eval_add, h1, (ha θ).1]
    ring
  · simp (disch := omega) only [polarFluxNumerator, eval_add, eval_resize, eval_mul, eval_sinθ,
      eval_cosθ, (ha θ).1, (ha θ).2.1]
    ring

/-- Each angular-Laplacian numerator has no β sine coefficients. -/
theorem cosβOnly_angularLaplacianNumerator (k : Fin 3) :
    CosβOnly (angularLaplacianNumerator U k) := by
  have hP : CosβOnly (radialDθDivSinθ U) := ((hU.cosβOnly 0).dθ).divSinθ
  have hW1 : CosβOnly (polarDivSinθ U) := (hU.cosβOnly 1).divSinθ
  have hW2 : CosβOnly (swirlDivSinθ U) := (hU.cosβOnly 2).divSinθ
  fin_cases k
  · exact (((((CosβOnly.cosθ.mul hP).smul _).add (CosβOnly.sinθ.mul hP.dθ)).sub
      ((CosβOnly.cosθ.mul hW1).smul _)).sub ((CosβOnly.sinθ.mul hW1.dθ).smul _)).resize.sub
      ((hU.cosβOnly 0).resize.smul _)
  · exact (((CosβOnly.sinθ.mul hW1).smul _).add ((CosβOnly.cosθ.mul hW1.dθ).smul _) |>.add
      (CosβOnly.sinθ.mul hW1.dθ.dθ)).resize.add ((hU.cosβOnly 0).dθ.resize.smul _)
  · exact (((CosβOnly.sinθ.mul hW2).smul _).add ((CosβOnly.cosθ.mul hW2.dθ).smul _) |>.add
      (CosβOnly.sinθ.mul hW2.dθ.dθ)).resize

/-- The polar flux numerator has no β sine coefficients. -/
theorem cosβOnly_polarFluxNumerator : CosβOnly (polarFluxNumerator U) :=
  (CosβOnly.sinθ.mul (hU.cosβOnly 0)).resize.add (CosβOnly.cosθ.mul (hU.cosβOnly 1)).resize

/-- A table without sines in `β` that vanishes at both endpoints is divisible by `sin β`. -/
private theorem eval_divSinβOfCos {p : TrigPoly2 Mβ Nθ R} (hp : CosβOnly p)
    (h : ∀ β θ, Real.sin β = 0 → (β = 0 ∨ β = Real.pi) → p.eval β θ = 0) (β θ : ℝ) :
    (divSinβOfCos p).eval β θ * Real.sin β = p.eval β θ :=
  eval_divSinβOfCos_mul_sin p hU.one_le hp (fun θ ↦ h 0 θ Real.sin_zero (Or.inl rfl))
    (fun θ ↦ h Real.pi θ Real.sin_pi (Or.inr rfl)) β θ

/-- The numerators vanish at both endpoints. -/
private theorem numerators_eq_zero {β : ℝ} (hβ : β = 0 ∨ β = Real.pi) (θ : ℝ) :
    (∀ k, (angularLaplacianNumerator U k).eval β θ = 0) ∧
    ((U 0).dθ - U 1).eval β θ = 0 ∧ (U 2).eval β θ = 0 ∧ ((U 1).dθ + U 0).eval β θ = 0 ∧
    (U 2).dθ.eval β θ = 0 ∧ (polarFluxNumerator U).eval β θ = 0 := by
  rcases hβ with rfl | rfl
  · obtain ⟨a, ha⟩ := hU.endpoint_zero
    exact hU.numerators_eq_zero_of_endpoint ha θ
  · obtain ⟨a, ha⟩ := hU.endpoint_pi
    exact hU.numerators_eq_zero_of_endpoint ha θ

/-- The algebraic sine-β quotient of each angular-Laplacian numerator recovers that numerator after
multiplication by `sin β`. -/
theorem eval_divSinβOfCos_angularLaplacianNumerator (k : Fin 3) (β θ : ℝ) :
    (divSinβOfCos (angularLaplacianNumerator U k)).eval β θ * Real.sin β =
      (angularLaplacianNumerator U k).eval β θ :=
  hU.eval_divSinβOfCos (hU.cosβOnly_angularLaplacianNumerator k)
    (fun _ θ _ hβ ↦ (hU.numerators_eq_zero hβ θ).1 k) β θ

/-- The algebraic sine-β quotient of radial θ derivative minus polar velocity recovers the original
combination after multiplication by `sin β`. -/
theorem eval_divSinβOfCos_radialDθ_sub (β θ : ℝ) :
    (divSinβOfCos ((U 0).dθ - U 1)).eval β θ * Real.sin β = ((U 0).dθ - U 1).eval β θ :=
  hU.eval_divSinβOfCos ((hU.cosβOnly 0).dθ.sub (hU.cosβOnly 1))
    (fun _ θ _ hβ ↦ (hU.numerators_eq_zero hβ θ).2.1) β θ

/-- The algebraic sine-β quotient of swirl velocity recovers that velocity after multiplication by
`sin β`. -/
theorem eval_divSinβOfCos_swirl (β θ : ℝ) :
    (divSinβOfCos (U 2)).eval β θ * Real.sin β = (U 2).eval β θ :=
  hU.eval_divSinβOfCos (hU.cosβOnly 2) (fun _ θ _ hβ ↦ (hU.numerators_eq_zero hβ θ).2.2.1) β θ

/-- The algebraic sine-β quotient of polar θ derivative plus radial velocity recovers that
combination after multiplication by `sin β`. -/
theorem eval_divSinβOfCos_polarDθ_add (β θ : ℝ) :
    (divSinβOfCos ((U 1).dθ + U 0)).eval β θ * Real.sin β = ((U 1).dθ + U 0).eval β θ :=
  hU.eval_divSinβOfCos ((hU.cosβOnly 1).dθ.add (hU.cosβOnly 0))
    (fun _ θ _ hβ ↦ (hU.numerators_eq_zero hβ θ).2.2.2.1) β θ

/-- The algebraic sine-β quotient of the swirl θ derivative recovers the derivative after
multiplication by `sin β`. -/
theorem eval_divSinβOfCos_swirlDθ (β θ : ℝ) :
    (divSinβOfCos (U 2).dθ).eval β θ * Real.sin β = (U 2).dθ.eval β θ :=
  hU.eval_divSinβOfCos (hU.cosβOnly 2).dθ
    (fun _ θ _ hβ ↦ (hU.numerators_eq_zero hβ θ).2.2.2.2.1) β θ

/-- The algebraic sine-β quotient of the polar flux numerator recovers the numerator after
multiplication by `sin β`. -/
theorem eval_divSinβOfCos_polarFluxNumerator (β θ : ℝ) :
    (divSinβOfCos (polarFluxNumerator U)).eval β θ * Real.sin β =
      (polarFluxNumerator U).eval β θ :=
  hU.eval_divSinβOfCos hU.cosβOnly_polarFluxNumerator
    (fun _ θ _ hβ ↦ (hU.numerators_eq_zero hβ θ).2.2.2.2.2) β θ

omit hU [Algebra R ℝ] in
/-- The quotient by `sin β` keeps the absence of cosines in `θ`. -/
theorem coeff_cos_θ_divSinβOfCos {p : TrigPoly2 Mβ Nθ R} (hp : ∀ i k l, p.coeff i 0 k l = 0)
    (i : Fin 2) (n : Fin (Mβ - 1 + 1)) (l : Fin (Nθ + 1)) : (divSinβOfCos p).coeff i 0 n l = 0 := by
  simp only [divSinβOfCos]
  split_ifs
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have : p.coeffN 0 0 k l = 0 := by
      unfold coeffN
      split_ifs
      · exact hp 0 _ _
      · rfl
    rw [this, mul_zero]
  · rfl

/-- The polar flux numerator has no cosine θ coefficients. -/
theorem coeff_cos_θ_polarFluxNumerator (i : Fin 2) (k : Fin (Mβ + 1)) (l : Fin (Mθ + 1 + 1)) :
    (polarFluxNumerator U).coeff i 0 k l = 0 := by
  have h1 : ∀ i (k : Fin (0 + Mβ + 1)) (l : Fin (1 + Mθ + 1)),
      ((sinθ : TrigPoly2 0 1 R).mul (U 0)).coeff i 0 k l = 0 :=
    fun i k l ↦ coeff_mul_eq_zero_of_θblock (j₀ := 1) (j₁ := 0)
      (fun i j k l hj ↦ by simp [TrigPoly2.sinθ, monomial, hj])
      (fun i j k l hj ↦ by rw [show j = 1 by omega]; exact hU.radial_coeff_sin_θ i k l) i
      (by decide) k l
  have h2 : ∀ i (k : Fin (0 + Mβ + 1)) (l : Fin (1 + Mθ + 1)),
      ((cosθ : TrigPoly2 0 1 R).mul (U 1)).coeff i 0 k l = 0 :=
    fun i k l ↦ coeff_mul_eq_zero_of_θblock (j₀ := 0) (j₁ := 1)
      (fun i j k l hj ↦ by simp [TrigPoly2.cosθ, monomial, hj])
      (fun i j k l hj ↦ by rw [show j = 0 by omega]; exact hU.polar_coeff_cos_θ i k l) i
      (by decide) k l
  have hN (p : TrigPoly2 (0 + Mβ) (1 + Mθ) R) (hp : ∀ i k l, p.coeff i 0 k l = 0) (k l : ℕ) :
      p.coeffN i 0 k l = 0 := by
    unfold coeffN
    split_ifs
    · exact hp i _ _
    · rfl
  simp only [polarFluxNumerator, coeff_add]
  change ((sinθ : TrigPoly2 0 1 R).mul (U 0)).coeffN i 0 k l +
    ((cosθ : TrigPoly2 0 1 R).mul (U 1)).coeffN i 0 k l = 0
  rw [hN _ h1, hN _ h2, add_zero]

end OriginSupported

end Supported

/-! ### Frame components -/

variable {s β θ : ℝ}

/-- The weighted vector Laplacian of the field of tables with the values of a constant axial
field at `β = 0` and `β = π`, in frame components. -/
theorem inner_frame_laplacian_origin (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hU : OriginSupported U)
    (h₁ : Mβ + 4 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      PDE.laplacian (field s U) (point (s * Real.tan β) θ φ)⟫ =
      (radialLaplacian s U k + originAngularLaplacian s U k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hr := mul_tan_pos hs hβ
  have hS : Real.sin β ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).ne'
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  have hT : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hs' : s ≠ 0 := hs.ne'
  have hM := hU.one_le
  have hP := hU.eval_radialDθDivSinθ_mul_sin β θ
  have hPθ := eval_dθ_mul_sin_θ hU.eval_radialDθDivSinθ_mul_sin β θ
  have hW1 := hU.eval_polarDivSinθ_mul_sin β θ
  have hW1θ := eval_dθ_mul_sin_θ hU.eval_polarDivSinθ_mul_sin β θ
  have hW1θθ := eval_dθ_dθ_mul_sin_θ hU.eval_polarDivSinθ_mul_sin β θ
  have hW2 := hU.eval_swirlDivSinθ_mul_sin β θ
  have hW2θ := eval_dθ_mul_sin_θ hU.eval_swirlDivSinθ_mul_sin β θ
  have hW2θθ := eval_dθ_dθ_mul_sin_θ hU.eval_swirlDivSinθ_mul_sin β θ
  have hA : (originAngularLaplacian s U k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      1 / s ^ 2 * Real.cos β * ((angularLaplacianNumerator U k).eval β θ / Real.sin β) := by
    simp (disch := omega) only [originAngularLaplacian, eval_smul, eval_resize, eval_mul,
      eval_cosβ, Algebra.algebraMap_self, RingHom.id_apply]
    rw [eq_div_of_mul_eq hS (hU.eval_divSinβOfCos_angularLaplacianNumerator k β θ)]
    ring
  rw [inner_frame_eq_frameCoords hr hθ φ, field,
    frame_laplacian_axisymmetricField_compactifiedProfile hs hβ hθ
      (contDiff_profile U).contDiffAt, eval_add,
    eval_radialLaplacian s U β θ (by omega) (by omega), hA]
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, compactifiedSphericalLaplacian, profile,
      smul_eq_mul, deriv_cos_mul_eval_β, deriv_deriv_cos_mul_eval_β, deriv_const_mul_eval_θ,
      deriv_deriv_const_mul_eval_θ, deriv_sin_mul_const_mul_eval_θ]
    simp (disch := omega) only [angularLaplacianNumerator, Matrix.cons_val_zero, eval_sub,
      eval_add, eval_smul, eval_resize, eval_mul, eval_cosθ, eval_sinθ, Algebra.algebraMap_self,
      RingHom.id_apply]
    simp only [← hP, ← hPθ, ← hW1, ← hW1θ]
    field_simp
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      compactifiedSphericalLaplacian, profile, smul_eq_mul, deriv_cos_mul_eval_β,
      deriv_deriv_cos_mul_eval_β, deriv_const_mul_eval_θ, deriv_deriv_const_mul_eval_θ,
      deriv_sin_mul_const_mul_eval_θ]
    simp (disch := omega) only [angularLaplacianNumerator, Matrix.cons_val_one,
      Matrix.cons_val_zero, eval_add, eval_smul, eval_resize, eval_mul, eval_cosθ,
      eval_sinθ, Algebra.algebraMap_self, RingHom.id_apply]
    simp only [← hP, ← hW1, ← hW1θ, ← hW1θθ]
    field_simp
    linear_combination (polarDivSinθ U).eval β θ * Real.sin_sq_add_cos_sq θ
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      compactifiedSphericalLaplacian, profile, smul_eq_mul, deriv_cos_mul_eval_β,
      deriv_deriv_cos_mul_eval_β, deriv_const_mul_eval_θ, deriv_deriv_const_mul_eval_θ,
      deriv_sin_mul_const_mul_eval_θ]
    simp (disch := omega) only [angularLaplacianNumerator, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, eval_add, eval_smul, eval_resize, eval_mul,
      eval_cosθ, eval_sinθ, Algebra.algebraMap_self, RingHom.id_apply]
    simp only [← hW2, ← hW2θ, ← hW2θθ]
    field_simp
    linear_combination (swirlDivSinθ U).eval β θ * Real.sin_sq_add_cos_sq θ

/-- The frame matrix of the derivative of the field of tables with the values of a constant axial
field at `β = 0` and `β = π`. -/
theorem inner_frame_fderiv_field_origin (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hU : OriginSupported U)
    (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    ⟪frame θ φ i, fderiv ℝ (field s U) (point (s * Real.tan β) θ φ) (frame θ φ j)⟫ =
      (originGradient s U i j : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hS : Real.sin β ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).ne'
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  have hT : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hs' : s ≠ 0 := hs.ne'
  have hM := hU.one_le
  have hQ01 := eq_div_of_mul_eq hS (hU.eval_divSinβOfCos_radialDθ_sub β θ)
  have hQ02 := eq_div_of_mul_eq hS (hU.eval_divSinβOfCos_swirl β θ)
  have hQ11 := eq_div_of_mul_eq hS (hU.eval_divSinβOfCos_polarDθ_add β θ)
  have hQ21 := eq_div_of_mul_eq hS (hU.eval_divSinβOfCos_swirlDθ β θ)
  have hQ12 : (TrigPoly2.divSinθ (divSinβOfCos (U 2))).eval β θ =
      (U 2).eval β θ / Real.sin β / Real.sin θ := by
    rw [eval_divSinθ_eq_div _ (OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ) β
      hT, hQ02]
  have hQ22 : (TrigPoly2.divSinθ (divSinβOfCos (polarFluxNumerator U))).eval β θ =
      (polarFluxNumerator U).eval β θ / Real.sin β / Real.sin θ := by
    rw [eval_divSinθ_eq_div _ (OriginSupported.coeff_cos_θ_divSinβOfCos
      hU.coeff_cos_θ_polarFluxNumerator) β hT,
      eq_div_of_mul_eq hS (hU.eval_divSinβOfCos_polarFluxNumerator β θ)]
  have hF : (polarFluxNumerator U).eval β θ =
      Real.sin θ * (U 0).eval β θ + Real.cos θ * (U 1).eval β θ := by
    simp (disch := omega) only [polarFluxNumerator, eval_add, eval_resize, eval_mul, eval_sinθ,
      eval_cosθ]
  rw [field, frame_fderiv_axisymmetricField_compactifiedProfile hs hβ hθ
    (contDiff_profile U).contDiffAt i j]
  fin_cases i <;> fin_cases j <;>
    simp only [compactifiedGradientMatrix, originGradient, gradient, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, profile, deriv_cos_mul_eval_β,
      deriv_const_mul_eval_θ] <;>
    simp (disch := omega) only [eval_smul, eval_add, eval_sub, eval_resize, eval_mul,
      eval_sinβ, eval_cosβ, eval_cosθ, Algebra.algebraMap_self, RingHom.id_apply, hQ01, hQ02,
      hQ11, hQ12, hQ21, hQ22, hF] <;>
    field_simp <;>
    ring

end NavierStokes.SpectralProfile.CompactifiedTrig

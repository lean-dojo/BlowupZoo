/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Calculus

/-!
# Trigonometric tables of the compactified stationary operators

Let `U 0, U 1, U 2` be tables in `(β, θ)` of the radial, polar and azimuthal components of a
velocity in the compactified radius `β = arctan (r / s)`, the physical components being
`cos β · U k`, and `P` a table of a pressure with physical value `cos β · P`. Multiplied by
`sin β / cos² β`, the frame components of the self-similar drift, the convection, the vector
Laplacian and the pressure gradient are again tables, of explicit degrees:

* `drift U k`: `-(S c U_k + S² ∂_β U_k) / 2`, with `S = sin β`, `c = cos β`;
* `convection s A U k` (`A` transports `U`): `(S c / s) A_r (c ∂_β U_k - S U_k)` plus `c / s`
  times the angular and curvature terms, `cot θ` being absorbed by `swirlDivSinθ`;
* `radialLaplacian s U k`: `(-3 S c³ U_k + (2c⁴ - 2S²c²) ∂_β U_k + S c³ ∂_β² U_k) / s²`;
* `angularLaplacian s U k`: `(c / s²)` times the angular operators of the vector Laplacian
  applied to the quotients `radialDθDivSinβθ U`, `polarDivSinβθ U`, `swirlDivSinβθ U`;
* `pressureGradient s P k`: `(S c ∂_β P - S² P) / s`, `∂_θ P / s`, `0`;

and `residual s U P k` combines them into the stationary residual with the stored pressure.
`gradient s U i j` is the frame matrix `⟪e_i, (DU) e_j⟫` of the velocity derivative. The
quotients by `sin β` and `sin θ` exist when the tables avoid the corresponding modes
(`Supported`), and the tables are defined over any field of coefficients; the gradient tables
commute with ring homomorphisms (`map_gradient`), so rational data give rational gradient tables.
The values are written out by `eval_drift` and the other `eval_` lemmas; their identification
with the operators is in `CompactifiedTrigFrame`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {Mβ Mθ Kβ Kθ Nβ Nθ : ℕ} {R : Type} [Field R]

/-- The velocity tables avoid the modes divided by: no cosines in `β`, no sines in `θ` in the
radial table and no cosines in `θ` in the polar and azimuthal tables. -/
structure Supported (U : Fin 3 → TrigPoly2 Mβ Mθ R) : Prop where
  /-- Every velocity component has zero cosine coefficients in the compactified radial variable
  β. -/
  coeff_cos_β : ∀ c j k l, (U c).coeff 0 j k l = 0
  /-- The radial velocity table has no sine coefficients in θ. -/
  radial_coeff_sin_θ : ∀ i k l, (U 0).coeff i 1 k l = 0
  /-- The polar velocity table has no cosine coefficients in θ. -/
  polar_coeff_cos_θ : ∀ i k l, (U 1).coeff i 0 k l = 0
  /-- The azimuthal velocity table has no cosine coefficients in θ. -/
  swirl_coeff_cos_θ : ∀ i k l, (U 2).coeff i 0 k l = 0

/-! ### Quotient tables -/

/-- `U 2 / sin θ`. -/
def swirlDivSinθ (U : Fin 3 → TrigPoly2 Mβ Mθ R) : TrigPoly2 Mβ (Mθ - 1) R := divSinθ (U 2)

/-- `∂_θ U 0 / (sin β sin θ)`. -/
def radialDθDivSinβθ (U : Fin 3 → TrigPoly2 Mβ Mθ R) : TrigPoly2 (Mβ - 1) (Mθ - 1) R :=
  divSinθ (divSinβ (U 0)).dθ

/-- `U 1 / (sin β sin θ)`. -/
def polarDivSinβθ (U : Fin 3 → TrigPoly2 Mβ Mθ R) : TrigPoly2 (Mβ - 1) (Mθ - 1) R :=
  divSinθ (divSinβ (U 1))

/-- `U 2 / (sin β sin θ)`. -/
def swirlDivSinβθ (U : Fin 3 → TrigPoly2 Mβ Mθ R) : TrigPoly2 (Mβ - 1) (Mθ - 1) R :=
  divSinθ (divSinβ (U 2))

/-! ### The operator tables -/

/-- The weighted self-similar drift `-(u + x·∇u)/2` of frame component `k`. -/
def drift (U : Fin 3 → TrigPoly2 Mβ Mθ R) (k : Fin 3) : TrigPoly2 Nβ Nθ R :=
  (-(1 / 2) : R) • ((sinβ.mul (cosβ.mul (U k))).resize + (sinβ.mul (sinβ.mul (U k).dβ)).resize)

/-- The weighted convection `(a·∇)u` of the velocity `u` with tables `U` by the velocity `a` with
tables `A`, in frame components. -/
def convection (s : R) (A : Fin 3 → TrigPoly2 Kβ Kθ R) (U : Fin 3 → TrigPoly2 Mβ Mθ R) :
    Fin 3 → TrigPoly2 Nβ Nθ R :=
  ![(1 / s) • ((sinβ.mul (cosβ.mul ((A 0).mul (cosβ.mul (U 0).dβ - sinβ.mul (U 0))))).resize +
      (cosβ.mul ((A 1).mul (U 0).dθ - (A 1).mul (U 1) - (A 2).mul (U 2))).resize),
    (1 / s) • ((sinβ.mul (cosβ.mul ((A 0).mul (cosβ.mul (U 1).dβ - sinβ.mul (U 1))))).resize +
      (cosβ.mul ((A 1).mul (U 1).dθ + (A 1).mul (U 0))).resize -
      (cosβ.mul (cosθ.mul ((A 2).mul (swirlDivSinθ U)))).resize),
    (1 / s) • ((sinβ.mul (cosβ.mul ((A 0).mul (cosβ.mul (U 2).dβ - sinβ.mul (U 2))))).resize +
      (cosβ.mul ((A 1).mul (U 2).dθ + (A 2).mul (U 0))).resize +
      (cosβ.mul (cosθ.mul ((swirlDivSinθ A).mul (U 1)))).resize)]

/-- The weighted radial part of the vector Laplacian of frame component `k`. -/
def radialLaplacian (s : R) (U : Fin 3 → TrigPoly2 Mβ Mθ R) (k : Fin 3) : TrigPoly2 Nβ Nθ R :=
  (1 / s ^ 2) • ((-3 : R) • sinβ.mul (cosβ.mul (cosβ.mul (cosβ.mul (U k)))) +
    (2 : R) • cosβ.mul (cosβ.mul (cosβ.mul (cosβ.mul (U k).dβ))) -
    (2 : R) • sinβ.mul (sinβ.mul (cosβ.mul (cosβ.mul (U k).dβ))) +
    sinβ.mul (cosβ.mul (cosβ.mul (cosβ.mul (U k).dβ.dβ)))).resize

/-- The weighted angular part of the vector Laplacian, in frame components. -/
def angularLaplacian (s : R) (U : Fin 3 → TrigPoly2 Mβ Mθ R) : Fin 3 → TrigPoly2 Nβ Nθ R :=
  ![(1 / s ^ 2) • ((cosβ.mul ((2 : R) • cosθ.mul (radialDθDivSinβθ U) +
        sinθ.mul (radialDθDivSinβθ U).dθ - (4 : R) • cosθ.mul (polarDivSinβθ U) -
        (2 : R) • sinθ.mul (polarDivSinβθ U).dθ)).resize -
      (2 : R) • (cosβ.mul (divSinβ (U 0))).resize),
    (1 / s ^ 2) • ((cosβ.mul ((-2 : R) • sinθ.mul (polarDivSinβθ U) +
        (3 : R) • cosθ.mul (polarDivSinβθ U).dθ + sinθ.mul (polarDivSinβθ U).dθ.dθ)).resize +
      (2 : R) • (cosβ.mul (divSinβ (U 0)).dθ).resize),
    (1 / s ^ 2) • (cosβ.mul ((-2 : R) • sinθ.mul (swirlDivSinβθ U) +
      (3 : R) • cosθ.mul (swirlDivSinβθ U).dθ + sinθ.mul (swirlDivSinβθ U).dθ.dθ)).resize]

/-- The weighted gradient of the pressure with table `P`, in frame components. -/
def pressureGradient (s : R) (P : TrigPoly2 Mβ Mθ R) : Fin 3 → TrigPoly2 Nβ Nθ R :=
  ![(1 / s) • (sinβ.mul (cosβ.mul P.dβ) - sinβ.mul (sinβ.mul P)).resize,
    (1 / s) • P.dθ.resize, 0]

/-- The weighted stationary residual `-(u + x·∇u)/2 + (u·∇)u - Δu - ∇p` in frame components. -/
def residual (s : R) (U : Fin 3 → TrigPoly2 Mβ Mθ R) (P : TrigPoly2 Mβ Mθ R) (k : Fin 3) :
    TrigPoly2 Nβ Nθ R :=
  drift U k + convection s U U k - radialLaplacian s U k - angularLaplacian s U k -
    pressureGradient s P k

/-- The frame matrix `⟪e_i, (Du) e_j⟫` of the velocity derivative. -/
def gradient (s : R) (U : Fin 3 → TrigPoly2 Mβ Mθ R) : Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ R :=
  ![![(1 / s) • (cosβ.mul (cosβ.mul (cosβ.mul (U 0).dβ - sinβ.mul (U 0)))).resize,
      (1 / s) • (cosβ.mul (cosβ.mul ((divSinβ (U 0)).dθ - divSinβ (U 1)))).resize,
      -(1 / s) • (cosβ.mul (cosβ.mul (divSinβ (U 2)))).resize],
    ![(1 / s) • (cosβ.mul (cosβ.mul (cosβ.mul (U 1).dβ - sinβ.mul (U 1)))).resize,
      (1 / s) • (cosβ.mul (cosβ.mul ((divSinβ (U 1)).dθ + divSinβ (U 0)))).resize,
      -(1 / s) • (cosβ.mul (cosβ.mul (cosθ.mul (swirlDivSinβθ U)))).resize],
    ![(1 / s) • (cosβ.mul (cosβ.mul (cosβ.mul (U 2).dβ - sinβ.mul (U 2)))).resize,
      (1 / s) • (cosβ.mul (cosβ.mul (divSinβ (U 2)).dθ)).resize,
      (1 / s) • ((cosβ.mul (cosβ.mul (divSinβ (U 0)))).resize +
        (cosβ.mul (cosβ.mul (cosθ.mul (polarDivSinβθ U)))).resize)]]

/-! ### Quotient identities -/

section Quotients

variable [Algebra R ℝ] {U : Fin 3 → TrigPoly2 Mβ Mθ R}

namespace Supported

omit [Algebra R ℝ] in
/-- Dividing the radial table by `sin β` preserves the absence of sine modes in `θ`. -/
theorem divSinβ_radial_coeff_sin_θ (hU : Supported U) (i : Fin 2) (k : Fin (Mβ - 1 + 1))
    (l : Fin (Mθ + 1)) : (divSinβ (U 0)).coeff i 1 k l = 0 :=
  coeff_divSinβ_of_coeff_one (fun k l ↦ hU.radial_coeff_sin_θ 1 k l) i k l

omit [Algebra R ℝ] in
/-- The `θ` derivative of the radial quotient by `sin β` has no cosine modes in `θ`,
so it can be divided by `sin θ`. -/
theorem dθ_divSinβ_radial_coeff_cos_θ (hU : Supported U) (i : Fin 2) (k : Fin (Mβ - 1 + 1))
    (l : Fin (Mθ + 1)) : (divSinβ (U 0)).dθ.coeff i 0 k l = 0 :=
  coeff_dθ_zero_of_coeff_one hU.divSinβ_radial_coeff_sin_θ i k l

omit [Algebra R ℝ] in
/-- Dividing the polar table by `sin β` preserves the absence of cosine modes in `θ`. -/
theorem divSinβ_polar_coeff_cos_θ (hU : Supported U) (i : Fin 2) (k : Fin (Mβ - 1 + 1))
    (l : Fin (Mθ + 1)) : (divSinβ (U 1)).coeff i 0 k l = 0 :=
  coeff_divSinβ_of_coeff_one (fun k l ↦ hU.polar_coeff_cos_θ 1 k l) i k l

omit [Algebra R ℝ] in
/-- Dividing the swirl table by `sin β` preserves the absence of cosine modes in `θ`. -/
theorem divSinβ_swirl_coeff_cos_θ (hU : Supported U) (i : Fin 2) (k : Fin (Mβ - 1 + 1))
    (l : Fin (Mθ + 1)) : (divSinβ (U 2)).coeff i 0 k l = 0 :=
  coeff_divSinβ_of_coeff_one (fun k l ↦ hU.swirl_coeff_cos_θ 1 k l) i k l

/-- Multiplication by `sin β` recovers each supported velocity table from its quotient,
including at zeros of `sin β`. -/
theorem eval_divSinβ_mul_sin (hU : Supported U) (c : Fin 3) (β θ : ℝ) :
    (divSinβ (U c)).eval β θ * Real.sin β = (U c).eval β θ :=
  TrigPoly2.eval_divSinβ_mul_sin _ (hU.coeff_cos_β c) β θ

/-- Multiplication by `sin θ` recovers the supported swirl table from its angular quotient. -/
theorem eval_swirlDivSinθ_mul_sin (hU : Supported U) (β θ : ℝ) :
    (swirlDivSinθ U).eval β θ * Real.sin θ = (U 2).eval β θ :=
  TrigPoly2.eval_divSinθ_mul_sin _ hU.swirl_coeff_cos_θ β θ

/-- Multiplication by `sin θ` recovers the `θ` derivative of the radial quotient by `sin β`. -/
theorem eval_radialDθDivSinβθ_mul_sin (hU : Supported U) (β θ : ℝ) :
    (radialDθDivSinβθ U).eval β θ * Real.sin θ = (divSinβ (U 0)).dθ.eval β θ :=
  TrigPoly2.eval_divSinθ_mul_sin _ hU.dθ_divSinβ_radial_coeff_cos_θ β θ

/-- Multiplication by `sin θ` recovers the polar quotient by `sin β` from its double quotient. -/
theorem eval_polarDivSinβθ_mul_sin (hU : Supported U) (β θ : ℝ) :
    (polarDivSinβθ U).eval β θ * Real.sin θ = (divSinβ (U 1)).eval β θ :=
  TrigPoly2.eval_divSinθ_mul_sin _ hU.divSinβ_polar_coeff_cos_θ β θ

/-- Multiplication by `sin θ` recovers the swirl quotient by `sin β` from its double quotient. -/
theorem eval_swirlDivSinβθ_mul_sin (hU : Supported U) (β θ : ℝ) :
    (swirlDivSinβθ U).eval β θ * Real.sin θ = (divSinβ (U 2)).eval β θ :=
  TrigPoly2.eval_divSinθ_mul_sin _ hU.divSinβ_swirl_coeff_cos_θ β θ

end Supported

end Quotients

/-! ### Values -/

section Values

variable (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ)
  (P : TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ)

/-- The drift table evaluates to `-(sin β cos β U_k + sin² β ∂_β U_k) / 2` when the
output degrees contain these products. -/
theorem eval_drift (h₁ : Mβ + 2 ≤ Nβ) (h₂ : Mθ ≤ Nθ) (k : Fin 3) :
    (drift U k : TrigPoly2 Nβ Nθ ℝ).eval β θ = -(1 / 2) * (Real.sin β * Real.cos β *
      (U k).eval β θ + Real.sin β ^ 2 * (U k).dβ.eval β θ) := by
  simp (disch := omega) only [drift, eval_smul, eval_add, eval_resize, eval_mul, eval_sinβ,
    eval_cosβ, Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The radial convection table contains radial and polar transport, minus the polar and
swirl curvature products, with scale factor `1 / s`. -/
theorem eval_convection_zero (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) :
    (convection s A U 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s *
      (Real.sin β * Real.cos β * (A 0).eval β θ *
          (Real.cos β * (U 0).dβ.eval β θ - Real.sin β * (U 0).eval β θ) +
        Real.cos β * ((A 1).eval β θ * (U 0).dθ.eval β θ - (A 1).eval β θ * (U 1).eval β θ -
          (A 2).eval β θ * (U 2).eval β θ)) := by
  simp (disch := omega) only [convection, Matrix.cons_val_zero, eval_smul, eval_add, eval_sub,
    eval_resize, eval_mul, eval_sinβ, eval_cosβ, Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The polar convection table contains radial and polar transport, the radial curvature
product, and the swirl curvature term represented using its quotient by `sin θ`. -/
theorem eval_convection_one (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) :
    (convection s A U 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s *
      (Real.sin β * Real.cos β * (A 0).eval β θ *
          (Real.cos β * (U 1).dβ.eval β θ - Real.sin β * (U 1).eval β θ) +
        Real.cos β * ((A 1).eval β θ * (U 1).dθ.eval β θ + (A 1).eval β θ * (U 0).eval β θ -
          Real.cos θ * (A 2).eval β θ * (swirlDivSinθ U).eval β θ)) := by
  simp (disch := omega) only [convection, Matrix.cons_val_one, Matrix.cons_val_zero, eval_smul,
    eval_add, eval_sub, eval_resize, eval_mul, eval_sinβ, eval_cosβ, eval_cosθ,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The swirl convection table contains radial and polar transport and both curvature
products; the angular transport quotient belongs to the transporting field. -/
theorem eval_convection_two (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) :
    (convection s A U 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s *
      (Real.sin β * Real.cos β * (A 0).eval β θ *
          (Real.cos β * (U 2).dβ.eval β θ - Real.sin β * (U 2).eval β θ) +
        Real.cos β * ((A 1).eval β θ * (U 2).dθ.eval β θ + (A 2).eval β θ * (U 0).eval β θ +
          Real.cos θ * (swirlDivSinθ A).eval β θ * (U 1).eval β θ)) := by
  simp (disch := omega) only [convection, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, eval_smul, eval_add, eval_sub, eval_resize, eval_mul, eval_sinβ,
    eval_cosβ, eval_cosθ, Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The radial Laplacian table evaluates to its zeroth, first and second `β` derivative
terms with factor `1 / s²`, provided the output degrees contain them. -/
theorem eval_radialLaplacian (h₁ : Mβ + 4 ≤ Nβ) (h₂ : Mθ ≤ Nθ) (k : Fin 3) :
    (radialLaplacian s U k : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s ^ 2 *
      (-3 * Real.sin β * Real.cos β ^ 3 * (U k).eval β θ +
        (2 * Real.cos β ^ 4 - 2 * Real.sin β ^ 2 * Real.cos β ^ 2) * (U k).dβ.eval β θ +
        Real.sin β * Real.cos β ^ 3 * (U k).dβ.dβ.eval β θ) := by
  simp (disch := omega) only [radialLaplacian, eval_smul, eval_add, eval_sub, eval_resize,
    eval_mul, eval_sinβ, eval_cosβ, Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The radial angular-Laplacian table evaluates through the radial derivative quotient
and the polar quotient, together with the radial curvature correction. -/
theorem eval_angularLaplacian_zero (h₁ : Mβ + 1 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) :
    (angularLaplacian s U 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s ^ 2 * Real.cos β *
      (2 * Real.cos θ * (radialDθDivSinβθ U).eval β θ +
        Real.sin θ * (radialDθDivSinβθ U).dθ.eval β θ - 2 * (divSinβ (U 0)).eval β θ -
        4 * Real.cos θ * (polarDivSinβθ U).eval β θ -
        2 * Real.sin θ * (polarDivSinβθ U).dθ.eval β θ) := by
  simp (disch := omega) only [angularLaplacian, Matrix.cons_val_zero, eval_smul, eval_add,
    eval_sub, eval_resize, eval_mul, eval_cosβ, eval_sinθ, eval_cosθ, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

/-- The polar angular-Laplacian table evaluates through the polar double quotient and
its first two `θ` derivatives, plus the coupling to the radial component. -/
theorem eval_angularLaplacian_one (h₁ : Mβ + 1 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) :
    (angularLaplacian s U 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s ^ 2 * Real.cos β *
      (-2 * Real.sin θ * (polarDivSinβθ U).eval β θ +
        3 * Real.cos θ * (polarDivSinβθ U).dθ.eval β θ +
        Real.sin θ * (polarDivSinβθ U).dθ.dθ.eval β θ + 2 * (divSinβ (U 0)).dθ.eval β θ) := by
  simp (disch := omega) only [angularLaplacian, Matrix.cons_val_one, Matrix.cons_val_zero,
    eval_smul, eval_add, eval_resize, eval_mul, eval_cosβ, eval_sinθ, eval_cosθ,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The swirl angular-Laplacian table evaluates through the swirl double quotient and
its first two `θ` derivatives, with factor `cos β / s²`. -/
theorem eval_angularLaplacian_two (h₁ : Mβ + 1 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) :
    (angularLaplacian s U 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s ^ 2 * Real.cos β *
      (-2 * Real.sin θ * (swirlDivSinβθ U).eval β θ +
        3 * Real.cos θ * (swirlDivSinβθ U).dθ.eval β θ +
        Real.sin θ * (swirlDivSinβθ U).dθ.dθ.eval β θ) := by
  simp (disch := omega) only [angularLaplacian, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, eval_smul, eval_add, eval_resize, eval_mul, eval_cosβ, eval_sinθ,
    eval_cosθ, Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The radial pressure-gradient table evaluates to
`(sin β cos β ∂_β P - sin² β P) / s`. -/
theorem eval_pressureGradient_zero (h₁ : Mβ + 2 ≤ Nβ) (h₂ : Mθ ≤ Nθ) :
    (pressureGradient s P 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s *
      (Real.sin β * Real.cos β * P.dβ.eval β θ - Real.sin β ^ 2 * P.eval β θ) := by
  simp (disch := omega) only [pressureGradient, Matrix.cons_val_zero, eval_smul, eval_sub,
    eval_resize, eval_mul, eval_sinβ, eval_cosβ, Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The polar pressure-gradient table evaluates to `∂_θ P / s` when resizing preserves
the pressure table. -/
theorem eval_pressureGradient_one (h₂ : Mθ ≤ Nθ) (h₁ : Mβ ≤ Nβ) :
    (pressureGradient s P 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s * P.dθ.eval β θ := by
  simp only [pressureGradient, Matrix.cons_val_one, Matrix.cons_val_zero, eval_smul,
    eval_resize h₁ h₂, Algebra.algebraMap_self, RingHom.id_apply]

/-- The azimuthal pressure-gradient table vanishes, as the pressure is axisymmetric. -/
theorem eval_pressureGradient_two :
    (pressureGradient s P 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 0 := by
  simp [pressureGradient]

end Values

/-! ### Change of coefficients -/

section Map

variable {S : Type} [Field S] (f : R →+* S)

/-- Changing coefficients by a field homomorphism commutes with division of the polar
table by `sin β sin θ`. -/
theorem map_polarDivSinβθ (U : Fin 3 → TrigPoly2 Mβ Mθ R) :
    (polarDivSinβθ U).map f = polarDivSinβθ fun c ↦ (U c).map f := by
  simp [polarDivSinβθ]

/-- Changing coefficients by a field homomorphism commutes with division of the swirl
table by `sin β sin θ`. -/
theorem map_swirlDivSinβθ (U : Fin 3 → TrigPoly2 Mβ Mθ R) :
    (swirlDivSinβθ U).map f = swirlDivSinβθ fun c ↦ (U c).map f := by
  simp [swirlDivSinβθ]

/-- The gradient tables commute with ring homomorphisms of the coefficients. -/
theorem map_gradient (s : R) (U : Fin 3 → TrigPoly2 Mβ Mθ R) (i j : Fin 3) :
    (gradient s U i j : TrigPoly2 Nβ Nθ R).map f = gradient (f s) (fun c ↦ (U c).map f) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [gradient, map_polarDivSinβθ, map_swirlDivSinβθ]

end Map

end NavierStokes.SpectralProfile.CompactifiedTrig

/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointPhysicalTimeSolve.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ConcreteInverses
public import Euler.Torus.Endpoint.MixedConcreteOperator
public import Euler.Torus.Endpoint.MixedProjectionUniform
public import Euler.Torus.Endpoint.MixedSource
public import Euler.Torus.Endpoint.MixedTimeRecovery

/-!
# The label pressure at one time: from the integrated equation to (4.11)

For continuous curves of Hölder fields with `ℙ(K v) = c + ℙ ∫₀ᵗ Ω v - ℙ L` on `[0, T]`, `ℙ` the
Leray projection, a time derivative at `t` yields a pressure.
`TorusEuler.exists_endpointPhysicalPulledBackMomentumPressure`: if `K = Fᵀ F`, `Ω = Fᵀ (Mᵀ - M) F`,
`F' = M F` and `K`, `v`, `L` have derivatives at `t`, a periodic `q` satisfies
`K v' + ∇q = -L' - 2 Fᵀ M F v` at `t` and every label. `Euler.Torus.Endpoint.PhysicalMeanSolve`
applies it.

## Motivation

Where does the pressure of the mean equation come from? In Theorem 4.2 of the paper the label
pressure is obtained by differentiating the integrated equation (4.9) in time, which gives the
label momentum equation (4.11), `K ∂ₜv + ∇q = g - 𝒟 v`. This module proves that step at one time
of the closed interval `[0, T]`, for the coefficients of a parent. The mean equation (5.11) of
the expansion is derived from it.

## The idea

Let `G(t) = K(t) v(t) - ∫₀ᵗ Ω v + L(t) - c` be the left side of (4.9) minus its constant field.
The projected equation says that the Leray projection kills `G(t)` at every time of `[0, T]`.
The projection is bounded and linear, so it also kills the time derivative of `G`, which is
`∂ₜK v + K ∂ₜv - Ω v + ∂ₜL`; at the two ends of the interval the derivative is one-sided. A
continuous field on the torus that the Leray projection kills is the gradient of a periodic
function of mean zero. This gives a pressure `q` with `∇q = -∂ₜG`. For a parent, `K = Fᵀ F` and
`Ω = Fᵀ (Mᵀ - M) F` with `∂ₜF = M F`, so `∂ₜK - Ω = 2 Fᵀ M F`, the second identity of (4.2), and
the equation for `q` becomes `K ∂ₜv + ∇q = -∂ₜL - 2 Fᵀ M F v`. With `L = -∫₀ᵗ Fᵀ f` for a force
`f` this is (4.11).

## Main results

* **definition** `TorusEuler.endpointPhysicalIntegratedResidual`: the curve `G` above, with
  values in the continuous fields on the torus.
* **definition** `TorusEuler.endpointPhysicalMomentumResidual`: the field
  `dK v + K dv - Ω v + dL`, the time derivative of `G` when `dK`, `dv` and `dL` are the
  derivatives of `K`, `v` and `L`.
* **lemma** `TorusEuler.hasDerivWithinAt_endpointPhysicalIntegratedResidual`: if `K`, `v` and `L`
  have derivatives at a time `t` of `[0, T]`, within `[0, T]`, and `Ω` and `v` are continuous on
  `[0, T]`, then `G` has the derivative above at `t`.
* **lemma** `TorusEuler.exists_endpointPhysicalMomentumPressure_of_derivatives`: for continuous
  curves `K`, `Ω`, `L` of Hölder fields and a continuous curve `v` of divergence-free Hölder
  fields with `ℙ(K v) = c + ℙ ∫₀ᵗ Ω v - ℙ L` on `[0, T]`, `T > 0`, and with derivatives of `K`,
  `v` and `L` at `t`, there is a periodic `q` with integral zero over the centered cube and
  `∇q = -∂ₜG(t)` at every point.
* **all** `TorusEuler.exists_endpointPhysicalPulledBackMomentumPressure`: if moreover
  `K = Fᵀ F` on `[0, T]`, `Ω(t) = Fᵀ (Mᵀ - M) F` and `∂ₜF = M F` at `t`, then
  `K ∂ₜv + ∇q = -∂ₜL - 2 Fᵀ M F v` at `t`, at every label.

## Relations

The module uses `TorusEuler.contDiffOn_endpointIntegratedPressureResidual`
(`Euler.Torus.Endpoint.TimeRegularity`) for the fact that the projection kills `G`,
`TorusEuler.exists_endpointMomentumPressure_of_projection_eq_zero`
(`Euler.Torus.Endpoint.PressureRecovery`) for the pressure, and
`TorusEuler.hasDerivWithinAt_kineticForm` (`Euler.Torus.Endpoint.Kinetic`) for the derivative
of `K`. `TorusEuler.exists_endpointPhysicalMeanFromJointVelocity` in
`Euler.Torus.Endpoint.PhysicalMeanSolve` applies
`exists_endpointPhysicalPulledBackMomentumPressure` at every time of `[0, T]` and turns (4.11)
into the mean equation.

## What stays open

The projected integrated equation, the continuity of the four curves and their derivatives at
the time `t` are hypotheses; `Euler.Torus.Endpoint.PhysicalMeanSolve` supplies them from the
smooth label velocity. The projection onto divergence-free Hölder fields is a parameter `P` that
must agree with the Leray projection of `L²`; the instance is
`TorusEuler.endpointStrongSpatialProjection`. The pressure is produced at one time, with no
statement about its dependence on time: its smoothness in time and space is proved in
`Euler.Torus.Endpoint.PhysicalMeanSolve` from the smoothness of its gradient.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "C½" => HalfHolder A Vec3
local notation "S" => endpointHalfHolderSolenoidal
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "TimeMeasure(" T ")" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Path(" T ")" => Lp Vec3 2 (TimeMeasure(T))
local notation "Mixed(" T ")" => HalfHolder A (Path(T))
local notation "MixedCoefficient(" T ")" => HalfHolder A (Path(T) →L[ℝ] Path(T))
local notation "Coefficient" => (Vec3 →L[ℝ] Vec3)
local notation "Slab(" T ")" => (Set.prod (Icc (0 : ℝ) T) (univ : Set A))

/-- The norm of the divergence-free subspace of the half-Hölder fields, as a normed group. -/
local instance physicalTimeSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- The divergence-free subspace of the half-Hölder fields, as a real normed space. -/
local instance physicalTimeSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

section Pressure

open ContinuousLinearMap

local notation "TimeSlab(" T ")" => Icc (0 : ℝ) T

/-- The residual of the integrated physical equation after the solenoidal constant
has been removed, as a time curve of continuous periodic fields.

It is `G(t) = K(t) g(t) - ∫₀ᵗ Ω g + L(t) - c`, the left side of (4.9) of the paper minus the
constant field `c`, for coefficient curves `K`, `Ω`, a source `L` and a curve `g` of
divergence-free Hölder fields. When `g` solves the projected equation, `G(t)` is a gradient at
every time, and the pressure of the momentum equation is read from its time derivative. -/
def endpointPhysicalIntegratedResidual
    (K Ω : ℝ → K½) (L : ℝ → C½) (g : ℝ → S) (c : S) : ℝ → C(A, Vec3) :=
  fun t => endpointHalfHolderToContinuous
    ((K t).coefficientMul (g t : C½) -
      endpointPrimitive (fun r => (Ω r).coefficientMul (g r : C½)) t + L t - (c : C½))

/-- The differentiated physical residual whose negative is the momentum pressure gradient.

It is the continuous field `dK g + K dg - Ω g + dL`, built from the values `K`, `Ω`, `g` at one
time and from candidates `dK`, `dg`, `dL` for the time derivatives of `K`, `g` and the source.
It is the time derivative of `endpointPhysicalIntegratedResidual`: the primitive of `Ω g`
contributes `Ω g`, and the constant field drops out. -/
def endpointPhysicalMomentumResidual
    (K Ω : K½) (g : S) (dK : K½) (dg : S) (dL : C½) : C(A, Vec3) :=
  endpointHalfHolderToContinuous
    (dK.coefficientMul (g : C½) + K.coefficientMul (dg : C½) -
      Ω.coefficientMul (g : C½) + dL)

/-- Differentiation on the closed slab retains the exact instantaneous integrand
from the primitive, including the one-sided derivatives at both endpoints.

Let `t` be a time of `[0, T]`. If `K`, `g` and `L` have the derivatives `dK`, `dg` and `dL` at
`t` within `[0, T]`, and `Ω` and `g` are continuous on `[0, T]`, then the residual
`endpointPhysicalIntegratedResidual K Ω L g c` has at `t`, within `[0, T]`, the derivative
`endpointPhysicalMomentumResidual (K t) (Ω t) (g t) dK dg dL`, as a curve of continuous fields
with the supremum norm. The next theorem reads the pressure from this derivative. The proof is
the product rule for `K g` and the fundamental theorem of calculus for the primitive. -/
theorem hasDerivWithinAt_endpointPhysicalIntegratedResidual
    {T t : ℝ} (ht : t ∈ TimeSlab(T)) (c : S)
    {K Ω : ℝ → K½} {L : ℝ → C½} {g : ℝ → S}
    {dK : K½} {dg : S} {dL : C½}
    (hK : HasDerivWithinAt K dK TimeSlab(T) t)
    (hg : HasDerivWithinAt g dg TimeSlab(T) t)
    (hL : HasDerivWithinAt L dL TimeSlab(T) t)
    (hΩ : ContinuousOn Ω TimeSlab(T)) (hgc : ContinuousOn g TimeSlab(T)) :
    HasDerivWithinAt (endpointPhysicalIntegratedResidual K Ω L g c)
      (endpointPhysicalMomentumResidual (K t) (Ω t) (g t) dK dg dL) TimeSlab(T) t := by
  let B : K½ →L[ℝ] (C½ →L[ℝ] C½) := HalfHolder.coefficientMulL
  have hB : HasFDerivAt (⇑B) B (K t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := K½) (F := C½ →L[ℝ] C½) B
  have hKg : HasDerivWithinAt (fun r => (K r).coefficientMul) dK.coefficientMul TimeSlab(T) t := by
    change HasDerivWithinAt ((⇑B) ∘ K) (B dK) TimeSlab(T) t
    exact HasFDerivAt.comp_hasDerivWithinAt (E := C½ →L[ℝ] C½) (F := K½) t hB hK
  have hgv : HasDerivWithinAt (fun r => (g r : C½)) (dg : C½) TimeSlab(T) t :=
    endpointHalfHolderSolenoidal.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t hg
  have hΩg : ContinuousOn (fun r => (Ω r).coefficientMul (g r : C½)) TimeSlab(T) :=
    (B.continuous.comp_continuousOn hΩ).clm_apply
      (endpointHalfHolderSolenoidal.subtypeL.continuous.comp_continuousOn hgc)
  have hJ := hasDerivWithinAt_endpointPrimitive_of_continuousOn hΩg ht
  have hR := (((hKg.clm_apply hgv).sub hJ).add hL).sub_const (c : C½)
  exact endpointHalfHolderToContinuous.hasFDerivAt.comp_hasDerivWithinAt t hR

/-- The projected physical equation gives a periodic mean-zero momentum pressure
from any supplied slab derivatives of the three factor curves.

Let `T > 0` and `t` in `[0, T]`. Let `P` be a bounded projection of the Hölder fields onto the
divergence-free ones that agrees with the Leray projection of `L²`. Let `K`, `Ω`, `L` be
continuous curves of Hölder fields and `g` a continuous curve of divergence-free Hölder fields
on `[0, T]` with `P (K g) = c + P ∫₀ᵗ Ω g - P L` on `[0, T]`, and let `K`, `g`, `L` have the
derivatives `dK`, `dg`, `dL` at `t` within `[0, T]`. Then the residual `G` has the derivative
`dG = dK g + K dg - Ω g + dL` at `t`, and there is a periodic function `q` on `ℝ³` with
integral zero over the centered cube whose gradient at every `x` is `-dG` at the class of `x`;
so the time derivative of `G` at each point is `-∇q`. This `q` is the pressure `-∂ₜφ` in the
proof of Theorem 4.2 of the paper. The proof notes that the projection kills `G` on `[0, T]`,
hence its derivative, and applies `exists_endpointMomentumPressure_of_projection_eq_zero`. -/
theorem exists_endpointPhysicalMomentumPressure_of_derivatives
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ TimeSlab(T))
    (P : C½ →L[ℝ] S) (c : S)
    (hP : ∀ f, endpointWeakSpatialProjection (endpointHalfHolderToL2 f) =
      endpointSolenoidalEmbedding (P f))
    {K Ω : ℝ → K½} {L : ℝ → C½} {g : ℝ → S}
    (hK : ContinuousOn K TimeSlab(T)) (hΩ : ContinuousOn Ω TimeSlab(T))
    (hL : ContinuousOn L TimeSlab(T)) (hg : ContinuousOn g TimeSlab(T))
    (hEq : ∀ r ∈ TimeSlab(T), P ((K r).coefficientMul (g r : C½)) =
      c + P (endpointPrimitive (fun s => (Ω s).coefficientMul (g s : C½)) r) - P (L r))
    {dK : K½} {dg : S} {dL : C½}
    (hdK : HasDerivWithinAt K dK TimeSlab(T) t)
    (hdg : HasDerivWithinAt g dg TimeSlab(T) t)
    (hdL : HasDerivWithinAt L dL TimeSlab(T) t) :
    let G := endpointPhysicalIntegratedResidual K Ω L g c
    let dG := endpointPhysicalMomentumResidual (K t) (Ω t) (g t) dK dg dL
    HasDerivWithinAt G dG TimeSlab(T) t ∧
      ∃ q : Vec3 → ℝ, SpatiallyPeriodic q ∧ (∫ x in centeredCell, q x) = 0 ∧
        (∀ x, HasGradientAt q (-(dG (toUnitTorus x))) x) ∧
        ∀ x, HasDerivWithinAt (fun r => G r (toUnitTorus x)) (-(gradient q x)) TimeSlab(T) t := by
  intro G dG
  have h := contDiffOn_endpointIntegratedPressureResidual (n := 0) hT P c hP
    (contDiffOn_zero.mpr hK) (contDiffOn_zero.mpr hΩ)
    (contDiffOn_zero.mpr hL) (contDiffOn_zero.mpr hg) hEq
  have hD : HasDerivWithinAt G dG TimeSlab(T) t :=
    hasDerivWithinAt_endpointPhysicalIntegratedResidual ht c hdK hdg hdL hΩ hg
  exact ⟨hD, exists_endpointMomentumPressure_of_projection_eq_zero hT ht hD h.2⟩

set_option maxHeartbeats 1000000 in
/-- The exact kinetic and vorticity coefficients turn the differentiated residual
into the pulled-back momentum equation at every label. The source can be any
time curve with a prescribed derivative at the time in question.

Under the hypotheses of `exists_endpointPhysicalMomentumPressure_of_derivatives`, let `F` and
`M` be fields on `[0, T] × 𝕋³` with `K = Fᵀ F` on `[0, T]`, `Ω(t) = Fᵀ (Mᵀ - M) F` and
`∂ₜF = M F` at the time `t`. Then there is a periodic `q` with integral zero over the centered
cube, with the gradient of the previous theorem, such that at every point
`K dg + ∇q = -dL - 2 Fᵀ M F g`. For `dL = -Fᵀ f` this is the label momentum equation (4.11) of
the paper for the velocity `g`, whose right side is `(DₐX)ᵀ f - 𝒟 g` with `𝒟 = 2 (DₐX)ᵀ ∂ₜDₐX`.
`exists_endpointPhysicalMeanFromJointVelocity` uses it at every time to obtain the pressure of
the mean equation. The proof evaluates the gradient identity at a label and replaces the
derivative of `K` by `Ω + 2 Fᵀ M F` (`hasDerivWithinAt_kineticForm`). -/
theorem exists_endpointPhysicalPulledBackMomentumPressure
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ TimeSlab(T))
    (P : C½ →L[ℝ] S) (c : S)
    (hP : ∀ f, endpointWeakSpatialProjection (endpointHalfHolderToL2 f) =
      endpointSolenoidalEmbedding (P f))
    {K Ω : ℝ → K½} {L : ℝ → C½} {g : ℝ → S}
    (hK : ContinuousOn K TimeSlab(T)) (hΩ : ContinuousOn Ω TimeSlab(T))
    (hL : ContinuousOn L TimeSlab(T)) (hg : ContinuousOn g TimeSlab(T))
    (hEq : ∀ r ∈ TimeSlab(T), P ((K r).coefficientMul (g r : C½)) =
      c + P (endpointPrimitive (fun s => (Ω s).coefficientMul (g s : C½)) r) - P (L r))
    {dK : K½} {dg : S} {dL : C½}
    (hdK : HasDerivWithinAt K dK TimeSlab(T) t)
    (hdg : HasDerivWithinAt g dg TimeSlab(T) t)
    (hdL : HasDerivWithinAt L dL TimeSlab(T) t)
    (F M : ℝ × A → Vec3 →L[ℝ] Vec3)
    (hKeval : ∀ r ∈ TimeSlab(T), ∀ a, HalfHolder.eval a (K r) = kineticForm (F (r, a)))
    (hΩeval : ∀ a, HalfHolder.eval a (Ω t) = vorticityForm (F (t, a)) (M (t, a)))
    (hF : ∀ a, HasDerivWithinAt (fun r => F (r, a))
      ((M (t, a)).comp (F (t, a))) TimeSlab(T) t) :
    ∃ q : Vec3 → ℝ, SpatiallyPeriodic q ∧ (∫ x in centeredCell, q x) = 0 ∧
      (∀ x, HasGradientAt q (-(endpointPhysicalMomentumResidual (K t) (Ω t) (g t) dK dg dL
        (toUnitTorus x))) x) ∧
      ∀ x, let a := toUnitTorus x
        kineticForm (F (t, a)) (HalfHolder.eval a (dg : C½)) + gradient q x =
          -HalfHolder.eval a dL -
            (2 : ℝ) • (F (t, a)).adjoint (M (t, a) (F (t, a) (HalfHolder.eval a (g t : C½)))) := by
  obtain ⟨_, q, hqper, hqmean, hqgrad, _⟩ := exists_endpointPhysicalMomentumPressure_of_derivatives
    hT ht P c hP hK hΩ hL hg hEq hdK hdg hdL
  refine ⟨q, hqper, hqmean, hqgrad, fun x => ?_⟩
  intro a
  have hEval : HasDerivWithinAt (fun r => HalfHolder.eval a (K r)) (HalfHolder.eval a dK) TimeSlab(T) t :=
    (HalfHolder.eval a).hasFDerivAt.comp_hasDerivWithinAt t hdK
  have hD := hEval.congr (fun r hr => (hKeval r hr a).symm) (hKeval t ht a).symm
  have hu := uniqueDiffOn_Icc hT t ht
  have hExact := (hD.derivWithin hu).symm.trans
    ((hasDerivWithinAt_kineticForm (hF a)).derivWithin hu)
  rw [(hqgrad x).gradient]
  change _ + -(HalfHolder.eval a (dK.coefficientMul (g t : C½) +
    (K t).coefficientMul (dg : C½) - (Ω t).coefficientMul (g t : C½) + dL)) = _
  simp only [map_add, map_sub, HalfHolder.eval_coefficientMul, hKeval t ht a, hΩeval a,
    hExact, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
  abel


end Pressure

end

end TorusEuler

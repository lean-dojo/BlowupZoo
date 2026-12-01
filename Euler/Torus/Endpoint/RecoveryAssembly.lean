/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointRecoveryAssembly.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.CoefficientCompatibility
public import Euler.Torus.Endpoint.WeakInstantaneous

/-!
# The continuous representative of the weak solution, with both end conditions

On the torus, a weak solution `v` of the projected endpoint problem is represented by a continuous
curve `g` of divergence-free Hölder fields whose primitive vanishes at `0` and `T`.
`TorusEuler.exists_endpointTorusContinuousRepresentative` proves it when `K t` is elliptic,
`S t f = P (K t f)` has inverses continuous in `t` and bounded by `M`, and the weak equation holds
at almost every time. It applies the abstract recovery of `Euler.Torus.Endpoint.RecoverTime`, and
`Euler.Torus.Endpoint.MixedTimeRecovery` uses it for the solution of the projected problem.

## Motivation

The weak solution of the projected endpoint problem is a function in `L²` of time and label,
with time integral zero at almost every label and divergence zero at almost every time. Has it
a representative that is a continuous curve of divergence-free Hölder fields, and does the
displacement of that curve vanish at the final time? This module answers yes, on the torus,
given the equation (A.9) at almost every time and the inverses at fixed times. It is the last
paragraph of the proof of Theorem A.1 of the paper (Appendix A.2) before the pressure: the
continuous representative has the same time mean zero, so `z = J v` satisfies both end
conditions.

## The idea

Take the abstract recovery of `Euler.Torus.Endpoint.RecoverTime` with the strong space of
divergence-free Hölder fields and the weak space of divergence-free fields of `L²`. The strong
operator is `S(t) u = ℙ(K(t) u)`. The weak operator is the same formula in `L²`. It agrees with
`S(t)` on Hölder fields because the two projections agree, and it is injective because `K(t)`
is elliptic (the Lax-Milgram theorem). The spatial slices of the weak solution are
divergence-free on one set of times of full measure, so the weak equation can be read as an
equation between divergence-free fields. The recovery then gives a continuous curve `g` that
solves the equation at every time and represents the weak solution. The time integral of a
continuous representative equals the time integral of the function of time and label, which is
zero. So the primitive of `g` vanishes at `T`, as well as at `0`.

## Main results

* **lemma** `TorusEuler.exists_endpointTorusContinuousRepresentative`: let `T > 0` and let `v`
  be in `endpointTorusSpace T`. Let `K` be a curve of Hölder coefficients with
  `κ ‖z‖² ≤ ⟪K(t) z, z⟫`, `κ > 0`, let `S t` be continuous linear equivalences of the
  divergence-free Hölder fields with `S t f = P (K t f)`, whose inverses are continuous in `t`
  and bounded by `M`, and let `JΩ` and `L` be continuous bounded curves of Hölder fields. If at
  almost every time the Leray projection of `K t` times the slice of `v` is the image of
  `c + P (JΩ t) - P (L t)`, then there is a continuous curve `g` of divergence-free Hölder
  fields with `S t (g t) = c + P (JΩ t) - P (L t)` on `[0, T]`, equal to the slice of `v` at
  almost every time, with `‖g t‖ ≤ M * (‖c‖ + ‖P‖ * (CJ + CL))`, whose primitive vanishes at
  `0` and at `T` and has the derivative `g t` on `[0, T]`.
* **lemma** `TorusEuler.endpointRecoveredPrimitive_of_joint`: a continuous curve of
  divergence-free Hölder fields that represents an element of `endpointTorusSpace T` has a
  primitive that vanishes at `0` and at `T`.
* **lemma** `TorusEuler.intervalIntegral_endpointSpatial_of_ae`: a continuous curve in `L²` of
  the torus that equals the slices of `v` at almost every time has the time integral of `v`.

## Relations

The module uses `TorusEuler.exists_endpointContinuousRepresentative` and
`TorusEuler.endpointRecoveredPrimitive_hasDerivWithinAt_and_zero_endpoints`
(`Euler.Torus.Endpoint.RecoverTime`), the agreement of the projected products
`TorusEuler.endpointCompressedCoefficient_compat` and the weak inverse
`TorusEuler.endpointWeakCoefficientEquiv` (`Euler.Torus.Endpoint.CoefficientCompatibility`),
the slices `TorusEuler.ae_endpointSpatialSlice_solenoidal`
(`Euler.Torus.Endpoint.SpaceCompatibility`) and
`TorusEuler.integral_inner_endpointSpatialSlice` (`Euler.Torus.Endpoint.WeakInstantaneous`), and
the space `TorusEuler.endpointTorusSpace` (`Euler.Torus.Endpoint.Space`).
`TorusEuler.exists_endpointMixedTimeRecovery` in `Euler.Torus.Endpoint.MixedTimeRecovery`
applies `exists_endpointTorusContinuousRepresentative` to the solution of the projected problem
in the space of Hölder fields with values in paths.

## What stays open

The inverses `S(t)⁻¹` with their bound and continuity in time, and the weak equation at almost
every time, are hypotheses. The first come from the freezing inverse at a fixed time
(`Euler.Torus.Endpoint.ConcreteInverses`), the second from
`TorusEuler.endpointWeakResidualProjected_eq_mean` through
`Euler.Torus.Endpoint.MixedTimeRecovery`. The module gives continuity in time only; higher
regularity in time is `Euler.Torus.Endpoint.TimeRegularity`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "timeMeasure" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "C½" => HalfHolder (UnitAddTorus (Fin 3)) Vec3
local notation "K½" => HalfHolder (UnitAddTorus (Fin 3)) (Vec3 →L[ℝ] Vec3)
local notation "X" => endpointHalfHolderSolenoidal
local notation "H" => Lp Vec3 2 unitTorusMeasure
local notation "Y" => endpointSpatialSolenoidal

/-- The half-Hölder fields on the torus, as a normed group. -/
local instance : NormedAddCommGroup C½ := inferInstance
/-- The divergence-free half-Hölder fields, as a normed group. -/
local instance : NormedAddCommGroup X := inferInstance
/-- The half-Hölder fields on the torus, as a real normed space. -/
local instance : NormedSpace ℝ C½ := inferInstance
/-- The divergence-free half-Hölder fields, as a real normed space. -/
local instance : NormedSpace ℝ X := inferInstance

/-- A continuous spatial representative of a joint weak path has the same
time integral as the original path.

Let `T ≥ 0`, let `v` be in `L²` of time and label, and let `g` be a continuous curve on
`[0, T]` in `L²` of the torus that equals the spatial slice of `v` at almost every time. Then
`∫₀ᵀ g` is the time integral of `v`, as an element of `L²` of the torus. The end condition at
`T` of the recovered velocity is read from this. The proof tests both sides against a field of
`L²` and exchanges the integrals in time and in space. -/
theorem intervalIntegral_endpointSpatial_of_ae {T : ℝ} (hT : 0 ≤ T)
    (v : EndpointTorusL2 T) {g : ℝ → H} (hg : ContinuousOn g (Icc 0 T))
    (hae : g =ᵐ[timeMeasure T] endpointSpatialSlice v) :
    (∫ t in (0 : ℝ)..T, g t) = endpointTorusTimeIntegral hT v := by
  have hgi : Integrable g (timeMeasure T) := (hg.intervalIntegrable_of_Icc hT).1
  apply ext_inner_right ℝ
  intro y
  calc
    ⟪∫ t in (0 : ℝ)..T, g t, y⟫_ℝ = ∫ t, ⟪g t, y⟫_ℝ ∂timeMeasure T := by
      rw [intervalIntegral.integral_of_le hT, real_inner_comm, ← integral_inner (𝕜 := ℝ) hgi]
      exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
    _ = ∫ t, ⟪endpointSpatialSlice v t, y⟫_ℝ ∂timeMeasure T :=
      integral_congr_ae (hae.mono fun t ht => congrArg (fun x : H => ⟪x, y⟫_ℝ) ht)
    _ = _ := integral_inner_endpointSpatialSlice hT v y

/-- The recovered projected path inherits the zero terminal time integral
from the weak product constraint.

Let `T ≥ 0`, let `v` be in `endpointTorusSpace T`, the fields of `L²` of time and label with
time integral zero at almost every label and divergence zero at almost every time, and let `g`
be a continuous curve on `[0, T]` of divergence-free Hölder fields whose class in `L²` is the
slice of `v` at almost every time. Then the primitive `z(t) = ∫₀ᵗ g` satisfies `z 0 = 0` and
`z T = 0`, and has the derivative `g t` at every time of `[0, T]`, within `[0, T]`. These are
the two end conditions `z(0) = z(T) = 0` of (4.9) of the paper for the recovered velocity. The
proof computes `∫₀ᵀ g` by `intervalIntegral_endpointSpatial_of_ae` and applies
`endpointRecoveredPrimitive_hasDerivWithinAt_and_zero_endpoints`. -/
theorem endpointRecoveredPrimitive_of_joint {T : ℝ} (hT : 0 ≤ T)
    (v : endpointTorusSpace T) {g : ℝ → X} (hg : ContinuousOn g (Icc 0 T))
    (hae : (fun t => endpointHalfHolderToL2 ((g t : X) : C½))
      =ᵐ[timeMeasure T] endpointSpatialSlice (v : EndpointTorusL2 T)) :
    endpointPrimitive g 0 = 0 ∧ endpointPrimitive g T = 0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (endpointPrimitive g) (g t) (Icc 0 T) t := by
  let _ : CompleteSpace X := isClosed_endpointHalfHolderSolenoidal.completeSpace_coe
  let _ : CompleteSpace Y := isClosed_endpointSpatialSolenoidal.completeSpace_coe
  let P : X →L[ℝ] Y := endpointSolenoidalEmbedding
  have htime : endpointTorusTimeIntegral hT (v : EndpointTorusL2 T) = 0 :=
    (endpointTimeIntegral_eq_zero_iff hT _).mpr
      ((mem_endpointTorusSpace_iff_slices T _).mp v.property).1
  have hmean : (∫ t in (0 : ℝ)..T, P (g t)) = 0 := by
    apply Subtype.ext
    have hc := P.continuous.comp_continuousOn hg
    change endpointSpatialSolenoidal.subtypeL (∫ t in (0 : ℝ)..T, P (g t)) = 0
    calc
      _ = ∫ t in (0 : ℝ)..T, endpointHalfHolderToL2 ((g t : X) : C½) :=
        (endpointSpatialSolenoidal.subtypeL.intervalIntegral_comp_comm
          (hc.intervalIntegrable_of_Icc hT)).symm
      _ = _ := (intervalIntegral_endpointSpatial_of_ae hT _
        ((endpointSpatialSolenoidal.subtypeL.comp P).continuous.comp_continuousOn hg) hae).trans htime
  exact endpointRecoveredPrimitive_hasDerivWithinAt_and_zero_endpoints hT P
    endpointSolenoidalEmbedding_injective hg (ae_eq_refl _) hmean

set_option maxHeartbeats 1000000 in
/-- A product weak solution with a compatible instantaneous right side has a
continuous half-Hölder representative and an endpoint primitive. The assumptions
on the strong fixed-time inverses and the compatible right side are the outputs
of the spatial solve and the mixed-space representation, respectively.

Let `T > 0` and let `v` be in `endpointTorusSpace T`. Let `P` be a bounded projection of the
Hölder fields onto the divergence-free ones that agrees with the Leray projection of `L²`. Let
`K` be a curve of Hölder coefficients with `κ ‖z‖² ≤ ⟪K(t) z, z⟫` at every label, `κ > 0`. For
`t` in `[0, T]` let `S t` be a continuous linear equivalence of the divergence-free Hölder
fields with `S t f = P (K t f)`, with inverses that are continuous in `t` in operator norm and
bounded by `M`. Let `c` be a divergence-free Hölder field and `JΩ`, `L` continuous curves of
Hölder fields on `[0, T]`, bounded by `CJ` and `CL`. Assume that at almost every time the Leray
projection in `L²` of `K t` times the slice of `v` is the class of `c + P (JΩ t) - P (L t)`,
which is (A.9) of the paper. Then there is a curve `g` of divergence-free Hölder fields,
continuous on `[0, T]`, with `S t (g t) = c + P (JΩ t) - P (L t)` at every time, whose class in
`L²` is the slice of `v` at almost every time, with `‖g t‖ ≤ M * (‖c‖ + ‖P‖ * (CJ + CL))`, and
whose primitive vanishes at `0` and at `T` and has the derivative `g t` on `[0, T]`.
`exists_endpointMixedTimeRecovery` applies it to the solution of the projected problem. The
proof restricts the slices of `v` to divergence-free fields on a set of times of full measure,
checks that the weak operator `ℙ(K(t) ·)` is injective and agrees with `S t` on Hölder fields,
and applies `exists_endpointContinuousRepresentative` and
`endpointRecoveredPrimitive_of_joint`. -/
theorem exists_endpointTorusContinuousRepresentative {T κ : ℝ} (hT : 0 < T)
    (v : endpointTorusSpace T) (P : C½ →L[ℝ] X)
    (hP : ∀ f, endpointWeakSpatialProjection (endpointHalfHolderToL2 f) =
      endpointSolenoidalEmbedding (P f))
    (K : ℝ → K½)
    (hκ : 0 < κ)
    (helliptic : ∀ t ∈ Icc 0 T, ∀ a (z : Vec3), κ * ‖z‖ ^ 2 ≤ ⟪HalfHolder.eval a (K t) z, z⟫_ℝ)
    (S : ℝ → X ≃L[ℝ] X)
    (hS : ∀ t ∈ Icc 0 T, ∀ f : X, S t f = P ((K t).coefficientMul (f : C½)))
    (hInv : ContinuousOn (fun t => ((S t).symm : X →L[ℝ] X)) (Icc 0 T))
    (c : X) {JΩ L : ℝ → C½} {M CJ CL : ℝ}
    (hJ : ContinuousOn JΩ (Icc 0 T)) (hL : ContinuousOn L (Icc 0 T))
    (hM : 0 ≤ M) (hBound : ∀ t ∈ Icc 0 T, ‖((S t).symm : X →L[ℝ] X)‖ ≤ M)
    (hJBound : ∀ t ∈ Icc 0 T, ‖JΩ t‖ ≤ CJ) (hLBound : ∀ t ∈ Icc 0 T, ‖L t‖ ≤ CL)
    (hWeak : ∀ᵐ t ∂timeMeasure T,
      endpointWeakSpatialProjection (endpointWeakCoefficient (K t)
        (endpointSpatialSlice (v : EndpointTorusL2 T) t)) =
        endpointSolenoidalEmbedding (c + P (JΩ t) - P (L t))) :
    ∃ g : ℝ → X, ContinuousOn g (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, S t (g t) = c + P (JΩ t) - P (L t)) ∧
      ((fun t => endpointHalfHolderToL2 ((g t : X) : C½)) =ᵐ[timeMeasure T]
        endpointSpatialSlice (v : EndpointTorusL2 T)) ∧
      (∀ t ∈ Icc 0 T, ‖g t‖ ≤ M * (‖c‖ + ‖P‖ * (CJ + CL))) ∧
      endpointPrimitive g 0 = 0 ∧ endpointPrimitive g T = 0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (endpointPrimitive g) (g t) (Icc 0 T) t := by
  classical
  -- the slices of `v` as divergence-free fields of `L²`, at almost every time
  let W (t : ℝ) : Y :=
    if ht : endpointSpatialSlice (v : EndpointTorusL2 T) t ∈ endpointSpatialSolenoidal then
      ⟨_, ht⟩ else 0
  have hW : (fun t => ((W t : Y) : H)) =ᵐ[timeMeasure T] endpointSpatialSlice (v : EndpointTorusL2 T) := by
    filter_upwards [ae_endpointSpatialSlice_solenoidal v.property] with t ht
    simp [W, ht]
  -- the weak operator `ℙ(K(t) ·)`: it agrees with `S t` on Hölder fields and is injective
  let Sweak (t : ℝ) : Y →L[ℝ] Y :=
    endpointWeakSpatialProjection.comp ((endpointWeakCoefficient (K t)).comp
      endpointSpatialSolenoidal.subtypeL)
  have hcompat (t : ℝ) (ht : t ∈ Icc 0 T) (f : X) :
      Sweak t (endpointSolenoidalEmbedding f) = endpointSolenoidalEmbedding (S t f) := by
    rw [hS t ht f]
    exact endpointCompressedCoefficient_compat (K t) P endpointWeakSpatialProjection hP f
  have hinjective (t : ℝ) (ht : t ∈ Icc 0 T) : Function.Injective (Sweak t) := by
    let e := endpointWeakCoefficientEquiv (K t) hκ (helliptic t ht)
    have h (f : Y) : Sweak t f = e f :=
      (endpointWeakCoefficientEquiv_apply (K t) hκ (helliptic t ht) f).symm
    exact fun _ _ hEq => e.injective ((h _).symm.trans (hEq.trans (h _)))
  have hWweak : ∀ᵐ t ∂timeMeasure T,
      Sweak t (W t) = endpointSolenoidalEmbedding (c + P (JΩ t) - P (L t)) := by
    filter_upwards [hW, hWeak] with t ht he
    change endpointWeakSpatialProjection (endpointWeakCoefficient (K t) ((W t : Y) : H)) = _
    rw [ht]
    exact he
  -- the continuous representative, then its end conditions
  obtain ⟨g, hg, hEq, hrep, hbound⟩ := exists_endpointContinuousRepresentative
    endpointSolenoidalEmbedding P c hInv hJ hL hM hBound hJBound hLBound hcompat hinjective hWweak
  have hgrepr : (fun t => endpointHalfHolderToL2 ((g t : X) : C½)) =ᵐ[timeMeasure T]
      endpointSpatialSlice (v : EndpointTorusL2 T) := by
    filter_upwards [hrep, hW] with t hr hw
    exact (congrArg Subtype.val hr).trans hw
  exact ⟨g, hg, hEq, hgrepr, hbound, endpointRecoveredPrimitive_of_joint hT.le v hg hgrepr⟩

end

end TorusEuler

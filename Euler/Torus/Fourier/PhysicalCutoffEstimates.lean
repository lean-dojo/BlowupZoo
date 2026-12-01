/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhysicalCutoffEstimates.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.PeriodicLerayReal
public import Euler.Torus.Flow.PeriodicLift
public import Euler.Torus.Flow.WaveDivergence
public import Euler.Torus.Fourier.HolderTail
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# The frequency cutoff of real vector fields

A real vector field on the torus is cut off by complexifying it, applying the cutoff and taking real
parts (`TorusEuler.realVectorFourierCutoff`), and neither linear map increases a norm `C^{m,1/2}`.
So `TorusEuler.spatialHolderHalfNorm_realVectorCutoffTail` is the tail estimate with the constant of
the complex case: `‖f - S_Λ f‖_{C^{s,1/2}} ≤ C_M Λ^{s-M} ‖f‖_{C^{M,1/2}}` for `s ≤ M`. Here `f` of
class `C^{M,1/2}` is the lift of a continuous field, `Λ > 0`, and `ψ` is smooth, supported in
`|ξ| ≤ 2` and one on the unit ball. `Euler.Torus.Fourier.TruncatedParentResidual` and
`Euler.Torus.Induction.TruncatedChildStage` apply it.

## Motivation

The velocity of the construction is a real vector field, and the cutoff of Appendix B of the paper
is defined on complex fields. How is the cutoff `u = S_Λ V` of Proposition 5.11 defined on real
velocities, and do the estimates of Lemma B.1 pass to it? This module defines the real cutoff and
proves for it the bound for the derivatives of the cutoff of a bounded field and the tail estimate.
The tail estimate is the first bound of (5.56), for the difference `v_Λ = S_Λ V - V`.

## The idea

A real vector field is read as a complex one coordinate by coordinate, cut off, and then its real
part is taken. Both maps are linear, do not increase the Euclidean norm, and commute with
derivatives. So a bound for the complex cutoff in the supremum norm or in a norm `C^{m,1/2}` holds
for the real cutoff with the same constant. The module also records that a continuous periodic
function on `ℝ³` comes from a continuous function on the torus. This is how the fields of the
construction, which are periodic lifts, enter the Fourier analysis of this folder.

## Main results

* **lemma** `TorusEuler.SpatiallyPeriodic.exists_continuousTorusFunction`: every continuous periodic
  function on `ℝ³` with values in a topological space is a continuous function on the unit torus
  composed with the quotient map.
* **definition** `TorusEuler.realVectorFourierCutoff`: the cutoff `S_Λ` of a continuous real vector
  field on the torus: complexify, apply `TorusEuler.smoothFourierCutoff`, take real parts.
* **lemma** `TorusEuler.norm_iteratedFDeriv_lift_cutoff_le`: for a smooth symbol that vanishes
  outside the ball of radius two, `Λ > 0` and a continuous field `g` with values in a complex Banach
  space and `|g| ≤ M`, `|Dᵐ(S_Λ g)(x)[v₁, …, vₘ]| ≤ Λᵐ (∫ |DᵐK(y)[v₁, …, vₘ]| dy) M`.
* **lemma** `TorusEuler.norm_iteratedFDeriv_realVectorFourierCutoff_le`: the same bound for the real
  cutoff of a continuous real vector field.
* **lemma** `TorusEuler.spatialHolderHalfNorm_realVectorCutoffTail`: the tail estimate (B.2) for the
  real cutoff. For a smooth symbol with `ψ = 1` on the unit ball and `ψ = 0` outside the ball of
  radius two, `Λ > 0`, `s ≤ M`, and a continuous real vector field `g` whose lift `f` is of class
  `C^{M,1/2}`: the lift of `g - S_Λ g` is of class `C^{s,1/2}`, with norm at most
  `C_M Λ^{s-M} ‖f‖_{C^{M,1/2}}`.

## Relations

The module uses the complexification `periodicComplexifyVector`
(`Euler.Torus.Endpoint.PeriodicLerayL2`) and the real part `periodicRealPartVector`
(`Euler.Torus.Endpoint.PeriodicLerayReal`), the kernel form of the derivatives of the cutoff
(`iteratedFDeriv_liftConvolution_cutoffSchwartzKernel` in `Euler.Torus.Fourier.CutoffBounds`), and
the complex tail estimate `spatialHolderHalfNorm_cutoffTail` of `Euler.Torus.Fourier.HolderTail`, of
which `spatialHolderHalfNorm_realVectorCutoffTail` is the real case. `realVectorFourierCutoff` is
the cutoff of the truncated parent in `Euler.Torus.Fourier.TruncatedParentAdmissibility`,
`Euler.Torus.Fourier.TruncatedParentResidual` and `Euler.Torus.Induction.TruncatedChildStage`, and
of the time derivatives in the folder `Terminal`. `Euler.Torus.Paper.AppendixB` uses
`norm_iteratedFDeriv_realVectorFourierCutoff_le`. `exists_continuousTorusFunction` is used in the
folders `Fourier`, `Induction`, `Limit`, `Terminal` and others to pass from a periodic lift to a
field on the torus.

## What stays open

That the real cutoff is odd, divergence free and smooth when the field is, and that the complex
cutoff of a real field is real for an even symbol, is proved in
`Euler.Torus.Fourier.TruncatedParentAdmissibility`. The derivative bound here is for the cutoff of a
bounded field and has the factor `Λᵐ`; the Bernstein inequality (B.1) for a field with frequencies
at most `4Λ` is in `Euler.Torus.Fourier.CutoffBounds`. The module contains no estimate of the cutoff
of a localized oscillation outside its transported support.
-/

@[expose] public section

open Filter LineDeriv MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff NNReal SchwartzMap Topology

namespace TorusEuler

private theorem isQuotientMap_toUnitTorus : IsQuotientMap toUnitTorus := by
  let c : (Fin 3 → ℝ) → UnitAddTorus (Fin 3) :=
    Pi.map (fun _ : Fin 3 => fun x : ℝ => (x : UnitAddCircle))
  have hc : IsOpenQuotientMap c :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  let e := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  change IsQuotientMap (c ∘ e)
  exact hc.isQuotientMap.comp e.isQuotientMap

/-- A continuous spatially periodic lift descends to a continuous torus field: for a continuous
function `f` on `ℝ³` with values in a topological space that is invariant under the integer
translations, there is a continuous function `g` on the unit torus with `g (toUnitTorus x) = f x`
for all `x`. The fields of the construction are periodic lifts, and this is how they enter the
Fourier analysis of this folder. The function exists by
`SpatiallyPeriodic.existsUnique_torusFunction`, and it is continuous because the map to the torus is
a topological quotient map. -/
theorem SpatiallyPeriodic.exists_continuousTorusFunction {E : Type*} [TopologicalSpace E]
    {f : Vec3 → E} (hper : SpatiallyPeriodic f) (hf : Continuous f) :
    ∃ g : C(UnitAddTorus (Fin 3), E), ∀ x, g (toUnitTorus x) = f x := by
  obtain ⟨g, hg, _⟩ := hper.existsUnique_torusFunction
  have hcomp : g ∘ toUnitTorus = f := funext hg
  refine ⟨⟨g, isQuotientMap_toUnitTorus.continuous_iff.mpr ?_⟩, hg⟩
  rw [hcomp]
  exact hf

section KernelMoments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

end KernelMoments

section PeriodicCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Bernstein bound for the actual cutoff of a bounded continuous periodic field, with the
undilated kernel constant: for a smooth symbol that vanishes outside the ball of radius two,
`Λ > 0`, and a continuous field `g` on the torus with values in a complex Banach space and
`|g| ≤ M`, the derivative of order `m` of the lift of the cutoff of `g` in the directions `v` is at
most `Λᵐ (∫ |DᵐK(y)[v]| dy) M` at every point. So every derivative of a truncated field is bounded
by a power of `Λ` times the supremum of the field before the truncation. The proof puts the
derivative on the dilated kernel (`iteratedFDeriv_liftConvolution_cutoffSchwartzKernel`) and uses
the scaling of its `L¹` norm. -/
theorem norm_iteratedFDeriv_lift_cutoff_le
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    {Λ : ℝ} (hΛ : 0 < Λ) (g : C(UnitAddTorus (Fin 3), E)) {M : ℝ}
    (hM : ∀ z, ‖g (toUnitTorus z)‖ ≤ M) {m : ℕ} (v : Fin m → Vec3) (x : Vec3) :
    ‖iteratedFDeriv ℝ m (fun z => smoothFourierCutoff ψ Λ g (toUnitTorus z)) x v‖ ≤
      Λ ^ m * (∫ y, ‖iteratedFDeriv ℝ m
        (cutoffSchwartzKernel hψ hs : Vec3 → ℂ) y v‖) * M := by
  let K := cutoffSchwartzKernel hψ hs
  let KR := scaledSchwartzKernel Λ hΛ.ne' K
  let DK := ∂^{v} KR
  have heq : (fun y => iteratedFDeriv ℝ m (scaledLiftKernel Λ (K : Vec3 → ℂ)) y v) =
      (DK : Vec3 → ℂ) := by
    funext y
    change iteratedFDeriv ℝ m (KR : Vec3 → ℂ) y v = (∂^{v} KR) y
    exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv.symm
  rw [iteratedFDeriv_liftConvolution_cutoffSchwartzKernel hψ hs hΛ]
  change ‖liftConvolution (fun y => iteratedFDeriv ℝ m (scaledLiftKernel Λ (K : Vec3 → ℂ)) y v)
    (fun z => g (toUnitTorus z)) x‖ ≤ _
  have h := norm_liftConvolution_le DK.integrable hM x
  rw [← heq, integral_norm_iteratedFDeriv_scaledLiftKernel hΛ] at h
  exact h

end PeriodicCutoff

section LocalizedProfiles

open scoped InnerProductSpace

end LocalizedProfiles

section RealCutoff

/-- The coordinatewise complexification of a real vector preserves the Euclidean norm. -/
theorem norm_periodicComplexifyVector (x : Vec3) :
    ‖periodicComplexifyVector x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, periodicComplexifyVector_apply, Complex.norm_real]

/-- The coordinatewise real part of a complex vector does not increase the Euclidean norm. -/
theorem norm_periodicRealPartVector_le (x : ComplexEuclideanVec3) :
    ‖periodicRealPartVector x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [periodicRealPartVector_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm (x i)) _

/-- A continuous real vector field on the torus read as a complex vector field, coordinate by
coordinate. It is the input of the complex cutoff in `realVectorFourierCutoff`. -/
noncomputable def complexifyCutoffInput (g : C(UnitAddTorus (Fin 3), Vec3)) :
    C(UnitAddTorus (Fin 3), ComplexEuclideanVec3) :=
  ⟨fun z => periodicComplexifyVector (g z), periodicComplexifyVector.continuous.comp g.continuous⟩

/-- The Fourier cutoff on real Euclidean vector fields, obtained by complex Fourier synthesis
followed by the coordinatewise real projection: `realVectorFourierCutoff ψ Λ g` complexifies the
continuous field `g`, applies `smoothFourierCutoff ψ Λ` and takes real parts. This is the operator
`S_Λ` that Proposition 5.11 of the paper applies to the approximate solution `V` to define the next
parent `u = S_Λ V`. For an even symbol the complex cutoff is already real, so taking the real part
loses nothing (`complexify_realPart_smoothFourierCutoff_of_even` in
`Euler.Torus.Fourier.TruncatedParentAdmissibility`). -/
noncomputable def realVectorFourierCutoff (ψ : Vec3 → ℝ) (Λ : ℝ)
    (g : C(UnitAddTorus (Fin 3), Vec3)) (z : UnitAddTorus (Fin 3)) : Vec3 :=
  periodicRealPartVector (smoothFourierCutoff ψ Λ (complexifyCutoffInput g) z)

private theorem iteratedFDeriv_realVectorFourierCutoff (ψ : Vec3 → ℝ) (Λ : ℝ)
    (g : C(UnitAddTorus (Fin 3), Vec3)) (m : ℕ) (v : Fin m → Vec3) (x : Vec3) :
    iteratedFDeriv ℝ m (fun z => realVectorFourierCutoff ψ Λ g (toUnitTorus z)) x v =
      periodicRealPartVector (iteratedFDeriv ℝ m
        (fun z => smoothFourierCutoff ψ Λ (complexifyCutoffInput g) (toUnitTorus z)) x v) := by
  let fc (z : Vec3) := smoothFourierCutoff ψ Λ (complexifyCutoffInput g) (toUnitTorus z)
  have hc : ContDiff ℝ ∞ fc := contDiff_lift_smoothFourierCutoff ψ Λ _
  change iteratedFDeriv ℝ m (periodicRealPartVector ∘ fc) x v = _
  rw [periodicRealPartVector.iteratedFDeriv_comp_left hc.contDiffAt (by simp)]
  rfl

/-- The directional Bernstein estimate for the real truncated velocity: for a smooth symbol that
vanishes outside the ball of radius two, `Λ > 0`, and a continuous real vector field `g` on the
torus with `|g| ≤ M`, the derivative of order `m` of the lift of `realVectorFourierCutoff ψ Λ g` in
the directions `v` is at most `Λᵐ (∫ |DᵐK(y)[v]| dy) M` at every point.
`Euler.Torus.Paper.AppendixB` uses it for the real form of Lemma B.1 of the paper. It follows from
`norm_iteratedFDeriv_lift_cutoff_le`, because the complexification preserves the norm and the real
part does not increase it. -/
theorem norm_iteratedFDeriv_realVectorFourierCutoff_le
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    {Λ : ℝ} (hΛ : 0 < Λ) (g : C(UnitAddTorus (Fin 3), Vec3)) {M : ℝ}
    (hM : ∀ z, ‖g (toUnitTorus z)‖ ≤ M) {m : ℕ} (v : Fin m → Vec3) (x : Vec3) :
    ‖iteratedFDeriv ℝ m (fun z => realVectorFourierCutoff ψ Λ g (toUnitTorus z)) x v‖ ≤
      Λ ^ m * (∫ y, ‖iteratedFDeriv ℝ m
        (cutoffSchwartzKernel hψ hs : Vec3 → ℂ) y v‖) * M := by
  rw [iteratedFDeriv_realVectorFourierCutoff]
  exact (norm_periodicRealPartVector_le _).trans (norm_iteratedFDeriv_lift_cutoff_le hψ hs hΛ
    (complexifyCutoffInput g)
    (fun z => by simpa [complexifyCutoffInput, norm_periodicComplexifyVector] using hM z) v x)

private theorem spatialHolderHalf_comp_contraction
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ∀ a, ‖L a‖ ≤ ‖a‖)
    {f : Vec3 → E} {m : ℕ} (hf : SpatialHolderHalf m f) :
    SpatialHolderHalf m (L ∘ f) ∧
      spatialHolderHalfNorm m (L ∘ f) ≤ spatialHolderHalfNorm m f := by
  have hnorm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun a => by simpa only [one_mul] using hL a)
  have hjets (j : ℕ) (hj : j ≤ m) (x : Vec3) :
      iteratedFDeriv ℝ j (L ∘ f) x = L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f x) :=
    L.iteratedFDeriv_comp_left hf.1.contDiffAt (by exact_mod_cast hj)
  have hmap (j : ℕ) (q : Vec3 [×j]→L[ℝ] E) :
      ‖L.compContinuousMultilinearMap q‖ ≤ ‖q‖ :=
    (L.norm_compContinuousMultilinearMap_le q).trans
      (mul_le_of_le_one_left (norm_nonneg _) hnorm)
  have hpoint (j : ℕ) (hj : j ≤ m) (x : Vec3) :
      ‖iteratedFDeriv ℝ j (L ∘ f) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ := by
    rw [hjets j hj]
    exact hmap _ _
  have hinc (j : ℕ) (hj : j ≤ m) (p : Vec3 × Vec3) :
      spatialHolderHalfQuotient (iteratedFDeriv ℝ j (L ∘ f)) p ≤
        spatialHolderHalfQuotient (iteratedFDeriv ℝ j f) p := by
    unfold spatialHolderHalfQuotient
    rw [hjets j hj, hjets j hj]
    let T := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => Vec3) E F L
    change ‖T (iteratedFDeriv ℝ j f (p.1 + p.2)) - T (iteratedFDeriv ℝ j f p.1)‖ /
      Real.sqrt ‖p.2‖ ≤ _
    rw [← map_sub]
    exact div_le_div_of_nonneg_right (hmap _ _) (Real.sqrt_nonneg _)
  have hsup (j : ℕ) (hj : j ≤ m) (x : Vec3) :
      ‖iteratedFDeriv ℝ j (L ∘ f) x‖ ≤ spatialSupNorm (iteratedFDeriv ℝ j f) :=
    (hpoint j hj x).trans (norm_le_spatialSupNorm (hf.2 j hj).1 x)
  have hsemi (j : ℕ) (hj : j ≤ m) (p : Vec3 × Vec3) :
      spatialHolderHalfQuotient (iteratedFDeriv ℝ j (L ∘ f)) p ≤
        spatialHolderHalfSeminorm (iteratedFDeriv ℝ j f) :=
    (hinc j hj p).trans (le_ciSup (hf.2 j hj).2 p)
  constructor
  · exact ⟨L.contDiff.comp hf.1, fun j hj =>
      ⟨⟨_, forall_mem_range.mpr (hsup j hj)⟩, ⟨_, forall_mem_range.mpr (hsemi j hj)⟩⟩⟩
  · unfold spatialHolderHalfNorm
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact add_le_add (ciSup_le (hsup j hj')) (ciSup_le (hsemi j hj'))

/-- The real velocity cutoff error in the first bound of (5.56), with the Appendix B tail constant.
Let `ψ` be smooth with `ψ = 1` on the unit ball and `ψ = 0` outside the ball of radius two, let
`Λ > 0` and `s ≤ M`, and let `g` be a continuous real vector field on the torus whose lift `f` is of
class `C^{M,1/2}`. Then the lift of `g - S_Λ g`, with the real cutoff, is of class `C^{s,1/2}` and
its norm is at most `cutoffHolderTailUniformConstant K M * Λ^{s-M} * ‖f‖_{C^{M,1/2}}`.
`Euler.Torus.Fourier.TruncatedParentResidual` and `Euler.Torus.Induction.TruncatedChildStage` apply
it to the approximate solution of a step. The proof applies `spatialHolderHalfNorm_cutoffTail` to
the complexified field and takes real parts; neither map increases a norm `C^{m,1/2}`. -/
theorem spatialHolderHalfNorm_realVectorCutoffTail
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (g : C(UnitAddTorus (Fin 3), Vec3)) {M s : ℕ} (hsM : s ≤ M)
    (hf : SpatialHolderHalf M (fun x => g (toUnitTorus x))) :
    let f : Vec3 → Vec3 := fun x => g (toUnitTorus x)
    let R : Vec3 → Vec3 := f - fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)
    SpatialHolderHalf s R ∧
      spatialHolderHalfNorm s R ≤ cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) M *
        Λ ^ ((s : ℤ) - M) * spatialHolderHalfNorm M f := by
  let f : Vec3 → Vec3 := fun x => g (toUnitTorus x)
  let gc := complexifyCutoffInput g
  let R : Vec3 → Vec3 := f - fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)
  let Rc : Vec3 → ComplexEuclideanVec3 :=
    (fun x => gc (toUnitTorus x)) - fun x => smoothFourierCutoff ψ Λ gc (toUnitTorus x)
  have hc := spatialHolderHalf_comp_contraction periodicComplexifyVector
    (fun x => (norm_periodicComplexifyVector x).le) hf
  change SpatialHolderHalf M (fun x => gc (toUnitTorus x)) ∧
    spatialHolderHalfNorm M (fun x => gc (toUnitTorus x)) ≤ spatialHolderHalfNorm M f at hc
  have htail := spatialHolderHalfNorm_cutoffTail hψ hs hunit hΛ gc hsM hc.1
  have hr := spatialHolderHalf_comp_contraction periodicRealPartVector
    norm_periodicRealPartVector_le htail.1
  have heq : periodicRealPartVector ∘ Rc = R := by
    funext x
    change periodicRealPartVector
      (periodicComplexifyVector (f x) - smoothFourierCutoff ψ Λ gc (toUnitTorus x)) = _
    rw [map_sub]
    congr 1
  change SpatialHolderHalf s (periodicRealPartVector ∘ Rc) ∧ _ at hr
  rw [heq] at hr
  have hC : 0 ≤ cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) M := by
    unfold cutoffHolderTailUniformConstant cutoffKernelAbsoluteMoment
    positivity
  exact ⟨hr.1, hr.2.trans (htail.2.trans
    (mul_le_mul_of_nonneg_left hc.2 (mul_nonneg hC (zpow_nonneg hΛ.le _))))⟩

end RealCutoff

end TorusEuler

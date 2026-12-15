/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.PoissonError
public import BoussinesqBlowup.Boundary.FiniteRank.Corrections
import PDE.Analysis.Calculus.Taylor.StarVanishing
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.LocalizedQuartic
import PDE.FDeriv.Laplacian.Product
import PDE.FDeriv.PartialDeriv.Energy
import PDE.FDeriv.PartialDeriv.HalfSpaceLimit
import PDE.FDeriv.PartialDeriv.OpenSet
import PDE.FDeriv.PartialDeriv.Smooth
import PDE.FDeriv.PartialDeriv.WordLipschitz
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.Fluid.Boussinesq.VorticityStream.OriginJetUniqueness
import BoussinesqBlowup.Boundary.FiniteRank.ProfileJets
import BoussinesqBlowup.Boundary.FiniteRank.KernelJets
import BoussinesqBlowup.Boundary.FiniteRank.RangeJets
import BoussinesqBlowup.Boundary.FiniteRank.Representation
import PDE.Analysis.Calculus.HalfSpaceGluing
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The split of the Poisson error

## Motivation

The Poisson error of the numerical stream function enters the modified system through its
velocity. Which part of it vanishes to third order at the origin, where the weights are
singular, and which strain does each part carry? This module proves the split of Part II (C.19)
and identifies the strains (steps 3 and 4 of the outline: the rates of the modified system and
the bound of the strain `U_x(0)`; question `bb-steps`).

## The idea

The Poisson error `ε̄ = ω̄ + Δφ̄^N` of the numerical stream vanishes only to second order at the
origin, Part I (7.13), which this module proves. Chen and Hou, Part II (C.19) and Part I (5.92),
split it as `ε̄ = ε̄₁ + ε̄₂` with `ε̄₂ = ε̄_xy(0) Δ((x y³/6) χ_ε̄)`
(`FrozenProfile.poissonErrorMixed`), so that `ε̄₁` (`FrozenProfile.poissonErrorRemainder`)
vanishes to third order. This module proves that claim from `FrozenProfile.Spec` alone and
identifies the strains of the two parts.

**Cubic vanishing.** `ω̄` and `φ̄^N` are `C^{4,1}`, so the second derivatives of `ε̄` are
Lipschitz near the origin on the open upper half-plane (the Lipschitz fourth derivative of `φ̄^N`
makes its coordinate words of length four Lipschitz). The symmetry (Sym) kills every jet of `ε̄`
of order at most two at the origin except `ε̄_x(0)` and the mixed one `ε̄_xy(0)`. The linear jet
`ε̄_x(0)` vanishes by the rank-one correction of Part I (7.12): on the open half-plane
`ω̄ + Δ(φ̄₁ + φ̄₂ + φ̄₃) = ε̄ + c Δ((x y²/2) χ_ε̂)` and `∂ₓΔ((x y²/2) χ_ε̂)(0) = 1`, so the
amplitude `c = ∂ₓ(ω̄ + Δ(φ̄₁ + φ̄₂ + φ̄₃))(0)` is `ε̄_x(0) + c`. So the jets of `ε̄` of order at
most two at the origin are those of `ε̄_xy(0) x y`, which gives `ε̄ = O(|x|²)`, the vanishing
(7.13), and with `Δ((x y³/6) χ_ε̄) = x y + O(|x|³)` for the smooth cutoff `χ_ε̄` with
`χ_ε̄(0) = 1`, `ε̄₁ = O(|x|³)` and `∂ₓε̄₁ = O(|x|²)` up to the boundary.

**Strains.** The stream `-ε̄_xy(0) (x y³/6) χ_ε̄` of `ε̄₂` has zero strain at the origin, so
`u_x(ε̄)(0) = u_x(ε̄₁)(0) = c_ω(ε̄₁)` (Part I (5.92), Part II (C.21)), `c_ω(ε̄₂) = 0`, and the
strain `c_ω(ε̄) = FrozenProfile.poissonStrain` of the Poisson error used in (D.11) is the difference
`c̄_ω - c̄_ω^N` of the exact and numerical rates (Part I (5.91), (5.94) and Part II (C.20)).

## Main results

* `streamStrain_poissonCorrector`, `strainAtOrigin_laplacian_poissonCorrector`: the corrector
  `(x y³/6) χ_ε̄` has zero strain at the origin and `c_ω(ε̄₂) = 0` (one explicit function).
* `FrozenProfile.Spec.poissonError_vanishes`: `ε̄ = O(|x|²)`, Part I (7.13) (all profiles with
  `P.Spec`).
* `FrozenProfile.Spec.vanishesToOrder_poissonErrorRemainder`: `ε̄₁ = O(|x|³)` (all profiles with
  `P.Spec`).
* `FrozenProfile.Spec.vanishesToOrder_partialDerivWithin_poissonErrorRemainder`:
  `∂ₓε̄₁ = O(|x|²)` (all profiles with `P.Spec`).
* `FrozenProfile.Spec.streamStrain_poissonErrorStream`: `u_x(ε̄)(0) = c_ω(ε̄₁)` (all profiles with
  `P.Spec`).
* `FrozenProfile.Spec.poissonStrain_eq`: `c_ω(ε̄) = c_ω(ε̄₁)` (all profiles with `P.Spec`).
* `FrozenProfile.Spec.vorticityRate_eq_add_poissonStrain`: `c̄_ω = c̄_ω^N + c_ω(ε̄)` (all profiles
  with `P.Spec`).

## Relations

The regularity, symmetry and decay of `ε̄₁` and its stream function are from
`Stability/PoissonError.lean`; `c̄_ω = c̄_ω^N + u_x(ε̄)(0)` for the stream is
`FrozenProfile.Spec.vorticityRate_eq_add` (`Stability/ModifiedSystem.lean`). The strain of a
decaying vorticity is `IsHalfPlaneStream.streamStrain_eq_of_decay` (`Stream/DecayingStream.lean`).
The cutoff `modeErrorCutoff`, the cubic `streamCorrector`, the amplitude
`FrozenProfile.streamCorrection` and the numerical stream `FrozenProfile.numericalStream` of (7.12)
are defined in `Interfaces/Profile.lean`; their smoothness and
`partialDeriv_laplacian_streamCorrector_zero`, `∂ₓΔ((x y²/2) χ_ε̂)(0) = 1`, are proved in
`FiniteRank/Corrections.lean`, which also corrects the approximate solutions of the modes by them.

`FrozenProfile.Spec.streamStrain_poissonErrorStream` and `FrozenProfile.Spec.poissonStrain_eq`
are used wherever the strain `U_x(0) = c_ω(ω) + u_x(ε̄)(0)` is bounded: `Stability/Bootstrap.lean`,
`Stability/StrainForcing.lean`, `Stability/NonlinearTables.lean` and
`Stability/FiniteRankStability.lean`, and for 3D Euler
`EulerBlowup/Boundary/Stability/OnePointBounds.lean`. `Stability/JetDefect.lean` uses the cubic
vanishing of `ε̄₁`, `Stability/CombinedVelocity.lean` uses `streamStrain_poissonCorrector`, and
`EulerBlowup/Boundary/Stability/NonlinearStability.lean` uses
`FrozenProfile.Spec.vorticityRate_eq_add_poissonStrain`.

## What stays open

The value of `u_x(ε̄)(0)` is not computed: only the identities between the strains are proved.
The constants of the cubic vanishing exist and are not computed.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data II: Rigorous numerics*, arXiv:2305.05660v3, (C.19)-(C.21).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter Asymptotics IncompressibleFlow MeasureTheory PDE PDE.Common
open PDE (laplacian laplacianWithin partialDerivWithin)
open scoped Topology NNReal ContDiff

set_option linter.missingDocs true

/-! ### Lipschitz words near the origin -/

/-- The part of the open upper half-plane in the unit disc. -/
private def nearHalfDisc : Set (ℝ^2) := upperHalfPlane ∩ Metric.ball 0 1

private theorem isOpen_nearHalfDisc : IsOpen nearHalfDisc :=
  isOpen_upperHalfPlane.inter Metric.isOpen_ball

private theorem convex_nearHalfDisc : Convex ℝ nearHalfDisc := by
  have h := convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.isLinear (0 : ℝ)
  refine Convex.inter ?_ (convex_ball 0 1)
  convert h using 1
  ext w
  simp [upperHalfPlane, coordinateUpperHalfSpace]

private theorem nearHalfDisc_subset : nearHalfDisc ⊆ upperHalfPlane := inter_subset_left

private theorem smul_mem_nearHalfDisc {x : ℝ^2} (hx : x ∈ nearHalfDisc) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : (0 : ℝ^2) + t • (x - 0) ∈ nearHalfDisc := by
  obtain ⟨hx1, hx2⟩ := hx
  simp only [zero_add, sub_zero]
  refine ⟨?_, ?_⟩
  · change 0 < (t • x) 1
    simpa using mul_pos ht.1 (show 0 < x 1 from hx1)
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    rw [Metric.mem_ball, dist_zero_right] at hx2
    nlinarith [ht.1, ht.2, norm_nonneg x]

private theorem nhdsWithin_nearHalfDisc :
    𝓝[nearHalfDisc] (0 : ℝ^2) = 𝓝[upperHalfPlane] 0 :=
  nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 one_pos))

/-- A word of length `j` of a function `C^{j+1}` on the closed upper half-plane is Lipschitz on
the part of the open half-plane in the unit disc. -/
private theorem exists_lipschitzOnWith_word {f : ℝ^2 → ℝ} {j : ℕ}
    (hf : ContDiffOn ℝ (j + 1 : ℕ) f {x | 0 ≤ x 1}) (w : List (Fin 2)) (hw : w.length = j) :
    ∃ C : ℝ≥0, LipschitzOnWith C (iteratedPartialDeriv w f) nearHalfDisc := by
  have hH := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hK : IsCompact ({x : ℝ^2 | 0 ≤ x 1} ∩ Metric.closedBall 0 1) :=
    (isCompact_closedBall 0 1).inter_left
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hbd : ∀ d : Fin 2, ∃ M : ℝ, ∀ y ∈ nearHalfDisc, ‖iteratedPartialDeriv (d :: w) f y‖ ≤ M := by
    intro d
    obtain ⟨heq, hreg⟩ := eqOn_iteratedPartialDeriv isOpen_upperHalfPlane
      upperHalfPlane_subset_closed hH (d :: w) (m := 0) (by simpa [hw] using hf)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hreg.continuousOn.mono inter_subset_left)
    refine ⟨M, fun y hy ↦ ?_⟩
    rw [heq hy.1]
    exact hM y ⟨upperHalfPlane_subset_closed hy.1, Metric.ball_subset_closedBall hy.2⟩
  choose M hM using hbd
  have hdiff : ∀ y ∈ nearHalfDisc, DifferentiableAt ℝ (iteratedPartialDeriv w f) y := by
    intro y hy
    have h := contDiffOn_iteratedPartialDeriv isOpen_upperHalfPlane w (m := 1)
      ((hf.mono upperHalfPlane_subset_closed).of_le (by rw [hw]))
    exact (h.differentiableOn one_ne_zero y hy.1).differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hy.1)
  refine ⟨Real.toNNReal (∑ d, M d), convex_nearHalfDisc.lipschitzOnWith_of_nnNorm_fderiv_le
    hdiff fun y hy ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine (norm_fderiv_le_sum_norm_partialDeriv _ y).trans ?_
  refine (Finset.sum_le_sum fun d _ ↦ hM d y hy).trans (Real.le_coe_toNNReal _)

/-! ### The corrector `(x y³/6) χ_ε̄` near the origin -/

/-- The cutoff `χ_ε̄` is smooth. -/
theorem contDiff_poissonCutoff : ContDiff ℝ ∞ poissonCutoff := by
  have hκ := contDiff_nearCutoff (ν₁ := 1 / 192) (ν₂ := 3 / 2) (by norm_num)
  exact (hκ.comp (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).mul
    (hκ.comp (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff)

/-- `χ_ε̄(0) = 1`. -/
theorem poissonCutoff_zero : poissonCutoff 0 = 1 := by
  simp [poissonCutoff, nearCutoff, Real.smoothTransition.zero]

/-- `Δ((x y³/6) χ_ε̄) = x y + O(|x|³)` at the origin. -/
theorem laplacian_poissonCorrector_sub_isBigO :
    (fun x : ℝ^2 ↦ laplacian poissonCorrector x - x 0 * x 1) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3 :=
  laplacian_localizedQuartic_sub_isBigO contDiff_poissonCutoff poissonCutoff_zero

/-- `∂ₓΔ((x y³/6) χ_ε̄) = y + O(|x|²)` at the origin. -/
theorem partialDeriv_laplacian_poissonCorrector_sub_isBigO :
    (fun x : ℝ^2 ↦ (∂[0] (laplacian poissonCorrector)) x - x 1) =O[𝓝 0] fun x ↦ ‖x‖ ^ 2 :=
  partialDeriv_laplacian_localizedQuartic_sub_isBigO contDiff_poissonCutoff poissonCutoff_zero

/-- The corrector vanishes to fourth order: `|(x y³/6) χ_ε̄| = O(|x|⁴)`. -/
private theorem poissonCorrector_isBigO :
    poissonCorrector =O[𝓝 0] fun x ↦ ‖x‖ ^ 4 :=
  isBigO_localizedQuartic contDiff_poissonCutoff.continuous

/-- The corrector has no mixed jet at the origin: `∂ₓ∂ᵧ((x y³/6) χ_ε̄)(0) = 0`, so the velocity of
`ε̄₂` has zero strain there (Part I (5.92)). -/
theorem streamStrain_poissonCorrector : streamStrain poissonCorrector = 0 :=
  streamStrain_eq_zero_of_isBigO (contDiff_poissonCorrector.of_le (by simp))
    poissonCorrector_isBigO

/-- The Laplacian of the corrector is a decaying vorticity: smooth, odd and compactly
supported. -/
theorem isDecayingVorticity_laplacian_poissonCorrector :
    IsDecayingVorticity (laplacian poissonCorrector) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_ball contDiff_laplacian_poissonCorrector.continuous
    (ρ := 3) fun x _ hx ↦ laplacian_poissonCorrector_eq_zero hx
  exact isDecayingVorticity_of_decay contDiff_laplacian_poissonCorrector.contDiffOn
    (fun x _ ↦ laplacian_poissonCorrector_coordinateReflection x) one_pos fun x hx ↦ hC x hx

/-- `-(x y³/6) χ_ε̄` is the half-plane stream function of `Δ((x y³/6) χ_ε̄)`. -/
theorem isHalfPlaneStream_laplacian_poissonCorrector :
    IsHalfPlaneStream (laplacian poissonCorrector) (fun y ↦ -poissonCorrector y) where
  contDiffOn := (contDiff_poissonCorrector.of_le (by simp)).neg.contDiffOn
  poisson x _ := by
    rw [show (fun y ↦ -poissonCorrector y) = -poissonCorrector from rfl, laplacian_neg, neg_neg]
  boundary x₁ := by simp [poissonCorrector_boundary]
  odd x _ := by simp [poissonCorrector_coordinateReflection]
  growth := by
    have h := hasCompactSupport_iff_eventuallyEq.mp hasCompactSupport_poissonCorrector
    rw [coclosedCompact_eq_cocompact] at h
    refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [h.filter_mono inf_le_left] with y hy
    simp only [Pi.zero_apply] at hy
    rw [hy, neg_zero]

/-- `c_ω(Δ((x y³/6) χ_ε̄)) = 0`: the strain functional of `ε̄₂` vanishes. -/
theorem strainAtOrigin_laplacian_poissonCorrector :
    strainAtOrigin (laplacian poissonCorrector) = 0 := by
  rw [← isHalfPlaneStream_laplacian_poissonCorrector.streamStrain_eq_of_decay
    isDecayingVorticity_laplacian_poissonCorrector]
  exact streamStrain_eq_zero_of_isBigO (contDiff_poissonCorrector.of_le (by simp)).neg
    (by simpa using poissonCorrector_isBigO.neg_left)

/-! ### The jets of the Poisson error at the origin -/

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- The Poisson error is odd in `x₁` on the closed upper half-plane. -/
theorem isTangentiallyOdd_poissonError : IsTangentiallyOdd P.poissonError := by
  intro x hx
  have hs : ∀ y ∈ {y : ℝ^2 | 0 ≤ y 1}, coordinateReflection 0 y ∈ {y : ℝ^2 | 0 ≤ y 1} :=
    fun y hy ↦ by simpa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)] using hy
  have hΔ := laplacianWithin_coordinateReflection_of_odd hs hP.numericalStream_odd
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1)
    (hP.numericalStream_regular.contDiffOn.of_le (by norm_num)) hx
  simp only [FrozenProfile.poissonError, hP.symmetric.vorticity_odd x hx, hΔ]
  ring

private theorem isSmoothToBoundary_poissonError : IsSmoothToBoundary 2 P.poissonError :=
  IsSmoothToBoundary.of_contDiffOn hP.contDiffOn_poissonError

private theorem parity_poissonError :
    IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) P.poissonError := fun x hx ↦ by
  rw [hP.isTangentiallyOdd_poissonError x (le_of_lt (show 0 < x 1 from hx)), neg_one_mul]

omit hP in
/-- On the open upper half-plane, `ε̄ = ω̄ + ∂₁²φ̄^N + ∂₂²φ̄^N`. -/
private theorem poissonError_eqOn_sum :
    EqOn P.poissonError (fun x ↦ P.vorticity x + ((∂[0] (∂[0] P.numericalStream)) x +
      (∂[1] (∂[1] P.numericalStream)) x)) upperHalfPlane := fun x hx ↦ by
  rw [P.poissonError_eqOn hx]
  simp only [laplacian, Fin.sum_univ_two]

/-- The second partials of `ε̄` on the open upper half-plane in terms of words of `ω̄` and
`φ̄^N`. -/
private theorem secondPartial_poissonError_eqOn (a c : Fin 2) :
    EqOn (∂[c] (∂[a] P.poissonError)) (fun x ↦ (∂[c] (∂[a] P.vorticity)) x +
      (iteratedPartialDeriv [c, a, 0, 0] P.numericalStream x +
        iteratedPartialDeriv [c, a, 1, 1] P.numericalStream x)) upperHalfPlane := by
  have hU := isOpen_upperHalfPlane
  have hω : ContDiffOn ℝ 2 P.vorticity upperHalfPlane :=
    (hP.vorticity_regular.contDiffOn.mono upperHalfPlane_subset_closed).of_le (by norm_num)
  have hφ : ContDiffOn ℝ 4 P.numericalStream upperHalfPlane :=
    hP.numericalStream_regular.contDiffOn.mono upperHalfPlane_subset_closed
  have hφ2 : ∀ k : Fin 2, ContDiffOn ℝ 2 (∂[k] (∂[k] P.numericalStream)) upperHalfPlane :=
    fun k ↦ contDiffOn_iteratedPartialDeriv hU [k, k] (m := 2) (by simpa using hφ)
  have h1 := eqOn_partialDeriv hU (eqOn_partialDeriv hU (poissonError_eqOn_sum (P := P)) a) c
  have h2 := eqOn_partialDeriv_partialDeriv_add hU hω ((hφ2 0).add (hφ2 1)) c a
  have h3 := eqOn_partialDeriv_partialDeriv_add hU (hφ2 0) (hφ2 1) c a
  intro x hx
  rw [h1 hx, h2 hx]
  simp only
  rw [h3 hx]
  rfl

/-- **Lipschitz second derivatives**: near the origin the second partials of `ε̄` are Lipschitz on
the open upper half-plane, from `C^{4,1}` of `ω̄` and `φ̄^N`. -/
private theorem exists_lipschitzOnWith_secondPartial :
    ∃ L : ℝ≥0, ∀ a c : Fin 2,
      LipschitzOnWith L (∂[c] (∂[a] P.poissonError)) nearHalfDisc := by
  obtain ⟨K, hK⟩ := hP.numericalStream_regular.lipschitzOn
  have hφ : ContDiffOn ℝ 4 P.numericalStream upperHalfPlane :=
    hP.numericalStream_regular.contDiffOn.mono upperHalfPlane_subset_closed
  have hw : ∀ w : List (Fin 2), w.length = 4 →
      LipschitzOnWith K (iteratedPartialDeriv w P.numericalStream) nearHalfDisc := fun w hw ↦
    (hK.iteratedPartialDeriv isOpen_upperHalfPlane hφ w hw).mono nearHalfDisc_subset
  have hω : ∀ a c : Fin 2, ∃ C : ℝ≥0,
      LipschitzOnWith C (iteratedPartialDeriv [c, a] P.vorticity) nearHalfDisc := fun a c ↦
    exists_lipschitzOnWith_word (j := 2) (hP.vorticity_regular.contDiffOn.of_le (by norm_num))
      [c, a] rfl
  choose C hC using hω
  refine ⟨∑ a, ∑ c, C a c + 2 * K, fun a c ↦ ?_⟩
  have hsum := (hC a c).add ((hw [c, a, 0, 0] rfl).add (hw [c, a, 1, 1] rfl))
  have hle : C a c + (K + K) ≤ ∑ a, ∑ c, C a c + 2 * K := by
    have h1 : C a c ≤ ∑ c', C a c' :=
      Finset.single_le_sum (f := fun c' ↦ C a c') (fun _ _ ↦ zero_le) (Finset.mem_univ c)
    have h2 : ∑ c', C a c' ≤ ∑ a', ∑ c', C a' c' :=
      Finset.single_le_sum (f := fun a' ↦ ∑ c', C a' c') (fun _ _ ↦ zero_le)
        (Finset.mem_univ a)
    rw [two_mul]
    exact add_le_add (h1.trans h2) le_rfl
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [hP.secondPartial_poissonError_eqOn a c hx.1, hP.secondPartial_poissonError_eqOn a c hy.1]
  exact (hsum.weaken hle).dist_le_mul x hx y hy

omit hP in
/-- The partial derivatives of the quadratic `ℓ x₁ + E x₁ x₂`. -/
private theorem partialDeriv_quadratic (ℓ E : ℝ) :
    ∂[0] (fun x : ℝ^2 ↦ ℓ * x 0 + E * (x 0 * x 1)) = (fun x ↦ ℓ + E * x 1) ∧
      ∂[1] (fun x : ℝ^2 ↦ ℓ * x 0 + E * (x 0 * x 1)) = (fun x ↦ E * x 0) := by
  constructor <;> funext y <;>
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt <;>
    simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_mul, partialDeriv_coord,
      partialDeriv_const] <;> simp

omit hP in
private theorem partialDeriv_affine (c E : ℝ) (i : Fin 2) :
    ∂[i] (fun x : ℝ^2 ↦ c + E * x 1) = (fun _ ↦ if i = 1 then E else 0) ∧
      ∂[i] (fun x : ℝ^2 ↦ E * x 0) = (fun _ ↦ if i = 0 then E else 0) := by
  constructor <;> funext y <;>
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt <;>
    simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_mul, partialDeriv_coord,
      partialDeriv_const] <;> fin_cases i <;> simp

omit hP in
private theorem contDiff_quadratic (ℓ E : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ^2 ↦ ℓ * x 0 + E * (x 0 * x 1)) :=
  (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).add
    (contDiff_const.mul ((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff))

/-- **Part I (7.12)**: the amplitude `c` of the rank-one correction makes `ε̄_x(0) = 0`. If `∂ₓε̄`
has the limit `ℓ` at the origin from the open upper half-plane, then `ℓ = 0`. Proof: on the open
half-plane `ω̄ + Δ(φ̄₁ + φ̄₂ + φ̄₃) = ε̄ + c Δ((x y²/2) χ_ε̂)`, so the derivative `∂ₓ` of the left
side has the limit `ℓ + c ∂ₓΔ((x y²/2) χ_ε̂)(0) = ℓ + c`, and this limit is `c` by the definition
of `c`. -/
private theorem eq_zero_of_tendsto_partialDeriv_poissonError {ℓ : ℝ}
    (h : Tendsto (∂[0] P.poissonError) (𝓝[upperHalfPlane] 0) (𝓝 ℓ)) : ℓ = 0 := by
  have hU := isOpen_upperHalfPlane
  have sK : ContDiff ℝ ∞ (laplacian streamCorrector) :=
    contDiff_laplacian_coord contDiff_streamCorrector
  have hcs : P.computedStream =
      fun x ↦ P.numericalStream x + P.streamCorrection * streamCorrector x := by
    funext x
    simp only [FrozenProfile.numericalStream]
    ring
  -- on the open half-plane, `ω̄ + Δ(φ̄₁ + φ̄₂ + φ̄₃) = ε̄ + c Δ((x y²/2) χ_ε̂)`
  have hg : EqOn (fun x ↦ P.vorticity x + laplacianWithin P.computedStream {y | 0 ≤ y 1} x)
      (fun x ↦ P.poissonError x + P.streamCorrection * laplacian streamCorrector x)
      upperHalfPlane := by
    intro x hx
    have hφ : ContDiffAt ℝ 2 P.numericalStream x :=
      (hP.numericalStream_regular.contDiffOn.contDiffAt
        (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx)).of_le (by norm_num)
    have hK : ContDiffAt ℝ 2 (fun y ↦ P.streamCorrection * streamCorrector y) x :=
      (contDiff_const.mul (contDiff_streamCorrector.of_le (by simp))).contDiffAt
    simp only [P.poissonError_eqOn hx,
      PDE.eqOn_laplacianWithin hU upperHalfPlane_subset_closed hx]
    rw [hcs, laplacian_add _ _ x hφ hK, laplacian_const_smul]
    ring
  have dε : DifferentiableOn ℝ P.poissonError upperHalfPlane :=
    (hP.contDiffOn_poissonError.mono upperHalfPlane_subset_closed).differentiableOn
      (by norm_num)
  have dK : DifferentiableOn ℝ (fun x ↦ P.streamCorrection * laplacian streamCorrector x)
      upperHalfPlane :=
    ((contDiff_const.mul sK).differentiable (by simp)).differentiableOn
  have hK0 : Tendsto (∂[0] (laplacian streamCorrector)) (𝓝[upperHalfPlane] 0) (𝓝 1) := by
    rw [← partialDeriv_laplacian_streamCorrector_zero]
    exact ((sK.partialDeriv (k := ∞) 0).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  -- `∂ₓ(ω̄ + Δ(φ̄₁ + φ̄₂ + φ̄₃))` tends to `ℓ + c`, and its limit is `c` by definition
  have hd : Tendsto (∂[0] fun x ↦ P.vorticity x + laplacianWithin P.computedStream {y | 0 ≤ y 1} x)
      (𝓝[upperHalfPlane] 0) (𝓝 (ℓ + P.streamCorrection)) := by
    refine Tendsto.congr' (eventuallyEq_nhdsWithin_of_eqOn ?_).symm
      (by simpa only [mul_one] using h.add (hK0.const_mul P.streamCorrection))
    intro x hx
    rw [eqOn_partialDeriv hU hg 0 hx, eqOn_partialDeriv_add hU dε dK 0 hx,
      partialDeriv_const_mul_fun]
  have hc : P.streamCorrection = ℓ + P.streamCorrection := originLimit_eq_of_tendsto hd
  linarith

/-- **The second-order Taylor expansion of `ε̄`** at the origin: near the origin on the open upper
half-plane, `|ε̄ - ε̄_xy(0) x y| ≤ C |x|³` and `|∂ₓε̄ - ε̄_xy(0) y| ≤ C |x|²`. -/
private theorem exists_poissonError_taylor : ∃ C : ℝ, ∀ y ∈ nearHalfDisc,
    |P.poissonError y - mixedDerivAtOrigin P.poissonError * (y 0 * y 1)| ≤ C * ‖y‖ ^ 3 ∧
      |(∂[0] P.poissonError) y - mixedDerivAtOrigin P.poissonError * y 1| ≤ C * ‖y‖ ^ 2 := by
  have hU := isOpen_upperHalfPlane
  have sε := hP.isSmoothToBoundary_poissonError
  have oε := hP.parity_poissonError
  have cε : ContDiffOn ℝ 2 P.poissonError upperHalfPlane := sε.contDiffOn
  obtain ⟨L, hL⟩ := hP.exists_lipschitzOnWith_secondPartial
  set E := mixedDerivAtOrigin P.poissonError with hE
  obtain ⟨ℓ, tℓ⟩ := sε.exists_tendsto [0] (by simp)
  have t0 : Tendsto P.poissonError (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    sε.tendsto_zero_of_parity [] (by simp) oε (by norm_num)
  have t1 : Tendsto (∂[1] P.poissonError) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    sε.tendsto_zero_of_parity [1] (by simp) oε (by norm_num)
  have t00 : Tendsto (∂[0] (∂[0] P.poissonError)) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    sε.tendsto_zero_of_parity [0, 0] (by simp) oε (by norm_num)
  have t11 : Tendsto (∂[1] (∂[1] P.poissonError)) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    sε.tendsto_zero_of_parity [1, 1] (by simp) oε (by norm_num)
  obtain ⟨E', t01⟩ := sε.exists_tendsto [0, 1] (by simp)
  have hE' : E' = E := (originLimit_eq_of_tendsto t01).symm
  rw [hE'] at t01
  change Tendsto (∂[0] (∂[1] P.poissonError)) _ _ at t01
  have t10 : Tendsto (∂[1] (∂[0] P.poissonError)) (𝓝[upperHalfPlane] 0) (𝓝 E) :=
    t01.congr' (eventuallyEq_nhdsWithin_of_eqOn
      (Boussinesq.eqOn_partialDeriv_comm cε).symm)
  change Tendsto (∂[0] P.poissonError) _ _ at tℓ
  -- the remainder `e = ε̄ - ℓ x₁ - E x₁ x₂` and its derivatives on the open half-plane
  set p : ℝ^2 → ℝ := fun x ↦ ℓ * x 0 + E * (x 0 * x 1) with hp
  set e : ℝ^2 → ℝ := fun x ↦ P.poissonError x - p x with he
  have sp : ContDiff ℝ ∞ p := contDiff_quadratic ℓ E
  have p0 : ∂[0] p = fun x ↦ ℓ + E * x 1 := (partialDeriv_quadratic ℓ E).1
  have p1 : ∂[1] p = fun x ↦ E * x 0 := (partialDeriv_quadratic ℓ E).2
  have ce : ContDiffOn ℝ 2 e upperHalfPlane := cε.sub (sp.of_le (by simp)).contDiffOn
  set G : Fin 2 → ℝ^2 → ℝ := fun a ↦ ∂[a] e with hG
  have hGeq : ∀ a, EqOn (G a) (fun x ↦ (∂[a] P.poissonError) x - (∂[a] p) x) upperHalfPlane :=
    fun a ↦ eqOn_partialDeriv_sub hU (cε.differentiableOn (by norm_num))
      ((sp.differentiable (by simp)).differentiableOn) a
  have hG2 : ∀ a c, EqOn (∂[c] (G a))
      (fun x ↦ (∂[c] (∂[a] P.poissonError)) x - (∂[c] (∂[a] p)) x) upperHalfPlane :=
    fun a c ↦ eqOn_partialDeriv_partialDeriv_sub hU cε (sp.of_le (by simp)).contDiffOn c a
  have hpc : ∀ a c : Fin 2, ∂[c] (∂[a] p) = fun _ ↦ if a = c then 0 else E := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [p0]; simpa using (partialDeriv_affine ℓ E 0).1
    · rw [p0]; simpa using (partialDeriv_affine ℓ E 1).1
    · rw [p1]; simpa using (partialDeriv_affine ℓ E 0).2
    · rw [p1]; simpa using (partialDeriv_affine ℓ E 1).2
  -- Lipschitz second derivatives of `e` with limit zero
  have hLG : ∀ a c, LipschitzOnWith L (∂[c] (G a)) nearHalfDisc := by
    intro a c
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [hG2 a c hx.1, hG2 a c hy.1, hpc a c]
    simp only [dist_sub_right]
    exact (hL a c).dist_le_mul x hx y hy
  have hlim2 : ∀ a c, Tendsto (∂[c] (G a)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro a c
    refine Tendsto.congr' (eventuallyEq_nhdsWithin_of_eqOn (hG2 a c).symm) ?_
    rw [hpc a c]
    revert a c
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · simpa using t00
    · simpa using t10.sub_const E
    · simpa using t01.sub_const E
    · simpa using t11
  have hlim1 : ∀ a, Tendsto (G a) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro a
    refine Tendsto.congr' (eventuallyEq_nhdsWithin_of_eqOn (hGeq a).symm) ?_
    revert a
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [p0]
      have := tℓ.sub ((tendsto_const_nhds (x := ℓ)).add
        ((Boussinesq.tendsto_coord_upperHalfPlane 1).const_mul E))
      simpa using this
    · rw [p1]
      have := t1.sub ((Boussinesq.tendsto_coord_upperHalfPlane 0).const_mul E)
      simpa using this
  have hlim0 : Tendsto e (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have hp0 : Tendsto p (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have := ((Boussinesq.tendsto_coord_upperHalfPlane 0).const_mul ℓ).add
        (((Boussinesq.tendsto_coord_upperHalfPlane 0).mul
          (Boussinesq.tendsto_coord_upperHalfPlane 1)).const_mul E)
      simpa using this
    simpa using t0.sub hp0
  -- the bounds
  have hne : (𝓝[nearHalfDisc] (0 : ℝ^2)).NeBot := by
    rw [nhdsWithin_nearHalfDisc]
    exact Boussinesq.neBot_upperHalfPlane
  have hstar := fun x hx t ht ↦ smul_mem_nearHalfDisc (x := x) hx (t := t) ht
  have B1 : ∀ a c, ∀ y ∈ nearHalfDisc, ‖(∂[c] (G a)) y‖ ≤ L * ‖y‖ := by
    intro a c y hy
    have h := (hLG a c).norm_le_mul_norm_sub hne
      (by rw [nhdsWithin_nearHalfDisc]; exact hlim2 a c) hy
    simpa using h
  have dG : ∀ a, DifferentiableOn ℝ (G a) nearHalfDisc := fun a ↦
    ((ce.partialDeriv a hU (k := 1) (by norm_num)).differentiableOn one_ne_zero).mono
      nearHalfDisc_subset
  have B2 : ∀ a, ∀ y ∈ nearHalfDisc, ‖fderiv ℝ (G a) y‖ ≤ (2 * L) * ‖y - 0‖ ^ 1 := by
    intro a y hy
    refine (norm_fderiv_le_sum_norm_partialDeriv _ y).trans ?_
    rw [Fin.sum_univ_two, sub_zero, pow_one]
    linarith [B1 a 0 y hy, B1 a 1 y hy]
  have B3 : ∀ a, ∀ y ∈ nearHalfDisc, ‖G a y‖ ≤ (2 * L) * ‖y - 0‖ ^ (1 + 1) := fun a y hy ↦
    norm_le_mul_pow_succ_of_norm_fderiv_le isOpen_nearHalfDisc hstar (dG a)
      (by rw [nhdsWithin_nearHalfDisc]; exact hlim1 a) (by positivity) (B2 a) hy
  have de : DifferentiableOn ℝ e nearHalfDisc :=
    (ce.differentiableOn (by norm_num)).mono nearHalfDisc_subset
  have B4 : ∀ y ∈ nearHalfDisc, ‖fderiv ℝ e y‖ ≤ (4 * L) * ‖y - 0‖ ^ 2 := by
    intro y hy
    refine (norm_fderiv_le_sum_norm_partialDeriv _ y).trans ?_
    rw [Fin.sum_univ_two]
    have h0 := B3 0 y hy
    have h1 := B3 1 y hy
    simp only [hG] at h0 h1
    rw [show (1 + 1 : ℕ) = 2 from rfl] at h0 h1
    linarith
  have B5 : ∀ y ∈ nearHalfDisc, ‖e y‖ ≤ (4 * L) * ‖y - 0‖ ^ (2 + 1) := fun y hy ↦
    norm_le_mul_pow_succ_of_norm_fderiv_le isOpen_nearHalfDisc hstar de
      (by rw [nhdsWithin_nearHalfDisc]; exact hlim0) (by positivity) B4 hy
  -- the linear coefficient `ℓ = ε̄_x(0)` vanishes by the choice of the amplitude of (7.12)
  have hℓ : ℓ = 0 := hP.eq_zero_of_tendsto_partialDeriv_poissonError tℓ
  refine ⟨4 * L, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have hb := B5 y hy
    rw [sub_zero, show (2 + 1 : ℕ) = 3 from rfl, Real.norm_eq_abs] at hb
    convert hb using 2
    simp only [he, hp, hℓ]
    ring
  · have hb := B3 0 y hy
    rw [sub_zero, show (1 + 1 : ℕ) = 2 from rfl, Real.norm_eq_abs, hGeq 0 hy.1] at hb
    rw [p0, hℓ] at hb
    have hL0 : (0 : ℝ) ≤ L := L.val_nonneg
    calc |(∂[0] P.poissonError) y - E * y 1| = |(∂[0] P.poissonError) y - (0 + E * y 1)| := by
          ring_nf
      _ ≤ 2 * L * ‖y‖ ^ 2 := hb
      _ ≤ 4 * L * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]

/-! ### Part I (7.13): the quadratic vanishing of `ε̄` -/

/-- **Part I (7.13)**: the Poisson error `ε̄ = ω̄ + Δφ̄^N` of the numerical stream of (7.12)
vanishes to second order at the origin on the closed upper half-plane, `ε̄ = O(|x|²)`. Proof: the
Taylor expansion `ε̄ = ε̄_xy(0) x y + O(|x|³)` on the open half-plane
(`exists_poissonError_taylor`), with no linear term since the amplitude `c` of the rank-one
correction makes `ε̄_x(0) = 0`; the bound extends to the boundary by continuity. -/
theorem poissonError_vanishes : VanishesToOrder 2 P.poissonError := by
  obtain ⟨C, hC⟩ := hP.exists_poissonError_taylor
  set E := mixedDerivAtOrigin P.poissonError
  have hV : nearHalfDisc ∈ 𝓝[upperHalfPlane] (0 : ℝ^2) := by
    rw [← nhdsWithin_nearHalfDisc]
    exact self_mem_nhdsWithin
  have h1 : P.poissonError =O[𝓝[upperHalfPlane] 0] fun y ↦ ‖y‖ ^ 2 := by
    refine IsBigO.of_bound (|E| + |C|) ?_
    filter_upwards [hV] with y hy
    have hy1 : ‖y‖ < 1 := by simpa using hy.2
    have a0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
    have a1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
    have hm : |E * (y 0 * y 1)| ≤ |E| * ‖y‖ ^ 2 := by
      rw [abs_mul, abs_mul]
      calc |E| * (|y 0| * |y 1|) ≤ |E| * (‖y‖ * ‖y‖) := by gcongr
        _ = |E| * ‖y‖ ^ 2 := by ring
    have h32 : ‖y‖ ^ 3 ≤ ‖y‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg y) hy1.le (by norm_num)
    have hc : C * ‖y‖ ^ 3 ≤ |C| * ‖y‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h32 (abs_nonneg C))
    have hs := abs_sub_abs_le_abs_sub (P.poissonError y) (E * (y 0 * y 1))
    rw [Real.norm_eq_abs, norm_pow, norm_norm, add_mul]
    linarith [(hC y hy).1]
  exact isBigO_closedUpper_of_isBigO_upper hP.contDiffOn_poissonError.continuousOn h1

/-! ### Part II (C.19): the cubic vanishing of `ε̄₁` -/

/-- **Part II (C.19)**: the remainder `ε̄₁ = ε̄ - ε̄_xy(0) Δ((x y³/6) χ_ε̄)` of the Poisson error
vanishes to third order at the origin on the closed upper half-plane. So the velocity of `ε̄₁`
has the vanishing that the weighted estimates near the origin need. Proof: the Taylor expansion
`ε̄ = ε̄_xy(0) x y + O(|x|³)` on the open half-plane (`exists_poissonError_taylor`) and
`Δ((x y³/6) χ_ε̄) = x y + O(|x|³)`; the bound extends to the boundary by continuity. -/
theorem vanishesToOrder_poissonErrorRemainder : VanishesToOrder 3 P.poissonErrorRemainder := by
  obtain ⟨C, hC⟩ := hP.exists_poissonError_taylor
  set E := mixedDerivAtOrigin P.poissonError
  have hV : nearHalfDisc ∈ 𝓝[upperHalfPlane] (0 : ℝ^2) := by
    rw [← nhdsWithin_nearHalfDisc]
    exact self_mem_nhdsWithin
  have h1 : (fun y : ℝ^2 ↦ P.poissonError y - E * (y 0 * y 1)) =O[𝓝[upperHalfPlane] 0]
      fun y ↦ ‖y‖ ^ 3 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hV] with y hy
    rw [Real.norm_eq_abs, norm_pow, norm_norm]
    exact (hC y hy).1
  have h2 := (laplacian_poissonCorrector_sub_isBigO.const_mul_left E).mono
    (nhdsWithin_le_nhds (s := upperHalfPlane))
  have h3 : P.poissonErrorRemainder =O[𝓝[upperHalfPlane] 0] fun y ↦ ‖y‖ ^ 3 := by
    refine (h1.sub h2).congr' (Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
    simp only [FrozenProfile.poissonErrorRemainder, FrozenProfile.poissonErrorMixed]
    ring
  exact isBigO_closedUpper_of_isBigO_upper hP.contDiffOn_poissonErrorRemainder.continuousOn h3

/-- **`∂ₓε̄₁ = O(|x|²)`** on the closed upper half-plane, with the derivative within it: the input
of the quadratic vanishing of `∇ũ(ε̄₁)` (`vanishesToOrder_strainFreeVelocity_ux_of_decay`). -/
theorem vanishesToOrder_partialDerivWithin_poissonErrorRemainder :
    VanishesToOrder 2 (partialDerivWithin 0 P.poissonErrorRemainder {y | 0 ≤ y 1}) := by
  obtain ⟨C, hC⟩ := hP.exists_poissonError_taylor
  set E := mixedDerivAtOrigin P.poissonError
  have hHu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hV : nearHalfDisc ∈ 𝓝[upperHalfPlane] (0 : ℝ^2) := by
    rw [← nhdsWithin_nearHalfDisc]
    exact self_mem_nhdsWithin
  have h1 : (fun y : ℝ^2 ↦ (∂[0] P.poissonError) y - E * y 1) =O[𝓝[upperHalfPlane] 0]
      fun y ↦ ‖y‖ ^ 2 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hV] with y hy
    rw [Real.norm_eq_abs, norm_pow, norm_norm]
    exact (hC y hy).2
  have h2 := (partialDeriv_laplacian_poissonCorrector_sub_isBigO.const_mul_left E).mono
    (nhdsWithin_le_nhds (s := upperHalfPlane))
  have hε : ContDiffOn ℝ 2 P.poissonError upperHalfPlane :=
    hP.contDiffOn_poissonError.mono upperHalfPlane_subset_closed
  have hQ : ContDiff ℝ 2 (laplacian poissonCorrector) := contDiff_laplacian_poissonCorrector
  have h3 : partialDerivWithin 0 P.poissonErrorRemainder {y | 0 ≤ y 1} =O[𝓝[upperHalfPlane] 0]
      fun y ↦ ‖y‖ ^ 2 := by
    refine (h1.sub h2).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
    rw [PDE.partialDerivWithin_of_mem_nhds 0 hy']
    have he : P.poissonErrorRemainder =
        fun x ↦ P.poissonError x - E * laplacian poissonCorrector x := rfl
    rw [he, partialDeriv_sub ((hε.differentiableOn (by norm_num)) y hy |>.differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hy)) (((hQ.differentiable (by norm_num)) y).const_mul E),
      partialDeriv_const_mul_fun]
    ring
  exact isBigO_closedUpper_of_isBigO_upper
    ((hP.contDiffOn_poissonErrorRemainder.partialDerivWithin (m := 1) 0 hHu
      (by norm_num)).continuousOn) h3

/-! ### The strains of the parts of the Poisson error -/

/-- **`u_x(ε̄)(0) = u_x(ε̄₁)(0) = c_ω(ε̄₁)`**, Part I (5.92) and Part II (C.21): the stream
`ψ̄ - φ̄^N` of the Poisson error has the strain of the stream of `ε̄₁`, since `u_x(ε̄₂)(0) = 0`.
It turns the strain of the combined velocity into a functional that the tables bound. Proof: the
streams differ by a multiple of the corrector, which has zero strain, and
`streamStrain_poissonErrorRemainderStream`. -/
theorem streamStrain_poissonErrorStream :
    streamStrain P.poissonErrorStream = strainAtOrigin P.poissonErrorRemainder := by
  set E := mixedDerivAtOrigin P.poissonError
  have hψ : P.poissonErrorStream =
      ∑ k : Fin 2, ![1, -E] k • ![P.poissonErrorRemainderStream, poissonCorrector] k := by
    funext y
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, FrozenProfile.poissonErrorRemainderStream]
    ring
  have hc : ∀ k ∈ (Finset.univ : Finset (Fin 2)),
      ContDiffOn ℝ 2 (![P.poissonErrorRemainderStream, poissonCorrector] k) {x | 0 ≤ x 1} := by
    intro k _
    fin_cases k
    · exact hP.isHalfPlaneStream_poissonErrorRemainder.contDiffOn
    · exact (contDiff_poissonCorrector.of_le (by simp)).contDiffOn
  rw [hψ, streamStrain_sum_smul _ _ _ hc, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    hP.streamStrain_poissonErrorRemainderStream, streamStrain_poissonCorrector, mul_zero,
    add_zero]

/-- **`c_ω(ε̄) = c_ω(ε̄₁)`**: the strain functional of the Poisson error (used in Part I (D.11) as
`u_x(ε̄)(0)`) is that of `ε̄₁`, since `c_ω(ε̄₂) = 0`. Proof: `c_ω` is additive on the two parts,
whose strain integrands are integrable, and `strainAtOrigin_laplacian_poissonCorrector`. -/
theorem poissonStrain_eq : P.poissonStrain = strainAtOrigin P.poissonErrorRemainder := by
  set E := mixedDerivAtOrigin P.poissonError
  have h1 := integrableOn_strainKernel_mul_of_decay hP.isDecayingVorticity_poissonErrorRemainder
  have h2 : IntegrableOn (fun y ↦ strainKernel y * (fun x ↦ -(E * laplacian poissonCorrector x)) y)
      quadrant := by
    have := (integrableOn_strainKernel_mul_of_decay
      isDecayingVorticity_laplacian_poissonCorrector).const_mul (-E)
    have hq : IsOpen quadrant :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
    refine IntegrableOn.congr_fun this (fun y _ ↦ ?_) hq.measurableSet
    ring
  have he : P.poissonError =
      P.poissonErrorRemainder - fun x ↦ -(E * laplacian poissonCorrector x) := by
    funext y
    simp only [Pi.sub_apply, FrozenProfile.poissonErrorRemainder,
      FrozenProfile.poissonErrorMixed]
    ring
  have h0 : strainAtOrigin (fun x ↦ -(E * laplacian poissonCorrector x)) = 0 := by
    unfold strainAtOrigin
    have : (fun y ↦ strainKernel y * -(E * laplacian poissonCorrector y)) =
        fun y ↦ -E * (strainKernel y * laplacian poissonCorrector y) := by
      funext y
      ring
    rw [this, integral_const_mul]
    have h := strainAtOrigin_laplacian_poissonCorrector
    unfold strainAtOrigin at h
    have hπ : (4 / Real.pi) ≠ 0 := by positivity
    have : ∫ y in quadrant, strainKernel y * laplacian poissonCorrector y = 0 := by
      rcases mul_eq_zero.1 h with h' | h'
      · exact absurd (neg_eq_zero.1 h') hπ
      · exact h'
    rw [this]
    ring
  rw [FrozenProfile.poissonStrain, he, strainAtOrigin_sub h1 h2, h0, sub_zero]

/-- **`c̄_ω = c̄_ω^N + u_x(ε̄)(0)`**, Part I (5.91), (5.94) and Part II (C.20): the exact rate of
the profile differs from the numerical one by the strain of the Poisson error. -/
theorem vorticityRate_eq_add_poissonStrain :
    P.vorticityRate = P.numericalVorticityRate + P.poissonStrain := by
  rw [hP.vorticityRate_eq_add, hP.streamStrain_poissonErrorStream, hP.poissonStrain_eq]

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup

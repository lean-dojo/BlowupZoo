/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Context.StressClasses
import NavierStokes.Original.Waves.Physical.ResidualNaturality

/-!
# The slow base on a coarsest common integer cover

The base enters the correction cycles through a context on the common torus of Section 6.3. The
physical base, virtual stress, dyadic band and small parameter stay fixed, and only the integer
cover used in the graph operators changes. The forward real-lift map is the integer covering
matrix, with its norm.

## Main definitions

* `context`: the base context on the coarsest common cover.

## Main results

* `context_operator_bounds`: the common-cover context satisfies the operator bounds.
* `context_matches_physical`: its operators match the physical graph at each band.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.3: the common torus `H` of (6.17) and the factorization (6.18); the proof of Lemma 6.2,
  Step 1: the bounded matrix norms of `J_g^Δ`.
-/

open NavierStokes.BaseContextAssembly (Point)

noncomputable section

namespace NavierStokes.CommonBaseContext

open Set Function Filter WeightedClasses
open scoped ContDiff Topology BigOperators

/-- Scalar hypotheses on the chosen common index, including every low band. -/
structure IndexBounds (h : ℝ) (index : ℕ → ℕ) (K : ℕ) : Prop where
  /-- The selected index is at most the native index at each band. -/
  le_native : ∀ n, index n ≤ ChartScales.nativeIndex h n
  /-- The gap from the selected index to the native index is uniformly at most K. -/
  gap_le : ∀ n, ChartScales.nativeIndex h n - index n ≤ K

/-- The radial frequency `Λ^index Q_n^(d/2)` on the common cover, with `d` the radial exponent. -/
noncomputable def radialFrequency (h : ℝ) (index : ℕ → ℕ) (n : ℕ) : ℝ :=
  ChartScales.Lambda ^ index n * ChartScales.Q n ^ (ChartScales.radialExponent h / 2)

/-- The fast temporal coefficient `Tg^index Q_n^(1+h)` on the common cover. -/
noncomputable def fastCoefficient (h : ℝ) (index : ℕ → ℕ) (n : ℕ) : ℝ :=
  ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h)

/-- The radial reconstruction data on `[a, b]` with the radial exponent of `h`. -/
noncomputable def reconstruction (h : ℝ) (index : ℕ → ℕ) (a b : ℝ) (hab : a < b) :
    CorrectionState.ReconstructionData where
  exponent := ChartScales.radialExponent h
  inner := a
  outer := b
  inner_lt_outer := hab
  frequency := radialFrequency h index
  radialDirection := TorusInverse.vector .radial

/-- The graph operators on the common cover with the given index. -/
noncomputable def operators (h : ℝ) (index : ℕ → ℕ) (a b : ℝ) (hab : a < b) :
    MeanIncrementBounds.Operators Point :=
  CorrectionState.graphOperators (reconstruction h index a b hab) (ChartScales.epsilon h)
    (fastCoefficient h index) ((0, 1), 0) ((1, 0), 0) (TorusInverse.vector .temporal)

/-- The common-cover operators match the physical graph at each band. -/
theorem operators_match_physical (h : ℝ) (index : ℕ → ℕ) (a b : ℝ) (hab : a < b) (n : ℕ) :
    PhysicalResidualTZ.MatchesAtTZ (operators h index a b hab)
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (index n)) n := by
  constructor <;> rfl

/-- When the index is at most the native index, the common-cover operators satisfy the operator
bounds with loss κ on the moving strip. -/
private theorem operator_bounds {h : ℝ} (hh : 0 ≤ h) (U : LocalSignedRequest.SlowRegion (2 * h))
    {index : ℕ → ℕ} (hi : ∀ n, index n ≤ ChartScales.nativeIndex h n)
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) :
    MeanIncrementBounds.OperatorBounds (BaseContextAssembly.movingStrip hh U a b cL cR ha hcL hcR)
      (operators h index a b hab) ChartScales.kappa := by
  have hn := BaseContextAssembly.operator_bounds hh U ha hab hcL hcR
  refine ⟨hn.epsilon_eq, hn.radialProfile, hn.invRadius, ?_, ?_, hn.kappa_nonneg, hn.weight_le_one⟩
  · obtain ⟨C, hC, p, hp⟩ := hn.radialFrequency
    refine ⟨C, hC, p, fun n ↦ le_trans ?_ (hp n)⟩
    change ‖radialFrequency h index n‖ ≤ ‖ChartScales.radialCoefficient h n‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < radialFrequency h index n from
      mul_pos (pow_pos ChartScales.Lambda_pos _) (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _)),
      abs_of_pos (ChartScales.radialCoefficient_pos h n)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [ChartScales.Lambda_two_lt]) (hi n))
      (Real.rpow_nonneg (ChartScales.Q_pos n).le _)
  · obtain ⟨C, hC, p, hp⟩ := hn.fastCoefficient
    refine ⟨C, hC, p, fun n ↦ le_trans ?_ (hp n)⟩
    change ‖fastCoefficient h index n‖ ≤ ‖ChartScales.timeCoefficient h n‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < fastCoefficient h index n from
      mul_pos (pow_pos ChartScales.Tg_pos _) (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _)),
      abs_of_pos (ChartScales.timeCoefficient_pos h n)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ChartScales.Tg_one_lt.le (hi n))
      (Real.rpow_nonneg (ChartScales.Q_pos n).le _)

section Cover

/-- The cover power scales the radial torus direction by `Λ^k`. -/
theorem coverPower_radial (k : ℕ) :
    CommonCoverSolve.coverPower k (TorusInverse.vector .radial) =
      ChartScales.Lambda ^ k • TorusInverse.vector .radial := by
  rw [CommonCoverSolve.coverPower_apply]
  exact PhysicalGraphBounds.cover_pow_radialDirection k

/-- The cover power scales the temporal torus direction by `Tg^k`. -/
theorem coverPower_temporal (k : ℕ) :
    CommonCoverSolve.coverPower k (TorusInverse.vector .temporal) =
      ChartScales.Tg ^ k • TorusInverse.vector .temporal := by
  rw [CommonCoverSolve.coverPower_apply]
  exact PhysicalGraphBounds.cover_pow_timeDirection k

end Cover

section Context

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)

/-- Same base and stress; only the graph's integer index changes. -/
noncomputable def context (index : ℕ → ℕ) : CorrectionState.Context Point :=
  { BaseContextAssembly.nativeContext H v upper B with
    operators :=
        operators F.data.h index (PrimaryTargetBounds.leftRadius W)
          (PrimaryTargetBounds.rightRadius W)
      (PrimaryTargetBounds.radii_ordered W) }

/-- The common-cover context satisfies the operator bounds on the native strip. -/
theorem context_operator_bounds (U : LocalSignedRequest.SlowRegion (2 * F.data.h))
    {index : ℕ → ℕ} (hi : ∀ n, index n ≤ ChartScales.nativeIndex F.data.h n) :
    MeanIncrementBounds.OperatorBounds (BaseContextAssembly.nativeStrip W U)
      (context H v upper B index).operators ChartScales.kappa :=
  operator_bounds F.data.h_pos.le U hi (PrimaryTargetBounds.leftRadius_pos W)
    (PrimaryTargetBounds.radii_ordered W)
        (div_pos (AnnularSlowBase.edgeExponent_pos W) (by norm_num))
        zero_lt_one

/-- The common-cover base satisfies the base bounds on the native strip. -/
theorem context_base_bounds (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) (index : ℕ → ℕ) :
    MeanIncrementBounds.BaseBounds (BaseContextAssembly.nativeStrip W U)
        (context H v upper B index).base :=
  BaseContextAssembly.base_bounds H v upper B U

/-- The common-cover base is smooth at positive radius. -/
theorem context_base_smooth (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) (index : ℕ → ℕ) :
    MeanIncrementBounds.SmoothTriple (LocalRankDefect.positiveDomain U.carrier)
        (context H v upper B index).base :=
  BaseContextAssembly.base_smooth H v upper B U.carrier U.time_pos

/-- The common-cover operators are local. -/
theorem context_operators_local (U : Set Plane) (index : ℕ → ℕ) :
    LocalRankDefect.LocalOperators U (context H v upper B index).operators := by
  refine ⟨rfl, fun x hx ↦ ?_⟩
  change ContDiffWithinAt ℝ ∞ (fun y : Point ↦
    ChartScales.radialExponent F.data.h * y.1 ^ (ChartScales.radialExponent F.data.h - 1)) _ x
  exact (contDiffAt_const.mul (contDiffAt_fst.rpow_const_of_ne hx.1.ne')).contDiffWithinAt

/-- All three base components are slow on any slow set. -/
theorem context_isSlow (U : Set Plane) (index : ℕ → ℕ) :
    LocalRankDefect.IsSlowOn U (context H v upper B index).base.radial ∧
    LocalRankDefect.IsSlowOn U (context H v upper B index).base.angular ∧
    LocalRankDefect.IsSlowOn U (context H v upper B index).base.axial :=
  ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- The common-cover operators match the physical graph at each band. -/
theorem context_matches_physical (index : ℕ → ℕ) (n : ℕ) :
    PhysicalResidualTZ.MatchesAtTZ (context H v upper B index).operators
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) F.data.h (index n)) n :=
  operators_match_physical _ _ _ _ _ _

/-- The radial base component is `Q_n^A` times the radial physical velocity. -/
theorem context_radial_physical (index : ℕ → ℕ) (n : ℕ) (x : Point) :
    (context H v upper B index).base.radial n x = ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
      AnnularSlowBase.velocity H v upper B (BaseContextAssembly.physicalPoint F.data.h n x) 0 := rfl

/-- At positive `T` and `R`, the angular base component is `Q_n^A` times the angular physical
velocity. -/
theorem context_angular_physical (index : ℕ → ℕ) (n : ℕ) {x : Point}
    (hT : 0 < x.2.1.1) (hR : 0 < x.1) :
    (context H v upper B index).base.angular n x = ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
      AnnularSlowBase.velocity H v upper B (BaseContextAssembly.physicalPoint F.data.h n x) 1 :=
  BaseContextAssembly.angularBase_physical H v upper B n hT hR

/-- At positive `T`, the axial base component is `Q_n^A` times the axial physical velocity. -/
theorem context_axial_physical (index : ℕ → ℕ) (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) :
    (context H v upper B index).base.axial n x = ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
      AnnularSlowBase.velocity H v upper B (BaseContextAssembly.physicalPoint F.data.h n x) 2 :=
  BaseContextAssembly.axialBase_physical H v upper B n hT

/-- The virtual stresses are smooth, periodic and supported in the moving primary window. -/
theorem context_stress_properties (U : LocalSignedRequest.SlowRegion (2 * F.data.h))
    (index : ℕ → ℕ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun x ↦ ((context H v upper B index).virtualTheta n x,
      (context H v upper B index).virtualAxial n x)) (PhysicalMeanDomain.slowDomain U.carrier) ∧
    PhysicalMeanDomain.PeriodicOn U.carrier ((context H v upper B index).virtualTheta n) ∧
    PhysicalMeanDomain.PeriodicOn U.carrier ((context H v upper B index).virtualAxial n) ∧
    LocalSignedRequest.MovingSupport (PrimaryTargetBounds.leftRadius W)
        (PrimaryTargetBounds.rightRadius W)
      (2 * F.data.h) U.carrier ((context H v upper B index).virtualTheta n) ∧
    LocalSignedRequest.MovingSupport (PrimaryTargetBounds.leftRadius W)
        (PrimaryTargetBounds.rightRadius W)
      (2 * F.data.h) U.carrier ((context H v upper B index).virtualAxial n) :=
  ⟨BaseContextAssembly.virtualStress_smooth H v upper B U.carrier U.time_pos n,
    fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
    (BaseContextAssembly.virtualStress_movingSupport H v upper B U n).1,
    (BaseContextAssembly.virtualStress_movingSupport H v upper B U n).2⟩

/-- On the full true cone, both virtual stresses lie in the mean class of order one. -/
theorem context_stress_classes (hcone : LeadingStressWeights.FullTrueCone v)
    (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) (index : ℕ → ℕ) :
    MeanClass (BaseContextAssembly.nativeStrip W U) 1 (context H v upper B index).virtualTheta ∧
    MeanClass (BaseContextAssembly.nativeStrip W U) 1 (context H v upper B index).virtualAxial :=
  BaseStressClasses.virtualStress_components H v hcone upper B U

/-- Beyond the leading stress, both virtual stresses lie in the mean class of order two. -/
theorem context_higher_stress_classes (U : LocalSignedRequest.SlowRegion (2 * F.data.h))
    (index : ℕ → ℕ) :
    MeanClass (BaseContextAssembly.nativeStrip W U) 2
      (fun n x ↦ (context H v upper B index).virtualTheta n x -
        (BaseContextAssembly.leadingVirtualStress H v n x).1) ∧
    MeanClass (BaseContextAssembly.nativeStrip W U) 2
      (fun n x ↦ (context H v upper B index).virtualAxial n x -
        (BaseContextAssembly.leadingVirtualStress H v n x).2) :=
  BaseStressClasses.higherStress_components H v upper B U

end Context

end NavierStokes.CommonBaseContext

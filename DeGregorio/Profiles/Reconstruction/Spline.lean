/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.Data.Replay
public import PDE.Analysis.Approximation.Splines.HermiteOriginRegularity
public import PDE.Analysis.Approximation.Splines.HermiteRightRegularity
public import PDE.Analysis.Fourier.HilbertTransform.RealPair.PrincipalValue
public import PDE.Analysis.Approximation.Splines.HermiteSystem
public import PDE.Analysis.Approximation.Splines.HermiteEndpointFlattening

/-!
# From the stored values to a compact vorticity and its velocity

The thirty binary64 smoothing sweeps supply the values at the 8001 knots.
For any shared slope vector, Hermite interpolation and odd reflection give
a compact `H¹` function on the real line. Integrating its Hilbert
transform constructs the normalized velocity and proves the Biot–Savart
relation used by the De Gregorio equation.

The slopes remain an argument: the public input does not contain the slope
vector produced by the original solve. Interior `C²` regularity requires
the exact slope equations and the natural row at the origin.

The reference itself is exact. On the positive half of the support the knots are
`xᵢ = i/800`, `0 ≤ i ≤ 8000`, the values are the exact reals of the samples after the thirty
sweeps, and `exactSlopes` solves the Hermite slope system with the natural row at the origin
and the prescribed backward difference at `x = 10`. Hermite interpolation, odd reflection and
zero extension give `f₀ = interpolatedProfile exactSlopes`, with velocity `U₀(x) = ∫₀ˣ H f₀`.
The stored candidate slopes only approximate `exactSlopes`: the checked slope residual bounds
their distance, and every later enclosure carries that error before it becomes a statement
about `f₀`.

The endpoint slopes are nonzero, so `f₀` is globally Lipschitz and `H¹`, and `C²` inside
`(-10, 10)`, but not `C²` across `±10`. The interior derivative traces proved here for arbitrary
slopes account for those corners. The reference is defined here, before the slope and factor
certificates are checked, and the sign proofs of `Reconstruction.Signs` come after the slope
certificate, so the certificate modules can use the spline without importing conclusions that
depend on them.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.1, the cubic spline profile with odd extension and the second-order endpoint slope,
  and Section 4.1.2, its regularity.
-/

@[expose] public section

noncomputable section

open Filter Set PDE.Analysis CAS.Splines
open scoped Topology NNReal Sobolev

namespace DeGregorio.Profiles

/-- The function obtained by Hermite interpolation, odd reflection, and zero extension.
The endpoint slopes may be nonzero. -/
def interpolatedProfile (slopes : Fin 8001 → ℝ) : ℝ → ℝ :=
  (referenceInput slopes).compactOddProfile referenceMesh

/-- The interpolated vorticity has odd parity on the entire real line. -/
theorem odd_interpolatedProfile (slopes : Fin 8001 → ℝ) :
    Function.Odd (interpolatedProfile slopes) :=
  (referenceInput slopes).compactOddProfile_neg referenceMesh

/-- An odd function minus the interpolated profile is odd. -/
theorem odd_sub_interpolatedProfile {g : ℝ → ℝ} (hg : Function.Odd g)
    (slopes : Fin 8001 → ℝ) : Function.Odd (fun x ↦ g x - interpolatedProfile slopes x) := by
  intro x
  change g (-x) - interpolatedProfile slopes (-x) = -(g x - interpolatedProfile slopes x)
  rw [hg x, odd_interpolatedProfile slopes x, neg_sub_neg, neg_sub]

/-- Every coarse knot recovers its value after the thirty binary64 smoothing sweeps. -/
theorem interpolatedProfile_knot (slopes : Fin 8001 → ℝ) (i : Fin 8001) :
    interpolatedProfile slopes ((i.val : ℝ) / 800) =
      FloatLib.Floats.Formats.BinaryInterchange.Model.toReal (smoothedProfile 30 i) :=
  (referenceInput slopes).compactOddProfile_knot referenceMesh referenceMesh_endpoints.1
    (referenceInput_endpoints slopes).1 i

/-- The extended vorticity vanishes outside the open interval `(-10,10)`. -/
theorem interpolatedProfile_eq_zero (slopes : Fin 8001 → ℝ) {x : ℝ}
    (hx : 10 ≤ |x|) : interpolatedProfile slopes x = 0 := by
  apply (referenceInput slopes).compactOddProfile_eq_zero referenceMesh referenceMesh_endpoints.1
    (referenceInput_endpoints slopes).1 (referenceInput_endpoints slopes).2
  simpa only [referenceMesh_endpoints.2] using hx

/-- A function that vanishes on `[10, ∞)` still vanishes there after the interpolated profile is
subtracted. -/
theorem sub_interpolatedProfile_eq_zero {g : ℝ → ℝ} (hg : ∀ x, 10 ≤ x → g x = 0)
    (slopes : Fin 8001 → ℝ) : ∀ x, 10 ≤ x → g x - interpolatedProfile slopes x = 0 := by
  intro x hx
  rw [hg x hx, interpolatedProfile_eq_zero slopes (hx.trans (le_abs_self x)), sub_self]

/-- Shared Hermite slopes give a global Lipschitz bound, including the support boundary. -/
theorem exists_lipschitzWith_interpolatedProfile (slopes : Fin 8001 → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (interpolatedProfile slopes) :=
  (referenceInput slopes).exists_lipschitzWith_compactOddProfile referenceMesh
    referenceMesh_endpoints.1

/-- The zero endpoint values make the odd extension compactly supported. -/
theorem hasCompactSupport_interpolatedProfile (slopes : Fin 8001 → ℝ) :
    HasCompactSupport (interpolatedProfile slopes) :=
  (referenceInput slopes).hasCompactSupport_compactOddProfile referenceMesh
    referenceMesh_endpoints.1
    (referenceInput_endpoints slopes).1 (referenceInput_endpoints slopes).2

/-- The interpolated profile as an `H¹` element, with its weak derivative. -/
def interpolatedProfileH1 (slopes : Fin 8001 → ℝ) :
    W^{1,2}(ℝ^1) :=
  (referenceInput slopes).compactOddProfileH1 referenceMesh referenceMesh_endpoints.1
    (referenceInput_endpoints slopes).1 (referenceInput_endpoints slopes).2

/-- The slope equations give interior `C²` regularity, including all knots and the origin.
No zero derivative is imposed at either exterior endpoint. -/
theorem contDiffOn_two_interpolatedProfile (slopes : Fin 8001 → ℝ)
    (heq : (referenceInput slopes).C2SlopeEquations referenceMesh)
    (hnatural : (referenceInput slopes).NaturalOriginRow referenceMesh) :
    ContDiffOn ℝ 2 (interpolatedProfile slopes) (Ioo (-10) 10) := by
  simpa only [referenceMesh_endpoints.2, interpolatedProfile] using
    (referenceInput slopes).contDiffOn_two_compactOddProfile referenceMesh referenceMesh_endpoints.1
      (referenceInput_endpoints slopes).1 heq hnatural

/-- Shared first jets determine the right origin trace for any slope vector.
The natural origin row and the interior second-jet equations are not needed. -/
theorem tendsto_deriv_interpolatedProfile_origin (slopes : Fin 8001 → ℝ) :
    Tendsto (deriv (interpolatedProfile slopes)) (𝓝[>] 0) (𝓝 (slopes 0)) := by
  let data := referenceInput slopes
  have hmem : (0 : ℝ) ∈ Icc (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0) := by
    norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot]
  have hd : deriv (data.assembledEvaluator referenceMesh) 0 = slopes 0 := by
    rw [data.deriv_assembledEvaluator_eq_piece referenceMesh 0 hmem]
    have hs := data.slope_left referenceMesh 0
    change ((data.polynomialData referenceMesh).piece 0).derivative.eval
      (referenceMesh.panelLeft 0) = slopes 0 at hs
    simpa only [show referenceMesh.panelLeft 0 = 0 from referenceMesh_endpoints.1] using hs
  have ht : Tendsto (deriv (data.assembledEvaluator referenceMesh)) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv (data.assembledEvaluator referenceMesh) 0)) :=
    ((data.contDiff_assembledEvaluator referenceMesh).continuous_deriv_one.tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [hd] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsGT_iff_exists_Ioo_subset).mpr
    ⟨10, by norm_num, subset_rfl⟩] with x hx
  have he := PDE.Analysis.Calculus.compactOddExtension_eventuallyEq
    (L := referenceMesh.knot (Fin.last 8000))
    (data.assembledEvaluator_zero referenceMesh referenceMesh_endpoints.1
      (referenceInput_endpoints slopes).1)
    (by simpa only [referenceMesh_endpoints.2] using
      (hx : x ∈ Ioo (0 : ℝ) 10))
  change interpolatedProfile slopes =ᶠ[𝓝 x] data.assembledEvaluator referenceMesh at he
  exact he.deriv_eq.symm

/-- The left derivative trace is the prescribed last slope for any slope vector.
This is a limit from inside the support, allowing the zero extension's corner. -/
theorem tendsto_deriv_interpolatedProfile_left (slopes : Fin 8001 → ℝ) :
    Tendsto (deriv (interpolatedProfile slopes)) (𝓝[<] 10)
      (𝓝 (slopes (Fin.last 8000))) := by
  let data := referenceInput slopes
  have hmem : (10 : ℝ) ∈ Icc (referenceMesh.panelLeft (Fin.last 7999))
      (referenceMesh.panelRight (Fin.last 7999)) := by
    norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot]
  have hd : deriv (data.assembledEvaluator referenceMesh) 10 = slopes (Fin.last 8000) := by
    rw [data.deriv_assembledEvaluator_eq_piece referenceMesh (Fin.last 7999) hmem]
    have hs := data.slope_right referenceMesh (Fin.last 7999)
    change ((data.polynomialData referenceMesh).piece (Fin.last 7999)).derivative.eval
      (referenceMesh.panelRight (Fin.last 7999)) = slopes (Fin.last 8000) at hs
    simpa only [show referenceMesh.panelRight (Fin.last 7999) = 10
      from referenceMesh_endpoints.2] using hs
  have ht : Tendsto (deriv (data.assembledEvaluator referenceMesh)) (𝓝[<] (10 : ℝ))
      (𝓝 (deriv (data.assembledEvaluator referenceMesh) 10)) :=
    ((data.contDiff_assembledEvaluator referenceMesh).continuous_deriv_one.tendsto 10).mono_left
      nhdsWithin_le_nhds
  rw [hd] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨0, by norm_num, subset_rfl⟩] with x hx
  have he := PDE.Analysis.Calculus.compactOddExtension_eventuallyEq
    (L := referenceMesh.knot (Fin.last 8000))
    (data.assembledEvaluator_zero referenceMesh referenceMesh_endpoints.1
      (referenceInput_endpoints slopes).1)
    (by simpa only [referenceMesh_endpoints.2] using
      (hx : x ∈ Ioo (0 : ℝ) 10))
  change interpolatedProfile slopes =ᶠ[𝓝 x] data.assembledEvaluator referenceMesh at he
  exact he.deriv_eq.symm

/-- The velocity obtained by integrating the principal value from the origin. -/
def interpolatedVelocity (slopes : Fin 8001 → ℝ) : ℝ → ℝ :=
  hilbertPVVelocity (interpolatedProfile slopes)

/-- The velocity has the prescribed normalization at the origin. -/
theorem interpolatedVelocity_zero (slopes : Fin 8001 → ℝ) :
    interpolatedVelocity slopes 0 = 0 :=
  hilbertPVVelocity_zero _

/-- The principal value is the classical velocity gradient at every real point. -/
theorem hasDerivAt_interpolatedVelocity (slopes : Fin 8001 → ℝ) (x : ℝ) :
    HasDerivAt (interpolatedVelocity slopes) (hilbertPV (interpolatedProfile slopes) x) x :=
  hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport
    (exists_lipschitzWith_interpolatedProfile slopes).choose_spec
    (hasCompactSupport_interpolatedProfile slopes) x

/-- The reconstructed velocity is globally `C¹`, even when the vorticity slope jumps
at the boundary of its support. -/
theorem contDiff_one_interpolatedVelocity (slopes : Fin 8001 → ℝ) :
    ContDiff ℝ 1 (interpolatedVelocity slopes) :=
  contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport
    (exists_lipschitzWith_interpolatedProfile slopes).choose_spec
    (hasCompactSupport_interpolatedProfile slopes)

/-- The concrete interpolated vorticity and classical velocity gradient satisfy the
spectral Biot–Savart relation used by the evolution equation. -/
theorem isHilbertPair_interpolatedProfile (slopes : Fin 8001 → ℝ) :
    _root_.PDE.Analysis.IsHilbertPair
      (interpolatedProfile slopes) (deriv (interpolatedVelocity slopes)) :=
  _root_.PDE.Analysis.isHilbertPair_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport
    (exists_lipschitzWith_interpolatedProfile slopes).choose_spec
    (hasCompactSupport_interpolatedProfile slopes)

end DeGregorio.Profiles
end
end

/-!
## Exact slopes for the reconstructed profile

The smoothed nodal values determine a unique exact spline once we impose
zero curvature at the origin and the final backward-difference slope.
Strict diagonal dominance of the Hermite system gives the slopes and their
equations. The resulting compact odd profile is C² throughout `(-10,10)`.

The mesh is the exact `i/800`. A computed slope vector is compared with these
exact slopes through numerical residual certificates.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines
open FloatLib.Floats.Formats.BinaryInterchange

namespace DeGregorio.Profiles

/-- The unique exact Hermite slopes for the smoothed values, with a natural
origin row and the prescribed final backward difference. -/
def exactSlopes : Fin 8001 → ℝ :=
  HermiteSlopeSystem.slopes referenceMesh (fun i ↦ Model.toReal (smoothedProfile 30 i))
    (HermiteSlopeSystem.backwardDifference
      (fun i ↦ Model.toReal (smoothedProfile 30 i)) (1 / 800))

/-- The chosen slopes match the second derivatives at every interior knot. -/
theorem c2SlopeEquations_exactSlopes :
    (referenceInput exactSlopes).C2SlopeEquations referenceMesh :=
  (HermiteSlopeSystem.slopes_conditions referenceMesh
    (fun i ↦ Model.toReal (smoothedProfile 30 i))
    (HermiteSlopeSystem.backwardDifference
      (fun i ↦ Model.toReal (smoothedProfile 30 i)) (1 / 800))).interior

/-- The first cubic has zero second derivative at the origin. This is the
compatibility condition for its odd extension to be C² across zero. -/
theorem naturalOriginRow_exactSlopes :
    (referenceInput exactSlopes).NaturalOriginRow referenceMesh := by
  have h := (HermiteSlopeSystem.slopes_conditions referenceMesh
      (fun i ↦ Model.toReal (smoothedProfile 30 i))
      (HermiteSlopeSystem.backwardDifference
        (fun i ↦ Model.toReal (smoothedProfile 30 i)) (1 / 800))).left_boundary
  change 2 * exactSlopes 0 + exactSlopes 1 = _ at h
  simpa only [HermiteData.NaturalOriginRow, referenceInput, HermiteSlopeSystem.width] using h

/-- The right slope is the exact backward difference of the last three values. -/
theorem exactSlopes_last :
    exactSlopes (Fin.last 8000) =
      HermiteSlopeSystem.backwardDifference
        (fun i ↦ Model.toReal (smoothedProfile 30 i)) (1 / 800) :=
  (HermiteSlopeSystem.slopes_conditions referenceMesh
    (fun i ↦ Model.toReal (smoothedProfile 30 i))
    (HermiteSlopeSystem.backwardDifference
      (fun i ↦ Model.toReal (smoothedProfile 30 i)) (1 / 800))).right_boundary

/-- The exact reconstructed profile is C² at all interior points, including
the origin and every mesh knot. The exterior endpoint corners are allowed. -/
theorem contDiffOn_two_interpolatedProfile_exactSlopes :
    ContDiffOn ℝ 2 (interpolatedProfile exactSlopes) (Ioo (-10) 10) :=
  contDiffOn_two_interpolatedProfile exactSlopes
    c2SlopeEquations_exactSlopes naturalOriginRow_exactSlopes

/-- The canonical profile's origin derivative is its first exact nodal slope. -/
theorem deriv_interpolatedProfile_exactSlopes_zero :
    deriv (interpolatedProfile exactSlopes) 0 = exactSlopes 0 :=
  (referenceInput exactSlopes).deriv_compactOddProfile_zero referenceMesh
    referenceMesh_endpoints.1

/-- The exact spline has its prescribed first slope as a classical derivative at zero. -/
theorem hasDerivAt_interpolatedProfile_exactSlopes_zero :
    HasDerivAt (interpolatedProfile exactSlopes) (exactSlopes 0) 0 := by
  have hd : DifferentiableAt ℝ (interpolatedProfile exactSlopes) 0 :=
    (contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
      (Ioo_mem_nhds (by norm_num) (by norm_num))).differentiableAt two_ne_zero
  exact hd.hasDerivAt.congr_deriv deriv_interpolatedProfile_exactSlopes_zero

end DeGregorio.Profiles
end
end

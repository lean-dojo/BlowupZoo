/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.HessianIntegrability
public import NavierStokes.Nonuniqueness.Profile.GradientIntegrability
public import PDE.Spaces.Sobolev.Calculus.IsolatedPoint
public import PDE.FDeriv.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Square-integrable second partial derivatives of the exact spectral velocity

At a point where a field is `C²`, every scalar second partial derivative of a component is a
coordinate of its Hessian. A field that is `C²` off the origin with a square-integrable Hessian
therefore has square-integrable scalar second partial derivatives; this applies to the Cartesian
velocity of every candidate with positive scale.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory SobolevSpace Filter PDE
open scoped ENNReal

/-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`. -/
local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on `ℝ^3 →L[ℝ] ℝ^3`, for the operator norm. -/
local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The operator norm on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`, where Hessians live. -/
local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`. -/
local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- At a `C²` point, a scalar component second partial is its vector Hessian coordinate. -/
theorem secondPartialDeriv_component_eq_hessian {U : ℝ^3 → ℝ^3} {x : ℝ^3}
    (hU : ContDiffAt ℝ 2 U x) (i j k : Fin 3) :
    PDE.partialDeriv k (PDE.partialDeriv j (fun y ↦ U y i)) x =
      (fderiv ℝ (fderiv ℝ U) x (EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ))) i := by
  have hc : ContDiffAt ℝ 2 (fun y ↦ U y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hU
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).iteratedFDeriv_comp_left hU
    (i := 2) (by norm_num)
  change iteratedFDeriv ℝ 2 (fun y ↦ U y i) x = _ at hproj
  rw [secondPartialDeriv_eq_iteratedFDeriv_apply k j hc, hproj]
  change (iteratedFDeriv ℝ 2 U x
    ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]) i = _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- For a field that is `C²` off zero with a square-integrable Hessian, every scalar
mixed second partial is square integrable. -/
theorem memLp_two_secondPartialDeriv_component_of_hessian {U : ℝ^3 → ℝ^3}
    (hU : ∀ {x : ℝ^3}, x ≠ 0 → ContDiffAt ℝ 2 U x)
    (hH : MemLp (fderiv ℝ (fderiv ℝ U)) 2 volume) (i j k : Fin 3) :
    MemLp (PDE.partialDeriv k (PDE.partialDeriv j (fun x ↦ U x i))) 2 volume := by
  let T : (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((ContinuousLinearMap.apply ℝ (ℝ^3) (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (ℝ^3 →L[ℝ] ℝ^3) (EuclideanSpace.single k (1 : ℝ))))
  apply MemLp.ae_eq ?_ (hH.continuousLinearMap_comp T)
  filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
  exact (secondPartialDeriv_component_eq_hessian (hU hx) i j k).symm

/-- Every scalar mixed second partial of the actual Cartesian velocity belongs to `L²`. -/
theorem CandidateCoefficients.memLp_two_secondPartialDeriv_cartesianVelocity_component
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (i j k : Fin 3) :
    MemLp (PDE.partialDeriv k (PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i)))
      2 volume :=
  memLp_two_secondPartialDeriv_component_of_hessian
    (fun hx ↦ (B.contDiffAt_cartesianVelocity hx).of_le (by simp))
    (B.memLp_two_hessian_cartesianVelocity hscale) i j k

end NavierStokes.SpectralProfile

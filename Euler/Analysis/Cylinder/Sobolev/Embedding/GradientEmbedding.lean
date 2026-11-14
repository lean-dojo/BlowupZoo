/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Sobolev.Embedding.SpatialEmbedding
public import Euler.Mean.Solenoidal.Space

/-!
# The constant-angle embedding preserves gradient spaces

A compact spatial test `φ` gives the angle-independent cylinder test `φ ∘ fst`, whose lifted
gradient is `κ ∇φ`. The bounded constant-angle embedding therefore carries the closure of the
spatial gradients into `gradientSpace κ m` after scaling by `κ`.

## Main definitions

* `scalarLift`: a spatial scalar extended constantly in the angle

## Main results

* `scalarLift_compact`: the extension of a compact scalar has compact support
* `scalarLift_smooth`: the extension of a smooth scalar has smooth local lifts
* `scalarLift_gradient`: the lifted gradient of the extension is `κ ∇φ`
* `smul_embedding_gradient_mem`: `κ` times the embedding of a spatial gradient lies in the lifted
  gradient space

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSpatialEmbedding

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
open scoped ContDiff Gradient
open PDE

variable (P : ℝ) [Fact (0 < P)]

/-- A spatial scalar extended constantly in the angle. -/
def scalarLift (φ : ℝ^3 → ℝ) : LiftDomain P → ℝ := fun z ↦ φ z.1

/-- The extension of a compact scalar has compact support. -/
private theorem scalarLift_compact (φ : ℝ^3 → ℝ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (scalarLift P φ) := by
  apply HasCompactSupport.intro (hφ.prod (isCompact_univ : IsCompact (univ : Set (AddCircle P))))
  intro z hz
  change φ z.1 = 0
  exact image_eq_zero_of_notMem_tsupport (by simpa only [mem_prod,mem_univ,and_true] using hz)

omit [Fact (0 < P)] in
/-- The extension of a smooth scalar has smooth local lifts. -/
private theorem scalarLift_smooth (φ : ℝ^3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : LiftDomain P) :
    ContDiff ℝ ∞ (localLift P (scalarLift P φ) z) :=
  hφ.comp (contDiff_const.add contDiff_fst)

omit [Fact (0 < P)] in
/-- The lifted gradient of the extension is `κ ∇φ`. -/
private theorem scalarLift_gradient (κ : ℝ) (m : ℝ^3) (φ : ℝ^3 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (z : LiftDomain P) :
    liftedGradient P κ m (scalarLift P φ) z = κ • ∇ φ z.1 := by
  have hh : HasFDerivAt (fun y : LiftTangent ↦ z.1+y.1) (fst ℝ ℝ^3 ℝ) 0 :=
    hasFDerivAt_fst.const_add z.1
  have hf : HasFDerivAt φ (fderiv ℝ φ z.1) (z.1+(0 : LiftTangent).1) := by
    simpa only [Prod.fst_zero,add_zero] using ((hφ.differentiable (by simp)) z.1).hasFDerivAt
  have h := hf.comp (0 : LiftTangent) hh
  have hd : fderiv ℝ (localLift P (scalarLift P φ) z) 0 =
      (fderiv ℝ φ z.1).comp (fst ℝ ℝ^3 ℝ) := by
    convert! h.fderiv using 1
  ext i
  change κ * (fderiv ℝ (localLift P (scalarLift P φ) z) 0) (EuclideanSpace.single i 1,0) +
    m i * (fderiv ℝ (localLift P (scalarLift P φ) z) 0) (0,1) = κ * ∇ φ z.1 i
  rw [hd, ← fderiv_apply_single_one_eq_gradient_apply]
  change κ * fderiv ℝ φ z.1 (EuclideanSpace.single i 1) + m i * fderiv ℝ φ z.1 0 = _
  rw [map_zero,mul_zero,add_zero]

/-- `κ` times the embedding of a spatial gradient lies in the lifted gradient space. -/
theorem smul_embedding_gradient_mem (κ : ℝ) (m : ℝ^3)
    (g : EulerMeanSolenoidal.L2) (hg : g ∈ EulerMeanSolenoidal.gradientSpace) :
    κ • embedding P g ∈ gradientSpace P κ m := by
  let L : EulerMeanSolenoidal.L2 →L[ℝ] LiftL2 P := κ • embedding P
  let K := (gradientSpace P κ m).comap L.toLinearMap
  have hgen : Submodule.span ℝ EulerMeanSolenoidal.gradientGenerators ≤ K := by
    apply Submodule.span_le.mpr
    rintro u ⟨φ,hφc,hφs,hu⟩
    change κ • embedding P u ∈ gradientSpace P κ m
    apply testGradient_mem P κ m
    refine ⟨scalarLift P φ,⟨scalarLift_compact P φ hφc,scalarLift_smooth P φ hφs⟩,?_⟩
    filter_upwards [Lp.coeFn_smul κ (embedding P u),lift_ae P u,
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ^3))
        (ν := (volume : Measure (AddCircle P)))).ae hu] with z hs hl hz
    change (κ • embedding P u) z = _
    rw [hs]
    change κ • embedding P u z = _
    rw [show embedding P u z = u z.1 from hl,hz,scalarLift_gradient P κ m φ hφs]
  have hclosed : IsClosed (K : Set EulerMeanSolenoidal.L2) :=
    (gradientSpace_closed P κ m).preimage L.continuous
  exact ((Submodule.span ℝ EulerMeanSolenoidal.gradientGenerators).topologicalClosure_minimal
    hgen hclosed) hg

end Euler.CylinderSpatialEmbedding

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Lp.FiniteTensorReconstruction
public import Euler.Mean.Classical.WordBounds
public import Euler.Mean.Reconstruction.Path.SpatialRepresentative
public import Euler.Analysis.Lp.Smooth.Field.Algebra

/-!
# Smooth L² fields from translation orbits

For an L² field with smooth translation orbit, every derivative tensor of the smooth
representative is in L², and its L² class is built from the strong coordinate derivatives. A
continuous-time path with smooth orbit has every tensor jet continuous in time. This packages
the reconstructed fields in the `SmoothL2Field` interface used downstream.

## Main definitions

* `orbitTensorLp`: the L² tensor jets of a field with smooth orbit.
* `smoothL2Field`: the packaged smooth L² field.

## Main results

* `representative_iteratedFDeriv_memLp`: the derivatives of the representative are in L².
* `smoothL2Field_path_jet_continuous`: the jets of a path with smooth orbit are continuous in time.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanSmoothRepresentative

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  Euler.MeanClassicalWordBounds Euler.ParameterWordGevrey Euler.LpFiniteTensor
  Euler.MeanTimeContinuousTranslation
open scoped ContDiff

/-- The tensor-valued L² field assembled from strong derivatives. -/
def orbitTensorLp (u : L2) (n : ℕ) : Lp (ℝ^3 [×n]→L[ℝ] ℝ^3) 2 (volume : Measure ℝ^3) :=
  tensorLpReassembly (volume : Measure ℝ^3) n (fun w ↦ ordinaryWord basisVector u w)

/-- The L² tensor jet is almost everywhere the iterated derivative of the representative. -/
private theorem orbitTensorLp_ae (u : L2) (hu : SmoothOrbit u) (n : ℕ) :
    (orbitTensorLp u n : ℝ^3 → (ℝ^3 [×n]→L[ℝ] ℝ^3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (representative u hu) := by
  apply tensorLpReassembly_eq_ae
  intro w
  exact ordinaryWord_ae basisVector u hu w

/-- Every iterated derivative of the smooth representative is in L². -/
theorem representative_iteratedFDeriv_memLp (u : L2) (hu : SmoothOrbit u) (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n (representative u hu)) 2 (volume : Measure ℝ^3) :=
  (Lp.memLp (orbitTensorLp u n)).ae_eq (orbitTensorLp_ae u hu n)

/-- A smooth translation orbit produces a smooth spatial L² field. -/
@[expose]
def smoothL2Field (u : L2) (hu : SmoothOrbit u) : EulerLpTranslation.SmoothL2Field ℝ^3 where
  field := representative u hu
  smooth := representative_smooth u hu
  integrable := representative_iteratedFDeriv_memLp u hu

/-- The field of the packaged smooth L² field is the representative. -/
@[simp] theorem smoothL2Field_field (u : L2) (hu : SmoothOrbit u) (x : ℝ^3) :
    (smoothL2Field u hu).field x = representative u hu x := by rfl

/-- The L² class of the packaged field is the original field. -/
@[simp] theorem smoothL2Field_toLp (u : L2) (hu : SmoothOrbit u) :
    (smoothL2Field u hu).toLp = u := by
  apply Lp.ext
  exact (smoothL2Field u hu).toLp_ae.trans (representative_ae u hu).symm

/-- The jets of the packaged field are the orbit tensor jets. -/
@[simp] private theorem smoothL2Field_jetLp (u : L2) (hu : SmoothOrbit u) (n : ℕ) :
    (smoothL2Field u hu).jetLp n = orbitTensorLp u n := by
  apply Lp.ext
  exact ((smoothL2Field u hu).jetLp_ae n).trans (orbitTensorLp_ae u hu n).symm

/-- The tensor jet of a family is continuous when its coordinate derivatives along the standard
basis are continuous. -/
private theorem orbitTensorLp_continuous {K : Type*} [TopologicalSpace K]
    (u : K → L2) (n : ℕ)
    (h : ∀ w : Fin n → Fin 3, Continuous (fun t ↦ ordinaryWord basisVector (u t) w)) :
    Continuous (fun t ↦ orbitTensorLp (u t) n) :=
  (tensorLpReassembly (V := ℝ^3) (volume : Measure ℝ^3) n).continuous.comp (continuous_pi h)

/-- Every tensor jet of the reconstructed path is continuous in L². -/
theorem smoothL2Field_path_jet_continuous (T : ℝ)
    (p : C(Icc (0 : ℝ) T, L2))
    (hp : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a p)) (n : ℕ) :
    Continuous
    (fun t ↦ (smoothL2Field (p t) (pathTranslation_evaluation_contDiff T p hp t)).jetLp n) := by
  simp only [smoothL2Field_jetLp]
  apply orbitTensorLp_continuous
  intro w
  let q : C(Icc (0 : ℝ) T,L2) :=
    iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ pathTranslation T a p) 0 (fun i ↦ basisVector (w i))
  have he : (fun t ↦ ordinaryWord basisVector (p t) w) = q := by
    funext t
    unfold ordinaryWord wordDerivative
    rw [path_orbit_tensor_evaluation T p hp]
    rfl
  rw [he]
  exact q.continuous

end Euler.MeanSmoothRepresentative

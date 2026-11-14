/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Limits.CauchyInterpolation
public import Euler.Analysis.Fields.Tower.Graph.Gevrey

/-!
# Sobolev towers and smooth representatives

A `SobolevTower` is a continuous `L²` path with a continuous realization in every Sobolev
space `SobolevSpace 1 q`, all with the same value. Such a path has smooth spatial
representatives with continuous `L²` jets of every order. The representative comes from the
unit-cylinder lift, which is only a realization in a complete Sobolev space. Its `L²` class
is the prescribed path. This is how limits in §5.1 recover smooth fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory ContinuousLinearMap EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal Euler.MeanOrdinaryLift
  Euler.MeanSmoothRepresentative Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.LpFiniteTensor
open scoped ContDiff Topology

/-- A continuous `L²` path with coherent continuous Sobolev realizations of every order. -/
structure SobolevTower (T : ℝ) where
  /-- The underlying continuous `L²` path. -/
  field : C(Icc (0 : ℝ) T, EulerMeanSolenoidal.L2)
  /-- A continuous `H^q` path for every order `q`. -/
  realization : ∀ q, C(Icc (0 : ℝ) T, SobolevSpace 1 q)
  /-- Each realization has the path as its value. -/
  value_eq : ∀ q t, value 1 (realization q t) = ordinaryLift (field t)

namespace SobolevTower

variable {T : ℝ} (A : SobolevTower T)

/-- The cylinder field tower of a Sobolev tower. -/
def cylinder : Euler.AllOrderCorrectionData.FieldTower 1 T where
  field := ordinaryLift.toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T) A.field
  realization := A.realization
  value_eq := A.value_eq

/-- The smooth representative at time `t`. -/
@[expose] def smoothField (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 := A.cylinder.zeroGraphField t

/-- The `L²` class of the smooth representative is the prescribed path. -/
theorem smoothField_toLp (t : Icc (0 : ℝ) T) : (A.smoothField t).toLp = A.field t := by
  have ha : (ordinaryLift (A.field t) : LiftDomain 1 → ℝ^3) =ᵐ[liftMeasure 1]
      A.cylinder.pointField t := A.cylinder.pointField_ae t
  obtain ⟨f, hf, hfa⟩ := exists_smooth_of_lift (A.field t) (A.cylinder.pointField t)
    (A.cylinder.pointField_smooth t) ha
  have hrep : (ordinaryLift (A.field t) : LiftDomain 1 → ℝ^3) =ᵐ[liftMeasure 1]
      (fun x : LiftDomain 1 ↦ f x.1) :=
    (ordinaryLift_ae (A.field t)).trans
        (ordinaryProjection_measurePreserving.quasiMeasurePreserving.ae hfa)
  have he := A.cylinder.pointField_unique t (fun x : LiftDomain 1 ↦ f x.1)
    (hf.continuous.comp continuous_fst) hrep
  have hv : (A.smoothField t).field = f := by
    funext x
    change (A.cylinder.zeroGraphField t).field x = f x
    rw [Euler.AllOrderCorrectionData.FieldTower.zeroGraphField_apply, he]
    rfl
  apply Lp.ext
  have hv' : (A.smoothField t).field=ᵐ[volume] f := Eventually.of_forall (congrFun hv)
  exact (A.smoothField t).toLp_ae.trans (hv'.trans hfa.symm)

/-- The jets of the smooth representative are continuous in time. -/
theorem smoothField_jet_continuous (n : ℕ) :
    Continuous (fun t ↦ (A.smoothField t).jetLp n) := A.cylinder.zeroGraphField_jetLp_continuous n

/-- The ordinary Sobolev lift of the representative is the given realization. -/
theorem smoothField_realization (q : ℕ) (t : Icc (0 : ℝ) T) :
    ordinarySobolev q (A.smoothField t).toLp (A.smoothField t).translation_contDiff =
      A.realization q t := by
  apply value_injective 1
  erw [ordinarySobolev_value, A.smoothField_toLp, A.value_eq]

end SobolevTower

/-- The `q`-th jet of a Sobolev element as a continuous linear map to tensor-valued `L²`. -/
@[expose] def ordinaryTensorOperator (q : ℕ) :
    SobolevSpace 1 q →L[ℝ] Lp (ℝ^3 [×q]→L[ℝ] ℝ^3) 2 (volume : Measure ℝ^3) :=
  (tensorLpReassembly (V := ℝ^3) (volume : Measure ℝ^3) q).comp
    (ContinuousLinearMap.pi (fun w : Fin q → Fin 3 ↦ ordinaryWordOperator w))

/-- On an ordinary Sobolev lift the tensor operator returns the `q`-th jet. -/
theorem ordinaryTensorOperator_apply (A : SmoothL2Field ℝ^3) (q : ℕ) :
    ordinaryTensorOperator q (ordinarySobolev q A.toLp A.translation_contDiff) = A.jetLp q := by
  have he : ordinaryTensorOperator q (ordinarySobolev q A.toLp A.translation_contDiff) =
      tensorLpReassembly (volume : Measure ℝ^3) q
          (fun w : Fin q → Fin 3 ↦ (wordField A w).toLp) := by
    unfold ordinaryTensorOperator
    rw [ContinuousLinearMap.comp_apply]
    congr 1
    funext w
    exact ordinaryWordOperator_apply A w
  rw [he]
  apply Lp.ext
  apply (tensorLpReassembly_eq_ae (volume : Measure ℝ^3) q
    (fun w : Fin q → Fin 3 ↦ (wordField A w).toLp) (iteratedFDeriv ℝ q A.field) ?_).trans
    (A.jetLp_ae q).symm
  intro w
  filter_upwards [(wordField A w).toLp_ae] with x hx
  rw [hx, wordField_field]
  rfl

/-- The tensor operator on a realization is the jet of the smooth representative. -/
theorem SobolevTower.tensorOperator_realization {T : ℝ} (A : SobolevTower T)
    (q : ℕ) (t : Icc (0 : ℝ) T) :
    ordinaryTensorOperator q (A.realization q t) = (A.smoothField t).jetLp q := by
  rw [← A.smoothField_realization q t]
  exact ordinaryTensorOperator_apply _ q

end EulerOrdinarySobolev

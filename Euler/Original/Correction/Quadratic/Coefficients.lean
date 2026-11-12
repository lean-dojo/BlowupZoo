/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Quadratic.Source

/-!
# Coefficients of the quadratic correction source

`Coefficients` packages continuous data for the pressure-projected quadratic source of the
correction equation. The source is jointly continuous in time and in the Sobolev unknown,
and restricts along any continuous parameter map. On a ball of radius `R` it satisfies a
uniform bound `ballBound R` and a uniform Lipschitz bound `ballLipschitz R`. Both are
computed from operator norms and the quadratic difference identity. These are the Picard
inputs for the correction of Lemma 3.3 in §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.QuadraticSource

open Set
open scoped Topology

variable {X Y T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace T]

/-- Continuous data for the pressure-projected quadratic source. -/
structure Coefficients (T : Type*) [TopologicalSpace T] (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- The projection applied to the source, at each time. -/
  projection : C(T, Y →L[ℝ] Y)
  /-- The forcing term, at each time. -/
  forcing : C(T, Y)
  /-- The linear part of the source, at each time. -/
  linear : C(T, X →L[ℝ] Y)
  /-- The bilinear part of the source, at each time. -/
  quadratic : C(T, X →L[ℝ] X →L[ℝ] Y)

/-- Evaluate the projected source. -/
@[expose] def Coefficients.apply (C : Coefficients T X Y) (t : T) (u : X) : Y :=
  source (C.projection t) (C.forcing t) (C.linear t) (C.quadratic t) u

/-- The source is jointly continuous in time and the Sobolev unknown. -/
theorem Coefficients.continuous (C : Coefficients T X Y) :
    Continuous (fun p : T × X ↦ C.apply p.1 p.2) :=
  source_continuous _ _ _ _ C.projection.continuous C.forcing.continuous C.linear.continuous
      C.quadratic.continuous

/-- Restrict coefficient data along any continuous parameter map. -/
@[expose]
def Coefficients.comp {U : Type*} [TopologicalSpace U] (C : Coefficients T X Y) (f : C(U, T)) :
    Coefficients U X Y where
  projection := C.projection.comp f
  forcing := C.forcing.comp f
  linear := C.linear.comp f
  quadratic := C.quadratic.comp f

/-- Evaluation of restricted coefficient data. -/
@[simp] theorem Coefficients.comp_apply {U : Type*} [TopologicalSpace U]
    (C : Coefficients T X Y) (f : C(U, T)) (t : U) (u : X) :
      (C.comp f).apply t u = C.apply (f t) u := by rfl

/-- Shortcut instance: bounded bilinear maps `X → X → Y` form a seminormed additive group. -/
local instance nestedGroup : SeminormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance

variable [CompactSpace T]

/-- A uniform norm bound for the source on a ball. -/
def Coefficients.ballBound (C : Coefficients T X Y) (R : ℝ) : ℝ :=
  ‖C.projection‖ * (‖C.forcing‖ + ‖C.linear‖ * R + ‖C.quadratic‖ * R ^ 2)

/-- A uniform Lipschitz constant for the source on a ball. -/
def Coefficients.ballLipschitz (C : Coefficients T X Y) (R : ℝ) : ℝ :=
  ‖C.projection‖ * (‖C.linear‖ + 2 * ‖C.quadratic‖ * R)

/-- The ball bound is nonnegative. -/
theorem Coefficients.ballBound_nonneg (C : Coefficients T X Y) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ C.ballBound R := by unfold Coefficients.ballBound; positivity

/-- The ball Lipschitz constant is nonnegative. -/
theorem Coefficients.ballLipschitz_nonneg (C : Coefficients T X Y) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ C.ballLipschitz R := by unfold Coefficients.ballLipschitz; positivity

/-- The uniform source bound follows from operator norms. -/
theorem Coefficients.apply_bound (C : Coefficients T X Y) (R : ℝ) (hR : 0 ≤ R)
    (t : T) (u : X) (hu : ‖u‖ ≤ R) : ‖C.apply t u‖ ≤ C.ballBound R :=
  source_uniform_bound _ _ _ _ _ _ _ _ R
    (C.projection.norm_coe_le_norm t) (C.forcing.norm_coe_le_norm t)
    (C.linear.norm_coe_le_norm t) (C.quadratic.norm_coe_le_norm t) hR u hu

/-- The uniform local Lipschitz estimate follows from the proved quadratic difference identity. -/
theorem Coefficients.apply_sub_bound (C : Coefficients T X Y) (R : ℝ) (hR : 0 ≤ R)
    (t : T) (u v : X) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖C.apply t u - C.apply t v‖ ≤ C.ballLipschitz R * ‖u - v‖ :=
  source_uniform_sub_bound _ _ _ _ _ _ _ R
    (C.projection.norm_coe_le_norm t) (C.linear.norm_coe_le_norm t)
    (C.quadratic.norm_coe_le_norm t) hR u v hu hv

end Euler.QuadraticSource

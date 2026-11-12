/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.Flow.Banach
public import Euler.Analysis.Finite.Path.TensorIntegral

/-!
# Time identities for all spatial jets of the constructed flow

The spatial derivative is taken in the full continuous-path Banach space.
The bounded time integral commutes with it at every order. Reassembling
the tensor paths therefore gives within-time derivatives of all
jets.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Euler.SmoothBanachFlow

open Set Euler.ContinuousTimeIntegral Euler.VolterraConvolution Euler.FinitePathTensor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

/-- The velocity `A(t, Φ(t, x))` along the trajectory of `x`, as a path. -/
@[expose] def velocityFamily (x : E) : C(Icc (0 : ℝ) T, E) :=
  A.superposition (pathFamily T hT A x)

/-- The velocity along trajectories is smooth in the label. -/
theorem velocityFamily_contDiff : ContDiff ℝ ∞ (velocityFamily T hT A) :=
  A.superposition_contDiff.comp (pathFamily_contDiff T hT A)

/-- The displacement `Φ(t, x) - x` along the trajectory of `x`, as a path. -/
@[expose] def displacementFamily (x : E) : C(Icc (0 : ℝ) T, E) :=
  pathFamily T hT A x - (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) x

/-- The displacement is smooth in the label. -/
theorem displacementFamily_contDiff : ContDiff ℝ ∞ (displacementFamily T hT A) := by
  exact (pathFamily_contDiff T hT A).sub
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := E)
      (F := C(Icc (0 : ℝ) T, E)) (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)))

/-- The displacement is the integral of the velocity along the trajectory. -/
theorem displacementFamily_integral (x : E) :
    displacementFamily T hT A x = integral T hT (velocityFamily T hT A x) := by
  unfold displacementFamily velocityFamily
  exact sub_eq_iff_eq_add.mpr (by
    simpa only [add_comm] using pathFamily_integral T hT A x)

/-- The path of `n`-th label derivatives of the velocity along trajectories. -/
@[expose] def velocityJetPath (n : ℕ) (x : E) : C(Icc (0 : ℝ) T, E [×n]→L[ℝ] E) :=
  tensorPathMap n (iteratedFDeriv ℝ n (velocityFamily T hT A) x)

/-- The path of `n`-th label derivatives of the displacement. -/
def displacementJetPath (n : ℕ) (x : E) : C(Icc (0 : ℝ) T, E [×n]→L[ℝ] E) :=
  tensorPathMap n (iteratedFDeriv ℝ n (displacementFamily T hT A) x)

/-- The velocity jet path evaluates to the `n`-th derivative of `A(t, Φ(t, ·))`. -/
theorem velocityJetPath_apply (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    velocityJetPath T hT A n x t = iteratedFDeriv ℝ n
      (fun y ↦ A.field t ((flowData T hT A).forward t y)) x :=
  tensorPathMap_iteratedFDeriv _ (velocityFamily_contDiff T hT A) n x t

/-- The displacement jets are the integrals of the velocity jets. -/
theorem displacementJetPath_integral (n : ℕ) (x : E) :
    displacementJetPath T hT A n x = integral T hT (velocityJetPath T hT A n x) := by
  have he : displacementFamily T hT A =
      (integral T hT) ∘ velocityFamily T hT A :=
    funext (displacementFamily_integral T hT A)
  unfold displacementJetPath
  rw [he, (integral T hT).iteratedFDeriv_comp_left
    (velocityFamily_contDiff T hT A).contDiffAt (by simp)]
  exact tensorPath_integral T hT n _

/-- The displacement jets have time derivative the velocity jets. -/
private theorem displacementJetPath_hasDerivWithinAt (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (displacementJetPath T hT A n x))
      (velocityJetPath T hT A n x t) (Icc (0 : ℝ) T) t := by
  rw [displacementJetPath_integral]
  exact integral_hasDerivWithinAt T hT _ t

/-- The clamped extension is used only to state derivatives on the closed
time interval; there it is exactly the constructed flow minus its label. -/
@[expose] def displacement (t : ℝ) (x : E) : E :=
  extendPath T hT (displacementFamily T hT A x) t

/-- The displacement is `Φ(t, x) - x`. -/
theorem displacement_eq (t : Icc (0 : ℝ) T) (x : E) :
    displacement T hT A t x = (flowData T hT A).forward t x - x := by
  simp only [displacement, extendPath, projIcc_of_mem hT t.property]
  rfl

/-- The displacement at each time is smooth. -/
theorem displacement_contDiff (t : ℝ) : ContDiff ℝ ∞ (displacement T hT A t) := by
  change ContDiff ℝ ∞ ((ContinuousMap.evalCLM ℝ (projIcc 0 T hT t)) ∘
    displacementFamily T hT A)
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) T, E)) (F := E)
    (ContinuousMap.evalCLM ℝ (projIcc 0 T hT t))).comp
      (displacementFamily_contDiff T hT A)

/-- The displacement vanishes at time zero. -/
theorem displacement_zero : displacement T hT A 0 = 0 := by
  funext x
  rw [show (0 : ℝ) = (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T).val from rfl, displacement_eq]
  simp only [Euler.BoundedLipschitzFlow.Data.forward_zero, sub_self, Pi.zero_apply]

/-- The displacement jet path evaluates to the `n`-th derivative of the displacement. -/
theorem displacementJetPath_apply (n : ℕ) (x : E) (t : ℝ) :
    extendPath T hT (displacementJetPath T hT A n x) t =
      iteratedFDeriv ℝ n (displacement T hT A t) x :=
  tensorPathMap_iteratedFDeriv _ (displacementFamily_contDiff T hT A) n x (projIcc 0 T hT t)

/-- The velocity jets are the jets of `A(t, y + d(t, y))`. -/
private theorem velocityJetPath_displacement (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    velocityJetPath T hT A n x t =
      iteratedFDeriv ℝ n (fun y ↦ A.field t (y + displacement T hT A t y)) x := by
  rw [velocityJetPath_apply]
  congr 1
  funext y
  rw [displacement_eq]
  congr 1
  abel

/-- Every spatial tensor has the differentiated ODE as its
time derivative, including one-sided derivatives at both endpoints. -/
theorem displacement_jet_hasDerivWithinAt (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ iteratedFDeriv ℝ n (displacement T hT A s) x)
      (iteratedFDeriv ℝ n (fun y ↦ A.field t (y + displacement T hT A t y)) x)
      (Icc (0 : ℝ) T) t := by
  have he : (fun s ↦ iteratedFDeriv ℝ n (displacement T hT A s) x) =
      extendPath T hT (displacementJetPath T hT A n x) :=
    funext (fun s ↦ (displacementJetPath_apply T hT A n x s).symm)
  rw [he, ← velocityJetPath_displacement]
  exact displacementJetPath_hasDerivWithinAt T hT A n x t

/-- The velocity jets are continuous in time. -/
theorem velocity_jet_continuous (n : ℕ) (x : E) :
    Continuous (fun t : Icc (0 : ℝ) T ↦ iteratedFDeriv ℝ n
      (fun y ↦ A.field t (y + displacement T hT A t y)) x) := by
  have he : (fun t : Icc (0 : ℝ) T ↦ iteratedFDeriv ℝ n
      (fun y ↦ A.field t (y + displacement T hT A t y)) x) =
      velocityJetPath T hT A n x :=
    funext (fun t ↦ (velocityJetPath_displacement T hT A n x t).symm)
  rw [he]
  exact (velocityJetPath T hT A n x).continuous

end Euler.SmoothBanachFlow

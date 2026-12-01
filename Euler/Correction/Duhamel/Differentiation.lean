/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Heat.Generator
public import Euler.Analysis.Volterra.Convolution
public import PDE.Analysis.Evolution.Semigroup.Duhamel.RegularitySpace

/-!
# Viscous heat as a semigroup, and the heat Duhamel integral

The mild form of the viscous correction equation in §3.6 is
`w(t) = ∫₀ᵗ e^{ν(t-t')Δ} f(t') dt'`. Viscous heat is a strongly continuous semigroup both on
the Sobolev space `H^q` and on `L²`, and taking the underlying field intertwines the two. On
`H^q` with `q ≥ 2` the `L²` generator is `ν Δ`, a bounded map `H^q → L²`. The mild integral is
LeanPDE's semigroup Duhamel integral of the clamped source, so LeanPDE's
`hasDerivAt_map_duhamel` differentiates it in `L²`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.DuhamelDifferentiation

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.SobolevHeat
  Euler.SobolevHeatGenerator Euler.VolterraConvolution Euler.GaussianCylinderHeat
open PDE.Analysis.Evolution (StronglyContinuousSemigroup)
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The Sobolev heat flow is jointly continuous in real time and its initial field. -/
private theorem heatFlow_joint_continuous (q : ℕ) (ν : ℝ) :
    Continuous (fun p : ℝ × SobolevSpace period q ↦ heatFlow period q ν p.1 p.2) := by
  have hp : Continuous (fun p : ℝ × SobolevSpace period q ↦ ((2 * ν * p.1).toNNReal, p.2)) :=
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_fst)).prodMk continuous_snd
  exact Continuous.comp
    (g := fun p : ℝ≥0 × SobolevSpace period q ↦ heatOperator period q p.1 p.2)
    (f := fun p : ℝ × SobolevSpace period q ↦ ((2 * ν * p.1).toNNReal, p.2))
    (heatOperator_joint_continuous period q) hp

/-- The Duhamel integrand is continuous in the source time, with the source path extended by
clamping. -/
theorem shiftedHeat_continuous {q : ℕ} (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) :
    Continuous (fun s : ℝ ↦ heatFlow period q ν (t - s) (extendPath T hT f s)) := by
  have hp : Continuous (fun s : ℝ ↦ (t - s, extendPath T hT f s)) :=
    (continuous_const.sub continuous_id).prodMk (extendPath_continuous T hT f)
  exact Continuous.comp
    (g := fun p : ℝ × SobolevSpace period q ↦ heatFlow period q ν p.1 p.2)
    (f := fun s : ℝ ↦ (t - s, extendPath T hT f s)) (heatFlow_joint_continuous period q ν) hp

/-- The ordinary, Sobolev heat Duhamel integral. -/
@[expose] def duhamel {q : ℕ} (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) : SobolevSpace period q :=
  ∫ s in (0 : ℝ)..t, heatFlow period q ν (t - s) (extendPath T hT f s)

/-- Viscous heat on `H^q` as a strongly continuous semigroup in physical time. -/
@[expose]
def sobolevHeatSemigroup (q : ℕ) (ν : ℝ) : StronglyContinuousSemigroup (SobolevSpace period q) where
  toMonoidHom :=
    { toFun := fun t ↦ heatOperator period q ((2 * ν).toNNReal * t.toAdd)
      map_one' := by
        ext1 u
        simp only [toAdd_one, mul_zero, heatOperator_zero, one_apply_eq_self]
      map_mul' := fun s t ↦ by
        ext1 u
        simp only [toAdd_mul, mul_add, mul_apply_eq_comp, heatOperator_semigroup] }
  continuous_toPointwise := PointwiseConvergenceCLM.continuous_of_continuous_eval fun u ↦
    ((heatOperator_continuous period u).comp (continuous_const_mul _)).comp continuous_toAdd

/-- Viscous heat on `L²` as a strongly continuous semigroup in physical time. -/
@[expose] def l2HeatSemigroup (ν : ℝ) : StronglyContinuousSemigroup (LiftL2 period) where
  toMonoidHom :=
    { toFun := fun t ↦ cylinderHeat period ((2 * ν).toNNReal * t.toAdd)
      map_one' := by
        ext1 u
        simp only [toAdd_one, mul_zero, cylinderHeat_zero, one_apply_eq_self]
      map_mul' := fun s t ↦ by
        ext1 u
        simp only [toAdd_mul, mul_add, mul_apply_eq_comp, cylinderHeat_semigroup] }
  continuous_toPointwise := PointwiseConvergenceCLM.continuous_of_continuous_eval fun u ↦
    ((cylinderHeat_continuous period u).comp (continuous_const_mul _)).comp continuous_toAdd

/-- On `H^q` with `q ≥ 2`, the `L²` heat generator acts on the underlying field as `ν Δ`. -/
theorem l2HeatSemigroup_hasGeneratorAt {q : ℕ} (hq : 2 ≤ q) {ν : ℝ} (hν : 0 ≤ ν)
    (u : SobolevSpace period q) :
    (l2HeatSemigroup period ν).HasGeneratorAt (value period u)
      (ν • laplacianEvaluation period q hq u) := by
  have h := (realHeat_value_hasDerivWithinAt period hq u 0 le_rfl).scomp_of_eq (0 : ℝ)
    ((hasDerivWithinAt_id 0 (Ici 0)).const_mul (2 * ν))
    (fun s (hs : 0 ≤ s) ↦ mul_nonneg (by positivity) hs) (by simp)
  have he : ∀ s, (l2HeatSemigroup period ν).realOrbit (value period u) s =
      realCylinderHeat period (2 * ν * s) (value period u) := fun s ↦ by
    rw [realCylinderHeat, Real.toNNReal_mul (by positivity : (0 : ℝ) ≤ 2 * ν)]
    rfl
  rw [StronglyContinuousSemigroup.HasGeneratorAt, funext he]
  refine h.congr_deriv ?_
  rw [realCylinderHeat, Real.toNNReal_zero, cylinderHeat_zero, smul_smul]
  congr 1
  ring

/-- The Duhamel integral is the semigroup Duhamel integral of the source extended by clamping. -/
theorem duhamel_eq_semigroup {q : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    duhamel period ν T hT f = (sobolevHeatSemigroup period q ν).duhamel (extendPath T hT f) :=
  funext fun _ ↦ intervalIntegral.integral_congr fun _ _ ↦
    congrArg (heatOperator period q · _) (Real.toNNReal_mul (by positivity))

end Euler.DuhamelDifferentiation

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Euler.Analysis.IsometricAction.Calculus
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Translations on L²(R³)

Translation `u ↦ u(· + a)` is an additive action of `R³` by linear isometries on `L²(R³; V)`,
strongly continuous in `a`. By `Euler.Analysis.IsometricAction.Calculus`, a translation orbit
differentiable at zero is differentiable everywhere, orbits of convergent sequences converge
uniformly in `a`, and the translation derivative is closed under L² limits.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace EulerLpTranslation

open MeasureTheory Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `L²(R³; V)` for Lebesgue measure. -/
abbrev L2Space (V : Type*) [NormedAddCommGroup V] := Lp V 2 (volume : Measure ℝ^3)

/-- Translation by `a` as a linear isometry of `L²(R³; V)`. -/
@[expose] def translation (a : ℝ^3) : L2Space V →ₗᵢ[ℝ] L2Space V :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ^3 ↦ x + a) (measurePreserving_add_right volume a)

/-- Translation acts pointwise almost everywhere. -/
theorem translation_ae (a : ℝ^3) (u : L2Space V) :
    translation a u =ᵐ[volume] fun x ↦ u (x + a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)

/-- Translation by zero is the identity. -/
@[simp] theorem translation_zero (u : L2Space V) : translation 0 u = u := by
  apply Lp.ext
  filter_upwards [translation_ae 0 u] with x hx
  simpa only [add_zero] using hx

/-- Translations compose additively. -/
theorem translation_add (a b : ℝ^3) (u : L2Space V) :
    translation a (translation b u) = translation (a + b) u := by
  apply Lp.ext
  filter_upwards [translation_ae a (translation b u),
    (measurePreserving_add_right (volume : Measure ℝ^3) a).quasiMeasurePreserving.ae
        (translation_ae b u),
    translation_ae (a + b) u] with x ha hb hab
  rw [ha, hb, hab, add_assoc]

/-- Translation orbits are continuous. -/
theorem translation_continuous (u : L2Space V) : Continuous (fun a : ℝ^3 ↦ translation a u) := by
  let g : ℝ^3 → C(ℝ^3, ℝ^3) := fun a ↦ ⟨fun x ↦ x + a, continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hg
    (fun a ↦ measurePreserving_add_right (volume : Measure ℝ^3) a) (by norm_num)

/-- A translation orbit differentiable at zero is differentiable everywhere. -/
theorem translation_hasFDerivAt_all (u : L2Space V) (D : ℝ^3 →L[ℝ] L2Space V)
    (h : HasFDerivAt (fun a : ℝ^3 ↦ translation a u) D 0) (a : ℝ^3) :
    HasFDerivAt (fun b : ℝ^3 ↦ translation b u)
      ((translation a).toContinuousLinearMap.comp D) a :=
  Euler.IsometricAction.hasFDerivAt_all translation translation_add u D h a

/-- Convergent ordinary L² fields and their translation derivatives have the expected derivative in
the limit. -/
theorem translation_hasFDerivAt_limit (u : ℕ → L2Space V)
    (D : ℕ → ℝ^3 →L[ℝ] L2Space V) (u₀ : L2Space V) (D₀ : ℝ^3 →L[ℝ] L2Space V)
    (h : ∀ n, HasFDerivAt (fun a : ℝ^3 ↦ translation a (u n)) (D n) 0)
    (hu : Tendsto u atTop (𝓝 u₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    HasFDerivAt (fun a : ℝ^3 ↦ translation a u₀) D₀ 0 :=
  Euler.IsometricAction.hasFDerivAt_limit translation translation_add translation_zero u D u₀ D₀
      h hu hD

end EulerLpTranslation

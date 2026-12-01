/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Topology.CompactFamilyBound
public import PDE.Analysis.Integration.ParametricIntervalSmooth.Local
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smooth parameter dependence of interval integrals

The radial and angular primitives of the Euler proof and the transport and mean operators of
the Navier–Stokes proof in OpenAI's NavierStokesAndEuler use the same
differentiation-under-the-integral argument. We state it for integrands smooth on `U × ℝ`, with
the parameter derivative written as an ordinary Fréchet derivative, and prove it from LeanPDE's
parametric interval integral lemmas.

## Main definitions

* `Core.ParameterIntegral.parameterDerivative`: the partial derivative of `g (x, t)` in `x`.

## Main results

* `Core.ParameterIntegral.hasFDerivAt`: differentiation under the integral sign.
* `Core.ParameterIntegral.contDiffOn`: integration over a fixed interval preserves smoothness
  on an open parameter domain. On the whole space this is LeanPDE's `contDiff_intervalIntegral`.
-/

public section

noncomputable section

open Set Function MeasureTheory Filter
open scoped ContDiff Interval Topology

universe u v

namespace Core.ParameterIntegral

variable {H : Type u} {G : Type (max u v)} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A slice over a parameter in the domain is continuous. -/
theorem continuous_slice {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {U : Set X} {g : X × Y → Z} (hg : ContinuousOn g (U ×ˢ univ)) {x : X}
    (hx : x ∈ U) : Continuous (fun y : Y ↦ g (x, y)) :=
  hg.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hx, mem_univ _⟩)

/-- Continuity gives a uniform bound near a parameter value on a compact interval.
Only a pseudometric on the parameter space and a seminorm on the values are needed;
the interval may have equal or reversed endpoints. -/
theorem uniform_local_bound {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {g : X × ℝ → Y} (hg : Continuous g) (x : X) (a b : ℝ) :
    ∃ ε > 0, ∃ C : ℝ, ∀ y ∈ Metric.ball x ε, ∀ u ∈ uIcc a b, ‖g (y, u)‖ ≤ C := by
  obtain ⟨V, hV, C, -, hC⟩ :=
    hg.continuousOn.exists_bound_nhds_of_isCompact isOpen_univ isCompact_uIcc (mem_univ x)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨ε, hε, C, fun y hy ↦ hC y (hball hy)⟩

/-- The parameter derivative of a jointly smooth integrand. -/
@[expose] noncomputable def parameterDerivative (g : H × ℝ → G) (z : H × ℝ) : H →L[ℝ] G :=
  (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ H ℝ)

/-- The parameter derivative of an integrand smooth on `U × ℝ` is smooth there. -/
theorem parameterDerivative_contDiffOn {U : Set H} (hU : IsOpen U) {g : H × ℝ → G}
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (parameterDerivative g) (U ×ˢ univ) :=
  (hg.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_comp contDiffOn_const

/-- The parameter derivative of a smooth integrand is smooth. -/
theorem parameterDerivative_contDiff {g : H × ℝ → G} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (parameterDerivative g) := by
  exact contDiffOn_univ.mp (by
    simpa using parameterDerivative_contDiffOn isOpen_univ hg.contDiffOn)

/-- For fixed `t`, the slice `y ↦ g (y, t)` has derivative `parameterDerivative g (x, t)`
at every `x` in the open parameter domain. -/
private theorem parameter_hasFDerivAt_of_contDiffOn {U : Set H} (hU : IsOpen U) {g : H × ℝ → G}
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ univ)) {x : H} (hx : x ∈ U) (t : ℝ) :
    HasFDerivAt (fun y ↦ g (y, t)) (parameterDerivative g (x, t)) x :=
  (((hg.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ t⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)))

/-- The slice `y ↦ g (y, u)` of a smooth integrand has derivative
`parameterDerivative g (x, u)`. -/
theorem parameter_hasFDerivAt {g : H × ℝ → G} (hg : ContDiff ℝ ∞ g)
    (x : H) (u : ℝ) :
    HasFDerivAt (fun y ↦ g (y, u)) (parameterDerivative g (x, u)) x :=
  parameter_hasFDerivAt_of_contDiffOn isOpen_univ hg.contDiffOn (mem_univ x) u

/-- Differentiation under the integral sign on an open parameter domain:
`D_x ∫_a^b g(x,t) dt = ∫_a^b D_x g(x,t) dt`. -/
theorem hasFDerivAt_of_contDiffOn {U : Set H} (hU : IsOpen U) {g : H × ℝ → G}
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ univ)) (a b : ℝ) {x : H} (hx : x ∈ U) :
    HasFDerivAt (fun y ↦ ∫ t in a..b, g (y, t))
      (∫ t in a..b, parameterDerivative g (x, t)) x := by
  have hs : U ×ˢ uIcc a b ⊆ U ×ˢ univ := prod_mono subset_rfl (subset_univ _)
  exact PDE.Analysis.hasFDerivAt_intervalIntegral_of_continuousOn hU
    (F := fun y t ↦ g (y, t)) (D := fun y t ↦ parameterDerivative g (y, t))
    (hg.continuousOn.mono hs) ((parameterDerivative_contDiffOn hU hg).continuousOn.mono hs)
    (fun _ hy t _ ↦ parameter_hasFDerivAt_of_contDiffOn hU hg hy t) hx

/-- Differentiation under the integral sign for a jointly smooth integrand. -/
theorem hasFDerivAt {g : H × ℝ → G} (hg : ContDiff ℝ ∞ g)
    (a b : ℝ) (x : H) :
    HasFDerivAt (fun y ↦ ∫ u in a..b, g (y, u))
      (∫ u in a..b, parameterDerivative g (x, u)) x :=
  PDE.Analysis.hasFDerivAt_intervalIntegral_of_contDiff (hg.of_le (by simp)) a b x

/-- Fixed interval integration preserves smoothness on an open parameter domain. -/
theorem contDiffOn [CompleteSpace G] {U : Set H} (hU : IsOpen U) {g : H × ℝ → G}
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ univ)) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in a..b, g (x, t)) U :=
  PDE.Analysis.contDiffOn_intervalIntegral hU (hg.mono (prod_mono subset_rfl (subset_univ _)))

end Core.ParameterIntegral

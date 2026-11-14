/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Periodic.Periodize.LatticeCover
import NavierStokes.Profiles.Residual.Stress.Regularity
import NavierStokes.R3.ProblemStatement
import PDE.Common.Euclidean

/-!
# Navier–Stokes equations under spatial periodization

This is the periodization step `U(x, t) = ∑ₖ ũ(x + k, t)` in the proof of
Corollary 10.6. When the velocity, pressure and force fit strictly inside the
fundamental unit cube, their lattice copies are locally disjoint, so at every
spacetime point the periodization agrees locally with a single translated field.
Ordinary derivatives, including the nonlinear advection term, therefore preserve
the whole-space equation at its original viscosity.

## Main results

* `divergence_free_periodize`: periodization preserves incompressibility.
* `navier_stokes_periodize`: periodization preserves the forced Navier–Stokes equation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Corollary 10.6, second paragraph: the periodized fields solve the equation.
-/

noncomputable section

namespace NavierStokes.PeriodicLocalization

open ProblemStatement Set Filter
open scoped BigOperators Topology

variable {V : Type*} [NormedAddCommGroup V]

/-- A neighborhood of any translated inner cube contains only that copy. -/
private theorem periodize_eventuallyEq_translate {r : ℝ} {f : SpaceTime → V}
    (hf : SupportedInCube r f) {z : SpaceTime} (n : Lattice)
    (hz : z.2 - lattice n ∈ innerCube r) :
    periodize f =ᶠ[𝓝 z] translate f n := by
  have hU : (fun w : SpaceTime ↦ w.2 - lattice n) ⁻¹' innerCube r ∈ 𝓝 z :=
    ((isOpen_innerCube r).preimage (continuous_snd.sub continuous_const)).mem_nhds hz
  filter_upwards [hU] with w hw
  have h := periodize_add_lattice f w.1 (w.2 - lattice n) n
  rw [sub_add_cancel] at h
  rw [h]
  exact periodize_eq_on_innerCube hf hw w.1

variable [NormedSpace ℝ V]

/-- Spatial differentiation commutes with a fixed spatial translation,
including at points where the ordinary derivative is totalized. -/
private theorem space_fderiv_translate (f : SpaceTime → V) (n : Lattice) (t : ℝ) (x : ℝ^3) :
    fderiv ℝ (fun y : ℝ^3 ↦ translate f n (t, y)) x =
      fderiv ℝ (fun y : ℝ^3 ↦ f (t, y)) (x - lattice n) := by
  simpa only [translate, sub_eq_add_neg] using
    (fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : ℝ^3 ↦ f (t, y))
      (x := x) (-lattice n))

/-- The spatial derivative commutes with a lattice translation. -/
private theorem spatialDerivative_translate (u : VelocityField) (n : Lattice)
    (t : ℝ) (x : ℝ^3) :
    spatialDerivative (translate u n) t x = spatialDerivative u t (x - lattice n) :=
  space_fderiv_translate u n t x

/-- The viscosity-dependent equation is covariant under spatial translation. -/
private theorem residual_translate (ν : ℝ) (u : VelocityField) (p : PressureField)
    (n : Lattice) (t : ℝ) (x : ℝ^3) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν (translate u n) (translate p n) t x =
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t (x - lattice n) := by
  have hL : spatialLaplacian (translate u n) t x = spatialLaplacian u t (x - lattice n) := by
    unfold spatialLaplacian
    simp only [spatialDerivative_translate]
    apply Finset.sum_congr rfl
    intro i _
    have h := fderiv_comp_add_right (𝕜 := ℝ)
      (f := fun y : ℝ^3 ↦ spatialDerivative u t y (coordinateVector i))
      (x := x) (-lattice n)
    simpa only [sub_eq_add_neg] using
      congrArg (fun L : ℝ^3 →L[ℝ] ℝ^3 ↦ L (coordinateVector i)) h
  unfold NavierStokesR3.ProblemStatement.navierStokesResidual
  rw [hL]
  simp only [advection, pressureGradient, spatialDerivative_translate, space_fderiv_translate]
  rfl

/-- Locality for the equation at arbitrary viscosity. -/
theorem residual_viscosity_congr (ν : ℝ) {u v : VelocityField} {p q : PressureField}
    {z : SpaceTime} (hu : u =ᶠ[𝓝 z] v) (hp : p =ᶠ[𝓝 z] q) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν u p z.1 z.2 =
      NavierStokesR3.ProblemStatement.navierStokesResidual ν v q z.1 z.2 := by
  unfold NavierStokesR3.ProblemStatement.navierStokesResidual
  rw [ResidualRegularity.temporalDerivative_congr hu,
    ResidualRegularity.advection_congr hu,
    ResidualRegularity.spatialLaplacian_congr hu,
    ResidualRegularity.pressureGradient_congr hp]

/-- Lattice periodization preserves incompressibility on any set of times,
including a closed initial-time boundary. -/
theorem divergence_free_periodize {r : ℝ} {u : VelocityField} {times : Set ℝ}
    (hu : SupportedInCube r u) (hr : r < 1 / 2)
    (hdiv : ∀ t ∈ times, ∀ x : ℝ^3, spatialDivergence u t x = 0) :
    ∀ t ∈ times, ∀ x : ℝ^3, spatialDivergence (periodize u) t x = 0 := by
  intro t ht x
  obtain ⟨n, hn⟩ := exists_lattice_near x
  have hx : x - lattice n ∈ innerCube r := by
    intro i
    have := hn i
    linarith
  rw [ResidualRegularity.spatialDivergence_congr
    (periodize_eventuallyEq_translate hu (z := (t, x)) n hx)]
  simp only [spatialDivergence, spatialDerivative_translate]
  exact hdiv t ht (x - lattice n)

/-- The lattice sums satisfy the same forced Navier–Stokes equation
at the same viscosity throughout every prescribed set of times. -/
theorem navier_stokes_periodize {r ν : ℝ} {u f : VelocityField} {p : PressureField}
    {times : Set ℝ} (hu : SupportedInCube r u) (hp : SupportedInCube r p)
    (hf : SupportedInCube r f) (hr : r < 1 / 2)
    (hNS : ∀ t ∈ times, ∀ x : ℝ^3,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x)) :
    ∀ t ∈ times, ∀ x : ℝ^3,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν
        (periodize u) (periodize p) t x = periodize f (t, x) := by
  intro t ht x
  obtain ⟨n, hn⟩ := exists_lattice_near x
  have hx : x - lattice n ∈ innerCube r := by
    intro i
    have := hn i
    linarith
  have hfu := periodize_eventuallyEq_translate hu (z := (t, x)) n hx
  have hfp := periodize_eventuallyEq_translate hp (z := (t, x)) n hx
  have hff := periodize_eventuallyEq_translate hf (z := (t, x)) n hx
  rw [residual_viscosity_congr ν hfu hfp, residual_translate, hNS t ht]
  exact hff.self_of_nhds.symm

end NavierStokes.PeriodicLocalization

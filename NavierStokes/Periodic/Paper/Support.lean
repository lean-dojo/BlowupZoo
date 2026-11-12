/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Periodic.Localization
import NavierStokes.R3.ProblemStatement
import PDE.Common.Euclidean

/-!
# Support of the periodic construction on its fundamental cube

Corollary 10.6 asserts that the velocity and pressure are supported in a fixed
compact subset of the interior of `Q₀` before time one. The periodic lift is not
compactly supported on all of R³, so these lemmas state support after intersecting
the topological support with the closed fundamental cube. An extension by zero
after the singular time makes the periodizing lattice family uniformly locally
finite.

## Main definitions

* `fundamentalCube`: the closed centered fundamental cube `Q₀`.
* `beforeOne`: the extension by zero after time one.

## Main results

* `speedUnbounded_periodize`: periodization preserves unbounded speed.
* `periodize_tsupport_on_fundamentalCube`: support of the periodized field inside `Q₀`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Corollary 10.6: the support in a fixed compact subset of the interior of `Q₀`.
-/

noncomputable section

namespace NavierStokes.PeriodicPaper

open ProblemStatement PeriodicLocalization Set Filter
open scoped Topology ContDiff

/-- The interior of the centered fundamental unit cube. -/
def fundamentalInterior : Set ℝ^3 := {x | ∀ i : Fin 3, |x i| < 1 / 2}

/-- The closed centered fundamental unit cube. -/
def fundamentalCube : Set ℝ^3 := {x | ∀ i : Fin 3, |x i| ≤ 1 / 2}

/-- The zero extension after the singular time. -/
def beforeOne {V : Type*} [Zero V] (g : SpaceTime → V) (z : SpaceTime) : V :=
  if z.1 < 1 then g z else 0

/-- Before time one, the zero extension agrees with the field. -/
theorem beforeOne_eq {V : Type*} [Zero V] (g : SpaceTime → V)
    {z : SpaceTime} (hz : z.1 < 1) : beforeOne g z = g z := by
  simp only [beforeOne, ite_eq_left hz]

/-- Before time one, the zero extension agrees with the field on a neighborhood. -/
theorem beforeOne_eventuallyEq {V : Type*} [Zero V] (g : SpaceTime → V)
    {z : SpaceTime} (hz : z.1 < 1) : beforeOne g =ᶠ[𝓝 z] g := by
  filter_upwards [continuous_fst.continuousAt.eventually_lt_const hz] with w hw
  exact beforeOne_eq g hw

/-- The zero extension is smooth on the pre-singular domain whenever the field is. -/
theorem beforeOne_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiffOn ℝ ∞ g preSingularDomain) :
    ContDiffOn ℝ ∞ (beforeOne g) preSingularDomain := by
  apply hg.congr
  intro z hz
  exact beforeOne_eq g hz.1.2

/-- A spatial support bound before time one gives a support bound for the zero extension at all
times. -/
theorem beforeOne_supported {V : Type*} [NormedAddCommGroup V]
    {g : SpaceTime → V} {r : ℝ}
    (hg : ∀ t < (1 : ℝ), ∀ x : ℝ^3, g (t, x) ≠ 0 → ∀ i, |x i| ≤ r) :
    SupportedInCube r (beforeOne g) := by
  intro z hz
  by_cases ht : z.1 < 1
  · exact hg z.1 ht z.2 (by simpa only [beforeOne, ite_eq_left ht] using hz)
  · exact False.elim (hz (by simp only [beforeOne, ite_eq_right ht]))

/-- Lattice periodization preserves unbounded speed when the original
support is contained strictly within the fundamental cube. -/
theorem speedUnbounded_periodize {u : VelocityField} {r : ℝ}
    (hu : SupportedInCube r u) (hr : r < 1 / 2) (h : SpeedUnboundedAtOne u) :
    SpeedUnboundedAtOne (periodize u) := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hnear, hlarge⟩ := h M hM δ hδ
  have hne : u (t, x) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hlarge
    linarith
  have hx : ∀ i : Fin 3, |x i| ≤ 1 / 2 :=
    fun i ↦ (hu (t, x) hne i).trans hr.le
  exact ⟨t, x, ht, hnear, by rwa [periodize_eq_on_unitCube hu hr hx]⟩

/-- Unbounded speed at time one survives the zero extension. -/
theorem speedUnbounded_beforeOne {u : VelocityField} (h : SpeedUnboundedAtOne u) :
    SpeedUnboundedAtOne (beforeOne u) := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hnear, hlarge⟩ := h M hM δ hδ
  exact ⟨t, x, ht, hnear, by rwa [beforeOne_eq u ht.2]⟩

/-- Inside the closed fundamental cube the support of the periodized field
is contained in the original compact set, including at cube boundary points. -/
theorem periodize_tsupport_on_fundamentalCube {V : Type*} [NormedAddCommGroup V]
    {g : SpaceTime → V} {r : ℝ} {K : Set ℝ^3}
    (hg : SupportedInCube r g) (hr : r < 1 / 2) {t : ℝ}
    (hK : tsupport (fun x : ℝ^3 ↦ g (t, x)) ⊆ K) :
    tsupport (fun x : ℝ^3 ↦ periodize g (t, x)) ∩ fundamentalCube ⊆ K := by
  rintro x ⟨hx, hcube⟩
  by_contra hnot
  have hnotg : x ∉ tsupport (fun y : ℝ^3 ↦ g (t, y)) := fun h ↦ hnot (hK h)
  have hzero := notMem_tsupport_iff_eventuallyEq.mp hnotg
  have hinner : x ∈ innerCube r := by
    intro i
    have := hcube i
    linarith
  have heq : (fun y : ℝ^3 ↦ periodize g (t, y)) =ᶠ[𝓝 x]
      (fun y : ℝ^3 ↦ g (t, y)) := by
    filter_upwards [(isOpen_innerCube r).mem_nhds hinner] with y hy
    exact periodize_eq_on_innerCube hg hy t
  exact (notMem_tsupport_iff_eventuallyEq.mpr (heq.trans hzero)) hx

/-- Compact spacetime support gives a common future time endpoint. -/
theorem compactFutureTimeSupport_of_hasCompactSupport {f : VelocityField}
    (hf : HasCompactSupport f) : CompactFutureTimeSupport f := by
  obtain ⟨B, hB⟩ := (hf.image continuous_fst).bddAbove
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro t ht x
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  have hBt : t ≤ B := hB ⟨(t, x), hz, rfl⟩
  have := le_max_left B 0
  linarith

end NavierStokes.PeriodicPaper

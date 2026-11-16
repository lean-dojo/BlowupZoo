/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NavierStokes.Analysis.Moments.Repair
import Mathlib.Tactic.Abel

/-!
# Exact quadratic covariance correction

For a continuous bilinear map `B`, the covariance is `w ↦ B w w`. The derivative
of this map at the current field `w`, restricted to corrections of the form `L z`,
is represented by an explicitly given invertible linear map `A`.

The existing quadratic moment-repair theorem then yields a correction whose
covariance increment is exactly the prescribed target. All inverse bounds,
quadratic remainder bounds, and smallness requirements are explicit hypotheses.
Uniqueness is among corrections with coefficient norm at most `r`.

This is a fixed-parameter algebraic result. It does not assert parameter
regularity, weighted estimates, localization at flat edges, curl completion,
or preservation of a Navier–Stokes iteration.
-/

public section

set_option autoImplicit false

noncomputable section

namespace NavierStokes.MomentRepair

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The fixed-parameter algebraic step. Parameter regularity, weighted estimates,
flat-edge localization, curl completion and cycle preservation are separate tasks. -/
theorem exists_unique_exact_covariance_correction
    (B : X →L[ℝ] X →L[ℝ] E) (L : E →L[ℝ] X) (w : X)
    (A : E ≃L[ℝ] E)
    (hlinear : ∀ z, A z = B w (L z) + B (L z) w)
    (d : E) (β K r : ℝ)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hbound : ∀ z, ‖A.symm z‖ ≤ β * ‖z‖)
    (hquad : ∀ z, ‖z‖ ≤ r → ‖B (L z) (L z)‖ ≤ K * ‖z‖ ^ 2)
    (hdiff : ∀ z, ‖z‖ ≤ r → ∀ y, ‖y‖ ≤ r →
      ‖B (L z) (L z) - B (L y) (L y)‖ ≤
        K * (‖z‖ + ‖y‖) * ‖z - y‖)
    (hsmall : 4 * β * K * r ≤ 1) (hdata : 2 * β * ‖d‖ ≤ r) :
    ∃! z : E, ‖z‖ ≤ r ∧ B (w + L z) (w + L z) - B w w = d := by
  have hexpand (z : E) :
      B (w + L z) (w + L z) - B w w = A z + B (L z) (L z) := by
    rw [hlinear]
    simp only [map_add, add_apply]
    abel
  obtain ⟨z, hz, hunique⟩ :=
    NavierStokes.MomentRepair.exists_unique_small_correction
      A (fun z ↦ B (L z) (L z)) d β K r hβ hK hr
      hbound hquad hdiff hsmall hdata
  refine ⟨z, ⟨hz.1, (hexpand z).trans hz.2⟩, ?_⟩
  intro y hy
  exact hunique y ⟨hy.1, (hexpand y).symm.trans hy.2⟩

end NavierStokes.MomentRepair

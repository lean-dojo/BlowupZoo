/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Support
import PDE.Analysis.Evolution.Time.GronwallInterior

/-!
# Vorticity support along ordinary particle trajectories

The ODE lemma needs a bound on the coefficient along one compact trajectory, not a spatially
uniform bound on the velocity or its derivatives. The transport theorem derives the support
statement from the ordinary differential equation for the vorticity. The Grönwall step for the
squared norm comes from LeanPDE.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 2.1.
-/

public section

noncomputable section

open Set InnerProductSpace
open scoped Topology

namespace Euler.ComparatorBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniqueness of the zero solution of a continuous linear ODE, with derivatives at interior times
and continuity at the two endpoints. -/
private theorem linearODE_eq_zero (w : ℝ → E) (B : ℝ → E →L[ℝ] E) (T : ℝ)
    (hw : ContinuousOn w (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt w (B t (w t)) t)
    (hzero : w 0 = 0) (t : ℝ) (ht : t ∈ Icc 0 T) : w t = 0 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hB).isBounded.exists_norm_le
  have hE := PDE.Analysis.Evolution.eq_zero_on_Icc_of_deriv_le_mul (E := (‖w ·‖ ^ 2)) (K := 2 * K)
    (hw.norm.pow 2) (fun _ _ ↦ by positivity) (fun r hr ↦ (hd r hr).norm_sq.differentiableAt)
    (fun r hr ↦ by
      rw [(hd r hr).norm_sq.deriv]
      have hnorm : ‖B r (w r)‖ ≤ K * ‖w r‖ :=
        ((B r).le_opNorm (w r)).trans
          (mul_le_mul_of_nonneg_right (hK _ (mem_image_of_mem B ⟨hr.1.le, hr.2.le⟩))
            (norm_nonneg _))
      have hi := (real_inner_le_norm (w r) (B r (w r))).trans
        (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
      nlinarith)
    (by simp [hzero]) t ht
  simpa using hE


/-- A field satisfying the stretching equation along a trajectory
stays zero on that trajectory if it is initially zero. Coefficient
boundedness follows from continuity on the compact time interval. -/
theorem transport_eq_zero_along_trajectory
    (ω u : ℝ × E → E) (X : ℝ → E) (T : ℝ)
    (hω : ContinuousOn ω (Icc 0 T ×ˢ (univ : Set E)))
    (hX : ContinuousOn X (Icc 0 T))
    (hB : ContinuousOn (fun r ↦ fderiv ℝ (fun x ↦ u (r, x)) (X r)) (Icc 0 T))
    (hωdiff : ∀ r ∈ Ioo 0 T, DifferentiableAt ℝ ω (r, X r))
    (hmaterial : ∀ r ∈ Ioo 0 T,
      fderiv ℝ ω (r, X r) (1, u (r, X r)) =
        fderiv ℝ (fun x ↦ u (r, x)) (X r) (ω (r, X r)))
    (hXderiv : ∀ r ∈ Ioo 0 T, HasDerivAt X (u (r, X r)) r)
    (hzero : ω (0, X 0) = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ω (t, X t) = 0 := by
  apply linearODE_eq_zero (fun r ↦ ω (r, X r))
    (fun r ↦ fderiv ℝ (fun x ↦ u (r, x)) (X r)) T
  · exact hω.comp (continuousOn_id.prodMk hX) (fun r hr ↦ ⟨hr, mem_univ _⟩)
  · exact hB
  · intro r hr
    have h := (hωdiff r hr).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hXderiv r hr))
    simpa only [Function.comp_def, id_eq, hmaterial r hr] using h
  · exact hzero
  · exact ht

end Euler.ComparatorBridge

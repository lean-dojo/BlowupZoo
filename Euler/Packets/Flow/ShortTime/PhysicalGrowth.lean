/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Linear.ShortTimeGrowth
public import Euler.Packets.Source.Propagator
public import Euler.Packets.Parent.ForwardBudget

/-!
# Short-time growth of physical velocities

The source tangent equation is a reflection of the strain applied to the
velocity, and the reflection preserves norms. So the normal factor does
not change the size of the right-hand side. A short interval controlled by
the low strain norm then gives hypothesis H3 with `g = 1`, without any
inverse normal bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketSourcePropagator

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider Euler.PacketPiola
  Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

/-- The reflection `r ↦ -r + 2⟨m,r⟩m/‖m‖²` in the line `ℝ ∙ m` preserves norms. -/
theorem normal_reflection_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m r : E) : ‖-r+(2*⟪m, r⟫_ℝ/‖m‖^2) • m‖ = ‖r‖ := by
  rw [← ((ℝ ∙ m).reflection).norm_map r, Submodule.reflection_singleton_apply]
  congr 1
  simp only [RCLike.ofReal_real_eq_id, id]
  module

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U)

omit [CompleteSpace U] in
/-- The source tangent right-hand side has the norm of the strain applied to
the velocity. -/
theorem physicalRhs_norm (t : Icc (0 : ℝ) D.T) (x w : ℝ^3) :
    ‖physicalRhs D t x w‖ = ‖D.M.field t x w‖ :=
  normal_reflection_norm (D.normal.field t x) (D.M.field t x w)

omit [CompleteSpace U] in
/-- If the strain is at most `C` on `S` and `C T ≤ 1/2`, physical velocities on `S` grow by at
most a factor `2`: `PhysicalGrowth` holds with `g = 1` and constant `2`. -/
theorem physicalGrowth_one_of_short (S : Set ℝ^3) (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ t : Icc (0 : ℝ) D.T, ∀ x ∈ S, ‖D.M.field t x‖ ≤ C)
    (hshort : C*D.T ≤ 1/2) : PhysicalGrowth D S (fun _ ↦ 1) 2 := by
  intro x hx w hd _ t s hst
  let f' : ℝ → ℝ^3 := fun r ↦ physicalRhs D (projIcc 0 D.T D.T_pos.le r) x (w r)
  have hd' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) D.T) :
      HasDerivWithinAt w (f' r) (Icc (0 : ℝ) D.T) r := by
    simpa only [f', projIcc_of_mem D.T_pos.le hr] using hd ⟨r, hr⟩
  have hb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) D.T) : ‖f' r‖ ≤ C*‖w r‖ := by
    simp only [f', projIcc_of_mem D.T_pos.le hr, physicalRhs_norm]
    exact (D.M.field ⟨r, hr⟩ x).le_of_opNorm_le (hM ⟨r, hr⟩ x hx) _
  simpa only [mul_one, div_one] using
    Euler.ShortTimeLinearGrowth.norm_le_two D.T C hC w f' hd' hb hshort s t hst


/-- The source forward budget of a short interval: Gevrey bounds on `F` and `F₁`, `det F = 1`,
and a strain bound `CM` on the ball of radius `1/2` with `CM T ≤ 1/2`. The coordinate
propagation cost is the polynomial `6 C³`. -/
@[expose] def shortPhysicalForwardBudget (q : ℕ) (R C C₁ CM : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hCM : 0 ≤ CM)
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C *
      majorant R 0 n)
    (hF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C₁ *
      majorant R 0 n)
    (hM : ∀ t x, ‖x‖ ≤ (1 / 2 : ℝ) → ‖D.M.field t x‖ ≤ CM)
    (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
    (hsub : D.support ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
    (hshort : CM * D.T ≤ 1 / 2) :
    Euler.TransversePacketForward.Budget D (Fin 4) q := by
  have hf (r : Icc (0 : ℝ) D.T) (y : ℝ^3) : ‖D.F.field r y‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, one_pow] using hF 0 r y
  let S : Set ℝ^3 := {x | ‖x‖ ≤ (1/2 : ℝ)}
  have hphysical : PhysicalGrowth D S (fun _ ↦ 1) 2 :=
    physicalGrowth_one_of_short D S CM hCM hM hshort
  apply Euler.PacketParentForwardBudget.sourceForwardBudget D q R C C₁ (6*C^3)
    hR hC hC₁ (by positivity) hdet hF hF₁ (1 : C(Icc (0 : ℝ) D.T, ℝ))
    (by intro t; norm_num) (by norm_num) Ω hΩ hΩo hsub hΩball
  intro t s hst x hx
  have hh := propagator_bound_of_deformation D S (fun _ ↦ 1) (by intro r; norm_num)
    2 C (by norm_num) hC hphysical (fun r y _ ↦ hdet r y) (fun r y _ ↦ hf r y) t s hst x hx
  simpa only [ContinuousMap.one_apply, mul_one, div_one, propagator, fundamental,
    show 3*C^3*2=6*C^3 by ring] using hh

end Euler.PacketSourcePropagator

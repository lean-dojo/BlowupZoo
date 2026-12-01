/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.Subinterval.Basic
import Euler.Analysis.Energy.PDE.SubintervalEnergyLimit

/-!
# Continuous majorants for forcing integrals

An almost-everywhere bound on the forcing gives the corresponding bound on every subinterval
integral. The resulting right-hand side is a continuous scalar path, which feeds the Gronwall step
of §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.TimeLpSubintervalBound

open MeasureTheory Set InnerProductSpace Euler.TimeLp Euler.VolterraConvolution
  Euler.TimeLpSubinterval Euler.PDESubintervalEnergyLimit

/-- Two real L² time fields have an integrable product. -/
private theorem integrable_time_product (T : ℝ) (u v : TimeLp T ℝ) :
    Integrable (fun t ↦ u t * v t) (timeMeasure T) := by
  have h := L2.integrable_inner (𝕜 := ℝ) u v
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- An almost-everywhere forcing bound gives its signed coefficient comparison on every time
subinterval. -/
private theorem subinterval_forcing_bound (T : ℝ) (hT : 0 ≤ T) (s t : ℝ)
    (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (k g : C(Icc (0 : ℝ) T, ℝ)) (hk : ∀ r, 0 ≤ k r) (F : TimeLp T ℝ)
    (hF : (F : ℝ → ℝ) ≤ᵐ[timeMeasure T] extendPath T hT g) :
    (∫ r in Icc s t, pathLp T hT k r * F r ∂timeMeasure T) ≤
      ∫ r in s..t, extendPath T hT k r * extendPath T hT g r := by
  have hi := (integrable_time_product T (pathLp T hT k) F).restrict (s := Icc s t)
  have hj := (integrable_time_product T (pathLp T hT k) (pathLp T hT g)).restrict (s := Icc s t)
  have h := integral_mono_ae hi hj (show
      (fun r ↦ pathLp T hT k r * F r) ≤ᵐ[(timeMeasure T).restrict (Icc s t)]
        (fun r ↦ pathLp T hT k r * pathLp T hT g r) from by
    filter_upwards [ae_restrict_of_ae hF, ae_restrict_of_ae (pathLp_ae T hT k),
      ae_restrict_of_ae (pathLp_ae T hT g)] with r hr hkr hgr
    rw [hkr, hgr]
    exact mul_le_mul_of_nonneg_left hr (hk (projIcc 0 T hT r)))
  have he := (subinterval_inner_eq T s t (pathLp T hT k) (pathLp T hT g)).symm.trans
    (subinterval_path_inner T hT s t h0s hst htT k g)
  exact h.trans_eq he

/-- The continuous scalar right-hand side after an almost-everywhere forcing estimate. -/
@[expose] def scalarEnergyRhs (T : ℝ) (a b k X Y F : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) :=
  a * X + b * Y + k * F

/-- Passing the forcing estimate through the integral yields a continuous scalar energy majorant. -/
theorem scalar_rhs_subinterval (T : ℝ) (hT : 0 ≤ T) (s t : ℝ)
    (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (a b k X Y g : C(Icc (0 : ℝ) T, ℝ)) (hk : ∀ r, 0 ≤ k r) (F : TimeLp T ℝ)
    (hF : (F : ℝ → ℝ) ≤ᵐ[timeMeasure T] extendPath T hT g)
    (he : X ⟨t, h0s.trans hst, htT⟩ - X ⟨s, h0s, hst.trans htT⟩ ≤
      (∫ r in s..t, extendPath T hT a r * extendPath T hT X r) +
      (∫ r in s..t, extendPath T hT b r * extendPath T hT Y r) +
      ∫ r in Icc s t, pathLp T hT k r * F r ∂timeMeasure T) :
    X ⟨t, h0s.trans hst, htT⟩ - X ⟨s, h0s, hst.trans htT⟩ ≤
      ∫ r in s..t, extendPath T hT (scalarEnergyRhs T a b k X Y g) r := by
  have h :=
      he.trans (add_le_add (le_refl _) (subinterval_forcing_bound T hT s t h0s hst htT k g hk F hF))
  have hi := integral_eq_three_subinterval_paths T hT s t hst a b k X Y g
    (extendPath T hT (scalarEnergyRhs T a b k X Y g)) (fun _ _ ↦ rfl)
  exact h.trans_eq hi.symm

end Euler.TimeLpSubintervalBound

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import Euler.Analysis.Transport.Flow.Lagrangian
public import Euler.Analysis.Smooth.Paths.FieldSobolevTime
public import Euler.Analysis.Lp.Smooth.Coefficient.Continuity

/-!
# Sobolev evolution from the classical Euler equation

If a smooth velocity `u` and pressure `p` satisfy `∂ₜu = -(u·∇)u - ∇p` pointwise and all L² jets of
`u` and `∇p` are continuous in time, then `u` evolves strongly in every Sobolev norm. The advection
field `(u·∇)u` and the continuity of its jets are constructed here. This connects classical
solutions to the Sobolev framework of §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.SmoothEvolution

open Set Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
  Euler.LpSmoothCoefficientProduct EulerMeanSobolevBoundedField
open scoped ContDiff Topology Gradient

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The advection field `(u·∇)u` as a smooth L² field. -/
def advection (U : K → SmoothL2Field ℝ^3)
    (hU : ∀ n, Continuous (fun t ↦ (U t).jetLp n)) (t : K) : SmoothL2Field ℝ^3 :=
  product (coefficientPath (fun s ↦ (U s).derivative) (continuous_jetLp_derivative U hU)) t (U t)

/-- The advection field evaluates to `Du(x) u(x)`. -/
theorem advection_field (U : K → SmoothL2Field ℝ^3)
    (hU : ∀ n, Continuous (fun t ↦ (U t).jetLp n)) (t : K) (x : ℝ^3) :
    (advection U hU t).field x = fderiv ℝ (U t).field x ((U t).field x) := by
  rw [advection, product_field, coefficientPath_apply]
  rfl

/-- The jets of the advection field are continuous in time. -/
theorem advection_jet_continuous (U : K → SmoothL2Field ℝ^3)
    (hU : ∀ n, Continuous (fun t ↦ (U t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (advection U hU t).jetLp n) :=
  continuous_product_jet _ U hU n

/-- The Euler right-hand side `-(u·∇)u - G` as a smooth L² field. -/
@[expose] def rhs (U : K → SmoothL2Field ℝ^3)
    (hU : ∀ n, Continuous (fun t ↦ (U t).jetLp n))
    (G : K → SmoothL2Field ℝ^3) (t : K) : SmoothL2Field ℝ^3 :=
  mapField (-(ContinuousLinearMap.id ℝ ℝ^3)) (addField (advection U hU t) (G t))

/-- The right-hand side evaluates to `-Du(x) u(x) - G(x)`. -/
theorem rhs_field (U : K → SmoothL2Field ℝ^3)
    (hU : ∀ n, Continuous (fun t ↦ (U t).jetLp n))
    (G : K → SmoothL2Field ℝ^3) (t : K) (x : ℝ^3) :
    (rhs U hU G t).field x = -fderiv ℝ (U t).field x ((U t).field x) - (G t).field x := by
  rw [rhs, mapField_field, addField_field, advection_field,
    neg_apply, ContinuousLinearMap.id_apply]
  abel

/-- The jets of the right-hand side are continuous in time. -/
theorem rhs_jet_continuous (U : K → SmoothL2Field ℝ^3)
    (hU : ∀ n, Continuous (fun t ↦ (U t).jetLp n))
    (G : K → SmoothL2Field ℝ^3) (hG : ∀ n, Continuous (fun t ↦ (G t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (rhs U hU G t).jetLp n) :=
  continuous_jetLp_mapField _ _
    (continuous_jetLp_addField _ _ (advection_jet_continuous U hU) hG) n

variable (T : ℝ) (hT : 0 ≤ T)
  (U G : Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
  (hU : ∀ n, Continuous (fun t ↦ (U t).jetLp n))
  (hG : ∀ n, Continuous (fun t ↦ (G t).jetLp n))

/-- A classical solution gives the pointwise time derivative of the velocity field. -/
theorem pointwise_time_derivative_of_classical
    (u : ℝ × ℝ^3 → ℝ^3) (p : ℝ × ℝ^3 → ℝ)
    (hmatch : ∀ (t : Icc (0 : ℝ) T) x, u (t, x) = (U t).field x)
    (hgradient : ∀ (t : Icc (0 : ℝ) T) x, ∇ (fun y ↦ p (t, y)) x = (G t).field x)
    (hdiff : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ u (t, x))
    (heuler : ∀ t ∈ Ioo 0 T, ∀ x, Euler.Lagrangian.momentumResidual u p (t, x) = 0)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ^3) :
    HasDerivAt (fun r ↦ (U (projIcc 0 T hT r)).field x)
      (-fderiv ℝ (U ⟨t, ht.1.le, ht.2.le⟩).field x ((U ⟨t, ht.1.le, ht.2.le⟩).field x) -
        (G ⟨t, ht.1.le, ht.2.le⟩).field x) t := by
  let s : Icc (0 : ℝ) T := ⟨t, ht.1.le, ht.2.le⟩
  have hu := (hdiff t ht x).hasFDerivAt
  have hv := hu.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hs : (fun y ↦ u (t, y)) = (U s).field := funext (hmatch s)
  have hx : fderiv ℝ u (t, x) (0, (U s).field x) =
      fderiv ℝ (U s).field x ((U s).field x) := by
    have h := (hu.comp x (hasFDerivAt_prodMk_right t x)).fderiv
    simp only [Function.comp_def] at h
    rw [hs] at h
    exact (congrArg (fun A : ℝ^3 →L[ℝ] ℝ^3 ↦ A ((U s).field x)) h).symm
  have he := heuler t ht x
  change fderiv ℝ u (t, x) (1, u (t, x)) + ∇ (fun y ↦ p (t, y)) x = 0 at he
  have hp : ((1 : ℝ), u (t, x)) = (1, 0) + (0, u (t, x)) := by simp
  rw [hp, map_add, hmatch s x, hx, hgradient s x] at he
  have htval : fderiv ℝ u (t, x) (1, 0) =
      -fderiv ℝ (U s).field x ((U s).field x) - (G s).field x := by
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, add_right_comm]; exact he
  have hv' : HasDerivAt (fun r ↦ u (r, x))
      (-fderiv ℝ (U s).field x ((U s).field x) - (G s).field x) t := by
    simpa only [Function.comp_def, id_eq, htval] using hv
  apply hv'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  rw [projIcc_of_mem hT ⟨hr.1.le, hr.2.le⟩]
  exact (hmatch ⟨r, hr.1.le, hr.2.le⟩ x).symm

end Euler.SmoothEvolution

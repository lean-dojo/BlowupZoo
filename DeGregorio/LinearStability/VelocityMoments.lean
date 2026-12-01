/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.LinearAlgebra.WeightedGram
public import DeGregorio.LinearStability.Weight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CAS.ExactTactic

/-!
# Hilbert velocity moments and the boundary Gram form

The normalization kernels use an arbitrary support length. The six-vector
Gram form also records the fixed comparison coefficients used by the
De Gregorio stability argument; approximate profiles are explicit inputs.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2.3, equations (4.22) and (4.24) to (4.28); Section 4.3, the matrix `X` after (4.36).
-/

/-!
## The six boundary moment numerators of Chen, Hou and Huang

The functions below are exactly those of (4.24), with `e = 1/200`,
`f = 1/250` and `a₂ = 7/1250`; `a₃` is the exterior coefficient in (4.22).
The pairs in (4.25) and (4.26) are `(g₀,g₁)`, `(g_c,g₂)`, `(g_L,g₃)`, with weight
`W = R ϕ`. Dividing the numerators by `√W` gives the six `L²` functions `f₁, ..., f₆` of
(4.26); their signed paired Gram matrix is the matrix `X` defined after (4.36). The generic
weighted moment bound yields (4.27) from these identifications and a strict trace certificate.

`VelocityMoments.Lipschitz` identifies the three velocity moments for compact
Lipschitz input from oddness, support, the pointwise PV relation, and `u(0) = 0`.
The approximate profile and the cutoffs are parameters here, as are the
profile enclosure, positive reserve, and Gram trace certificate.
-/

@[expose] public section

namespace DeGregorio.LinearStability.VelocityMoments

open MeasureTheory Set PDE.Analysis

noncomputable section

/-- `g_{u_x(0)}` in (4.24), with the paper's Hilbert transform sign convention. -/
def g0 (x : ℝ) : ℝ := -2 / (Real.pi * x)

/-- `g_{c_ω}` in (4.24), where `c_ω = -u(L)/L`. -/
def gc (L x : ℝ) : ℝ := Real.log ((L + x) / (L - x)) / (L * Real.pi)

/-- `g_{u_x(L)}` in (4.24). Endpoint values of these kernels are irrelevant to the moments. -/
def gL (L x : ℝ) : ℝ := 2 * x / (Real.pi * (L ^ 2 - x ^ 2))

/-- The exterior coefficient `a₃ = a₂(3/L + 3/(7L))` in (4.22). -/
def a3 (L : ℝ) : ℝ := (7 / 1250) * (3 / L + 3 / (7 * L))

/-- The exact value of the paper's exterior coefficient at `L = 10`. -/
theorem a3_ten : a3 10 = 6 / 3125 := by
  cas

/-- `g₁` in (4.24), including its `eπ/4` origin correction. -/
def g1 (omegaBarX chiOrigin phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  -1 / x ^ 3 - (1 / 200) / x - (4 / 5) * x * omegaBarX x * chiOrigin x * phi x -
    ((1 / 200) * Real.pi / 4) * g0 x

/-- `g₂` in (4.24), including the `fπ` endpoint and `a₃` mean corrections. -/
def g2 (L : ℝ) (omegaBarX chiOrigin chiRight phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  -1 / x ^ 3 - (1 / 200) / x - (4 / 5) * x * omegaBarX x * chiOrigin x * phi x -
    (2 / 3) * (x - L) * omegaBarX x * chiRight x * phi x -
    ((1 / 250) * Real.pi) * gL L x - a3 L * gc L x

/-- `g₃` in (4.24). Its coefficient is `fπ/2 + a₃`. -/
def g3 (L : ℝ) (omegaBarX chiRight phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(2 / 3) * (x - L) * omegaBarX x * chiRight x * phi x -
    ((1 / 250) * Real.pi / 2 + a3 L) * gL L x - 2 * a3 L * gc L x

/-- The ordering of the six numerator functions in (4.26). -/
def numerators (L : ℝ) (omegaBarX chiOrigin chiRight phi : ℝ → ℝ) :
    Fin 3 × Bool → ℝ → ℝ :=
  fun i ↦ if i.2 then
    ![g1 omegaBarX chiOrigin phi, g2 L omegaBarX chiOrigin chiRight phi,
      g3 L omegaBarX chiRight phi] i.1
  else ![g0, gc L, gL L] i.1

/-- The exact linear dependence used in (4.28). It proves dimension at most five,
without assuming the first five functions are linearly independent. -/
theorem g3_eq_linear_combination (L : ℝ)
    (omegaBarX chiOrigin chiRight phi : ℝ → ℝ) (x : ℝ) :
    g3 L omegaBarX chiRight phi x =
      g2 L omegaBarX chiOrigin chiRight phi x - g1 omegaBarX chiOrigin phi x -
        ((1 / 200) * Real.pi / 4) * g0 x +
        ((1 / 250) * Real.pi / 2 - a3 L) * gL L x - a3 L * gc L x := by
  unfold g3 g2 g1
  cas

end

end DeGregorio.LinearStability.VelocityMoments
end

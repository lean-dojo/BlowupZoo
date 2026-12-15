/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.FiniteRank
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PDE.FDeriv.Calculus
import PDE.FDeriv.PartialDeriv.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The jets of the nonlinear ranges at the origin

## Motivation

Are the three nonlinear ranges `f_{χ,k}` smooth, and what are their second-order jets at the
origin? This module proves that they are smooth and that their jets are the unit vectors, from
which the two nonlinear modes start (step 2 of the outline, the finite-rank split; question
`bb-steps`).

## The idea

The definition `nearCutoff` evaluates the one-dimensional cutoff of Part I (C.6) at `|t|`. For
`ν₂ > 0` the cutoff is
`κ(t; ν₁, ν₂) = (1 + (t/ν₁)⁴)⁻¹ (1 - χ_e(t/ν₂) - χ_e(-t/ν₂))`, since `χ_e` vanishes on
`(-∞, 0]`. This form has no absolute value; hence the cutoff is smooth, and so is
`χ_NF(x) = κ(x₁; 2, 10) κ(x₂; 2, 10)` of Part I (C.9b), which equals one at the origin.

The ranges `F̄_{χ,k} = f_{χ,k} e_k` of the nonlinear modes (Part I (4.11) and (4.18)) are built
from products of functions of one variable: `x y χ_NF = (s κ(s))(x) (s κ(s))(y)`,
`(x²/2) χ_NF = (s² κ(s)/2)(x) κ(y)` and `(x y³/6) χ_NF = (s κ(s))(x) (s³ κ(s)/6)(y)`. For a
product `f(x) g(y)` the coordinate derivatives act on the factors, so
`∂ₓ∂ᵧ(f g)(0) = f'(0) g'(0)`, `∂ₓ²(f g)(0) = f''(0) g(0)`, `Δ(f g) = f'' g + f g''` and
`∂ₓ∂ᵧΔ(f g)(0) = f'''(0) g'(0) + f'(0) g'''(0)`. The derivatives of the factors at zero follow
from the product rule and `κ(0) = 1`: `(s κ)'(0) = 1`, `(s² κ/2)''(0) = 1`, `(s³ κ/6)'(0) = 0` and
`(s³ κ/6)'''(0) = 1`. Hence the second-order jets of the ranges at the origin are the unit
vectors: `∂ₓ∂ᵧ f_{χ,1}(0) = ∂ₓ∂ᵧ f_{χ,2}(0) = ∂ₓ² f_{χ,3}(0) = 1`, and the other jets in
`nonlinearRange_jets` vanish.

## Main results

* `nearCutoff_eq`: the formula of `κ(t; ν₁, ν₂)` without absolute value (all `ν₁`, all `ν₂ > 0`,
  all `t`).
* `contDiff_nearCutoff`: the one-dimensional cutoff `κ(·; ν₁, ν₂)` is smooth (all `ν₁`, all
  `ν₂ > 0`).
* `contDiff_nonlinearCutoff`: the cutoff `χ_NF` is smooth (one example: the cutoff with the
  parameters `(2, 10)`).
* `contDiff_nonlinearRange`: every component of every nonlinear range is smooth (family: the
  three ranges `F̄_{χ,k}`).
* `nonlinearRange_jets`: the unit jets of the nonlinear ranges (family: the three ranges).

## Relations

The cutoff is `nearCutoff` (`Interfaces/Weights.lean`) with the parameters `nonlinearCutoffScale`
(`Interfaces/Parameters.lean`); `nonlinearCutoff` and `nonlinearRange` are defined in
`Interfaces/FiniteRank.lean`. The transition function `χ_e` is `Real.smoothTransition` of
Mathlib, and the smoothness of a Laplacian is `PDE.contDiff_laplacian_coord` of PDEAtlas.

Later modules use the results as follows. `FiniteRank/KernelJets.lean` uses `nonlinearRange_jets`
and `contDiff_nonlinearRange` for the initial jets of the nonlinear modes
(`jetKernel_zero_nonlinear`). `FiniteRank/ProfileTaylor.lean` makes the jets quantitative
(`exists_abs_nonlinearRange_sub_jetMonomial_le`). `Stability/VelocityFunctionals.lean` uses the
jet of `f_{χ,2} = x y χ_NF` and the smoothness of `χ_NF`. `Stability/ModifiedSystem.lean` and
`Stability/PoissonErrorSplit.lean` use `contDiff_nearCutoff` for the cutoff `χ_ε̄` of the Poisson
error, with the parameters `(1/192, 3/2)`. For 3D Euler, `FiniteRankNearOrigin.lean`,
`ResidualFarTerms.lean`, `ResidualNearRanges.lean` and `VelocityTermIncrement.lean` in
`EulerBlowup/Boundary/Stability/` use the smoothness statements. No other module uses
`nearCutoff_eq`.

## What stays open

Nothing in this module. The statements are about explicit functions and take no hypothesis from
the bundle.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE
open scoped ContDiff

set_option linter.missingDocs true

/-- For `ν₂ > 0`, `κ(t; ν₁, ν₂) = (1 + (t/ν₁)⁴)⁻¹ (1 - χ_e(t/ν₂) - χ_e(-t/ν₂))`. The definition
`nearCutoff` has `|t|` in place of `t`; this form has no absolute value, which gives the
smoothness at `t = 0` (`contDiff_nearCutoff`). Proof: the fourth power is even, and of
`χ_e(t/ν₂)` and `χ_e(-t/ν₂)` the one with a nonpositive argument vanishes. -/
theorem nearCutoff_eq {ν₁ ν₂ : ℝ} (hν₂ : 0 < ν₂) (t : ℝ) :
    nearCutoff ν₁ ν₂ t = (1 + (t / ν₁) ^ 4)⁻¹ *
      (1 - (Real.smoothTransition (t / ν₂) + Real.smoothTransition (-t / ν₂))) := by
  have h4 : (|t| / ν₁) ^ 4 = (t / ν₁) ^ 4 := by
    rw [div_pow, div_pow, (by decide : Even 4).pow_abs]
  unfold nearCutoff
  rcases le_total 0 t with ht | ht
  · rw [h4, abs_of_nonneg ht, Real.smoothTransition.zero_of_nonpos (x := -t / ν₂)
      (div_nonpos_iff.2 (Or.inr ⟨by linarith, hν₂.le⟩)), add_zero]
  · rw [h4, abs_of_nonpos ht, Real.smoothTransition.zero_of_nonpos (x := t / ν₂)
      (div_nonpos_iff.2 (Or.inr ⟨ht, hν₂.le⟩)), zero_add]

/-- The one-dimensional cutoff `κ(·; ν₁, ν₂)` is smooth for `ν₂ > 0`. The cutoff `χ_NF` of the
nonlinear modes and the cutoff `χ_ε̄` of the Poisson error are products of two such factors, so
they are smooth. Proof: by `nearCutoff_eq` the cutoff is a product of the inverse of the positive
polynomial `1 + (t/ν₁)⁴` and of compositions of the smooth transition function `χ_e`. -/
theorem contDiff_nearCutoff {ν₁ ν₂ : ℝ} (hν₂ : 0 < ν₂) : ContDiff ℝ ∞ (nearCutoff ν₁ ν₂) := by
  have heq : nearCutoff ν₁ ν₂ = fun t ↦ (1 + (t / ν₁) ^ 4)⁻¹ *
      (1 - (Real.smoothTransition (t / ν₂) + Real.smoothTransition (-t / ν₂))) :=
    funext (nearCutoff_eq hν₂)
  have hden : ContDiff ℝ ∞ fun t : ℝ ↦ 1 + (t / ν₁) ^ 4 :=
    contDiff_const.add ((contDiff_id.div_const ν₁).pow 4)
  rw [heq]
  refine (hden.inv fun t ↦ by positivity).mul (contDiff_const.sub
    ((Real.smoothTransition.contDiff.comp (contDiff_id.div_const ν₂)).add
      (Real.smoothTransition.contDiff.comp (contDiff_id.neg.div_const ν₂))))

/-- The factor `κ(·; 2, 10)` of `χ_NF`. -/
private def cut (t : ℝ) : ℝ :=
  nearCutoff (nonlinearCutoffScale 0) (nonlinearCutoffScale 1) t

private theorem nonlinearCutoff_eq (x : ℝ^2) : nonlinearCutoff x = cut (x 0) * cut (x 1) := rfl

private theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  contDiff_nearCutoff (by norm_num [nonlinearCutoffScale])

private theorem cut_zero : cut 0 = 1 := by
  simp [cut, nearCutoff, Real.smoothTransition.zero]

/-- The cutoff `χ_NF` of the nonlinear modes is smooth. The smoothness of the ranges and their
expansions at the origin rest on it. Proof: `χ_NF(x) = κ(x₁) κ(x₂)` with the smooth factor
`κ = κ(·; 2, 10)` (`contDiff_nearCutoff`). -/
theorem contDiff_nonlinearCutoff : ContDiff ℝ ∞ nonlinearCutoff := by
  have h0 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  exact (contDiff_cut.comp h0).mul (contDiff_cut.comp h1)

/-! ### Products of functions of one variable -/

section Product

variable {f g : ℝ → ℝ}

private theorem differentiableAt_comp_coord (hf : Differentiable ℝ f) (i : Fin 2) (x : ℝ^2) :
    DifferentiableAt ℝ (fun y : ℝ^2 ↦ f (y i)) x :=
  (hf (x i)).comp x (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).differentiableAt

private theorem differentiableAt_prod (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : ℝ^2) : DifferentiableAt ℝ (fun y : ℝ^2 ↦ f (y 0) * g (y 1)) x :=
  (differentiableAt_comp_coord hf 0 x).mul (differentiableAt_comp_coord hg 1 x)

private theorem partialDeriv_zero_prod (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ∂[0] (fun y : ℝ^2 ↦ f (y 0) * g (y 1)) = fun y ↦ deriv f (y 0) * g (y 1) := by
  funext x
  rw [partialDeriv_mul (differentiableAt_comp_coord hf 0 x) (differentiableAt_comp_coord hg 1 x),
    partialDeriv_comp_coord _ _ (hf (x 0)), partialDeriv_comp_coord _ _ (hg (x 1))]
  simp

private theorem partialDeriv_one_prod (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ∂[1] (fun y : ℝ^2 ↦ f (y 0) * g (y 1)) = fun y ↦ f (y 0) * deriv g (y 1) := by
  funext x
  rw [partialDeriv_mul (differentiableAt_comp_coord hf 0 x) (differentiableAt_comp_coord hg 1 x),
    partialDeriv_comp_coord _ _ (hf (x 0)), partialDeriv_comp_coord _ _ (hg (x 1))]
  simp

private theorem differentiable_deriv (hf : ContDiff ℝ ∞ f) : Differentiable ℝ (deriv f) :=
  (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hf).2).1

private theorem contDiff_deriv (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.1 hf).2

private theorem differentiable_of_smooth (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  (contDiff_infty_iff_deriv.1 hf).1

/-- The mixed jet of a product: `∂ₓ∂ᵧ (f(x) g(y))(0) = f'(0) g'(0)`. -/
private theorem mixed_prod (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∂[0] (∂[1] (fun y : ℝ^2 ↦ f (y 0) * g (y 1)))) 0 = deriv f 0 * deriv g 0 := by
  have df := differentiable_of_smooth hf
  have dg := differentiable_of_smooth hg
  rw [partialDeriv_one_prod df dg, partialDeriv_zero_prod df (differentiable_deriv hg)]
  simp

/-- The second horizontal jet of a product: `∂ₓ² (f(x) g(y))(0) = f''(0) g(0)`. -/
private theorem xx_prod (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∂[0] (∂[0] (fun y : ℝ^2 ↦ f (y 0) * g (y 1)))) 0 = deriv (deriv f) 0 * g 0 := by
  have df := differentiable_of_smooth hf
  have dg := differentiable_of_smooth hg
  rw [partialDeriv_zero_prod df dg, partialDeriv_zero_prod (differentiable_deriv hf) dg]
  simp

/-- The Laplacian of a product: `Δ(f(x) g(y)) = f''(x) g(y) + f(x) g''(y)`. -/
private theorem laplacian_prod (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    laplacian (fun y : ℝ^2 ↦ f (y 0) * g (y 1)) =
      fun y ↦ deriv (deriv f) (y 0) * g (y 1) + f (y 0) * deriv (deriv g) (y 1) := by
  have df := differentiable_of_smooth hf
  have dg := differentiable_of_smooth hg
  funext x
  simp only [laplacian, Fin.sum_univ_two, partialDeriv_zero_prod df dg,
    partialDeriv_zero_prod (differentiable_deriv hf) dg, partialDeriv_one_prod df dg,
    partialDeriv_one_prod df (differentiable_deriv hg)]

/-- The mixed jet of the Laplacian of a product:
`∂ₓ∂ᵧΔ(f(x) g(y))(0) = f⁽³⁾(0) g'(0) + f'(0) g⁽³⁾(0)`. -/
private theorem mixed_laplacian_prod (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∂[0] (∂[1] (laplacian (fun y : ℝ^2 ↦ f (y 0) * g (y 1))))) 0 =
      deriv (deriv (deriv f)) 0 * deriv g 0 + deriv f 0 * deriv (deriv (deriv g)) 0 := by
  have hf2 := contDiff_deriv (contDiff_deriv hf)
  have hg2 := contDiff_deriv (contDiff_deriv hg)
  have df := differentiable_of_smooth hf
  have dg := differentiable_of_smooth hg
  have df2 := differentiable_of_smooth hf2
  have dg2 := differentiable_of_smooth hg2
  have h1 : ∂[1] (fun y : ℝ^2 ↦ deriv (deriv f) (y 0) * g (y 1) +
      f (y 0) * deriv (deriv g) (y 1)) = fun y ↦ deriv (deriv f) (y 0) * deriv g (y 1) +
      f (y 0) * deriv (deriv (deriv g)) (y 1) := by
    funext x
    rw [partialDeriv_add (differentiableAt_prod df2 dg x) (differentiableAt_prod df dg2 x),
      partialDeriv_one_prod df2 dg, partialDeriv_one_prod df dg2]
  rw [laplacian_prod hf hg, h1, partialDeriv_add
    (differentiableAt_prod df2 (differentiable_deriv hg) 0)
    (differentiableAt_prod df (differentiable_deriv hg2) 0),
    partialDeriv_zero_prod df2 (differentiable_deriv hg),
    partialDeriv_zero_prod df (differentiable_deriv hg2)]
  simp

end Product

/-! ### The one-dimensional factors -/

section Factors

private theorem hasDerivAt_cut (s : ℝ) : HasDerivAt cut (deriv cut s) s :=
  ((differentiable_of_smooth contDiff_cut) s).hasDerivAt

private theorem hasDerivAt_cut' (s : ℝ) : HasDerivAt (deriv cut) (deriv (deriv cut) s) s :=
  ((differentiable_deriv contDiff_cut) s).hasDerivAt

private theorem hasDerivAt_cut'' (s : ℝ) :
    HasDerivAt (deriv (deriv cut)) (deriv (deriv (deriv cut)) s) s :=
  ((differentiable_deriv (contDiff_deriv contDiff_cut)) s).hasDerivAt

private theorem contDiff_mul_cut : ContDiff ℝ ∞ fun s : ℝ ↦ s * cut s :=
  contDiff_id.mul contDiff_cut

private theorem contDiff_sq_mul_cut : ContDiff ℝ ∞ fun s : ℝ ↦ s ^ 2 / 2 * cut s :=
  ((contDiff_id.pow 2).div_const 2).mul contDiff_cut

private theorem contDiff_cube_mul_cut : ContDiff ℝ ∞ fun s : ℝ ↦ s ^ 3 / 6 * cut s :=
  ((contDiff_id.pow 3).div_const 6).mul contDiff_cut

private theorem deriv_mul_cut_zero : deriv (fun s : ℝ ↦ s * cut s) 0 = 1 := by
  refine ((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_cut 0)).deriv.trans ?_
  simp [cut_zero]

private theorem deriv_sq_mul_cut :
    deriv (fun s : ℝ ↦ s ^ 2 / 2 * cut s) = fun s ↦ s * cut s + s ^ 2 / 2 * deriv cut s := by
  funext s
  refine (((hasDerivAt_pow 2 s).div_const 2).mul (hasDerivAt_cut s)).deriv.trans ?_
  ring

private theorem deriv_deriv_sq_mul_cut_zero :
    deriv (deriv (fun s : ℝ ↦ s ^ 2 / 2 * cut s)) 0 = 1 := by
  rw [deriv_sq_mul_cut]
  refine (((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_cut 0)).add
    (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul (hasDerivAt_cut' 0))).deriv.trans ?_
  simp [cut_zero]

private theorem deriv_cube_mul_cut : deriv (fun s : ℝ ↦ s ^ 3 / 6 * cut s) =
    fun s ↦ s ^ 2 / 2 * cut s + s ^ 3 / 6 * deriv cut s := by
  funext s
  refine (((hasDerivAt_pow 3 s).div_const 6).mul (hasDerivAt_cut s)).deriv.trans ?_
  ring

private theorem deriv_cube_mul_cut_zero : deriv (fun s : ℝ ↦ s ^ 3 / 6 * cut s) 0 = 0 := by
  rw [deriv_cube_mul_cut]
  simp

private theorem deriv_deriv_cube_mul_cut : deriv (deriv (fun s : ℝ ↦ s ^ 3 / 6 * cut s)) =
    fun s ↦ (s * cut s + s ^ 2 / 2 * deriv cut s) +
      (s ^ 2 / 2 * deriv cut s + s ^ 3 / 6 * deriv (deriv cut) s) := by
  rw [deriv_cube_mul_cut]
  funext s
  refine ((((hasDerivAt_pow 2 s).div_const 2).mul (hasDerivAt_cut s)).add
    (((hasDerivAt_pow 3 s).div_const 6).mul (hasDerivAt_cut' s))).deriv.trans ?_
  ring

private theorem deriv_deriv_deriv_cube_mul_cut_zero :
    deriv (deriv (deriv (fun s : ℝ ↦ s ^ 3 / 6 * cut s))) 0 = 1 := by
  rw [deriv_deriv_cube_mul_cut]
  refine ((((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_cut 0)).add
    (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul (hasDerivAt_cut' 0))).add
    ((((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul (hasDerivAt_cut' 0)).add
      (((hasDerivAt_pow 3 (0 : ℝ)).div_const 6).mul (hasDerivAt_cut'' 0)))).deriv.trans ?_
  simp [cut_zero]

end Factors

/-! ### The ranges -/

private theorem nonlinearRange_zero_omega :
    (nonlinearRange 0).omega =
      laplacian (fun y : ℝ^2 ↦ y 0 * cut (y 0) * (y 1 ^ 3 / 6 * cut (y 1))) := by
  change laplacian (fun x : ℝ^2 ↦ x 0 * x 1 ^ 3 / 6 * nonlinearCutoff x) = _
  congr 1
  funext y
  rw [nonlinearCutoff_eq]
  ring

private theorem nonlinearRange_one_eta :
    (nonlinearRange 1).eta = fun y : ℝ^2 ↦ y 0 * cut (y 0) * (y 1 * cut (y 1)) := by
  change (fun x : ℝ^2 ↦ x 0 * x 1 * nonlinearCutoff x) = _
  funext y
  rw [nonlinearCutoff_eq]
  ring

private theorem nonlinearRange_two_xi :
    (nonlinearRange 2).xi = fun y : ℝ^2 ↦ y 0 ^ 2 / 2 * cut (y 0) * cut (y 1) := by
  change (fun x : ℝ^2 ↦ x 0 ^ 2 / 2 * nonlinearCutoff x) = _
  funext y
  rw [nonlinearCutoff_eq]
  ring

/-- The components of the nonlinear ranges are smooth: all nine components of the three ranges
`F̄_{χ,k}`, of which six are zero. This is the regularity under which the jets and the Taylor
remainders of the ranges are taken (`FiniteRank/KernelJets.lean`, `FiniteRank/ProfileTaylor.lean`).
Proof: each nonzero component is a polynomial times the smooth cutoff `χ_NF`, or the Laplacian
of such a product. -/
theorem contDiff_nonlinearRange (k j : Fin 3) :
    ContDiff ℝ ∞ ((nonlinearRange k).component j) := by
  have h0 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have hz : ContDiff ℝ ∞ (0 : ℝ^2 → ℝ) := contDiff_const
  fin_cases k <;> fin_cases j
  · exact contDiff_laplacian_coord ((h0.mul (h1.pow 3)).div_const 6 |>.mul contDiff_nonlinearCutoff)
  · exact hz
  · exact hz
  · exact hz
  · exact (h0.mul h1).mul contDiff_nonlinearCutoff
  · exact hz
  · exact hz
  · exact hz
  · exact ((h0.pow 2).div_const 2).mul contDiff_nonlinearCutoff

private theorem jet_zero (a b : Fin 2) : (∂[a] (∂[b] (0 : ℝ^2 → ℝ))) 0 = 0 := by
  have h : ∂[b] (0 : ℝ^2 → ℝ) = fun _ ↦ 0 := funext fun _ ↦ partialDeriv_const (0 : ℝ)
  rw [h]
  exact partialDeriv_const (0 : ℝ)

private theorem jets_zero : (∂[0] (∂[1] (nonlinearRange 0).omega)) 0 = 1 ∧
    (∂[0] (∂[1] (nonlinearRange 0).eta)) 0 = 0 ∧ (∂[0] (∂[0] (nonlinearRange 0).xi)) 0 = 0 := by
  refine ⟨?_, jet_zero 0 1, jet_zero 0 0⟩
  rw [nonlinearRange_zero_omega, mixed_laplacian_prod contDiff_mul_cut contDiff_cube_mul_cut,
    deriv_cube_mul_cut_zero, deriv_mul_cut_zero, deriv_deriv_deriv_cube_mul_cut_zero]
  ring

private theorem jets_one : (∂[0] (∂[1] (nonlinearRange 1).omega)) 0 = 0 ∧
    (∂[0] (∂[1] (nonlinearRange 1).eta)) 0 = 1 ∧ (∂[0] (∂[0] (nonlinearRange 1).xi)) 0 = 0 := by
  refine ⟨jet_zero 0 1, ?_, jet_zero 0 0⟩
  rw [nonlinearRange_one_eta, mixed_prod contDiff_mul_cut contDiff_mul_cut, deriv_mul_cut_zero,
    one_mul]

private theorem jets_two : (∂[0] (∂[1] (nonlinearRange 2).omega)) 0 = 0 ∧
    (∂[0] (∂[1] (nonlinearRange 2).eta)) 0 = 0 ∧ (∂[0] (∂[0] (nonlinearRange 2).xi)) 0 = 1 := by
  refine ⟨jet_zero 0 1, jet_zero 0 1, ?_⟩
  rw [nonlinearRange_two_xi, xx_prod contDiff_sq_mul_cut contDiff_cut,
    deriv_deriv_sq_mul_cut_zero, cut_zero, one_mul]

/-- **The unit jets of the nonlinear ranges**: `∂ₓ∂ᵧ f_{χ,1}(0) = ∂ₓ∂ᵧ f_{χ,2}(0) =
∂ₓ² f_{χ,3}(0) = 1`, and the jets `∂ₓ∂ᵧ ω`, `∂ₓ∂ᵧ η`, `∂ₓ² ξ` of the other components vanish. So
the range of the jet direction `k` has the unit vector `e_k` as its second-order jets, and the two
nonlinear modes start from `(1, 0, 0)` and `(0, 1, 1)` (`jetKernel_zero_nonlinear` in
`FiniteRank/KernelJets.lean`). Proof: each range is a product of
functions of one variable, or the Laplacian of one, so its jet is a product of derivatives of the
factors at zero, and these are computed from `κ(0) = 1`. -/
theorem nonlinearRange_jets (k : Fin 3) :
    (∂[0] (∂[1] (nonlinearRange k).omega)) 0 = (if k = 0 then 1 else 0) ∧
      (∂[0] (∂[1] (nonlinearRange k).eta)) 0 = (if k = 1 then 1 else 0) ∧
      (∂[0] (∂[0] (nonlinearRange k).xi)) 0 = (if k = 2 then 1 else 0) := by
  fin_cases k
  · exact jets_zero
  · exact jets_one
  · exact jets_two

end Boussinesq.BoundaryBlowup

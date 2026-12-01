/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Evolution.WeakStrong.Basic

/-!
# The critical bound of Prodi and Serrin, abstractly

## Motivation

In the uniqueness theorem of Prodi and Serrin (the condition (1.3) of Hou, Wang and Yang,
arXiv:2509.25116v3, p. 2) the strong solution lies in `Lˢ_t L^q_x` with `3/q + 2/s = 1`. The
proof uses this through one inequality for the convection form,

`|b(x, y, d)| ≤ C ‖d‖_q ‖x‖₂^{1-α} ‖∇x‖₂^α ‖∇y‖₂`, `α = 3/q`,

and through `‖u(t)‖_q ∈ L^{2/(1-α)}_t`. What do these two facts give for the equation
`∂ₜ (ι u) + A u + B(u, u) = 0`?

## The idea

The second norm lives on a space `X`, and a linear relation `R ⊆ E × X` says which `ξ ∈ X`
is the `X`-class of which `d ∈ E`. With the form skew on the constraint subspace `K`, the
bound controls the prescribed derivative `g(e) = -(A e + B(e, e))` in two ways. Tested with
`ψ ∈ K` at a state `e` that has an `X`-class `ξ`,

`|g(e)(ψ)| ≤ (‖a‖ ‖e‖ + C M^{1-α} √‖a‖ ‖ξ‖ a(e, e)^{α/2}) ‖ψ‖`,

and the weight is square integrable along a path in the critical class. Tested at any state
`e ∈ K` with a vector `d` that has an `X`-class `ξ`,

`|g(e)(d)| ≤ ‖a‖ ‖e‖ ‖d‖ + C M^{1-α} a(e, e)^{(1+α)/2} ‖ξ‖`,

and the second weight is in `L^{2/(1+α)}`, the dual exponent of `2/(1-α)`. The two bounds
use only the critical bound, skewness and the operator norm of `a`. That the weights are
integrable is proved with the cross identity, from the weighted inequality between the
geometric and the arithmetic mean.

## Main results

* `CriticalBound`, `IsCriticalPath`, `strongWeight`, `weakWeight`: the definitions.
* `CriticalBound.abs_quadraticDual_le_strongWeight` (**all** states of `K` with an `X`-class,
  all `α ≤ 1`, `C ≥ 0`) and `CriticalBound.abs_quadraticDual_le_weakWeight` (**all** states of
  `K`, all `0 ≤ α ≤ 1`, `C ≥ 0`): the two bounds above.

## Relations

Uses PDEAtlas's `ContinuousTrilinearForm.IsSkewInLastTwoOn`. The integrability of the weights
is `integrable_strongWeight_sq` and `integrable_weakWeight_rpow`, with the staged
`Real.sq_mul_rpow_le` and `Real.mul_sqrt_rpow_le`. Used by
`IsWeakSolution.exists_cross_identity` and `ae_eq_of_isWeakSolution`.

## What stays open

The two endpoints are not covered by the theorems that use these definitions. At `α = 1` (for
the Navier–Stokes equations `q = 3`, `s = ∞`) the term `C ‖U‖ a(w, w)` has the order of the
dissipation, so Gronwall's lemma does not close without smallness, and translation is not
continuous in `L^∞` in time. At `α = 0` (`q = ∞`, `s = 2`) the proofs here ask `0 < α`.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis

namespace PDE.Analysis.Evolution.WeakStrong

set_option linter.missingDocs true

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The critical bound.** The trilinear form `b` sees its third argument through the norm of
a second space `X`: for every pair `(d, ξ)` of the relation `R` and all `x, y` in the
constraint subspace,

`|b(x, y, d)| ≤ C ‖ξ‖ ‖ι x‖^{1-α} a(x, x)^{α/2} a(y, y)^{1/2}`.

For the Navier–Stokes equations on `ℝ³`, `X = L^q` with `q > 3`, `α = 3/q`, and `R` relates a
field of `H¹` to its class in `L^q`. -/
def CriticalBound (ι : E →L[ℝ] H) (a : E →L[ℝ] E →L[ℝ] ℝ) (b : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (K : Submodule ℝ E) (R : Submodule ℝ (E × X)) (α C : ℝ) : Prop :=
  ∀ p ∈ R, ∀ x ∈ K, ∀ y ∈ K,
    |b x y p.1| ≤ C * ‖p.2‖ * ‖ι x‖ ^ (1 - α) * √(a x x) ^ α * √(a y y)

/-- **A path in the critical class.** The path `u` in `E` has, at almost every time of
`(0, T)`, the `X`-class `U t`, and `‖U‖ ∈ L^{2/(1-α)}(0, T)`. For the Navier–Stokes equations
this is the condition (1.3) of Prodi and Serrin with `3/q + 2/s = 1`. The definition is that
condition for `α < 1` only: at `α = 1` Lean reads `2 / (1 - α)` as `0`, and the second field
says nothing. Every theorem that uses the definition assumes `α < 1`. -/
structure IsCriticalPath (R : Submodule ℝ (E × X)) (T α : ℝ) (u : ℝ → E) (U : ℝ → X) :
    Prop where
  /-- The `X`-valued path is measurable on `(0, T)`. -/
  aestronglyMeasurable : AEStronglyMeasurable U (volume.restrict (Ioo 0 T))
  /-- `‖U‖ ∈ L^{2/(1-α)}(0, T)`. -/
  integrable_rpow : IntegrableOn (fun t ↦ ‖U t‖ ^ (2 / (1 - α))) (Ioo 0 T)
  /-- `U t` is the `X`-class of `u t`. -/
  rel : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (u t, U t) ∈ R

/-- The weight of a state `e` with `X`-class `ξ`:
`‖a‖ ‖e‖ + C M^{1-α} √‖a‖ ‖ξ‖ (√a(e, e))^α`. When `‖ι e‖ ≤ M` it bounds the norm on `K` of the
prescribed derivative at `e` (`CriticalBound.abs_quadraticDual_le_strongWeight`). -/
noncomputable def strongWeight (a : E →L[ℝ] E →L[ℝ] ℝ) (α C M : ℝ) (e : E) (ξ : X) : ℝ :=
  ‖a‖ * ‖e‖ + C * M ^ (1 - α) * √‖a‖ * (‖ξ‖ * √(a e e) ^ α)

/-- The weight of a state `e` against the second norm: `C M^{1-α} (√a(e, e))^{1+α}`. -/
noncomputable def weakWeight (a : E →L[ℝ] E →L[ℝ] ℝ) (α C M : ℝ) (e : E) : ℝ :=
  C * M ^ (1 - α) * √(a e e) ^ (1 + α)

variable {ι : E →L[ℝ] H} {a : E →L[ℝ] E →L[ℝ] ℝ} {b : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
  {K : Submodule ℝ E} {R : Submodule ℝ (E × X)} {α C M : ℝ}

omit [NormedSpace ℝ X] in
/-- The weight `strongWeight` is nonnegative when `C ≥ 0` and `M ≥ 0`. -/
theorem strongWeight_nonneg (hC : 0 ≤ C) (hM : 0 ≤ M) (e : E) (ξ : X) :
    0 ≤ strongWeight a α C M e ξ := by
  have := Real.rpow_nonneg hM (1 - α)
  have := Real.rpow_nonneg (Real.sqrt_nonneg (a e e)) α
  rw [strongWeight]
  positivity

/-- The weight `weakWeight` is nonnegative when `C ≥ 0` and `M ≥ 0`. -/
theorem weakWeight_nonneg (hC : 0 ≤ C) (hM : 0 ≤ M) (e : E) : 0 ≤ weakWeight a α C M e := by
  have := Real.rpow_nonneg hM (1 - α)
  have := Real.rpow_nonneg (Real.sqrt_nonneg (a e e)) (1 + α)
  rw [weakWeight]
  positivity

/-- `a(ψ, ψ) ≤ ‖a‖ ‖ψ‖²` for a bounded bilinear form. -/
theorem apply_self_le (a : E →L[ℝ] E →L[ℝ] ℝ) (ψ : E) : a ψ ψ ≤ ‖a‖ * ‖ψ‖ ^ 2 := by
  have h := a.le_opNorm₂ ψ ψ
  rw [Real.norm_eq_abs] at h
  nlinarith [le_abs_self (a ψ ψ)]

/-- `√(a(ψ, ψ)) ≤ √‖a‖ ‖ψ‖` for a bounded bilinear form. -/
theorem sqrt_apply_self_le (a : E →L[ℝ] E →L[ℝ] ℝ) (ψ : E) : √(a ψ ψ) ≤ √‖a‖ * ‖ψ‖ :=
  calc √(a ψ ψ) ≤ √(‖a‖ * ‖ψ‖ ^ 2) := Real.sqrt_le_sqrt (apply_self_le a ψ)
    _ = √‖a‖ * ‖ψ‖ := by rw [Real.sqrt_mul (norm_nonneg a), Real.sqrt_sq (norm_nonneg ψ)]

/-- **The prescribed derivative of a state in the critical class, on `K`.** Let the form `b`
be skew on `K` with the critical bound, for `α ≤ 1` and `C ≥ 0`. For a state `e ∈ K` with
`X`-class `ξ` and `‖ι e‖ ≤ M`, and every `ψ ∈ K`,

`|g(e)(ψ)| ≤ (‖a‖ ‖e‖ + C M^{1-α} √‖a‖ ‖ξ‖ (√a(e, e))^α) ‖ψ‖`.

Proof: `b(e, e, ψ) = -b(e, ψ, e)` by skewness, and the critical bound with third argument
`e`. -/
theorem CriticalBound.abs_quadraticDual_le_strongWeight (hbR : CriticalBound ι a b K R α C)
    (hskew : ContinuousTrilinearForm.IsSkewInLastTwoOn b K) (hα1 : α ≤ 1) (hC : 0 ≤ C) {e : E}
    {ξ : X} (he : e ∈ K) (hrel : (e, ξ) ∈ R) (hM : ‖ι e‖ ≤ M) {ψ : E} (hψ : ψ ∈ K) :
    |quadraticDual a b e ψ| ≤ strongWeight a α C M e ξ * ‖ψ‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have h1 : |a e ψ| ≤ ‖a‖ * ‖e‖ * ‖ψ‖ := a.le_opNorm₂ e ψ
  have h2 : b e e ψ = -b e ψ e := hskew e he e ψ
  have h3 := hbR (e, ξ) hrel e he ψ hψ
  have h4 := sqrt_apply_self_le a ψ
  have h5 : ‖ι e‖ ^ (1 - α) ≤ M ^ (1 - α) :=
    Real.rpow_le_rpow (norm_nonneg _) hM (by linarith)
  have h6 : 0 ≤ √(a e e) ^ α := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have h7 : 0 ≤ M ^ (1 - α) := Real.rpow_nonneg hM0 _
  have h8 : 0 ≤ ‖ι e‖ ^ (1 - α) := Real.rpow_nonneg (norm_nonneg _) _
  rw [quadraticDual_apply, abs_neg, strongWeight]
  calc |a e ψ + b e e ψ| ≤ |a e ψ| + |b e e ψ| := abs_add_le _ _
    _ ≤ ‖a‖ * ‖e‖ * ‖ψ‖ + C * ‖ξ‖ * M ^ (1 - α) * √(a e e) ^ α * (√‖a‖ * ‖ψ‖) := by
      rw [h2, abs_neg]
      refine add_le_add h1 (h3.trans ?_)
      gcongr
    _ = (‖a‖ * ‖e‖ + C * M ^ (1 - α) * √‖a‖ * (‖ξ‖ * √(a e e) ^ α)) * ‖ψ‖ := by ring

/-- **The prescribed derivative of any state, against a vector of the critical class.** Let
the form `b` have the critical bound, for `0 ≤ α ≤ 1` and `C ≥ 0`. For a state `e ∈ K` with
`‖ι e‖ ≤ M`, and every pair `(d, ξ)` of the relation,

`|g(e)(d)| ≤ ‖a‖ ‖e‖ ‖d‖ + C M^{1-α} (√a(e, e))^{1+α} ‖ξ‖`.

Proof: the critical bound with `x = y = e` and third argument `d`. -/
theorem CriticalBound.abs_quadraticDual_le_weakWeight (hbR : CriticalBound ι a b K R α C)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C) {e : E} (he : e ∈ K) (hM : ‖ι e‖ ≤ M) {p : E × X}
    (hp : p ∈ R) :
    |quadraticDual a b e p.1| ≤ ‖a‖ * ‖e‖ * ‖p.1‖ + weakWeight a α C M e * ‖p.2‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have h1 : |a e p.1| ≤ ‖a‖ * ‖e‖ * ‖p.1‖ := a.le_opNorm₂ e p.1
  have h3 := hbR p hp e he e he
  have h5 : ‖ι e‖ ^ (1 - α) ≤ M ^ (1 - α) :=
    Real.rpow_le_rpow (norm_nonneg _) hM (by linarith)
  have h6 : √(a e e) ^ α * √(a e e) = √(a e e) ^ (1 + α) := by
    rw [add_comm, Real.rpow_add_one' (Real.sqrt_nonneg _) (by linarith)]
  have h7 : 0 ≤ √(a e e) ^ (1 + α) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  rw [quadraticDual_apply, abs_neg, weakWeight]
  calc |a e p.1 + b e e p.1| ≤ |a e p.1| + |b e e p.1| := abs_add_le _ _
    _ ≤ ‖a‖ * ‖e‖ * ‖p.1‖ + C * ‖p.2‖ * M ^ (1 - α) * √(a e e) ^ (1 + α) := by
      refine add_le_add h1 (h3.trans ?_)
      rw [mul_assoc (C * ‖p.2‖ * ‖ι e‖ ^ (1 - α)), h6]
      gcongr
    _ = ‖a‖ * ‖e‖ * ‖p.1‖ + C * M ^ (1 - α) * √(a e e) ^ (1 + α) * ‖p.2‖ := by ring

end PDE.Analysis.Evolution.WeakStrong

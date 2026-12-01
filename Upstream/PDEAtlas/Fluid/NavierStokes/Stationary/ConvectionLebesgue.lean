/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Stationary.Trilinear
public import Upstream.PDEAtlas.Spaces.Sobolev.Inequalities.Sobolev.FirstOrder.Interpolation

/-!
# The convection form with the third argument in `L^q`, `q > 3`

## Motivation

The condition (1.3) of Prodi and Serrin (Hou, Wang and Yang, arXiv:2509.25116v3, p. 2) puts the
strong solution in `L^q(ℝ³)` at almost every time, with `q > 3`. How does the convection form
`b(u, v, w) = ∫ (u·∇)v·w` on `H¹(ℝ³)³` see a third argument that is in `L^q`?

## The idea

The form is a sum of nine integrals `∫ uᵢ ∂ᵢvₖ wₖ` of products of three scalar functions.
Hölder's inequality with `1/r + 1/2 + 1/q = 1` bounds each of them by `‖uᵢ‖_r ‖∂ᵢvₖ‖₂ ‖wₖ‖_q`.
The exponent `r = 2q/(q-2)` lies between `2` and `6`, and the inequality of Gagliardo and
Nirenberg gives `‖uᵢ‖_r ≤ ‖uᵢ‖₂^{1-3/q} (c ∑ⱼ ‖∂ⱼuᵢ‖₂)^{3/q}`. Here `c` is the constant of the
Sobolev inequality `‖f‖₆ ≤ c ∑ⱼ ‖∂ⱼf‖₂` on `ℝ³`. These two steps are the staged scalar bound.
The norm of a component is at most the norm of the field, the sum over `j` has three terms, and
there are nine integrals. This gives

`|b(u, v, w)| ≤ 9 (3c)^{3/q} ‖u‖₂^{1-3/q} ‖∇u‖₂^{3/q} ‖∇v‖₂ ‖w‖_q`.

## Main results

* `MeasureTheory.lintegral_eNorm_finsetSum_le` (**all** measures, all finite families of almost
  everywhere strongly measurable functions): `∫ ‖∑ᵢ fᵢ‖ ≤ ∑ᵢ ∫ ‖fᵢ‖`.
* `SobolevSpace.GraphSpace.eLpNorm_coe_derivLp_univ` (**all** dimensions and exponents, all
  elements of `Lᵖ(ℝⁿ)`): the `Lᵖ` seminorm of the chosen representative for Lebesgue measure is
  the norm of the element.
* `memLp_representative_apply`, `eLpNorm_representative_apply_le_norm_massCLM`,
  `eLpNorm_gradientRepresentative_le_norm_gradientCLM`, `eLpNorm_representative_apply_le`
  (**all** dimensions, all fields of `H¹(ℝⁿ)ⁿ`): `wᵢ` is in `L²`, `‖wᵢ‖₂ ≤ ‖w‖₂`,
  `‖∂ⱼwᵢ‖₂ ≤ ‖∇w‖₂`, and `‖wᵢ‖_p ≤ ‖w‖_p` for every exponent `p`.
* `lintegral_eNorm_convectionTerm_le` (**all** `q > 3`, all fields of `H¹(ℝ³)³`, all `k`, `i`):
  `∫ |uᵢ ∂ᵢvₖ wₖ| ≤ (3c)^{3/q} ‖u‖₂^{1-3/q} ‖∇u‖₂^{3/q} ‖∇v‖₂ ‖w‖_q` in `[0, ∞]`.
* `eNorm_convectionTrilinear_le` (**all** `q > 3`, all fields of `H¹(ℝ³)³`): the bound for the
  form in `[0, ∞]`. No finiteness is assumed.
* `abs_convectionTrilinear_le_eLpNorm` (**all** `q > 3`, all `u`, `v`, all `w` whose
  representative has a finite `L^q` seminorm): the bound with the constant `9 (3c)^{3/q}`.
* `exists_abs_convectionTrilinear_le_eLpNorm` (the same scope): the bound with a constant that
  depends only on `q`.
* `exists_abs_convectionTrilinear_le_norm_Lp` (**all** `q > 3`, all `u`, `v`, all `w` whose
  representative is almost everywhere equal to an element `ξ` of `L^q(ℝ³; ℝ³)`): the bound
  with `‖ξ‖`.

## Relations

Uses `SobolevSpace.Inequalities.lintegral_enorm_mul_mul_le_of_weakDeriv` for each term and
`convectionTrilinear_eq_integral` for the form. `norm_convectionTrilinear_le` is the bound with
all three arguments in `H¹`. The staged `abs_convectionTrilinear_le_of_norm_le_right` is the
bound for a bounded third argument, with constant one.
`exists_abs_convectionTrilinear_le_norm_Lp` is the form that
`NavierStokes.WeakStrong.exists_criticalBound` uses for the weak-strong uniqueness theorem.

Two lemmas here are general. `lintegral_eNorm_finsetSum_le` belongs next to Mathlib's
`lintegral_finsetSum'`. Mathlib's `eLpNorm_sum_le` is the same inequality for the seminorms
`eLpNorm`, for every exponent `p ≥ 1`. It asks for a continuous addition on the target
(`ContinuousAdd`) and for no measurability. The lemma here asks for almost everywhere strongly
measurable functions and for no continuous addition. So `eLpNorm_sum_le` cannot be applied to
it, and it is proved from `eNorm_sum_le` and `lintegral_finsetSum'`. On a target with a
continuous addition the lemma here follows from `eLpNorm_sum_le` at `p = 1`, with
`lintegral_eNorm_le_eLpNorm_one` on the left and `eLpNorm_one_eq_lintegral_eNorm` on the right.
This derivation is an example of `scripts/SerrinRelations.lean`. `eLpNorm_coe_derivLp_univ`
belongs next to `DerivLp`.

## What stays open

The constant is not sharp. The nine terms are bounded one at a time, and every component norm
by the norm of the field. The endpoint `q = 3` is not stated. The endpoint `q = ∞` is not
stated in this form: `abs_convectionTrilinear_le_of_norm_le_right` has it for a bounded `w`.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation", arXiv:2509.25116v3, the condition (1.3), p. 2.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Inequalities
open scoped ENNReal Sobolev

namespace MeasureTheory

/-- **The integral of the norm of a finite sum.** For a finite family of almost everywhere
strongly measurable functions `fᵢ`, `∫ ‖∑ᵢ fᵢ‖ ≤ ∑ᵢ ∫ ‖fᵢ‖` in `[0, ∞]`. The functions take
their values in a commutative monoid `ε` with a topology and an extended seminorm
(`ESeminormedAddCommMonoid`). At each point the norm of the sum is at most the sum of the norms
(`eNorm_sum_le`), and the integral of a finite sum of measurable functions is the sum of the
integrals (`lintegral_finsetSum'`).

Mathlib's `eLpNorm_sum_le` at `p = 1` is this inequality for the seminorms `eLpNorm (fᵢ) 1 μ`.
It asks for a continuous addition on `ε` (`ContinuousAdd`), which is not assumed here, so it
does not give this lemma. If the addition of `ε` is continuous, the inequality here follows
from `eLpNorm_sum_le` with `lintegral_eNorm_le_eLpNorm_one` on the left and
`eLpNorm_one_eq_lintegral_eNorm` on the right. That derivation is an example of
`scripts/SerrinRelations.lean`. -/
theorem lintegral_eNorm_finsetSum_le {α ε ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace ε] [ESeminormedAddCommMonoid ε] (s : Finset ι) {f : ι → α → ε}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    ∫⁻ x, ‖∑ i ∈ s, f i x‖ₑ ∂μ ≤ ∑ i ∈ s, ∫⁻ x, ‖f i x‖ₑ ∂μ :=
  calc ∫⁻ x, ‖∑ i ∈ s, f i x‖ₑ ∂μ ≤ ∫⁻ x, ∑ i ∈ s, ‖f i x‖ₑ ∂μ :=
        lintegral_mono fun x ↦ eNorm_sum_le s fun i ↦ f i x
    _ = ∑ i ∈ s, ∫⁻ x, ‖f i x‖ₑ ∂μ := lintegral_finsetSum' s fun i hi ↦ (hf i hi).eNorm

end MeasureTheory

namespace SobolevSpace.GraphSpace

/-- The `Lᵖ` seminorm for Lebesgue measure of the chosen representative of an element of
`Lᵖ(ℝⁿ)` is the norm of the element. The space `DerivLp n p univ` is built on Lebesgue measure
restricted to the whole space, and that measure is Lebesgue measure. -/
theorem eLpNorm_coe_derivLp_univ {n : ℕ} {p : ℝ≥0∞} (F : DerivLp n p univ) :
    eLpNorm (F : ℝ^n → ℝ) p volume = ENNReal.ofReal ‖F‖ := by
  have hμ : eLpNorm (F : ℝ^n → ℝ) p (domainMeasure n univ) =
      eLpNorm (F : ℝ^n → ℝ) p volume := by
    simp [domainMeasure]
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), hμ]

end SobolevSpace.GraphSpace

namespace NavierStokes.Stationary

set_option linter.missingDocs true

/-- Monotonicity of the right side of the scalar trilinear bound in its four norms. Let `θ₁`,
`θ₂`, `A`, `G` be real numbers with `0 ≤ θ₁`, `0 ≤ θ₂`, `0 ≤ A`, `0 ≤ G`, let `B` be a real
number and let `c` be a nonnegative real number. If the three `L²` norms `a`, `gⱼ`, `b` are at
most the real numbers `A`, `G`, `B`, for every index `j` of `Fin 3`, and the last norm `m` is
at most `N`, then `a^{θ₁} (c ∑ⱼ gⱼ)^{θ₂} b m ≤ (3c)^{θ₂} A^{θ₁} G^{θ₂} B N` in `[0, ∞]`. Here
`a`, `gⱼ`, `b`, `m`, `N` are any elements of `[0, ∞]`. A real number is read in `[0, ∞]` by
`ENNReal.ofReal`, and on the right this is done once, for the product
`(3c)^{θ₂} A^{θ₁} G^{θ₂} B`. -/
private theorem rpow_mul_rpow_mul_mul_le_ofReal {θ₁ θ₂ A G B : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (c : NNReal) {a b m N : ℝ≥0∞} {g : Fin 3 → ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal A) (hg : ∀ j, g j ≤ ENNReal.ofReal G) (hb : b ≤ ENNReal.ofReal B)
    (hm : m ≤ N) :
    a ^ θ₁ * ((c : ℝ≥0∞) * ∑ j, g j) ^ θ₂ * b * m ≤
      ENNReal.ofReal ((3 * (c : ℝ)) ^ θ₂ * A ^ θ₁ * G ^ θ₂ * B) * N := by
  have h3c : 0 ≤ 3 * (c : ℝ) := mul_nonneg (by norm_num) c.coe_nonneg
  have hcG : 0 ≤ (c : ℝ) * (3 * G) := mul_nonneg c.coe_nonneg (mul_nonneg (by norm_num) hG)
  have hA' : 0 ≤ A ^ θ₁ := Real.rpow_nonneg hA _
  have hG' : 0 ≤ ((c : ℝ) * (3 * G)) ^ θ₂ := Real.rpow_nonneg hcG _
  have hsum : ∑ j, g j ≤ ENNReal.ofReal (3 * G) :=
    calc ∑ j, g j = g 0 + g 1 + g 2 := Fin.sum_univ_three g
      _ ≤ ENNReal.ofReal G + ENNReal.ofReal G + ENNReal.ofReal G :=
          add_le_add (add_le_add (hg 0) (hg 1)) (hg 2)
      _ = ENNReal.ofReal (3 * G) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat 3]
          ring
  have hc : (c : ℝ≥0∞) * ∑ j, g j ≤ ENNReal.ofReal ((c : ℝ) * (3 * G)) := by
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul' le_rfl hsum
  have hreal : (3 * (c : ℝ)) ^ θ₂ * A ^ θ₁ * G ^ θ₂ * B =
      A ^ θ₁ * ((c : ℝ) * (3 * G)) ^ θ₂ * B := by
    rw [show (c : ℝ) * (3 * G) = 3 * (c : ℝ) * G by ring, Real.mul_rpow h3c hG]
    ring
  calc a ^ θ₁ * ((c : ℝ≥0∞) * ∑ j, g j) ^ θ₂ * b * m
      ≤ ENNReal.ofReal A ^ θ₁ * ENNReal.ofReal ((c : ℝ) * (3 * G)) ^ θ₂ *
          ENNReal.ofReal B * N :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow ha hθ₁)
          (ENNReal.rpow_le_rpow hc hθ₂)) hb) hm
    _ = ENNReal.ofReal ((3 * (c : ℝ)) ^ θ₂ * A ^ θ₁ * G ^ θ₂ * B) * N := by
        rw [hreal, ENNReal.ofReal_mul (mul_nonneg hA' hG'), ENNReal.ofReal_mul hA',
          ENNReal.ofReal_rpow_of_nonneg hA hθ₁, ENNReal.ofReal_rpow_of_nonneg hcG hθ₂]

/-- Nine terms that are each at most `T` add up to at most `9 T`. -/
private theorem sum_sum_le_nine_mul {F : Fin 3 → Fin 3 → ℝ≥0∞} {T : ℝ≥0∞}
    (h : ∀ k i, F k i ≤ T) : ∑ k, ∑ i, F k i ≤ 9 * T :=
  calc ∑ k, ∑ i, F k i ≤ ∑ _k : Fin 3, ∑ _i : Fin 3, T :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ h k i
    _ = 9 * T := by
        simp only [Fin.sum_univ_three]
        ring

variable {n : ℕ}

local notation "H" => PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))

/-- Each component of the representative of a field of `H¹(ℝⁿ)ⁿ` is square integrable. -/
theorem memLp_representative_apply (w : H) (i : Fin n) :
    MemLp (fun x ↦ representative w x i) 2 volume := by
  have h := Lp.memLp (massCLM w i)
  simp only [domainMeasure, Measure.restrict_univ] at h
  exact h

/-- The `L²` norm of a component of the representative of a field of `H¹(ℝⁿ)ⁿ` is at most the
mass norm of the field: `‖wᵢ‖₂ ≤ ‖w‖₂`. -/
theorem eLpNorm_representative_apply_le_norm_massCLM (w : H) (i : Fin n) :
    eLpNorm (fun x ↦ representative w x i) 2 volume ≤ ENNReal.ofReal ‖massCLM w‖ :=
  -- The left side is `eLpNorm ⇑(massCLM w i) 2 volume` by the definition of `representative`.
  (eLpNorm_coe_derivLp_univ (massCLM w i)).trans_le
    (ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (massCLM w) i))

/-- The `L²` norm of a chosen weak partial derivative of a field of `H¹(ℝⁿ)ⁿ` is at most the
gradient norm of the field: `‖∂ⱼwᵢ‖₂ ≤ ‖∇w‖₂`. -/
theorem eLpNorm_gradientRepresentative_le_norm_gradientCLM (w : H) (i j : Fin n) :
    eLpNorm (fun x ↦ gradientRepresentative w x i j) 2 volume ≤
      ENNReal.ofReal ‖gradientCLM w‖ :=
  -- The left side is `eLpNorm ⇑(gradientCLM w i j) 2 volume` by the definition of
  -- `gradientRepresentative`.
  (eLpNorm_coe_derivLp_univ (gradientCLM w i j)).trans_le (ENNReal.ofReal_le_ofReal
    ((PiLp.norm_apply_le (gradientCLM w i) j).trans (PiLp.norm_apply_le (gradientCLM w) i)))

/-- In every `Lᵖ` seminorm a component of the representative of a field of `H¹(ℝⁿ)ⁿ` is at
most the field: `‖wᵢ‖_p ≤ ‖w‖_p`, because `|wᵢ(x)| ≤ |w(x)|` at every point. Both sides may be
infinite. -/
theorem eLpNorm_representative_apply_le (w : H) (i : Fin n) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ representative w x i) p volume ≤ eLpNorm (representative w) p volume :=
  eLpNorm_mono (memLp_representative_apply w i).aestronglyMeasurable
    fun x ↦ PiLp.norm_apply_le (representative w x) i

local notation "E" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

-- Mathlib's constant `c` of the Sobolev inequality `‖f‖₆ ≤ c ∑ⱼ ‖∂ⱼf‖₂` on `ℝ³`, as a real
-- number.
local notation "c₆" =>
  ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (ℝ^3)) (2 : ℝ) : NNReal) : ℝ)

/-- **One term of the convection form with the third factor in `L^q`.** For `q > 3`, fields
`u`, `v`, `w` of `H¹(ℝ³)³` and indices `k`, `i`,

`∫ |uᵢ ∂ᵢvₖ wₖ| ≤ (3c)^{3/q} ‖u‖₂^{1-3/q} ‖∇u‖₂^{3/q} ‖∇v‖₂ ‖w‖_q`

in `[0, ∞]`, where `c` is Mathlib's constant of the Sobolev inequality `‖f‖₆ ≤ c ∑ⱼ ‖∂ⱼf‖₂` on
`ℝ³` and `‖w‖_q` is the `L^q` seminorm of the representative of `w`, finite or not. This is the
scalar bound `lintegral_enorm_mul_mul_le_of_weakDeriv` for `a = uᵢ`, `b = ∂ᵢvₖ`, `c = wₖ`, with
every component norm bounded by the norm of the field. -/
theorem lintegral_eNorm_convectionTerm_le {q : ℝ} (hq : 3 < q) (u v w : E) (k i : Fin 3) :
    ∫⁻ x, ‖representative u x i * gradientRepresentative v x k i * representative w x k‖ₑ ≤
      ENNReal.ofReal ((3 * c₆) ^ (3 / q) * ‖massCLM u‖ ^ (1 - 3 / q) *
        ‖gradientCLM u‖ ^ (3 / q) * ‖gradientCLM v‖) *
        eLpNorm (representative w) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hθ₁ : 0 < 1 - 3 / q := by
    rw [sub_pos, div_lt_one hq0]
    exact hq
  have hθ₂ : 0 < 3 / q := div_pos (by norm_num) hq0
  exact (lintegral_enorm_mul_mul_le_of_weakDeriv hq (memLp_representative_apply u i)
    (fun j ↦ memLp_gradientRepresentative u i j)
    (fun j ↦ hasWeakDerivativeOn_gradientRepresentative u i j)
    (memLp_gradientRepresentative v k i).aestronglyMeasurable
    (memLp_representative_apply w k).aestronglyMeasurable).trans
    (rpow_mul_rpow_mul_mul_le_ofReal (A := ‖massCLM u‖) (G := ‖gradientCLM u‖)
      (B := ‖gradientCLM v‖) hθ₁.le hθ₂.le (norm_nonneg _) (norm_nonneg _) _
      (eLpNorm_representative_apply_le_norm_massCLM u i)
      (fun j ↦ eLpNorm_gradientRepresentative_le_norm_gradientCLM u i j)
      (eLpNorm_gradientRepresentative_le_norm_gradientCLM v k i)
      (eLpNorm_representative_apply_le w k (ENNReal.ofReal q)))

/-- The convection form of three fields of `H¹(ℝ³)³` is at most the sum of the nine integrals
`∫ |uᵢ ∂ᵢvₖ wₖ|`, in `[0, ∞]`. -/
theorem eNorm_convectionTrilinear_le_sum (u v w : E) :
    ‖convectionTrilinear u v w‖ₑ ≤ ∑ k : Fin 3, ∑ i : Fin 3,
      ∫⁻ x, ‖representative u x i * gradientRepresentative v x k i * representative w x k‖ₑ := by
  have hm (k i : Fin 3) : AEStronglyMeasurable (fun x ↦ representative u x i *
      gradientRepresentative v x k i * representative w x k) volume :=
    ((memLp_representative_apply u i).aestronglyMeasurable.mul
      (memLp_gradientRepresentative v k i).aestronglyMeasurable).mul
      (memLp_representative_apply w k).aestronglyMeasurable
  rw [convectionTrilinear_eq_integral]
  calc _ ≤ ∫⁻ x, ‖∑ k : Fin 3, ∑ i : Fin 3, representative u x i *
        gradientRepresentative v x k i * representative w x k‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∑ k : Fin 3, ∫⁻ x, ‖∑ i : Fin 3, representative u x i *
        gradientRepresentative v x k i * representative w x k‖ₑ :=
        lintegral_eNorm_finsetSum_le Finset.univ fun k _ ↦
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hm k i
    _ ≤ ∑ k : Fin 3, ∑ i : Fin 3, ∫⁻ x, ‖representative u x i *
        gradientRepresentative v x k i * representative w x k‖ₑ :=
        Finset.sum_le_sum fun k _ ↦
          lintegral_eNorm_finsetSum_le Finset.univ fun i _ ↦ hm k i

/-- **The convection form with the third argument in `L^q`, in `[0, ∞]`.** For `q > 3` and
fields `u`, `v`, `w` of `H¹(ℝ³)³`,

`|b(u, v, w)| ≤ 9 (3c)^{3/q} ‖u‖₂^{1-3/q} ‖∇u‖₂^{3/q} ‖∇v‖₂ ‖w‖_q`,

where `‖w‖_q` is the `L^q` seminorm of the representative of `w`. No finiteness is assumed: if
the seminorm is infinite, the right side is infinite or zero, and the bound still holds. The
nine terms of the form are bounded by `lintegral_eNorm_convectionTerm_le`. -/
theorem eNorm_convectionTrilinear_le {q : ℝ} (hq : 3 < q) (u v w : E) :
    ‖convectionTrilinear u v w‖ₑ ≤
      9 * (ENNReal.ofReal ((3 * c₆) ^ (3 / q) * ‖massCLM u‖ ^ (1 - 3 / q) *
        ‖gradientCLM u‖ ^ (3 / q) * ‖gradientCLM v‖) *
          eLpNorm (representative w) (ENNReal.ofReal q) volume) :=
  (eNorm_convectionTrilinear_le_sum u v w).trans
    (sum_sum_le_nine_mul fun k i ↦ lintegral_eNorm_convectionTerm_le hq u v w k i)

/-- **The convection form with the third argument in `L^q`, `q > 3`.** For fields `u`, `v`, `w`
of `H¹(ℝ³)³` such that the representative of `w` has a finite `L^q` seminorm `‖w‖_q`,

`|b(u, v, w)| ≤ 9 (3c)^{3/q} ‖u‖₂^{1-3/q} ‖∇u‖₂^{3/q} ‖∇v‖₂ ‖w‖_q`,

where `c` is Mathlib's constant of the Sobolev inequality `‖f‖₆ ≤ c ∑ⱼ ‖∂ⱼf‖₂` on `ℝ³`. With
`w` a strong solution in `L^q` and `u = v` the difference of two solutions, this is the bound
`C ‖w‖_q ‖u‖₂^{1-3/q} ‖∇u‖₂^{1+3/q}` of the uniqueness theorem of Prodi and Serrin. The proof
is Hölder's inequality with the exponents `2q/(q-2)`, `2`, `q` and the inequality of Gagliardo
and Nirenberg, for each of the nine terms. -/
theorem abs_convectionTrilinear_le_eLpNorm {q : ℝ} (hq : 3 < q) (u v w : E)
    (hw : eLpNorm (representative w) (ENNReal.ofReal q) volume ≠ ∞) :
    |convectionTrilinear u v w| ≤ 9 * (3 * c₆) ^ (3 / q) * ‖massCLM u‖ ^ (1 - 3 / q) *
      ‖gradientCLM u‖ ^ (3 / q) * ‖gradientCLM v‖ *
      (eLpNorm (representative w) (ENNReal.ofReal q) volume).toReal := by
  have hK : 0 ≤ (3 * c₆) ^ (3 / q) * ‖massCLM u‖ ^ (1 - 3 / q) * ‖gradientCLM u‖ ^ (3 / q) *
      ‖gradientCLM v‖ := by positivity
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top : (9 : ℝ≥0∞) ≠ ∞)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw))
    (eNorm_convectionTrilinear_le hq u v w)
  -- The rewrites turn `h` into `|b(u, v, w)| ≤ 9 * (K * ‖w‖_q)`, with `K` the product in `hK`.
  rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_ofNat 9,
    ENNReal.toReal_ofReal_mul _ _ hK] at h
  exact h.trans (le_of_eq (by ring))

/-- **The convection form with the third argument in `L^q`, with some constant.** For every
`q > 3` there is a constant `C ≥ 0` such that for all fields `u`, `v`, `w` of `H¹(ℝ³)³` with a
finite `L^q` seminorm `‖w‖_q` of the representative of `w`,

`|b(u, v, w)| ≤ C ‖u‖₂^{1-3/q} ‖∇u‖₂^{3/q} ‖∇v‖₂ ‖w‖_q`.

The constant of the proof is `C = 9 (3c)^{3/q}` (`abs_convectionTrilinear_le_eLpNorm`). It
depends only on `q`. -/
theorem exists_abs_convectionTrilinear_le_eLpNorm {q : ℝ} (hq : 3 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v w : E,
      eLpNorm (representative w) (ENNReal.ofReal q) volume ≠ ∞ →
      |convectionTrilinear u v w| ≤ C * ‖massCLM u‖ ^ (1 - 3 / q) * ‖gradientCLM u‖ ^ (3 / q) *
        ‖gradientCLM v‖ * (eLpNorm (representative w) (ENNReal.ofReal q) volume).toReal :=
  ⟨9 * (3 * c₆) ^ (3 / q), by positivity,
    fun u v w hw ↦ abs_convectionTrilinear_le_eLpNorm hq u v w hw⟩

/-- **The convection form against a field of `L^q(ℝ³; ℝ³)`.** For every `q > 3` there is a
constant `C ≥ 0` such that for all fields `u`, `v`, `w` of `H¹(ℝ³)³` and every `ξ` in
`L^q(ℝ³; ℝ³)` that is almost everywhere equal to the representative of `w`,

`|b(u, v, w)| ≤ C ‖ξ‖ ‖u‖₂^{1-3/q} ‖∇u‖₂^{3/q} ‖∇v‖₂`.

The constant of the proof is `C = 9 (3c)^{3/q}`. This is
`exists_abs_convectionTrilinear_le_eLpNorm`, since the norm of `ξ` is the `L^q` seminorm of
the representative of `w`. -/
theorem exists_abs_convectionTrilinear_le_norm_Lp {q : ℝ} (hq : 3 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v w : E) (ξ : Lp (ℝ^3) (ENNReal.ofReal q) (volume : Measure (ℝ^3))),
      representative w =ᵐ[volume] ξ →
      |convectionTrilinear u v w| ≤ C * ‖ξ‖ * ‖massCLM u‖ ^ (1 - 3 / q) *
        ‖gradientCLM u‖ ^ (3 / q) * ‖gradientCLM v‖ := by
  obtain ⟨C, hC, h⟩ := exists_abs_convectionTrilinear_le_eLpNorm hq
  refine ⟨C, hC, fun u v w ξ hξ ↦ ?_⟩
  have he : eLpNorm (representative w) (ENNReal.ofReal q) volume =
      eLpNorm (ξ : ℝ^3 → ℝ^3) (ENNReal.ofReal q) volume := eLpNorm_congr_ae hξ
  have hw : eLpNorm (representative w) (ENNReal.ofReal q) volume ≠ ∞ := by
    rw [he]
    exact Lp.eLpNorm_ne_top ξ
  have h' := h u v w hw
  rw [he] at h'
  -- `Lp.norm_def` rewrites `‖ξ‖` only: the other norms are not norms of `Lp` classes.
  rw [Lp.norm_def]
  exact h'.trans (le_of_eq (by ring))

end NavierStokes.Stationary

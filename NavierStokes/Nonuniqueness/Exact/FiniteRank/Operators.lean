/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.FiniteRank.Lemmas
public import NavierStokes.Nonuniqueness.Exact.Framework.ExactSolution
public import PDE.Analysis.Operator.FiniteRankNorms

/-!
# The operators of Section 4.2 of Hou, Wang and Yang: `L₂`, `L_ap`, `G` and `P_v̄`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.1 (p. 30) and
Section 4.2 (pp. 30-31):

> `P_v̄ f := f - ⟨f, v̄⟩ v̄` (4.8). Since `v̄` is divergence-free, it follows that `P_v̄` commutes
> with the Leray projection operator `Π`.
>
> For a general compact operator in the form of (4.4) and (4.9) as `L₂ = -P(U · Q)` (4.11),
> where `Q` is compactly supported and positive semidefinite, and `P` denotes a projection on
> `L²` that equals the Leray projection `Π` for the case of `U` and `P_v̄ Π` for the case of `v`.
> Notice that `L` maps the image of the projection operator to itself: for any `f = P f`, we
> have `P L f = L f`. […] For each `j ≤ m`, we […] solve for `φ̄ⱼ` as `L φ̄ⱼ = P Q ψ̄ⱼ + rⱼ`,
> `P φ̄ⱼ = φ̄ⱼ` (4.13), […] we define the final finite-rank approximation as
> `L_ap f := -∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω P(Q ψ̄ⱼ + rⱼ)` (4.14), with the finite-rank map `G`, satisfying
> `L G = -L_ap`, given by `G f = ∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω φ̄ⱼ`.

## Motivation

Lemma 3 bounds `⟨(L₂ - L_ap) f, f⟩`. Which operators are these on `L²`, for both projections of
the paper, and why is the pairing the three-term expression that the lemma estimates?

## The idea

On a real Hilbert space take an orthogonal projection `P` (symmetric and idempotent), a
symmetric operator `Q` (multiplication by the matrix `Q`, zero outside `Ω`), the fields `ψ̄ⱼ`
and the residuals `rⱼ`. Then `L₂ = -P Q`, and `L_ap` is the finite-rank operator
`f ↦ -∑ⱼ ⟪λ̄ⱼ⁻¹ Q ψ̄ⱼ, f⟫ P(Q ψ̄ⱼ + rⱼ)`. For `P f = f`, moving `P` to the other side of the inner
product gives `-⟨(L₂ - L_ap) f, f⟩ = ⟨Q f, f⟩ - ∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩² - ∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩ ⟨rⱼ, f⟩`,
which is `I₁ + I₂ + I₃` of Appendix B. Any linear `L` with `L φ̄ⱼ = P(Q ψ̄ⱼ + rⱼ)` satisfies
`L G = -L_ap` by linearity; no inverse of `L` is involved.

`P_v̄ = 1 - ⟪v̄, ·⟫ v̄` is an orthogonal projection when `‖v̄‖ = 1`. If `Π` is an orthogonal
projection with `Π v̄ = v̄`, the two commute and `P_v̄ Π` is an orthogonal projection again.

## Main results

All statements hold for every real Hilbert space and all data (scope: all).

* `Pv`, `Pv_apply`, `Pv_idempotent`, `Pv_symmetric`, `inner_Pv_self`, `Pv_comm`,
  `Pv_comp_idempotent`, `Pv_comp_symmetric`: (4.8) and the projection `P_v̄ Π`.
* `L₂`, `Lap`, `G`: (4.11), (4.14) and the finite-rank map.
* `apply_L₂_eq`, `apply_Lap_eq`: `P L f = L f` for both operators.
* `L_comp_G`: `L G = -L_ap` from (4.13); this is (4.25) and (4.47).
* `neg_inner_L₂_sub_Lap`: `-⟨(L₂ - L_ap) f, f⟩ = I₁ + I₂ + I₃` for `P f = f` (p. 73).
* `abs_inner_L₂_sub_Lap_le`: Lemma 3 as printed, `|⟨(L₂ - L_ap) f, f⟩| ≤ M₁ ‖∇f‖² + M₂ ‖f‖²`.
* `Lap_eq_framework`: `L_ap` is the `L_ap` of Section 3.2.1 (`Framework.Lap`).

## Readings

* "A projection on `L²`" is an orthogonal projection: symmetric and idempotent. Both `Π` and
  `P_v̄ Π` are.
* In `abs_inner_L₂_sub_Lap_le` the Hilbert space is `L²(ℝ³)³`, and the field `g` of the setting of
  Lemma 3 is the restriction of `f` to `Ω`; the hypotheses `hQ` and `hmode` say that the forms
  of the setting compute `⟨Q f, f⟩` and `⟨Q ψ̄ⱼ, f⟩`.
* `Θ_r` is the supremum of `|∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩ ⟨rⱼ, f⟩|` over `‖f‖ = 1`, `P f = f`. The
  hypothesis `hΘ` is the bound by `Θ_r ‖f‖²` for the field at hand, (B.5).

## Relations

`Lap` and `G` are `PDE.Analysis.Operator.finiteRank`, so the bounds of Remark 8 apply to them.
`abs_inner_L₂_sub_Lap_le` is `Setting.abs_capture_sub_residual_le` after `neg_inner_L₂_sub_Lap`.
`Lap_eq_framework` relates (4.14) to (3.11) of `Framework/ExactSolution.lean`.

## What stays open

The concrete operators: the Leray projection on `L²(ℝ³)³`, multiplication by the November `Q`,
and the fields `ψ̄ⱼ`, `φ̄ⱼ`, `rⱼ` of both families.
-/

@[expose] public noncomputable section

open scoped RealInnerProductSpace
open InnerProductSpace (rankOne)
open PDE.Analysis.Operator

namespace NavierStokes.Nonuniqueness.Exact.FiniteRank

set_option linter.missingDocs true

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-! ### The projection `P_v̄` -/

/-- **(4.8)**: `P_v̄ f := f - ⟨f, v̄⟩ v̄`. -/
def Pv (v : 𝓗) : 𝓗 →L[ℝ] 𝓗 := ContinuousLinearMap.id ℝ 𝓗 - rankOne ℝ v v

/-- `P_v̄ f = f - ⟨v̄, f⟩ v̄`. -/
theorem Pv_apply (v f : 𝓗) : Pv v f = f - ⟪v, f⟫ • v := by
  simp [Pv]

/-- `P_v̄ f` is orthogonal to `v̄` when `‖v̄‖ = 1`. -/
theorem inner_Pv_self {v : 𝓗} (hv : ‖v‖ = 1) (f : 𝓗) : ⟪v, Pv v f⟫ = 0 := by
  rw [Pv_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]
  ring

/-- `P_v̄` is idempotent when `‖v̄‖ = 1`. -/
theorem Pv_idempotent {v : 𝓗} (hv : ‖v‖ = 1) (f : 𝓗) : Pv v (Pv v f) = Pv v f := by
  rw [Pv_apply v (Pv v f), inner_Pv_self hv, zero_smul, sub_zero]

/-- `P_v̄` is symmetric. -/
theorem Pv_symmetric (v f g : 𝓗) : ⟪Pv v f, g⟫ = ⟪f, Pv v g⟫ := by
  rw [Pv_apply, Pv_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_comm f v]
  simp [mul_comm]

/-- **"`P_v̄` commutes with the Leray projection operator `Π`"** (p. 30): for a symmetric `Π`
with `Π v̄ = v̄`, which is what "`v̄` is divergence-free" gives. -/
theorem Pv_comm {v : 𝓗} (leray : 𝓗 →L[ℝ] 𝓗) (hsymm : ∀ f g, ⟪leray f, g⟫ = ⟪f, leray g⟫)
    (hv : leray v = v) (f : 𝓗) : Pv v (leray f) = leray (Pv v f) := by
  rw [Pv_apply, Pv_apply, map_sub, map_smul, hv, ← hsymm, hv]

/-- `P_v̄ Π` is idempotent: the projection `P` of (4.11) for the eigenpair. -/
theorem Pv_comp_idempotent {v : 𝓗} (hv : ‖v‖ = 1) (leray : 𝓗 →L[ℝ] 𝓗)
    (hsymm : ∀ f g, ⟪leray f, g⟫ = ⟪f, leray g⟫) (hidem : ∀ f, leray (leray f) = leray f)
    (hlv : leray v = v) (f : 𝓗) :
    Pv v (leray (Pv v (leray f))) = Pv v (leray f) := by
  rw [← Pv_comm leray hsymm hlv, hidem, Pv_idempotent hv]

/-- `P_v̄ Π` is symmetric. -/
theorem Pv_comp_symmetric {v : 𝓗} (leray : 𝓗 →L[ℝ] 𝓗)
    (hsymm : ∀ f g, ⟪leray f, g⟫ = ⟪f, leray g⟫) (hv : leray v = v) (f g : 𝓗) :
    ⟪Pv v (leray f), g⟫ = ⟪f, Pv v (leray g)⟫ := by
  rw [Pv_symmetric, hsymm, Pv_comm leray hsymm hv]

/-! ### The operators `L₂`, `L_ap` and `G` -/

variable {m : ℕ}

/-- **(4.11)**: `L₂ = -P(Q ·)`, for a projection `P` and the multiplication `Q`. -/
def L₂ (P Q : 𝓗 →L[ℝ] 𝓗) : 𝓗 →L[ℝ] 𝓗 := -(P.comp Q)

/-- The coordinate fields `λ̄ⱼ⁻¹ Q ψ̄ⱼ` of the finite-rank maps: `⟪λ̄ⱼ⁻¹ Q ψ̄ⱼ, f⟫` is the
coefficient `λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω`. -/
def coordinate (Q : 𝓗 →L[ℝ] 𝓗) (ψ : Fin m → 𝓗) (lam : Fin m → ℝ) (j : Fin m) : 𝓗 :=
  (lam j)⁻¹ • Q (ψ j)

/-- **(4.14)**: `L_ap f := -∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω P(Q ψ̄ⱼ + rⱼ)`. With `P = Π` and the fields of the
profile it is (4.22); with `P = P_v̄ Π` and those of the eigenpair it is (4.45). -/
def Lap (P Q : 𝓗 →L[ℝ] 𝓗) (ψ : Fin m → 𝓗) (lam : Fin m → ℝ) (r : Fin m → 𝓗) : 𝓗 →L[ℝ] 𝓗 :=
  -finiteRank (coordinate Q ψ lam) fun j ↦ P (Q (ψ j) + r j)

/-- **The finite-rank map `G f = ∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω φ̄ⱼ`** (p. 31), into any space that holds the
`φ̄ⱼ`. It is `G^U` of (4.26) and `G^v` of (4.46). -/
def G {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (Q : 𝓗 →L[ℝ] 𝓗)
    (ψ : Fin m → 𝓗) (lam : Fin m → ℝ) (φ : Fin m → Y) : 𝓗 →L[ℝ] Y :=
  finiteRank (coordinate Q ψ lam) φ

/-- `L_ap f = -∑ⱼ λ̄ⱼ⁻¹ ⟪Q ψ̄ⱼ, f⟫ P(Q ψ̄ⱼ + rⱼ)`. -/
theorem Lap_apply (P Q : 𝓗 →L[ℝ] 𝓗) (ψ : Fin m → 𝓗) (lam : Fin m → ℝ) (r : Fin m → 𝓗)
    (f : 𝓗) :
    Lap P Q ψ lam r f = -∑ j, ((lam j)⁻¹ * ⟪Q (ψ j), f⟫) • P (Q (ψ j) + r j) := by
  simp [Lap, finiteRank_apply, coordinate, inner_smul_left]

/-- `G f = ∑ⱼ λ̄ⱼ⁻¹ ⟪Q ψ̄ⱼ, f⟫ φ̄ⱼ`. -/
theorem G_apply {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (Q : 𝓗 →L[ℝ] 𝓗)
    (ψ : Fin m → 𝓗) (lam : Fin m → ℝ) (φ : Fin m → Y) (f : 𝓗) :
    G Q ψ lam φ f = ∑ j, ((lam j)⁻¹ * ⟪Q (ψ j), f⟫) • φ j := by
  simp [G, finiteRank_apply, coordinate, inner_smul_left]

/-- **"`P L f = L f`"** for `L₂` (p. 30): `L₂` maps into the image of the projection. -/
theorem apply_L₂_eq (P Q : 𝓗 →L[ℝ] 𝓗) (hPP : ∀ f, P (P f) = P f) (f : 𝓗) :
    P (L₂ P Q f) = L₂ P Q f := by
  simp [L₂, hPP]

/-- **"`P L f = L f`"** for `L_ap`: `L_ap` maps into the image of the projection. -/
theorem apply_Lap_eq (P Q : 𝓗 →L[ℝ] 𝓗) (hPP : ∀ f, P (P f) = P f) (ψ : Fin m → 𝓗)
    (lam : Fin m → ℝ) (r : Fin m → 𝓗) (f : 𝓗) : P (Lap P Q ψ lam r f) = Lap P Q ψ lam r f := by
  simp [Lap_apply, map_sum, hPP]

/-- **`L G = -L_ap`** (p. 31; (4.25) for the profile, (4.47) for the eigenpair). If a linear
map `L` satisfies `L φ̄ⱼ = P Q ψ̄ⱼ + rⱼ` with `P rⱼ = rⱼ` (4.13), then `L (G f) = -L_ap f` for
every `f`. "This follows directly from the finite sum and the prescribed residual identities;
no inverse of the full operator `L` is assumed" (p. 34). -/
theorem L_comp_G {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (P Q : 𝓗 →L[ℝ] 𝓗) (ψ : Fin m → 𝓗) (lam : Fin m → ℝ) (r : Fin m → 𝓗) (φ : Fin m → Y)
    (L : Y →ₗ[ℝ] 𝓗) (hr : ∀ j, P (r j) = r j) (h413 : ∀ j, L (φ j) = P (Q (ψ j)) + r j)
    (f : 𝓗) : L (G Q ψ lam φ f) = -Lap P Q ψ lam r f := by
  rw [G_apply, Lap_apply, map_sum, neg_neg]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, h413 j, map_add, hr j]

/-- **`-⟨(L₂ - L_ap) f, f⟩ = I₁ + I₂ + I₃`** (p. 73). For an orthogonal projection `P` and
`P f = f`,

`-⟨(L₂ - L_ap) f, f⟩ = ⟨Q f, f⟩ - ∑ⱼ λ̄ⱼ⁻¹ ⟨Q ψ̄ⱼ, f⟩² - ∑ⱼ λ̄ⱼ⁻¹ ⟨Q ψ̄ⱼ, f⟩ ⟨rⱼ, f⟩`.

The first two terms are `I₁ + I₂` (after the `Q`-orthogonal splitting of `f`) and the last is
`I₃`. -/
theorem neg_inner_L₂_sub_Lap (P Q : 𝓗 →L[ℝ] 𝓗) (hPsymm : ∀ f g, ⟪P f, g⟫ = ⟪f, P g⟫)
    (ψ : Fin m → 𝓗) (lam : Fin m → ℝ) (r : Fin m → 𝓗) {f : 𝓗} (hf : P f = f) :
    -⟪(L₂ P Q - Lap P Q ψ lam r) f, f⟫ =
      ⟪Q f, f⟫ - ∑ j, ⟪Q (ψ j), f⟫ ^ 2 / lam j - ∑ j, ⟪Q (ψ j), f⟫ * ⟪r j, f⟫ / lam j := by
  have h₂ : ⟪L₂ P Q f, f⟫ = -⟪Q f, f⟫ := by
    simp only [L₂, neg_apply, ContinuousLinearMap.comp_apply, inner_neg_left]
    rw [hPsymm, hf]
  have hap : ⟪Lap P Q ψ lam r f, f⟫ =
      -(∑ j, ⟪Q (ψ j), f⟫ ^ 2 / lam j + ∑ j, ⟪Q (ψ j), f⟫ * ⟪r j, f⟫ / lam j) := by
    rw [Lap_apply, inner_neg_left, sum_inner, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, hPsymm, hf, inner_add_left]
    simp only [conj_trivial]
    ring
  rw [sub_apply, inner_sub_left, h₂, hap]
  ring

/-! ### Lemma 3 with the operators -/

/-- **Lemma 3 (Finite-rank approximation), as printed** (p. 33): for `L_ap` defined by (4.14)
and `L₂` defined by (4.11), for any `f` such that `P f = f`,

`|⟨(L₂ - L_ap) f, f⟩| ≤ M₁ ‖∇f‖²_{L²(ℝ³)} + M₂ ‖f‖²_{L²(ℝ³)}`,

with `M₁ = K₅ + K₆ / (1 - ε₄)²` and `M₂ = η₂ M₁ + ε₃ ‖λ_max(Q)‖_{L^∞} + Θ_r` (4.20). The field
`g` is the restriction of `f` to `Ω` in the setting of Section 4.2.1, `gradSq` is
`‖∇f‖²_{L²(ℝ³)}`, and the norm of the Hilbert space is `‖f‖_{L²(ℝ³)}`. -/
theorem abs_inner_L₂_sub_Lap_le {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {N : ℕ} (S : Setting X N m) (hG : S.gramDefect < 1) (hε₄ : S.ε₄ < 1) (hη₂ : 0 ≤ S.η₂)
    {K₅ K₆ Θr : ℝ} (hK₅ : S.IsApproximationRate K₅) (hK₆ : S.IsK6 K₆) (hK₅0 : 0 ≤ K₅)
    (hK₆0 : 0 ≤ K₆) (P Q : 𝓗 →L[ℝ] 𝓗) (hPsymm : ∀ f g, ⟪P f, g⟫ = ⟪f, P g⟫) (ψ : Fin m → 𝓗)
    (r : Fin m → 𝓗) {f : 𝓗} (hf : P f = f) (g : X) {gradSq : ℝ} (hQ : S.Q g g = ⟪Q f, f⟫)
    (hmode : ∀ j, S.Q g (S.mode j) = ⟪Q (ψ j), f⟫) (hgrad : S.dirichlet g g ≤ gradSq)
    (hmass : S.mass g g ≤ ‖f‖ ^ 2)
    (hΘ : |∑ j, ⟪Q (ψ j), f⟫ * ⟪r j, f⟫ / S.eigenvalue j| ≤ Θr * ‖f‖ ^ 2) :
    |⟪(L₂ P Q - Lap P Q ψ S.eigenvalue r) f, f⟫| ≤
      M1 K₅ K₆ S.ε₄ * gradSq + M2 S.η₂ (M1 K₅ K₆ S.ε₄) S.ε₃ S.lamQ Θr * ‖f‖ ^ 2 := by
  have h := S.abs_capture_sub_residual_le hG hε₄ hη₂ hK₅ hK₆ hK₅0 hK₆0 g
      (fun j ↦ ⟪r j, f⟫) hgrad hmass
    (by simpa only [hmode] using hΘ)
  rw [← abs_neg, neg_inner_L₂_sub_Lap P Q hPsymm ψ S.eigenvalue r hf]
  simpa only [hQ, hmode] using h

/-! ### The relation with Section 3 -/

/-- The coordinate functionals `sⱼ(f) = λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω` of Section 3.2.1 for the finite-rank
approximation of Section 4.2, as a map into the Euclidean space of coefficients. -/
def coordinates (Q : 𝓗 →L[ℝ] 𝓗) (ψ : Fin m → 𝓗) (lam : Fin m → ℝ) :
    𝓗 →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ innerSL ℝ (coordinate Q ψ lam j))

/-- The `j`-th coordinate is `λ̄ⱼ⁻¹ ⟪Q ψ̄ⱼ, f⟫`. -/
theorem coordinates_apply (Q : 𝓗 →L[ℝ] 𝓗) (ψ : Fin m → 𝓗) (lam : Fin m → ℝ) (f : 𝓗)
    (j : Fin m) : coordinates Q ψ lam f j = (lam j)⁻¹ * ⟪Q (ψ j), f⟫ := by
  simp [coordinates, coordinate]

/-- **(4.14) is the `L_ap` of Section 3.2.1.** With the coordinate functionals
`sⱼ(f) = λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω`, the fields `ψ̄ⱼ` and the residuals `P rⱼ`, the operator
`∑ⱼ sⱼ(f) (L₂ ψ̄ⱼ - P rⱼ)` of (3.11) (`Framework.Lap`) is `L_ap`. -/
theorem Lap_eq_framework (P Q : 𝓗 →L[ℝ] 𝓗) (ψ : Fin m → 𝓗) (lam : Fin m → ℝ)
    (r : Fin m → 𝓗) :
    Lap P Q ψ lam r = Framework.Lap (L₂ P Q) (coordinates Q ψ lam) ψ fun j ↦ P (r j) := by
  ext f
  rw [Lap_apply, Framework.Lap_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordinates_apply, map_add]
  simp only [L₂, neg_apply, ContinuousLinearMap.comp_apply, smul_sub, smul_neg, smul_add]
  abel

end NavierStokes.Nonuniqueness.Exact.FiniteRank

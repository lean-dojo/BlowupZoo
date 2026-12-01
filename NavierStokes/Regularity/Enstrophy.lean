/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Regularity.Ladyzhenskaya
import NavierStokes.Regularity.Scalar
import Questions.NavierStokes

/-!
# The balance of the Dirichlet energy, an inequality for it, and the second level

## Motivation

How does the Dirichlet energy `Y = ∑ᵢ ∫ ‖∂ᵢu‖²` of a smooth solution of the forced Navier–Stokes
equations change in time, and how fast can it grow? The module answers this for every smooth
solution on a time slab whose velocity slices are supported in one compact set, and it does the
same for `Z = ∫ ‖Δu‖²`. The two balances ask for a continuous force slice (for `Z`: a `C¹` force
slice). The two inequalities ask also for `ν > 0` and for a force slice in `L²(ℝ³)` (for `Z`: for
first spatial derivatives of the force in `L²(ℝ³)`). No datum, no smallness and no
blowup is assumed. The results that use them answer question `force` (Hou's second question;
thought experiment `force-size`): the necessary bounds for the force of every flow of Theorem 1.1
in `NavierStokes.Regularity.ForceBound`. The lower bound for the growth of `Y` there answers a
part of question `zoom` (Hou's fifth question).

## The idea

Differentiate `Y` in time and insert the equation `∂ₜu = ν Δu - (u · ∇)u - ∇p + f`. The viscous
term gives `-2ν Z`. The pressure term vanishes because `u` is divergence free. The advection
term and the force remain: `Y' = -2ν Z + 2 ∫ ⟪Δu, (u · ∇)u - f⟫`. Twice the pairing with the
force is at most `(ν/2) Z + (2/ν) ‖f‖₂²` by Young's inequality. The pairing with the advection
term is at most `‖Δu‖₂ ‖(u · ∇)u‖₂`, and Ladyzhenskaya's inequality with constant one
(`NavierStokes.Regularity.Ladyzhenskaya`) bounds `‖(u · ∇)u‖₂⁸` by `E Y⁴ Z³ / 27`, with
`E = ∫ ‖u‖²`. So the eighth power of the pairing is at most `Z⁷ E Y⁴ / 27`, and the weighted
inequality of arithmetic and geometric means bounds twice the pairing by `(ν/2) Z` plus a
multiple of `ν⁻⁷ E Y⁴`. The viscous term absorbs the two terms `(ν/2) Z`. The result is quartic
in `Y` and carries the energy `E`.

The second level repeats this for `Z`. The viscous term is `-2ν ∑ᵢ ∫ ‖∂ᵢΔu‖²`. The first
derivatives of the advection term are bounded by `E`, `Y`, `Z` and the third derivatives of `u`,
and the viscous term absorbs the third derivatives. What remains is `Z` times a coefficient that
depends on `Z`, `Y` and `E`.

The first inequality is a variant of the classical enstrophy inequality. The classical one
(Leray's argument for the unforced equations, with a force term added) is
`Y' + ν Z ≤ C ν⁻³ Y³ + (2/ν) ‖f‖₂²`, cubic in `Y`, from the Sobolev inequality `‖u‖₆ ≤ C ‖∇u‖₂`.
The one here is quartic in `Y` and carries the energy `E`; it comes from the `L⁴` inequality.

## Main results

In this list "on a slab" means: `u` and `p` are smooth on `[a, b] × ℝ³`, the slices of `u` at the
times of `[a, b]` are supported in one compact set, and at the interior time `a < t < b`
considered `u` is divergence free and `(u, p)` solves the Navier–Stokes equations at viscosity
`ν` with the force `f`. Here `E = ∫ ‖u‖²`, `Y = ∑ᵢ ∫ ‖∂ᵢu‖²` (`dissipation u`) and `Z = ∫ ‖Δu‖²`
(`palinstrophy u`).

* **all** `NavierStokesR3.Regularity.hasDerivAt_dissipation_navierStokes`: the balance of the
  Dirichlet energy (the enstrophy balance). On a slab, for every real `ν` and a continuous force
  slice: `Y' = -2ν Z + 2 ∫ ⟪Δu, (u · ∇)u - f⟫`.
* **all** `NavierStokesR3.Regularity.exists_deriv_dissipation_le`: the quartic inequality. On a
  slab, for `ν > 0` and a continuous force slice in `L²(ℝ³)`:
  `Y' + ν Z ≤ (7⁷ / (2⁹ 3³)) ν⁻⁷ E Y⁴ + (2/ν) ‖f‖₂²`.
* **all** `NavierStokesR3.Regularity.hasDerivAt_palinstrophy_navierStokes`: the second balance.
  On a slab, for every real `ν` and a force slice that is `C¹` in space:
  `Z' = -2ν ∑ᵢ ∫ ‖∂ᵢΔu‖² + 2 ∑ᵢ ∫ ⟪∂ᵢΔu, ∂ᵢ((u · ∇)u) - ∂ᵢf⟫`.
* **all** `NavierStokesR3.Regularity.exists_deriv_palinstrophy_le`: the second inequality. On a
  slab, for `ν > 0` and a force slice that is `C¹` in space with first spatial derivatives in
  `L²(ℝ³)`: `Z' ≤ ((2/ν) Z + (6/ν) Y + 243 ν⁻⁷ E Y³) Z + (2/ν) ∑ᵢ ∫ ‖∂ᵢf‖²`.

## Relations

* `hasDerivAt_dissipation_navierStokes` is a corollary of `hasDerivAt_dissipation` and
  `integral_inner_lapField_pressureGradient` of `NavierStokes.Regularity.Calculus`. It is the
  analogue, for the Dirichlet energy, of the energy balance
  `NavierStokesR3.CompactEnergy.hasDerivAt_energy_balance_viscosity` of the older library.
* `exists_deriv_dissipation_le` uses `hasDerivAt_dissipation_navierStokes`,
  `advection_l2_pow_four_le` of `NavierStokes.Regularity.Ladyzhenskaya` and
  `abs_le_of_pow_eight_le` of `NavierStokes.Regularity.Scalar`.
* `hasDerivAt_palinstrophy_navierStokes` is a corollary of `hasDerivAt_palinstrophy` and
  `sum_integral_inner_partialField_lapField_pressureGradient` of
  `NavierStokes.Regularity.Calculus`.
* `exists_deriv_palinstrophy_le` uses `hasDerivAt_palinstrophy_navierStokes`,
  `exists_partialDeriv_advection_l2_le` of `NavierStokes.Regularity.Ladyzhenskaya` and
  `le_of_pow_four_le` of `NavierStokes.Regularity.Scalar`.
* `NavierStokes.Regularity.ForceBound` uses the two inequalities for smooth flows from rest
  (`RestFlow.deriv_dissipation_le`, `RestFlow.deriv_palinstrophy_le`). The first gives
  `RestFlow.dissipation_le_of_small` and `candidate_dissipation_rate`; both give
  `exists_norm_le_of_dissipation_le`.

## What stays open

* The classical cubic enstrophy inequality `Y' + ν Z ≤ C ν⁻³ Y³ + (2/ν) ‖f‖₂²` is not proved here.
* The constants are explicit, because the nonlinear terms are bounded with Ladyzhenskaya's
  inequality with constant one. They are not optimal.
* The statements are for smooth solutions with velocity slices supported in one compact set, at
  an interior time of the slab. Weak solutions and solutions with decay only are not treated.
* No bound for `Y` or `Z` follows from this module alone. The inequalities are integrated in
  `NavierStokes.Regularity.ForceBound`.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934),
  193–248. Leray's differential inequality for `∫ ‖∇u‖²` is cubic; the inequality of this
  module is the quartic variant with the energy.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff InnerProductSpace

namespace NavierStokesR3.Regularity

open ProblemStatement CompactEnergy H3Compact
open NavierStokes.ProblemStatement
  (temporalDerivative advection spatialDerivative spatialDivergence spatialLaplacian
    pressureGradient)
open NavierStokes.PeriodicUniqueness (slab)

variable {ν a b t : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}

/-- Young's inequality under the integral: `2 ∫ ⟪v, g⟫ ≤ (c/2) ∫ ‖v‖² + (2/c) ∫ ‖g‖²` for a
continuous compactly supported `v`, a continuous square-integrable `g` and `c > 0`. -/
private theorem two_mul_integral_inner_le {v g : ℝ^3 → ℝ^3} {c : ℝ} (hc : 0 < c)
    (hv : Continuous v) (hg : Continuous g) (hcv : HasCompactSupport v)
    (hgi : Integrable (fun x ↦ ‖g x‖ ^ 2)) :
    2 * ∫ x, ⟪v x, g x⟫_ℝ ≤ c / 2 * (∫ x, ‖v x‖ ^ 2) + 2 / c * ∫ x, ‖g x‖ ^ 2 := by
  have hvi : Integrable (fun x ↦ ‖v x‖ ^ 2) := integrable_norm_sq hv hcv
  have hip : Integrable (fun x ↦ ⟪v x, g x⟫_ℝ) := integrable_inner_left hv hg hcv
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hvi.const_mul _) (hgi.const_mul _)]
  apply integral_mono (hip.const_mul 2) ((hvi.const_mul _).add (hgi.const_mul _))
  intro x
  have hcs : ⟪v x, g x⟫_ℝ ≤ ‖v x‖ * ‖g x‖ := real_inner_le_norm _ _
  have hsq : 0 ≤ (c * ‖v x‖ - 2 * ‖g x‖) ^ 2 := sq_nonneg _
  have hkey : 2 * (‖v x‖ * ‖g x‖) ≤ c / 2 * ‖v x‖ ^ 2 + 2 / c * ‖g x‖ ^ 2 := by
    have h2 : c / 2 * ‖v x‖ ^ 2 + 2 / c * ‖g x‖ ^ 2 - 2 * (‖v x‖ * ‖g x‖) =
        (c * ‖v x‖ - 2 * ‖g x‖) ^ 2 / (2 * c) := by
      field_simp
      ring
    have h3 : 0 ≤ (c * ‖v x‖ - 2 * ‖g x‖) ^ 2 / (2 * c) := by positivity
    linarith
  dsimp only [Pi.add_apply]
  linarith

/-- **The enstrophy balance.** For a smooth solution of the forced Navier–Stokes equations on a
slab with velocity slices supported in a fixed compact set and a continuous force slice at the
interior time considered, where incompressibility and the equation hold:
`d/dt ∑ᵢ ∫ ‖∂ᵢu‖² = -2ν ∫ ‖Δu‖² + 2 ∫ ⟪Δu, (u · ∇)u - f⟫`. The viscosity `ν` is any real number.

Why it matters: it is the identity behind the inequality `exists_deriv_dissipation_le`, and it
shows which terms can make the Dirichlet energy grow: the advection term and the force.
Proof idea: `hasDerivAt_dissipation` with `∂ₜu = ν Δu - ((u · ∇)u - f) - ∇p` from the equation.
The pressure term vanishes by `integral_inner_lapField_pressureGradient`. -/
@[answers force : all]
theorem hasDerivAt_dissipation_navierStokes (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (hp : ContDiffOn ℝ ∞ p (slab a b))
    (hf : Continuous (fun x : ℝ^3 ↦ f (t, x)))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K) (ht : t ∈ Ioo a b)
    (hdiv : ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ x, navierStokesResidual ν u p t x = f (t, x)) :
    HasDerivAt (dissipation u)
      (-2 * ν * palinstrophy u t +
        2 * ∫ x, ⟪lapField u (t, x), advection u t x - f (t, x)⟫_ℝ) t := by
  have hab : a < b := ht.1.trans ht.2
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hus : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ u (t, y)) := hu.contDiff_prodMk_right htI
  have hps : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ p (t, y)) := hp.contDiff_prodMk_right htI
  have hcu : HasCompactSupport (fun y : ℝ^3 ↦ u (t, y)) := slice_compact hK (hsupp t htI)
  have hΔ : Continuous (fun y : ℝ^3 ↦ lapField u (t, y)) :=
    ((lapField_contDiffOn hab hu).contDiff_prodMk_right htI).continuous
  have hcΔ : HasCompactSupport (fun y : ℝ^3 ↦ lapField u (t, y)) :=
    slice_compact hK (lapField_support hsupp t htI)
  have hadv : Continuous (fun y : ℝ^3 ↦ advection u t y) :=
    ((hus.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hus).continuous
  have hgrad : Continuous (fun y : ℝ^3 ↦ pressureGradient p t y) :=
    (NavierStokes.PeriodicUniqueness.pressureGradient_contDiff hps).continuous
  have hiΔΔ : Integrable (fun x ↦ ⟪lapField u (t, x), lapField u (t, x)⟫_ℝ) :=
    integrable_inner_left hΔ hΔ hcΔ
  have hiΔa : Integrable (fun x ↦ ⟪lapField u (t, x), advection u t x⟫_ℝ) :=
    integrable_inner_left hΔ hadv hcΔ
  have hiΔf : Integrable (fun x ↦ ⟪lapField u (t, x), f (t, x)⟫_ℝ) :=
    integrable_inner_left hΔ hf hcΔ
  have hiΔp : Integrable (fun x ↦ ⟪lapField u (t, x), pressureGradient p t x⟫_ℝ) :=
    integrable_inner_left hΔ hgrad hcΔ
  -- the pressure term vanishes, and the derivative without the equation is known
  have hpress := integral_inner_lapField_pressureGradient hus hps hcu hdiv
  have hbase := hasDerivAt_dissipation hK hu hsupp ht
  -- the equation gives `∂ₜu = ν Δu - ((u · ∇)u - f) - ∇p`
  have heq : (fun x ↦ ⟪lapField u (t, x), temporalDerivative u t x⟫_ℝ) =
      fun x ↦ ν * ⟪lapField u (t, x), lapField u (t, x)⟫_ℝ -
        ⟪lapField u (t, x), advection u t x - f (t, x)⟫_ℝ -
        ⟪lapField u (t, x), pressureGradient p t x⟫_ℝ := by
    funext x
    have hx : temporalDerivative u t x =
        ν • lapField u (t, x) - (advection u t x - f (t, x)) - pressureGradient p t x := by
      have h := hNS x
      unfold navierStokesResidual at h
      change _ = ν • spatialLaplacian u t x - _ - _
      rw [← h]
      abel
    rw [hx]
    simp only [inner_sub_right, inner_smul_right]
  have hiB : Integrable (fun x ↦ ⟪lapField u (t, x), advection u t x - f (t, x)⟫_ℝ) :=
    integrable_inner_left hΔ (hadv.sub hf) hcΔ
  have hi1 : Integrable (fun x ↦ ν * ⟪lapField u (t, x), lapField u (t, x)⟫_ℝ) :=
    hiΔΔ.const_mul ν
  have hi2 : Integrable (fun x ↦ ν * ⟪lapField u (t, x), lapField u (t, x)⟫_ℝ -
      ⟪lapField u (t, x), advection u t x - f (t, x)⟫_ℝ) := hi1.sub hiB
  -- integrate the three terms
  have hval : -2 * ∫ x, ⟪lapField u (t, x), temporalDerivative u t x⟫_ℝ =
      -2 * ν * palinstrophy u t +
        2 * ∫ x, ⟪lapField u (t, x), advection u t x - f (t, x)⟫_ℝ := by
    rw [heq, integral_sub hi2 hiΔp, integral_sub hi1 hiB, integral_const_mul, hpress]
    have hpal : (∫ x, ⟪lapField u (t, x), lapField u (t, x)⟫_ℝ) = palinstrophy u t := by
      simp only [real_inner_self_eq_norm_sq]
      rfl
    rw [hpal]
    ring
  rw [← hval]
  exact hbase

/-- **An inequality for the Dirichlet energy (quartic variant of the enstrophy inequality).**
Under the hypotheses of the enstrophy balance, assume also
`ν > 0` and `f(t, ·) ∈ L²(ℝ³)`. Then
`Y' + ν ∫ ‖Δu‖² ≤ (7⁷ / (2⁹ 3³)) ν⁻⁷ ‖u‖₂² Y⁴ + (2/ν) ‖f‖₂²`, where `Y = ∑ᵢ ∫ ‖∂ᵢu‖²`. No datum, no
smallness and no blowup is assumed. The classical enstrophy inequality is cubic in `Y`; this
variant is quartic and carries the energy `‖u‖₂²`.

Why it matters: integrated in time with the energy bound from rest, it bounds `Y` when the force
is small (`RestFlow.dissipation_le_of_small`), and so it gives the necessary bound for the force
of every flow of Theorem 1.1 (`candidate_force_product_ge`).
Proof idea: in the balance `hasDerivAt_dissipation_navierStokes`, twice the pairing with the
advection term is bounded by the Cauchy–Schwarz inequality, `advection_l2_pow_four_le` and the
weighted inequality of arithmetic and geometric means, and twice the pairing with the force by
Young's inequality. Each bound costs `(ν/2) ∫ ‖Δu‖²`. -/
@[answers force : all]
theorem exists_deriv_dissipation_le (hν : 0 < ν) (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (hp : ContDiffOn ℝ ∞ p (slab a b))
    (hf : Continuous (fun x : ℝ^3 ↦ f (t, x)))
    (hfi : Integrable (fun x : ℝ^3 ↦ ‖f (t, x)‖ ^ 2))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K) (ht : t ∈ Ioo a b)
    (hdiv : ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ x, navierStokesResidual ν u p t x = f (t, x)) :
    ∃ D : ℝ, HasDerivAt (dissipation u) D t ∧
      D + ν * palinstrophy u t ≤
        823543 / 13824 * l2Sq u t * dissipation u t ^ 4 / ν ^ 7 + 2 / ν * l2Sq f t := by
  refine ⟨_, hasDerivAt_dissipation_navierStokes hK hu hp hf hsupp ht hdiv hNS, ?_⟩
  have hab : a < b := ht.1.trans ht.2
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hus : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ u (t, y)) := hu.contDiff_prodMk_right htI
  have hcu : HasCompactSupport (fun y : ℝ^3 ↦ u (t, y)) := slice_compact hK (hsupp t htI)
  have hΔ : Continuous (fun y : ℝ^3 ↦ lapField u (t, y)) :=
    ((lapField_contDiffOn hab hu).contDiff_prodMk_right htI).continuous
  have hcΔ : HasCompactSupport (fun y : ℝ^3 ↦ lapField u (t, y)) :=
    slice_compact hK (lapField_support hsupp t htI)
  have hadv : Continuous (fun y : ℝ^3 ↦ advection u t y) :=
    ((hus.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hus).continuous
  have hcadv : HasCompactSupport (fun y : ℝ^3 ↦ advection u t y) := by
    refine hcu.mono fun x hx ↦ ?_
    contrapose hx
    simp only [mem_support, not_not] at hx ⊢
    change spatialDerivative u t x (u (t, x)) = 0
    rw [hx, map_zero]
  have hiΔa : Integrable (fun x ↦ ⟪lapField u (t, x), advection u t x⟫_ℝ) :=
    integrable_inner_left hΔ hadv hcΔ
  have hiΔf : Integrable (fun x ↦ ⟪lapField u (t, x), f (t, x)⟫_ℝ) :=
    integrable_inner_left hΔ hf hcΔ
  -- names for the quantities
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = l2Sq u t := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = dissipation u t := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = palinstrophy u t := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∫ x, ‖advection u t x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∫ x, ⟪lapField u (t, x), advection u t x⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∫ x, ⟪lapField u (t, x), f (t, x)⟫_ℝ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have hY0 : 0 ≤ Y := hY ▸ dissipation_nonneg u t
  have hZ0 : 0 ≤ Z := hZ ▸ palinstrophy_nonneg u t
  have hS0 : 0 ≤ S := hS ▸ integral_nonneg fun _ ↦ sq_nonneg _
  -- the advection term
  have hadvbound : 27 * S ^ 4 ≤ E * Y ^ 4 * Z ^ 3 := by
    have h := advection_l2_pow_four_le hus hcu
    rw [sum_dirichlet_partialDeriv_slice hus hcu] at h
    rw [hS, hE, hY, hZ]
    exact h
  -- the pairing with the advection term: `P² ≤ Z S`, hence `P⁸ ≤ Z⁷ E Y⁴ / 27`
  have hPS : P ^ 2 ≤ Z * S := by
    rw [hP, hZ, hS]
    exact MeasureTheory.sq_integral_inner_le_integral_norm_sq_mul
      (hΔ.memLp_of_hasCompactSupport hcΔ) (hadv.memLp_of_hasCompactSupport hcadv)
  have hP8 : P ^ 8 ≤ (2 * ν / 7 * Z) ^ 7 * ((7 / (2 * ν)) ^ 7 * (E * Y ^ 4) / 27) := by
    have h1 : P ^ 8 ≤ (Z * S) ^ 4 := by
      calc P ^ 8 = (P ^ 2) ^ 4 := by ring
        _ ≤ (Z * S) ^ 4 := pow_le_pow_left₀ (sq_nonneg P) hPS 4
    have h2 : (Z * S) ^ 4 ≤ Z ^ 7 * (E * Y ^ 4) / 27 := by
      have h3 : 27 * (Z * S) ^ 4 ≤ Z ^ 7 * (E * Y ^ 4) := by
        calc 27 * (Z * S) ^ 4 = Z ^ 4 * (27 * S ^ 4) := by ring
          _ ≤ Z ^ 4 * (E * Y ^ 4 * Z ^ 3) :=
            mul_le_mul_of_nonneg_left hadvbound (by positivity)
          _ = Z ^ 7 * (E * Y ^ 4) := by ring
      linarith
    have h4 : (2 * ν / 7 * Z) ^ 7 * ((7 / (2 * ν)) ^ 7 * (E * Y ^ 4) / 27) =
        Z ^ 7 * (E * Y ^ 4) / 27 := by
      field_simp
    rw [h4]
    exact h1.trans h2
  -- the weighted inequality of arithmetic and geometric means:
  -- `2 P ≤ (ν/2) Z + (7⁷ / (2⁹ 3³)) E Y⁴ / ν⁷`
  have hPabs := abs_le_of_pow_eight_le (by positivity : 0 ≤ 2 * ν / 7 * Z)
    (by positivity : 0 ≤ (7 / (2 * ν)) ^ 7 * (E * Y ^ 4) / 27) hP8
  have hPle : 2 * P ≤ ν / 2 * Z + 823543 / 13824 * E * Y ^ 4 / ν ^ 7 := by
    have h1 : P ≤ |P| := le_abs_self P
    have h2 : (7 * (2 * ν / 7 * Z) + (7 / (2 * ν)) ^ 7 * (E * Y ^ 4) / 27) / 8 * 2 =
        ν / 2 * Z + 823543 / 13824 * E * Y ^ 4 / ν ^ 7 := by
      field_simp
      ring
    linarith
  -- the force term
  have hWle : -(2 * W) ≤ ν / 2 * Z + 2 / ν * l2Sq f t := by
    have h := two_mul_integral_inner_le hν hΔ hf.neg hcΔ (by simpa using hfi)
    have hneg : (∫ x, ⟪lapField u (t, x), -f (t, x)⟫_ℝ) = -W := by
      rw [hW]
      simp only [inner_neg_right]
      exact integral_neg _
    have hfn : (∫ x, ‖-f (t, x)‖ ^ 2) = l2Sq f t := by simp [l2Sq]
    change 2 * (∫ x, ⟪lapField u (t, x), -f (t, x)⟫_ℝ) ≤
      ν / 2 * palinstrophy u t + 2 / ν * ∫ x, ‖-f (t, x)‖ ^ 2 at h
    rw [hneg, hfn, ← hZ] at h
    linarith
  -- insert the two bounds in the balance
  have hsplit : (∫ x, ⟪lapField u (t, x), advection u t x - f (t, x)⟫_ℝ) = P - W := by
    rw [hP, hW, ← integral_sub hiΔa hiΔf]
    simp only [inner_sub_right]
  rw [hsplit, ← hE, ← hY, ← hZ]
  linarith

/-- **The second balance.** For a smooth solution of the forced Navier–Stokes equations on a
slab with slices supported in a fixed compact set and a force that is `C¹` in space, at interior
times `d/dt ∫ ‖Δu‖² = -2ν ∑ᵢ ∫ ‖∂ᵢΔu‖² + 2 ∑ᵢ ∫ ⟪∂ᵢΔu, ∂ᵢ((u · ∇)u) - ∂ᵢf⟫`. Incompressibility and
the equation are assumed at the interior time considered, and the force slice at that time is
`C¹`. The viscosity `ν` is any real number.

Why it matters: it is the identity behind the inequality `exists_deriv_palinstrophy_le`.
Proof idea: `hasDerivAt_palinstrophy` with the equation differentiated in space. The pressure
terms vanish by `sum_integral_inner_partialField_lapField_pressureGradient`. -/
theorem hasDerivAt_palinstrophy_navierStokes (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (hp : ContDiffOn ℝ ∞ p (slab a b))
    (hf : ContDiff ℝ 1 (fun x : ℝ^3 ↦ f (t, x)))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K) (ht : t ∈ Ioo a b)
    (hdiv : ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ x, navierStokesResidual ν u p t x = f (t, x)) :
    HasDerivAt (palinstrophy u)
      (-2 * ν * dissipation (lapField u) t +
        2 * ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
          ∂[i] (fun y ↦ advection u t y) x - partialField i f (t, x)⟫_ℝ) t := by
  have hab : a < b := ht.1.trans ht.2
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hus : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ u (t, y)) := hu.contDiff_prodMk_right htI
  have hps : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ p (t, y)) := hp.contDiff_prodMk_right htI
  have hcu : HasCompactSupport (fun y : ℝ^3 ↦ u (t, y)) := slice_compact hK (hsupp t htI)
  have hΔ : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ lapField u (t, y)) :=
    (lapField_contDiffOn hab hu).contDiff_prodMk_right htI
  have hcΔ : HasCompactSupport (fun y : ℝ^3 ↦ lapField u (t, y)) :=
    slice_compact hK (lapField_support hsupp t htI)
  have hadv : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ advection u t y) :=
    (hus.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hus
  have hgrad : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ pressureGradient p t y) :=
    NavierStokes.PeriodicUniqueness.pressureGradient_contDiff hps
  -- the derivative fields that occur
  have hdΔ (i : Fin 3) : Continuous (∂[i] (fun y : ℝ^3 ↦ lapField u (t, y))) :=
    (hΔ.partialDeriv i).continuous
  have hcdΔ (i : Fin 3) : HasCompactSupport (∂[i] (fun y : ℝ^3 ↦ lapField u (t, y))) :=
    hcΔ.partialDeriv i
  have hdadv (i : Fin 3) : Continuous (∂[i] (fun y : ℝ^3 ↦ advection u t y)) :=
    (hadv.partialDeriv i).continuous
  have hdf (i : Fin 3) : Continuous (∂[i] (fun y : ℝ^3 ↦ f (t, y))) :=
    hf.continuous_partialDeriv i
  have hdgrad (i : Fin 3) : Continuous (∂[i] (fun y : ℝ^3 ↦ pressureGradient p t y)) :=
    (hgrad.partialDeriv i).continuous
  have hpress := sum_integral_inner_partialField_lapField_pressureGradient hus hps hcu hdiv
  have hbase := hasDerivAt_palinstrophy hK hu hsupp ht
  -- the equation, differentiated in space
  have hfun : (fun y : ℝ^3 ↦ temporalDerivative u t y) =
      fun y ↦ ν • lapField u (t, y) - (advection u t y - f (t, y)) -
        pressureGradient p t y := by
    funext y
    have h := hNS y
    unfold navierStokesResidual at h
    change _ = ν • spatialLaplacian u t y - _ - _
    rw [← h]
    abel
  have hd (i : Fin 3) (x : ℝ^3) : ∂[i] (fun y ↦ temporalDerivative u t y) x =
      ν • ∂[i] (fun y ↦ lapField u (t, y)) x -
        (∂[i] (fun y ↦ advection u t y) x - ∂[i] (fun y ↦ f (t, y)) x) -
        ∂[i] (fun y ↦ pressureGradient p t y) x := by
    have h1 : DifferentiableAt ℝ (fun y : ℝ^3 ↦ lapField u (t, y)) x :=
      (hΔ.differentiable (by simp)) x
    have h2 : DifferentiableAt ℝ (fun y : ℝ^3 ↦ advection u t y) x :=
      (hadv.differentiable (by simp)) x
    have h3 : DifferentiableAt ℝ (fun y : ℝ^3 ↦ f (t, y)) x :=
      (hf.differentiable (by simp)) x
    have h4 : DifferentiableAt ℝ (fun y : ℝ^3 ↦ pressureGradient p t y) x :=
      (hgrad.differentiable (by simp)) x
    have hfd : HasFDerivAt (fun y : ℝ^3 ↦ ν • lapField u (t, y) -
        (advection u t y - f (t, y)) - pressureGradient p t y)
        (ν • fderiv ℝ (fun y : ℝ^3 ↦ lapField u (t, y)) x -
          (fderiv ℝ (fun y : ℝ^3 ↦ advection u t y) x - fderiv ℝ (fun y : ℝ^3 ↦ f (t, y)) x) -
          fderiv ℝ (fun y : ℝ^3 ↦ pressureGradient p t y) x) x :=
      ((h1.hasFDerivAt.const_smul ν).sub (h2.hasFDerivAt.sub h3.hasFDerivAt)).sub
        h4.hasFDerivAt
    rw [hfun]
    change fderiv ℝ (fun y : ℝ^3 ↦ ν • lapField u (t, y) -
      (advection u t y - f (t, y)) - pressureGradient p t y) x (EuclideanSpace.single i 1) = _
    rw [hfd.fderiv]
    rfl
  -- each pairing `∫ ⟪∂ᵢΔu, ∂ᵢ∂ₜu⟫`, with the differentiated equation inserted
  have hint1 (i : Fin 3) : Integrable (fun x ↦ ⟪partialField i (lapField u) (t, x),
      partialField i (lapField u) (t, x)⟫_ℝ) :=
    integrable_inner_left (hdΔ i) (hdΔ i) (hcdΔ i)
  have hint2 (i : Fin 3) : Integrable (fun x ↦ ⟪partialField i (lapField u) (t, x),
      ∂[i] (fun y ↦ advection u t y) x - partialField i f (t, x)⟫_ℝ) :=
    integrable_inner_left (hdΔ i) ((hdadv i).sub (hdf i)) (hcdΔ i)
  have hint3 (i : Fin 3) : Integrable (fun x ↦ ⟪partialField i (lapField u) (t, x),
      ∂[i] (fun y ↦ pressureGradient p t y) x⟫_ℝ) :=
    integrable_inner_left (hdΔ i) (hdgrad i) (hcdΔ i)
  have hterm (i : Fin 3) : (∫ x, ⟪partialField i (lapField u) (t, x),
      ∂[i] (fun y ↦ temporalDerivative u t y) x⟫_ℝ) =
      ν * (∫ x, ‖partialField i (lapField u) (t, x)‖ ^ 2) -
        (∫ x, ⟪partialField i (lapField u) (t, x),
          ∂[i] (fun y ↦ advection u t y) x - partialField i f (t, x)⟫_ℝ) -
        ∫ x, ⟪partialField i (lapField u) (t, x),
          ∂[i] (fun y ↦ pressureGradient p t y) x⟫_ℝ := by
    have heq : (fun x ↦ ⟪partialField i (lapField u) (t, x),
        ∂[i] (fun y ↦ temporalDerivative u t y) x⟫_ℝ) =
        fun x ↦ ν * ⟪partialField i (lapField u) (t, x),
            partialField i (lapField u) (t, x)⟫_ℝ -
          ⟪partialField i (lapField u) (t, x),
            ∂[i] (fun y ↦ advection u t y) x - partialField i f (t, x)⟫_ℝ -
          ⟪partialField i (lapField u) (t, x),
            ∂[i] (fun y ↦ pressureGradient p t y) x⟫_ℝ := by
      funext x
      rw [hd i x]
      simp only [inner_sub_right, inner_smul_right]
      rfl
    have hi1 : Integrable (fun x ↦ ν * ⟪partialField i (lapField u) (t, x),
        partialField i (lapField u) (t, x)⟫_ℝ) := (hint1 i).const_mul ν
    have hi2 : Integrable (fun x ↦ ν * ⟪partialField i (lapField u) (t, x),
          partialField i (lapField u) (t, x)⟫_ℝ -
        ⟪partialField i (lapField u) (t, x),
          ∂[i] (fun y ↦ advection u t y) x - partialField i f (t, x)⟫_ℝ) := hi1.sub (hint2 i)
    rw [heq, integral_sub hi2 (hint3 i), integral_sub hi1 (hint2 i), integral_const_mul]
    simp only [real_inner_self_eq_norm_sq]
  -- the sum over `i`; the pressure terms add up to zero
  have hval : -2 * ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
      ∂[i] (fun y ↦ temporalDerivative u t y) x⟫_ℝ =
      -2 * ν * dissipation (lapField u) t +
        2 * ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
          ∂[i] (fun y ↦ advection u t y) x - partialField i f (t, x)⟫_ℝ := by
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hpress, ← Finset.mul_sum]
    change _ = -2 * ν * (∑ i : Fin 3, ∫ x, ‖partialField i (lapField u) (t, x)‖ ^ 2) + _
    ring
  rw [← hval]
  exact hbase

/-- **The second inequality.** Under the hypotheses of the second balance, assume also `ν > 0`
and `∂ᵢf(t, ·) ∈ L²(ℝ³)` for each coordinate `i`. With `E = ‖u‖₂²`, `Y = ∑ᵢ ∫ ‖∂ᵢu‖²`,
`Z = ∫ ‖Δu‖²`: `Z' ≤ ((2/ν) Z + (6/ν) Y + 243 ν⁻⁷ E Y³) Z + (2/ν) ∑ᵢ ∫ ‖∂ᵢf‖²`.

Why it matters: when `Y` is bounded, the right side is `Z` times a coefficient whose time
integral the first inequality bounds, plus a term of the force. Gronwall's inequality then
bounds `Z`, and with it the speed (`exists_norm_le_of_dissipation_le`).
Proof idea: Young's inequality for the two pairings of `hasDerivAt_palinstrophy_navierStokes`,
then `exists_partialDeriv_advection_l2_le` for the derivatives of the advection term. The
viscous term absorbs the third derivatives of `u`. -/
@[answers force : all]
theorem exists_deriv_palinstrophy_le (hν : 0 < ν) (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (hp : ContDiffOn ℝ ∞ p (slab a b))
    (hf : ContDiff ℝ 1 (fun x : ℝ^3 ↦ f (t, x)))
    (hfi : ∀ i : Fin 3, Integrable (fun x : ℝ^3 ↦ ‖partialField i f (t, x)‖ ^ 2))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K) (ht : t ∈ Ioo a b)
    (hdiv : ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ x, navierStokesResidual ν u p t x = f (t, x)) :
    ∃ D : ℝ, HasDerivAt (palinstrophy u) D t ∧
      D ≤ (2 / ν * palinstrophy u t + 6 / ν * dissipation u t +
          243 * l2Sq u t * dissipation u t ^ 3 / ν ^ 7) * palinstrophy u t +
        2 / ν * dissipation f t := by
  refine ⟨_, hasDerivAt_palinstrophy_navierStokes hK hu hp hf hsupp ht hdiv hNS, ?_⟩
  have hab : a < b := ht.1.trans ht.2
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hus : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ u (t, y)) := hu.contDiff_prodMk_right htI
  have hcu : HasCompactSupport (fun y : ℝ^3 ↦ u (t, y)) := slice_compact hK (hsupp t htI)
  have hΔ : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ lapField u (t, y)) :=
    (lapField_contDiffOn hab hu).contDiff_prodMk_right htI
  have hcΔ : HasCompactSupport (fun y : ℝ^3 ↦ lapField u (t, y)) :=
    slice_compact hK (lapField_support hsupp t htI)
  have hadv : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ advection u t y) :=
    (hus.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hus
  have hcadv : HasCompactSupport (fun y : ℝ^3 ↦ advection u t y) := by
    refine hcu.mono fun x hx ↦ ?_
    contrapose hx
    simp only [mem_support, not_not] at hx ⊢
    change spatialDerivative u t x (u (t, x)) = 0
    rw [hx, map_zero]
  have hdΔ (i : Fin 3) : Continuous (∂[i] (fun y : ℝ^3 ↦ lapField u (t, y))) :=
    (hΔ.partialDeriv i).continuous
  have hcdΔ (i : Fin 3) : HasCompactSupport (∂[i] (fun y : ℝ^3 ↦ lapField u (t, y))) :=
    hcΔ.partialDeriv i
  have hdadv (i : Fin 3) : Continuous (∂[i] (fun y : ℝ^3 ↦ advection u t y)) :=
    (hadv.partialDeriv i).continuous
  have hdadvi (i : Fin 3) : Integrable (fun x ↦ ‖∂[i] (fun y ↦ advection u t y) x‖ ^ 2) :=
    integrable_norm_sq (hdadv i) (hcadv.partialDeriv i)
  have hdf (i : Fin 3) : Continuous (∂[i] (fun y : ℝ^3 ↦ f (t, y))) :=
    hf.continuous_partialDeriv i
  -- names for the quantities
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = l2Sq u t := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = dissipation u t := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = palinstrophy u t := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = dissipation (lapField u) t := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = dissipation f t := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      S = ∑ i : Fin 3, ∫ x, ‖∂[i] (fun y ↦ advection u t y) x‖ ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have hY0 : 0 ≤ Y := hY ▸ dissipation_nonneg u t
  have hZ0 : 0 ≤ Z := hZ ▸ palinstrophy_nonneg u t
  have hW0 : 0 ≤ W := hW ▸ dissipation_nonneg _ t
  -- the two pairings, term by term
  have hsplit (i : Fin 3) : (∫ x, ⟪partialField i (lapField u) (t, x),
      ∂[i] (fun y ↦ advection u t y) x - partialField i f (t, x)⟫_ℝ) =
      (∫ x, ⟪partialField i (lapField u) (t, x), ∂[i] (fun y ↦ advection u t y) x⟫_ℝ) +
        ∫ x, ⟪partialField i (lapField u) (t, x), -partialField i f (t, x)⟫_ℝ := by
    have hA : Integrable (fun x ↦ ⟪partialField i (lapField u) (t, x),
        ∂[i] (fun y ↦ advection u t y) x⟫_ℝ) :=
      integrable_inner_left (hdΔ i) (hdadv i) (hcdΔ i)
    have hB : Integrable (fun x ↦ ⟪partialField i (lapField u) (t, x),
        -partialField i f (t, x)⟫_ℝ) :=
      integrable_inner_left (hdΔ i) (hdf i).neg (hcdΔ i)
    rw [← integral_add hA hB]
    congr 1
    funext x
    rw [sub_eq_add_neg, inner_add_right]
  -- Young's inequality for each pairing
  have hadvterm (i : Fin 3) :
      2 * (∫ x, ⟪partialField i (lapField u) (t, x),
        ∂[i] (fun y ↦ advection u t y) x⟫_ℝ) ≤
      ν / 2 * (∫ x, ‖partialField i (lapField u) (t, x)‖ ^ 2) +
        2 / ν * ∫ x, ‖∂[i] (fun y ↦ advection u t y) x‖ ^ 2 :=
    two_mul_integral_inner_le (v := fun x ↦ partialField i (lapField u) (t, x))
      (g := fun x ↦ ∂[i] (fun y ↦ advection u t y) x) hν (hdΔ i) (hdadv i) (hcdΔ i)
      (hdadvi i)
  have hforceterm (i : Fin 3) :
      2 * (∫ x, ⟪partialField i (lapField u) (t, x), -partialField i f (t, x)⟫_ℝ) ≤
      ν / 2 * (∫ x, ‖partialField i (lapField u) (t, x)‖ ^ 2) +
        2 / ν * ∫ x, ‖partialField i f (t, x)‖ ^ 2 := by
    have h := two_mul_integral_inner_le (v := fun x ↦ partialField i (lapField u) (t, x))
      (g := fun x ↦ -partialField i f (t, x)) hν (hdΔ i) (hdf i).neg (hcdΔ i)
      (by simpa only [norm_neg] using hfi i)
    simpa only [norm_neg] using h
  have hpair : 2 * ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
      ∂[i] (fun y ↦ advection u t y) x - partialField i f (t, x)⟫_ℝ ≤
      ν * W + 2 / ν * S + 2 / ν * G := by
    have hsum1 : 2 * ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
        ∂[i] (fun y ↦ advection u t y) x⟫_ℝ ≤ ν / 2 * W + 2 / ν * S := by
      calc 2 * ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
            ∂[i] (fun y ↦ advection u t y) x⟫_ℝ
          = ∑ i : Fin 3, 2 * ∫ x, ⟪partialField i (lapField u) (t, x),
            ∂[i] (fun y ↦ advection u t y) x⟫_ℝ := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin 3, (ν / 2 * (∫ x, ‖partialField i (lapField u) (t, x)‖ ^ 2) +
            2 / ν * ∫ x, ‖∂[i] (fun y ↦ advection u t y) x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hadvterm i
        _ = ν / 2 * (∑ i : Fin 3, ∫ x, ‖partialField i (lapField u) (t, x)‖ ^ 2) +
            2 / ν * ∑ i : Fin 3, ∫ x, ‖∂[i] (fun y ↦ advection u t y) x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = ν / 2 * W + 2 / ν * S := by rw [hW, hS]; rfl
    have hsum2 : 2 * ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
        -partialField i f (t, x)⟫_ℝ ≤ ν / 2 * W + 2 / ν * G := by
      calc 2 * ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
            -partialField i f (t, x)⟫_ℝ
          = ∑ i : Fin 3, 2 * ∫ x, ⟪partialField i (lapField u) (t, x),
            -partialField i f (t, x)⟫_ℝ := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin 3, (ν / 2 * (∫ x, ‖partialField i (lapField u) (t, x)‖ ^ 2) +
            2 / ν * ∫ x, ‖partialField i f (t, x)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hforceterm i
        _ = ν / 2 * (∑ i : Fin 3, ∫ x, ‖partialField i (lapField u) (t, x)‖ ^ 2) +
            2 / ν * ∑ i : Fin 3, ∫ x, ‖partialField i f (t, x)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = ν / 2 * W + 2 / ν * G := by rw [hW, hG]; rfl
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, mul_add]
    linarith
  -- the derivatives of the advection term
  obtain ⟨α, β, hα0, hβ0, hSle, hα, hβ⟩ := exists_partialDeriv_advection_l2_le hus hcu
  rw [sum_dirichlet_partialDeriv_slice hus hcu,
    sum_dirichlet_partialDeriv_partialDeriv_slice hus hcu] at hβ
  rw [sum_dirichlet_partialDeriv_slice hus hcu] at hα
  have hSle' : S ≤ 2 * (α + β) := by rw [hS]; exact hSle
  have hα' : α ^ 2 ≤ 3 * Y * Z ^ 3 := by rw [hY, hZ]; exact hα
  have hβ' : β ^ 4 ≤ 9 * E * Y ^ 3 * Z * W ^ 3 := by rw [hE, hY, hZ, hW]; exact hβ
  -- `α` is bounded by `Y` and `Z`; `β` is split so that the viscous term absorbs `W`
  have hαle : α ≤ Z * (3 * Y + Z) / 2 := by
    refine le_of_pow_le_pow_left₀ (two_ne_zero) (by positivity) (hα'.trans ?_)
    nlinarith [sq_nonneg (Z * (3 * Y - Z))]
  have hβle : β ≤ (3 * (ν ^ 2 / 3 * W) + 243 * E * Y ^ 3 * Z / ν ^ 6) / 4 := by
    refine le_of_pow_four_le (by positivity) (by positivity) (hβ'.trans_eq ?_)
    field_simp
    ring
  have h1 : 4 / ν * α ≤ 2 / ν * (Z * (3 * Y + Z)) := by
    have h := mul_le_mul_of_nonneg_left hαle (by positivity : 0 ≤ 4 / ν)
    calc 4 / ν * α ≤ 4 / ν * (Z * (3 * Y + Z) / 2) := h
      _ = 2 / ν * (Z * (3 * Y + Z)) := by ring
  have h2 : 4 / ν * β ≤ ν * W + 243 * E * Y ^ 3 * Z / ν ^ 7 := by
    have h := mul_le_mul_of_nonneg_left hβle (by positivity : 0 ≤ 4 / ν)
    calc 4 / ν * β ≤ 4 / ν * ((3 * (ν ^ 2 / 3 * W) + 243 * E * Y ^ 3 * Z / ν ^ 6) / 4) := h
      _ = ν * W + 243 * E * Y ^ 3 * Z / ν ^ 7 := by
        field_simp
  have h3 : 2 / ν * S ≤ 4 / ν * α + 4 / ν * β := by
    have h := mul_le_mul_of_nonneg_left hSle' (by positivity : 0 ≤ 2 / ν)
    calc 2 / ν * S ≤ 2 / ν * (2 * (α + β)) := h
      _ = 4 / ν * α + 4 / ν * β := by ring
  rw [← hE, ← hY, ← hZ, ← hW, ← hG]
  have hfinal : (2 / ν * Z + 6 / ν * Y + 243 * E * Y ^ 3 / ν ^ 7) * Z =
      2 / ν * (Z * (3 * Y + Z)) + 243 * E * Y ^ 3 * Z / ν ^ 7 := by
    ring
  rw [hfinal]
  linarith

end NavierStokesR3.Regularity

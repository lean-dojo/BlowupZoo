/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.ExtendedNodes
public import PDE.Analysis.Scalar.Sums

/-!
# The row seminorm: triangle inequality and bound by the `L²` norm

The coercive estimate of an extended certificate measures part of the right side `F` by the row
seminorm `[F] = (Σ_a τ_a ⟨F, e_a⟩²)^(1/2)`, with orthonormal fields `e_a` and weights `τ_a`.
`Breakdown.Cert.rowNormHolds` proves, for `0 ≤ τ_a ≤ B²`, the triangle inequality
`[F + F'] ≤ [F] + [F']`, `[-F] = [F]` and the bound `[F] ≤ B ‖F‖` for periodic square integrable
fields. It holds in full generality, by Bessel's inequality in `L²` of the slab `[0, 1] × ℝ³`.
`Breakdown.Cert.extendedHeldMapsToHolds_of` and `Breakdown.Cert.extendedHeldContractsHolds_of` take
it as a hypothesis.

## Motivation

The coercive estimate of an extended certificate measures part of the right side `F` by the
seminorm `[F] = (Σ_a τ_a ⟨F, e_a⟩²)^(1/2)`, built from finitely many orthonormal fields `e_a`
(the rows) and weights `τ_a`. The fixed point iteration applies it to a sum of the defect and
the nonlinear term, so it needs the triangle inequality and a bound of `[F]` by the norm of
`F`. This module proves both. It serves the fixed point argument that leads from an extended
certificate to a weak profile (question `unforced`); the chains certificate and cell reach it.

## The idea

A measurable field of period one that is square integrable over a period and `ℝ³` is an
element of `L²` of the slab `[0, 1] × ℝ³`; there `periodPairing` is the inner product and
`periodNorm` the norm. The pairing is additive in `F`, and a weighted `ℓ²` norm satisfies the
triangle inequality by the Cauchy-Schwarz inequality, so `[F + F'] ≤ [F] + [F']`. If the `e_a`
are orthonormal and `0 ≤ τ_a ≤ B²`, the Bessel inequality gives
`Σ_a τ_a ⟨F, e_a⟩² ≤ B² ‖F‖²`.

## Main results

* **general lemma** `Breakdown.Cert.rowNormHolds`: the proposition `RowNormHolds`. Let `e_a` be
  finitely many measurable fields of period one, square integrable over a period and
  orthonormal for `periodPairing`, and let `0 ≤ τ_a ≤ B²` with `B ≥ 0`. Then for periodic
  square integrable `F`, `F'`: `rowNorm e τ (F + F') ≤ rowNorm e τ F + rowNorm e τ F'`,
  `rowNorm e τ (-F) = rowNorm e τ F`, and `rowNorm e τ F ≤ B * periodNorm F`.
* **general lemma** `Breakdown.Cert.Internal.ExtendedRowNorm.periodPairing_eq_inner`,
  `Breakdown.Cert.Internal.ExtendedRowNorm.periodNorm_eq_norm`: for periodic square integrable
  fields, `periodPairing F M` is the inner product and `periodNorm F` the norm in `L²` of the
  slab.
* **general lemma** `Breakdown.Cert.Internal.ExtendedRowNorm.isPeriodicField_add`: the sum of two
  periodic square integrable fields is one.

The other nine public declarations set up the measure of the slab and the linearity of
`periodPairing` in its first argument.

## Relations

`Breakdown.rowNorm` is defined in `NavierStokes.Unforced.Cert.ExtendedStatement` and the
proposition `Breakdown.Cert.RowNormHolds` in `NavierStokes.Unforced.Cert.ExtendedNodes`.
`Breakdown.extended_certificate_orbit_proved` passes the proof to the assembly, where
`Breakdown.Cert.extendedHeldMapsToHolds_of` and the contraction estimate of
`NavierStokes.Unforced.Cert.ExtendedHeldContracts` consume it.

The module uses the shared lemmas `PDE.Analysis.sqrt_sum_mul_add_sq_le` of
`PDE.Analysis.Scalar.Sums`.

## What stays open

Nothing: the proposition is proved in full generality as stated. That the rows of a certificate
are orthonormal and that the weights are bounded are clauses of `IsExtendedCertificate`.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown.Cert

namespace Internal.ExtendedRowNorm

abbrev slabMeasure : Measure (ℝ × Space) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume

theorem slabMeasure_eq :
    slabMeasure = (volume : Measure (ℝ × Space)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  rw [slabMeasure, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem aestronglyMeasurable_slab {F : ℝ → Space → Space} (hF : IsPeriodicField F) :
    AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) slabMeasure := by
  rw [slabMeasure_eq]
  exact hF.1.restrict

theorem periodLIntegral_eq_slab' {F : ℝ → Space → Space}
    (h : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) :
    periodLIntegral (fun σ y => ‖F σ y‖ ^ 2)
      = ∫⁻ z, ENNReal.ofReal (‖F z.1 z.2‖ ^ 2) ∂slabMeasure := by
  have hm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) slabMeasure := by
    rw [slabMeasure_eq]
    exact h.restrict
  exact (lintegral_prod (fun z : ℝ × Space => ENNReal.ofReal (‖F z.1 z.2‖ ^ 2))
    ((hm.norm.aemeasurable.pow_const 2).ennreal_ofReal)).symm

theorem periodLIntegral_eq_slab {F : ℝ → Space → Space} (hF : IsPeriodicField F) :
    periodLIntegral (fun σ y => ‖F σ y‖ ^ 2)
      = ∫⁻ z, ENNReal.ofReal (‖F z.1 z.2‖ ^ 2) ∂slabMeasure :=
  periodLIntegral_eq_slab' hF.1

theorem integrable_sq_slab {F : ℝ → Space → Space} (hF : IsPeriodicField F) :
    Integrable (fun z : ℝ × Space => ‖F z.1 z.2‖ ^ 2) slabMeasure := by
  have hm := aestronglyMeasurable_slab hF
  have hfin : ∫⁻ z, ENNReal.ofReal (‖F z.1 z.2‖ ^ 2) ∂slabMeasure ≠ ⊤ := by
    rw [← periodLIntegral_eq_slab hF]
    exact hF.2.2.ne
  refine (integrable_toReal_of_lintegral_ne_top (hm.norm.pow 2).aemeasurable.ennreal_ofReal
    hfin).congr ?_
  exact ae_of_all _ (fun z => ENNReal.toReal_ofReal (sq_nonneg _))

theorem memLp_slab {F : ℝ → Space → Space} (hF : IsPeriodicField F) :
    MemLp (fun z : ℝ × Space => F z.1 z.2) 2 slabMeasure :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_slab hF)).2 (integrable_sq_slab hF)

theorem periodPairing_eq_inner {F M : ℝ → Space → Space} (hF : IsPeriodicField F)
    (hM : IsPeriodicField M) :
    periodPairing F M = inner ℝ ((memLp_slab hF).toLp _) ((memLp_slab hM).toLp _) := by
  rw [L2.inner_def]
  have hae : (fun z : ℝ × Space => inner ℝ (((memLp_slab hF).toLp _ : ℝ × Space →₂[slabMeasure] Space) z)
      (((memLp_slab hM).toLp _ : ℝ × Space →₂[slabMeasure] Space) z))
      =ᵐ[slabMeasure] fun z => inner ℝ (F z.1 z.2) (M z.1 z.2) := by
    filter_upwards [(memLp_slab hF).coeFn_toLp, (memLp_slab hM).coeFn_toLp] with z h1 h2
    rw [h1, h2]
  have hint : Integrable (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (M z.1 z.2)) slabMeasure :=
    (L2.integrable_inner _ _).congr hae
  rw [integral_congr_ae hae, slabMeasure, integral_prod _ hint]
  rfl

theorem periodNorm_eq_norm {F : ℝ → Space → Space} (hF : IsPeriodicField F) :
    periodNorm F = ‖(memLp_slab hF).toLp (fun z : ℝ × Space => F z.1 z.2)‖ := by
  rw [norm_eq_sqrt_real_inner, ← periodPairing_eq_inner hF hF, periodNorm]
  congr 1
  have hm := aestronglyMeasurable_slab hF
  have hint : Integrable (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (F z.1 z.2)) slabMeasure :=
    (integrable_sq_slab hF).congr (ae_of_all _ fun z => (real_inner_self_eq_norm_sq _).symm)
  have h1 : periodPairing F F = ∫ z, ‖F z.1 z.2‖ ^ 2 ∂slabMeasure := by
    rw [show (fun z : ℝ × Space => ‖F z.1 z.2‖ ^ 2)
        = fun z : ℝ × Space => inner ℝ (F z.1 z.2) (F z.1 z.2) from
      funext fun z => (real_inner_self_eq_norm_sq _).symm, slabMeasure, integral_prod _ hint]
    rfl
  rw [h1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _) (hm.norm.pow 2),
    ← periodLIntegral_eq_slab hF]

theorem periodPairing_add_left {F F' M : ℝ → Space → Space} (hF : IsPeriodicField F)
    (hF' : IsPeriodicField F') (hM : IsPeriodicField M) (hS : IsPeriodicField fun σ y => F σ y + F' σ y) :
    periodPairing (fun σ y => F σ y + F' σ y) M = periodPairing F M + periodPairing F' M := by
  rw [periodPairing_eq_inner hS hM, periodPairing_eq_inner hF hM, periodPairing_eq_inner hF' hM,
    ← inner_add_left]
  congr 1

theorem periodPairing_neg_left (F M : ℝ → Space → Space) :
    periodPairing (fun σ y => -F σ y) M = -periodPairing F M := by
  unfold periodPairing
  simp only [inner_neg_left, integral_neg]

/-- The sum of two fields with `IsPeriodicField` has `IsPeriodicField`. Such a field is measurable
up to a null set, of period one in time and square integrable over a period. -/
theorem isPeriodicField_add {F F' : ℝ → Space → Space} (hF : IsPeriodicField F)
    (hF' : IsPeriodicField F') : IsPeriodicField fun σ y => F σ y + F' σ y := by
  have hm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2 + F' z.1 z.2) volume := hF.1.add hF'.1
  refine ⟨hm, fun σ y => by simp only [hF.2.1 σ y, hF'.2.1 σ y], ?_⟩
  have hL : MemLp (fun z : ℝ × Space => F z.1 z.2 + F' z.1 z.2) 2 slabMeasure :=
    (memLp_slab hF).add (memLp_slab hF')
  have hmS : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2 + F' z.1 z.2) slabMeasure := by
    rw [slabMeasure_eq]
    exact hm.restrict
  have hi := (memLp_two_iff_integrable_sq_norm hmS).1 hL
  rw [periodLIntegral_eq_slab' hm]
  exact hi.lintegral_lt_top

end Internal.ExtendedRowNorm

open Internal.ExtendedRowNorm in
/-- The row seminorm satisfies the triangle inequality, is even, and is bounded by `B` times the
`L²` norm. This is `RowNormHolds`: for finitely many periodic square integrable fields `e a`,
orthonormal for `periodPairing`, and weights `0 ≤ τ a ≤ B ^ 2` with `B ≥ 0`, `rowNorm e τ` is
subadditive, `rowNorm e τ (-F) = rowNorm e τ F` and `rowNorm e τ F ≤ B * periodNorm F`. The proof
uses `periodPairing_add_left` with `sqrt_sum_mul_add_sq_le` of PDEAtlas for the first,
`periodPairing_neg_left` for the second, and for the third Bessel's inequality in `L²` of the slab,
through `periodPairing_eq_inner` and `periodNorm_eq_norm`. -/
theorem rowNormHolds : RowNormHolds := by
  intro m e τ B he hortho hτ hτB hB F F' hF hF'
  have hS := isPeriodicField_add hF hF'
  refine ⟨?_, ?_, ?_⟩
  · unfold rowNorm
    simp only [periodPairing_add_left hF hF' (he _) hS]
    exact sqrt_sum_mul_add_sq_le τ _ _ hτ
  · unfold rowNorm
    simp only [periodPairing_neg_left, neg_sq]
  · unfold rowNorm
    classical
    set x : Fin m → (ℝ × Space →₂[slabMeasure] Space) := fun a => (memLp_slab (he a)).toLp _
    have hon : Orthonormal ℝ x := by
      rw [orthonormal_iff_ite]
      intro a b
      rw [← periodPairing_eq_inner (he a) (he b)]
      convert hortho a b
    have hsumInner := hon.sum_inner_products_le (s := Finset.univ)
      (x := (memLp_slab hF).toLp (fun z : ℝ × Space => F z.1 z.2))
    have hp : ∀ a, periodPairing F (e a) ^ 2 = ‖inner ℝ (x a) ((memLp_slab hF).toLp (fun z : ℝ × Space => F z.1 z.2))‖ ^ 2 := fun a => by
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm, periodPairing_eq_inner hF (he a)]
    have hsum : ∑ a, τ a * periodPairing F (e a) ^ 2 ≤ (B * periodNorm F) ^ 2 := by
      calc ∑ a, τ a * periodPairing F (e a) ^ 2 ≤ ∑ a, B ^ 2 * periodPairing F (e a) ^ 2 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hτB a) (sq_nonneg _)
        _ = B ^ 2 * ∑ a, periodPairing F (e a) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ B ^ 2 * periodNorm F ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            simp only [hp]
            rw [periodNorm_eq_norm hF]
            exact hsumInner
        _ = (B * periodNorm F) ^ 2 := by ring
    calc Real.sqrt (∑ a, τ a * periodPairing F (e a) ^ 2) ≤ Real.sqrt ((B * periodNorm F) ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = B * periodNorm F := Real.sqrt_sq (mul_nonneg hB (Real.sqrt_nonneg _))

end Breakdown.Cert

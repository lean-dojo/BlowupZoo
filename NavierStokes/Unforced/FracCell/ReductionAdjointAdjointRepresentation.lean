/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionAdjointAdjointExtension
public import NavierStokes.Unforced.FracCert.InverseSquare
public import NavierStokes.Unforced.FracCert.LinearSolveCore
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# The representation of the local adjoint pairing by dual data

## Motivation

The clause `adjoint_local` of the fractional certificate bounds, for every perturbation `v`,
the pairing of the local part of the linearized operator with an adjoint field `ζ`. This module
proves the identity behind the bound: the pairing equals four pairings of `v` and its weak
derivatives with fields that are attached to `ζ`. It serves the analogue with fractional
dissipation, in the adjoint clauses of the fractional certificate (question `unforced`).

## The idea

The local field is `drift(v) - ν_s tr H + (W·∇)v + (v·∇)W`: the drift of the scaling and of the
rotation, the part `ν_s (-Δ)` of the dissipation, and the convection linearized at the profile
`W`. Each term is moved to `ζ` by a pairing identity of
`NavierStokes.Unforced.FracCell.ReductionAdjointAdjointExtension`. The pins are treated in the
same way, since each smooth pin is a multiple of the gradient of a potential of class `C¹`
with compact support. The result is `⟨v, R₀⟩`, where the residual field `R₀` is the adjoint
drift of `ζ`, plus the weak `-Δ(ν_s ζ + ζ^♯)`, plus the adjoint convection of `ζ`, minus the
pin terms, plus a pressure gradient. The pressure gradient pairs to zero with `v`, because `v`
has zero divergence. The dual data split `R₀` into `-ΔD`, `s (-ΔΠ)`, the divergence of a flux
`Y` and a remainder `R`. Moving these derivatives back to `v` gives
`⟨-tr H, D⟩ + s ∫ ⟨G, ∇Π⟩ - ∫ ⟨G, Y⟩ + ⟨v, R⟩`.

## Main results

* **all** `Breakdown.CellCert.Reduction.adjointRepresentation`: `AdjointRepresentationStatement`
  holds. That is: let `1 < α < 5/4`, let `d` be certificate data, `j` an index, `p` a parameter
  and `D` dual data with `IsAdjointDual α d j p D`. Let the profile `d.profile p` be of class
  `C¹` with zero divergence, `|W| ≤ C/(1 + |y|)` and `|∇W| ≤ C/(1 + |y|)²`, and let the adjoint
  field `ζ = d.adjoint j p` be solenoidal in `L²`. Then for every second order field
  `(v, G, H)` of the class `d.order` with a square integrable drift field,
  `⟨localField α p v G H 0, ζ⟩ + ⟨-tr H, ζ^♯⟩ - Σ_l adjointPin j p l · pinValue (smoothPin l) G`
  equals `⟨-tr H, D.dualField⟩ + D.potentialScale ∫ ⟨G, D.potentialGrad⟩ - ∫ ⟨G, D.fluxField⟩`
  plus `⟨v, D.remainderField α d j p⟩`; here `ζ^♯` is `d.adjointSharp j p`.
* **all** `Breakdown.CellCert.Reduction.adjointRepresentation_of`: the same statement from the
  eight statements `DriftPairingStatement`, `ConvectionPairingStatement`,
  `NegTracePairingStatement`, `GradientTracePairingStatement`,
  `MatrixDivergencePairingStatement`, `ScalarGradientTracePairingStatement`,
  `CompactTraceWeightStatement` and `CompactWeakGradientStatement`.
* **general lemma** `Breakdown.CellCert.Reduction.AdjointRepresentationInternal.weighted_pair`: if
  `v` is measurable, `|v|²/|y|²` is integrable and `|y| X` is in `L²`, then `⟨v, X⟩` is integrable.

The module has 3 further lemmas: `pair_of_two` (the inner product of two fields in
`L²` is integrable), `aesm_of_weighted` and `integral_eight` (the integral of a combination of
eight integrable functions).

## Relations

Uses the pairing theorems of `NavierStokes.Unforced.FracCell.ReductionAdjointAdjointExtension`,
`Breakdown.SteadyCert.inverseSquareBound` of `NavierStokes.Unforced.FracCert.InverseSquare`, and
a bound of the product with the profile from `NavierStokes.Unforced.FracCert.LinearSolveCore`.
`Breakdown.CellCert.Reduction.adjointRepresentation` is the first hypothesis of
`Breakdown.CellCert.Reduction.adjointLocal_of_dual`; `NavierStokes.Unforced.FracCell.FinalChain`
joins the two.

The module uses the shared lemma `Breakdown.SteadyCert.memLp_negSecondTrace` of
`NavierStokes.Unforced.FracCert.DefsLemmas`.

## What stays open

Nothing beyond the hypotheses of the statement: the properties `IsAdjointDual` of the dual
data, the regularity and the decay of the profile, and the square integrability of the drift
field. The identity itself is proved.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

namespace AdjointRepresentationInternal

theorem weighted_pair {v X : Space → Space} (hv : AEStronglyMeasurable v volume)
    (hh : Integrable (fun y => ‖v y‖ ^ 2 / ‖y‖ ^ 2)) (hw : MemLp (fun y => ‖y‖ • X y) 2 volume) :
    Integrable (fun y => inner ℝ (v y) (X y)) := by
  have h2 : Integrable (fun y => ‖‖y‖ • X y‖ ^ 2) := hw.integrable_norm_pow two_ne_zero
  refine Integrable.mono' ((hh.add h2).div_const 2) (hv.inner (aesm_of_weighted hw)) ?_
  filter_upwards [Measure.ae_ne volume 0] with y hy
  have ht : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h1 : ‖inner ℝ (v y) (X y)‖ ≤ ‖v y‖ * ‖X y‖ := by
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have e1 : ‖‖y‖ • X y‖ = ‖y‖ * ‖X y‖ := by rw [norm_smul, norm_norm]
  have e2 : (‖v y‖ / ‖y‖ - ‖y‖ * ‖X y‖) ^ 2 =
      ‖v y‖ ^ 2 / ‖y‖ ^ 2 - 2 * (‖v y‖ * ‖X y‖) + (‖y‖ * ‖X y‖) ^ 2 := by
    field_simp
    ring
  simp only [Pi.add_apply, e1]
  nlinarith [sq_nonneg (‖v y‖ / ‖y‖ - ‖y‖ * ‖X y‖)]

theorem integral_eight {f1 f2 f3 f4 f5 f6 f7 f8 : Space → ℝ} (h1 : Integrable f1) (h2 : Integrable f2)
    (h3 : Integrable f3) (h4 : Integrable f4) (h5 : Integrable f5) (h6 : Integrable f6) (h7 : Integrable f7)
    (h8 : Integrable f8) (w : ℝ) :
    ∫ y, (f1 y + f2 y + f3 y - f4 y + f5 y - f6 y - w * f7 y - f8 y) =
      (∫ y, f1 y) + (∫ y, f2 y) + (∫ y, f3 y) - (∫ y, f4 y) + (∫ y, f5 y) - (∫ y, f6 y) - w * (∫ y, f7 y)
        - ∫ y, f8 y := by
  have g7 : Integrable (fun y => w * f7 y) := h7.const_mul w
  have a2 : Integrable (fun y => f1 y + f2 y) := h1.add h2
  have a3 : Integrable (fun y => f1 y + f2 y + f3 y) := a2.add h3
  have a4 : Integrable (fun y => f1 y + f2 y + f3 y - f4 y) := a3.sub h4
  have a5 : Integrable (fun y => f1 y + f2 y + f3 y - f4 y + f5 y) := a4.add h5
  have a6 : Integrable (fun y => f1 y + f2 y + f3 y - f4 y + f5 y - f6 y) := a5.sub h6
  have a7 : Integrable (fun y => f1 y + f2 y + f3 y - f4 y + f5 y - f6 y - w * f7 y) := a6.sub g7
  rw [integral_sub a7 h8, integral_sub a6 g7, integral_sub a5 h6, integral_add a4 h5, integral_sub a3 h4,
    integral_add a2 h3, integral_add h1 h2, integral_const_mul]

end AdjointRepresentationInternal

open AdjointRepresentationInternal in
theorem adjointRepresentation_of (hA : DriftPairingStatement) (hB : ConvectionPairingStatement)
    (hT : NegTracePairingStatement) (hGr : GradientTracePairingStatement) (hY : MatrixDivergencePairingStatement)
    (hQ : ScalarGradientTracePairingStatement) (hK : CompactTraceWeightStatement)
    (hC : CompactWeakGradientStatement) : AdjointRepresentationStatement := by
  intro α hα1 hα2 k N d j p D hD hW1 hWdiv hWb hζs v G H hs hdr
  obtain ⟨C, hCb⟩ := hWb
  have hreg := hD.adjoint_regular
  have hζ2 : MemLp (d.adjoint j p) 2 volume := hreg.1
  have hvm := hs.measurable_velocity
  have hh := (inverseSquareBound v G hs.measurable_velocity hs.velocity_six hs.gradient_two
    hs.weak_gradient).1
  have htr := SteadyCert.memLp_negSecondTrace hs
  obtain ⟨iA, eA⟩ := hA α (d.rotationRate p) d.order v G H hs _ _ _ hreg
  obtain ⟨iB, eB⟩ := hB d.order v G H hs _ _ _ hreg (d.profile p) (d.gradProfile p) C hW1 (fun y => rfl)
    hWdiv hCb
  obtain ⟨hsw1, hsw2, -, -, -⟩ := hD.sharp_weighted
  have hX : MemLp (fun y => d.splitVisc • d.adjoint j p y + d.adjointSharp j p y) 2 volume :=
    (hζ2.const_smul d.splitVisc).add hsw2
  have eS := hT d.order v G H hs _ _ hD.sharp_trace hX (aesm_of_weighted hsw1) hsw1
  obtain ⟨hd1, hd2, -, -, -⟩ := hD.dual_two
  have eD := hT d.order v G H hs _ _ hD.dual_trace hd1 (aesm_of_weighted hd2) hd2
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hD.potential_two
  have eP1 := hGr d.order v G H hs _ _ hD.potential_gradient hp1 hp2 hp3
  have eP2 := hT d.order v G H hs _ _ hD.potential_trace hp1 (aesm_of_weighted hp4) hp4
  obtain ⟨hf1, hf2, hf3⟩ := hD.flux_two
  have eF := hY d.order v G H hs _ _ hD.flux_divergence hf1 hf2 (aesm_of_weighted hf3) hf3
  have eQ := hQ d.order v G H hs _ _ hD.pressure_gradient hD.pressure_two.1
    (aesm_of_weighted hD.pressure_two.2) hD.pressure_two.2
  have ePin : ∀ l, pinValue (d.smoothPin l) G = l2Pair v (D.pinDual l) ∧
      Integrable (fun y => inner ℝ (v y) (D.pinDual l y)) := by
    intro l
    obtain ⟨h1, h2, -, -, -, h6, h7, h8⟩ := hD.pin_regular l
    have hw : MemLp (fun y => ‖y‖ • D.pinTrace l y) 2 volume := hK _ _ h1 h2 h6 h7 h8
    have hfe : (fun y => ‖y‖ • D.pinDual l y) = fun y => (1 / D.pinScale l) • (‖y‖ • D.pinTrace l y) := by
      funext y
      simp only [AdjointDual.pinDual, smul_smul, mul_comm]
    have hw' : MemLp (fun y => ‖y‖ • D.pinDual l y) 2 volume := by
      rw [hfe]
      exact hw.const_smul (1 / D.pinScale l)
    refine ⟨?_, weighted_pair hvm hh hw'⟩
    have hΞ2 : MemLp (D.pinPotential l) 2 volume := h1.continuous.memLp_of_hasCompactSupport h2
    have hdc : Continuous (fun y => fderiv ℝ (D.pinPotential l) y) := h1.continuous_fderiv one_ne_zero
    have hec : Continuous (fun y => entrySq (fderiv ℝ (D.pinPotential l) y)) :=
      continuous_finsetSum _ fun i _ => ((hdc.clm_apply continuous_const).norm.pow 2)
    have hds : HasCompactSupport (fun y => entrySq (fderiv ℝ (D.pinPotential l) y)) :=
      (h2.fderiv (𝕜 := ℝ)).comp_left (g := entrySq) (by simp [entrySq])
    have hdi : Integrable (fun y => entrySq (fderiv ℝ (D.pinPotential l) y)) :=
      hec.integrable_of_hasCompactSupport hds
    have e1 := hGr d.order v G H hs _ _ (hC _ h1 h2) hΞ2 hdc.aestronglyMeasurable hdi
    have e2 := hT d.order v G H hs _ _ h6 hΞ2 h7 hw
    have e3 : pinValue (d.smoothPin l) G =
        (1 / D.pinScale l) * ∫ y, entryInner (G y) (fderiv ℝ (D.pinPotential l) y) := by
      unfold pinValue
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hD.pin_field l y, entryInner, smul_apply, real_inner_smul_right,
        Finset.mul_sum]
    have e4 : l2Pair v (D.pinDual l) = (1 / D.pinScale l) * l2Pair v (D.pinTrace l) := by
      unfold l2Pair
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [AdjointDual.pinDual, real_inner_smul_right]
    rw [e3, e4, ← e1, e2]
  have hb' : ∀ y, ‖d.profile p y‖ ≤ C * (1 + ‖y‖) ^ (-(1 : ℝ)) ∧
      ‖fderiv ℝ (d.profile p) y‖ ≤ C * (1 + ‖y‖) ^ (-(2 : ℝ)) := by
    intro y
    rw [Real.rpow_neg_one]
    exact hCb y
  have hsym : MemLp (fun y => (2 : ℝ) • symProduct (d.profile p) (d.gradProfile p) v G y) 2 volume :=
    (LinearSolveCore.symProduct_memLp inverseSquareBound hW1 hb' hs).const_smul (2 : ℝ)
  have iD : Integrable (fun y => inner ℝ (driftField α (d.rotationRate p) v G y) (d.adjoint j p y)) :=
    MeasureTheory.integrable_inner_of_memLp_two hdr hζ2
  have iT : Integrable (fun y => inner ℝ (negSecondTrace H y) (d.adjoint j p y)) := MeasureTheory.integrable_inner_of_memLp_two htr hζ2
  have iT2 : Integrable (fun y => inner ℝ (negSecondTrace H y) (d.adjointSharp j p y)) := MeasureTheory.integrable_inner_of_memLp_two htr hsw2
  have iS := MeasureTheory.integrable_inner_of_memLp_two hsym hζ2
  have eL : l2Pair (d.localField α p v G H 0) (d.adjoint j p) =
      l2Pair (driftField α (d.rotationRate p) v G) (d.adjoint j p)
        + d.splitVisc * l2Pair (negSecondTrace H) (d.adjoint j p)
        + l2Pair (fun y => (2 : ℝ) • symProduct (d.profile p) (d.gradProfile p) v G y) (d.adjoint j p) := by
    have hpt : (fun y => inner ℝ (d.localField α p v G H 0 y) (d.adjoint j p y)) = fun y =>
        (inner ℝ (driftField α (d.rotationRate p) v G y) (d.adjoint j p y)
          + d.splitVisc * inner ℝ (negSecondTrace H y) (d.adjoint j p y))
          + inner ℝ ((2 : ℝ) • symProduct (d.profile p) (d.gradProfile p) v G y) (d.adjoint j p y) := by
      funext y
      simp only [FracCertData.localField, negSecondTrace, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        add_zero, inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left]
      ring
    have j1 : Integrable (fun y => inner ℝ (driftField α (d.rotationRate p) v G y) (d.adjoint j p y)
        + d.splitVisc * inner ℝ (negSecondTrace H y) (d.adjoint j p y)) := iD.add (iT.const_mul _)
    unfold l2Pair
    rw [hpt, integral_add j1 iS, integral_add iD (iT.const_mul _), integral_const_mul]
  have eSplit : l2Pair (negSecondTrace H) (fun y => d.splitVisc • d.adjoint j p y + d.adjointSharp j p y) =
      d.splitVisc * l2Pair (negSecondTrace H) (d.adjoint j p) + l2Pair (negSecondTrace H) (d.adjointSharp j p) := by
    have hpt : (fun y => inner ℝ (negSecondTrace H y) (d.splitVisc • d.adjoint j p y + d.adjointSharp j p y)) =
        fun y => d.splitVisc * inner ℝ (negSecondTrace H y) (d.adjoint j p y)
          + inner ℝ (negSecondTrace H y) (d.adjointSharp j p y) := by
      funext y
      rw [inner_add_right, real_inner_smul_right]
    unfold l2Pair
    rw [hpt, integral_add (iT.const_mul _) iT2, integral_const_mul]
  have i2 := weighted_pair hvm hh hsw1
  have i4 : Integrable (fun y => ∑ l, d.adjointPin j p l * inner ℝ (v y) (D.pinDual l y)) :=
    integrable_finsetSum _ fun l _ => (ePin l).2.const_mul _
  have i5 := weighted_pair hvm hh hD.pressure_two.2
  have i6 := weighted_pair hvm hh hd2
  have i7 := weighted_pair hvm hh hp4
  have i8 := weighted_pair hvm hh hf3
  have eR : l2Pair v (D.remainderField α d j p) =
      (∫ y, inner ℝ (v y) (driftAdjointField α (d.rotationRate p) (d.adjoint j p) D.adjointGrad y))
        + (∫ y, inner ℝ (v y) (D.sharpTrace y))
        + (∫ y, inner ℝ (v y) (convectionAdjointField (d.profile p) (d.gradProfile p) (d.adjoint j p)
            D.adjointGrad y))
        - (∫ y, ∑ l, d.adjointPin j p l * inner ℝ (v y) (D.pinDual l y))
        + (∫ y, inner ℝ (v y) (D.pressureGrad y)) - (∫ y, inner ℝ (v y) (D.dualTrace y))
        - D.potentialScale * (∫ y, inner ℝ (v y) (D.potentialTrace y)) - ∫ y, inner ℝ (v y) (D.fluxDiv y) := by
    rw [← integral_eight iA i2 iB i4 i5 i6 i7 i8 D.potentialScale]
    unfold l2Pair
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [AdjointDual.remainderField, AdjointDual.residualField, inner_add_right, inner_sub_right,
      real_inner_smul_right, inner_sum]
  have ePinSum : (∫ y, ∑ l, d.adjointPin j p l * inner ℝ (v y) (D.pinDual l y)) =
      ∑ l, d.adjointPin j p l * pinValue (d.smoothPin l) G := by
    rw [integral_finsetSum _ fun l _ => (ePin l).2.const_mul _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, (ePin l).1]
    rfl
  rw [eL, eR, ePinSum]
  simp only [l2Pair] at eA eB eS eD eP1 eP2 eF eQ eSplit ⊢
  linear_combination eA + eB + eS - eSplit - eQ - eD + D.potentialScale * eP1 - D.potentialScale * eP2 + eF

theorem adjointRepresentation : AdjointRepresentationStatement :=
  adjointRepresentation_of driftPairing convectionPairing negTracePairing gradientTracePairing
    matrixDivergencePairing scalarGradientPairing compactTraceWeight compactWeakGradient

end Reduction

end CellCert

end Breakdown

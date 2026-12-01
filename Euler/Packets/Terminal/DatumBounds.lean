/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Normed.Operator.Prod

public import Euler.Packets.Terminal.Datum
public import Euler.Analysis.Cylinder.Support.CompactBounds
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Gevrey bounds for the terminal datum

The terminal datum of §3.5 is `χ₁(y) fδ(θ) ξT`, with the cutoff `χ₁` and the profile `fδ` from
(3.4). All of its jets have explicit bounds. The cutoff has Gevrey radius `64` and amplitude
`(9/ψ(0))³` with `ψ = rawBump`, the profile has radius `40/δ²` and amplitude `100/δ²`. The product
rule needs a common radius, here the sum `64 + 40/δ²`, and costs a factor `3`. The only support
factor is the L² mass of the cutoff support cylinder, `terminalMass`. The tensor jets are then
converted once into word blocks along a fixed family of directions, the form that the fixed radius
linear solves consume.

## Main definitions

* `jetRadius`, `scalarJetCost`: the Gevrey radius and amplitude of `χ₁ fδ`.
* `terminalMass`: the L² mass of the cutoff support cylinder.
* `wordRadius`, `wordCost`: the radius and amplitude of the word blocks.

## Main results

* `scalarField_jet_bound`, `field_jet_bound`: the jet bounds of the scalar and vector fields.
* `terminal_block_bound`: the word block bound of the translated terminal datum.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.SpatialCutoffs Euler.PeriodicProfile Euler.GevreyCutoff Euler.CylinderCompact
  Euler.LpCylinderTranslation Euler.Gevrey Euler.GevreyFunctions Euler.ParameterWordGevrey
  Euler.OperatorGevreyCalculus
open scoped ContDiff

/-- The Gevrey radius of the terminal datum: the cutoff radius `64` plus the
profile radius `40/δ²`. -/
@[expose] def jetRadius (δ : ℝ) : ℝ := 64 + 40 * (δ^2)⁻¹

/-- The Gevrey amplitude of the scalar terminal field `χ₁ fδ`: the product
of the cutoff and profile amplitudes, times the factor `3` from the product
rule. -/
@[expose] def scalarJetCost (δ : ℝ) : ℝ := 3 * (9 / rawBump 0)^3 * (100 * (δ^2)⁻¹)

/-- The jet radius is nonnegative. -/
theorem jetRadius_nonneg (δ : ℝ) : 0 ≤ jetRadius δ := by cas

/-- The scalar jet cost is nonnegative. -/
theorem scalarJetCost_nonneg (δ : ℝ) : 0 ≤ scalarJetCost δ := by
  have := rawBump_pos_zero
  unfold scalarJetCost
  positivity

/-- The translated cutoff, lifted to the tangent space `ℝ³ × ℝ`, keeps the
Gevrey bound of `innerCutoff`. -/
private theorem cutoffLift_bound (y : ℝ^3) (n : ℕ) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent ↦ innerCutoff (y+b.1)) a‖ ≤
      (9 / rawBump 0)^3 * majorant 64 0 n := by
  let L : LiftTangent →L[ℝ] ℝ^3 := ContinuousLinearMap.fst ℝ ℝ^3 ℝ
  have hf : ContDiff ℝ ∞ (fun z : ℝ^3 ↦ innerCutoff (y+z)) :=
    innerCutoff_contDiff.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ n ((fun z : ℝ^3 ↦ innerCutoff (y+z)) ∘ L) a‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf a (by simp)]
  rw [iteratedFDeriv_comp_add_left]
  have hn :=
      (iteratedFDeriv ℝ n (fun z : ℝ^3 ↦ innerCutoff (y+z))
        (L a)).norm_compContinuousLinearMap_le
    (fun _ ↦ L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      iteratedFDeriv_comp_add_left] at hn
  have hp : ‖L‖^n ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg L) (norm_fst_le ℝ ℝ^3 ℝ) n
  exact hn.trans ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
    (by simpa only [mul_one] using innerCutoff_gevrey n (y+L a)))

/-- Every jet of the local lift of `χ₁(y) fδ(θ)` is bounded by
`scalarJetCost δ` times the majorant at `jetRadius δ`. -/
private theorem scalarField_jet_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (x : LiftDomain period) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (localFieldLift period (scalarField δ) x) a‖ ≤
      scalarJetCost δ * majorant (jetRadius δ) 0 n := by
  rcases x with ⟨y, θ⟩
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective θ
  rw [← hs, local_scalarField]
  have hc : 0 ≤ (9 / rawBump 0)^3 := by have := rawBump_pos_zero; positivity
  have hp : 0 ≤ 100*(δ^2)⁻¹ := by positivity
  have hR₁ : (64 : ℝ) ≤ jetRadius δ := le_add_of_nonneg_right (by positivity)
  have hR₂ : 40*(δ^2)⁻¹ ≤ jetRadius δ := by unfold jetRadius; linarith
  have hb₁ (k : ℕ) (b : LiftTangent) :=
    (cutoffLift_bound y k b).trans (mul_le_mul_of_nonneg_left
      (majorant_radius_mono 64 (jetRadius δ) (by norm_num) hR₁ 0 k) hc)
  have hb₂ (k : ℕ) (b : LiftTangent) :
      ‖iteratedFDeriv ℝ k (fun z : LiftTangent ↦ profile δ (s+z.2)) b‖ ≤
        (100*(δ^2)⁻¹) * majorant (jetRadius δ) 0 k := by
    have hh := affine_composition_bound (profile δ) (profile_contDiff δ hδ)
      (ContinuousLinearMap.snd ℝ ℝ^3 ℝ) s (40*(δ^2)⁻¹) (100*(δ^2)⁻¹) 1
      (by positivity) hp (norm_snd_le ℝ ℝ^3 ℝ)
      (profile_gevrey δ hδ hδ1) k b
    simp only [mul_one, add_comm _ s] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (majorant_radius_mono _ (jetRadius δ) (by positivity) hR₂ 0 k) hp)
  exact product_bound _ _
    (innerCutoff_contDiff.comp (contDiff_const.add contDiff_fst))
    ((profile_contDiff δ hδ).comp (contDiff_const.add contDiff_snd))
    (jetRadius δ) ((9/rawBump 0)^3) (100*(δ^2)⁻¹)
    (jetRadius_nonneg δ) hc hp hb₁ hb₂ n a

/-- The vector terminal field `χ₁ fδ ξ` has the scalar jet bound times
`‖ξ‖`. -/
theorem field_jet_bound {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
    (n : ℕ) (x : LiftDomain period) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (localFieldLift period (field δ ξ) x) a‖ ≤
      (scalarJetCost δ * ‖ξ‖) * majorant (jetRadius δ) 0 n := by
  let L : ℝ →L[ℝ] U := toSpanSingleton ℝ ξ
  have hn := L.norm_iteratedFDeriv_comp_left
    ((scalarField_smooth δ hδ x).contDiffAt (x := a)) (n := n) (by simp)
  change ‖iteratedFDeriv ℝ n (L ∘ localFieldLift period (scalarField δ) x) a‖ ≤ _
  exact hn.trans ((mul_le_mul_of_nonneg_left (scalarField_jet_bound δ hδ hδ1 n x a)
    (norm_nonneg L)).trans_eq (by simp only [L, norm_toSpanSingleton]; ring))

/-- The L² mass of the cutoff support cylinder, the only support factor in
the terminal bounds. -/
def terminalMass : ℝ := supportMass period supportSet supportSet_compact

/-- The terminal mass is nonnegative. -/
theorem terminalMass_nonneg : 0 ≤ terminalMass := norm_nonneg _

/-- The word block radius obtained from `jetRadius` by the conversion from
tensor jets to words over `ι`. -/
@[expose] def wordRadius (ι : Type*) [Fintype ι] (δ : ℝ) : ℝ :=
  sobolevCoefficientRadius ι (jetRadius δ)

/-- The word block amplitude obtained from the terminal jet amplitude at
Sobolev order `q`, per unit `‖ξ‖`. -/
@[expose] def wordCost (ι : Type*) [Fintype ι] (q : ℕ) (δ : ℝ) : ℝ :=
  sobolevCoefficientAmplitude ι q (jetRadius δ) (scalarJetCost δ * terminalMass)

/-- The word blocks of the translated terminal datum along directions of
norm at most one are bounded at radius `wordRadius ι δ`. -/
theorem terminal_block_bound {ι U : Type*} [Fintype ι]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b : LiftTangent ↦ translate period b (terminal δ hδ ξ)) n a ≤
      sobolevCoefficientAmplitude ι q (jetRadius δ) (scalarJetCost δ * ‖ξ‖ * terminalMass) *
        majorant (wordRadius ι δ) 0 n :=
  (compactField δ hδ ξ).translation_block_bound directions hd q supportSet supportSet_compact
    (field_support δ ξ) (jetRadius δ) (scalarJetCost δ * ‖ξ‖)
    (jetRadius_nonneg δ) (mul_nonneg (scalarJetCost_nonneg δ) (norm_nonneg ξ))
    (fun k x ↦ field_jet_bound δ hδ hδ1 ξ k x 0) n a

end Euler.PacketTerminalDatum

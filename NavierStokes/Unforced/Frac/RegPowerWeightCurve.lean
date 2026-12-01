/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Lp.Curves

/-!
# A solution in all Sobolev classes is a smooth curve in the weighted `L¹` spaces

## Motivation

Smoothness of the field in `(t, x)` is read off from smoothness in time of the symbol in the
spaces `L¹((1 + |ξ|)^k dξ)`. The Sobolev theory gives continuity in weighted `L²` spaces and
a pointwise time derivative. This module converts these into derivatives of every order in
the weighted `L¹` spaces. It serves the regularity of mild solutions on `ℝ³`, in the analogue
with fractional dissipation (question `unforced`).

## The idea

A symbol in all Sobolev classes lies in every weighted `L¹` space, and a curve that is
continuous in all Sobolev classes is continuous in all weighted `L¹` spaces. The map
`f ↦ -(2π|ξ|)^{2α} f + N(f)` is smooth from the weighted spaces of weights `k + 3` and
`k + 1` to the space of weight `k`: the multiplier costs three powers of the weight, since
`2α < 3`, and the nonlinear term costs one. At each frequency the time derivative of
`F` is this symbol. A curve with a pointwise derivative that is continuous in the weighted
space has that derivative in the weighted space. Induction on the order of the derivative
gives `n` times continuous differentiability.

## Main results

* **all** `Breakdown.SmoothFlow.powerWeightCurve_of`: for `1 < α < 3/2`,
  `PowerPointwiseDerivStatement α` implies `PowerWeightCurveStatement α`: for a solenoidal
  curve `F` in all Sobolev classes on `[0, T]` with the Duhamel formula, the curve
  `τ ↦ toWeightL1 k (F τ)` has within `[0, T]` the derivative
  `toWeightL1 k (powerTimeDerivSymbol α (F t))` for all `k` and `t`, and it is `n` times
  continuously differentiable on `[0, T]` for all `k` and `n`.

The 7 private declarations are the membership and continuity of the curve in the weighted
spaces, a bound of the multiplier, the continuous linear map that multiplies by the
multiplier with a loss of weight, and the representation of the derivative symbol.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg`; the weighted spaces
come from `NavierStokes.Unforced.Uniqueness.RegCurve`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`
(`Breakdown.FracInternal.SpaceAssembly.weightCurve`), as a hypothesis of
`Breakdown.SmoothFlow.powerPressureCurve_of` and `Breakdown.SmoothFlow.powerPhysCurve_of`.

## What stays open

Nothing beyond `Breakdown.SmoothFlow.PowerPointwiseDerivStatement`, which
`Breakdown.SmoothFlow.powerPointwiseDeriv` proves.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace PowerInternal

private theorem powerFactor_le {α : ℝ} (hα : 1 < α) (hα2 : α < 3 / 2) (ξ : Space) :
    (2 * π * ‖ξ‖) ^ (2 * α) ≤ (2 * π) ^ (2 * α) * (1 + ‖ξ‖) ^ 3 := by
  have hn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have he : 0 ≤ 2 * α := by linarith
  rw [Real.mul_rpow (by positivity) hn]
  gcongr
  calc ‖ξ‖ ^ (2 * α) ≤ (1 + ‖ξ‖) ^ (2 * α) := Real.rpow_le_rpow hn (by linarith) he
    _ ≤ (1 + ‖ξ‖) ^ ((3 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    _ = (1 + ‖ξ‖) ^ 3 := Real.rpow_natCast _ 3

private theorem exists_clm_power {α : ℝ} (hα : 1 < α) (hα2 : α < 3 / 2) (k : ℕ) :
    ∃ L : Lp Coef 1 (weightedVolume (k + 3)) →L[ℝ] Lp Coef 1 (weightedVolume k),
      ∀ (f : Space → Coef) (hf : MemLp f 1 (weightedVolume (k + 3))),
        ∃ hg : MemLp (fun ξ => -((((2 * π * ‖ξ‖) ^ (2 * α) : ℝ)) : ℂ) • f ξ) 1 (weightedVolume k),
          L (hf.toLp f) = hg.toLp _ := by
  refine Internal.exists_clm_mult k (k + 3)
    (fun ξ z => -((((2 * π * ‖ξ‖) ^ (2 * α) : ℝ)) : ℂ) • z) ?_
    (fun ξ z w => smul_add _ z w) (fun ξ c z => smul_comm _ c z) ((2 * π) ^ (2 * α))
    (by positivity) ?_
  · change Measurable fun p : Space × Coef => -((((2 * π * ‖p.1‖) ^ (2 * α) : ℝ)) : ℂ) • p.2
    fun_prop
  · intro ξ z
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_add]
    have h0 := powerFactor_le hα hα2 ξ
    calc (1 + ‖ξ‖) ^ k * ((2 * π * ‖ξ‖) ^ (2 * α) * ‖z‖)
        ≤ (1 + ‖ξ‖) ^ k * (((2 * π) ^ (2 * α) * (1 + ‖ξ‖) ^ 3) * ‖z‖) := by gcongr
      _ = (2 * π) ^ (2 * α) * ((1 + ‖ξ‖) ^ k * (1 + ‖ξ‖) ^ 3 * ‖z‖) := by ring

private theorem powerTimeDeriv_repr {α : ℝ} (hα : 1 < α) (hα2 : α < 3 / 2) (k : ℕ) :
    ∃ Φ : Lp Coef 1 (weightL1Measure (k + 3)) × Lp Coef 1 (weightL1Measure (k + 1)) →
        Lp Coef 1 (weightL1Measure k), (∀ n : WithTop ℕ∞, ContDiff ℝ n Φ) ∧
      ∀ (f : Space → Coef) (hf3 : MemLp f 1 (weightL1Measure (k + 3)))
        (hf1 : MemLp f 1 (weightL1Measure (k + 1))),
        ∃ h : MemLp (powerTimeDerivSymbol α f) 1 (weightL1Measure k),
          Φ (hf3.toLp f, hf1.toLp f) = h.toLp _ := by
  obtain ⟨L, hL⟩ : ∃ L : Lp Coef 1 (weightL1Measure (k + 3)) →L[ℝ] Lp Coef 1 (weightL1Measure k),
      ∀ (f : Space → Coef) (hf : MemLp f 1 (weightL1Measure (k + 3))),
        ∃ hg : MemLp (fun ξ => -((((2 * π * ‖ξ‖) ^ (2 * α) : ℝ)) : ℂ) • f ξ) 1 (weightL1Measure k),
          L (hf.toLp f) = hg.toLp _ := exists_clm_power hα hα2 k
  obtain ⟨P, hP⟩ : ∃ L : Lp Coef 1 (weightL1Measure k) →L[ℝ] Lp Coef 1 (weightL1Measure k),
      ∀ (f : Space → Coef) (hf : MemLp f 1 (weightL1Measure k)),
        ∃ hg : MemLp (fun ξ => -divFreeC ξ (f ξ)) 1 (weightL1Measure k),
          L (hf.toLp f) = hg.toLp _ := exists_clm_divFree k
  obtain ⟨B, hB⟩ : ∃ B : Lp Coef 1 (weightL1Measure (k + 1)) →L[ℝ]
      Lp Coef 1 (weightL1Measure (k + 1)) →L[ℝ] Lp Coef 1 (weightL1Measure k),
      ∀ (f g : Space → Coef) (hf : MemLp f 1 (weightL1Measure (k + 1)))
        (hg : MemLp g 1 (weightL1Measure (k + 1))),
        ∃ h : MemLp (advectionBilin f g) 1 (weightL1Measure k),
          B (hf.toLp f) (hg.toLp g) = h.toLp _ := exists_bilin_advection k
  refine ⟨fun p => L p.1 + P (B p.2 p.2), fun n => ?_, ?_⟩
  · exact (L.contDiff.comp contDiff_fst).add
      (P.contDiff.comp (B.isBoundedBilinearMap.contDiff.comp (contDiff_snd.prodMk contDiff_snd)))
  · intro f hf3 hf1
    obtain ⟨hg, hLg⟩ := hL f hf3
    obtain ⟨hb, hBb⟩ := hB f f hf1 hf1
    obtain ⟨hp, hPp⟩ := hP _ hb
    have hsum := hg.add hp
    have heq : (fun ξ => -((((2 * π * ‖ξ‖) ^ (2 * α) : ℝ)) : ℂ) • f ξ) +
        (fun ξ => -divFreeC ξ (advectionBilin f f ξ)) = powerTimeDerivSymbol α f := by
      funext ξ
      simp only [Pi.add_apply, powerTimeDerivSymbol, powerSymbol, neg_smul]
      rfl
    refine ⟨heq ▸ hsum, ?_⟩
    simp only
    rw [hLg, hBb, hPp, ← MemLp.toLp_add hg hp]
    congr 1

end PowerInternal

open PowerInternal

theorem powerWeightCurve_of (α : ℝ) (hα : 1 < α) (hα2 : α < 3 / 2)
    (h1 : PowerPointwiseDerivStatement α) : PowerWeightCurveStatement α := by
  intro T hT F hF hd hs
  have hderiv : ∀ (k : ℕ), ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ => toWeightL1 k (F τ)) (toWeightL1 k (powerTimeDerivSymbol α (F t)))
        (Icc 0 T) t := by
    intro k t ht
    obtain ⟨Φ, hΦ, hΦeq⟩ := powerTimeDeriv_repr hα hα2 k
    have hD : ∀ s ∈ Icc 0 T, ∃ h : MemLp (powerTimeDerivSymbol α (F s)) 1 (weightL1Measure k),
        Φ (toWeightL1 (k + 3) (F s), toWeightL1 (k + 1) (F s)) = h.toLp _ := by
      intro s hs
      rw [Breakdown.SmoothFlow.toWeightL1_eq_toLp (Breakdown.SmoothFlow.memLp_weightL1_of_curve hF (k + 3) hs),
        Breakdown.SmoothFlow.toWeightL1_eq_toLp (Breakdown.SmoothFlow.memLp_weightL1_of_curve hF (k + 1) hs)]
      exact hΦeq _ _ _
    choose hDm hDeq using hD
    have hcN : ∀ ξ, ContinuousOn (fun s => nonlinSymbol (F s) ξ) (Icc 0 T) := fun ξ =>
      ((continuous_projC_fixed ξ).comp_continuousOn
        (continuousOn_advectionSymbol_apply (hF 1) ξ)).neg
    have hder : ∀ ξ, ∀ s ∈ Icc 0 T,
        HasDerivWithinAt (fun τ => F τ ξ) (powerTimeDerivSymbol α (F s) ξ) (Icc 0 T) s :=
      fun ξ s hs => h1 T hT F hd ξ (hcN ξ) s hs
    have hvc : ∀ ξ, ContinuousOn (fun s => powerTimeDerivSymbol α (F s) ξ) (Icc 0 T) := by
      intro ξ
      have hc : ContinuousOn (fun s => F s ξ) (Icc 0 T) := fun s hs =>
        (hder ξ s hs).continuousWithinAt
      exact ((hc.const_smul ((((2 * π * ‖ξ‖) ^ (2 * α) : ℝ)) : ℂ)).neg).add (hcN ξ)
    have hcont : ContinuousWithinAt
        (fun s => Φ (toWeightL1 (k + 3) (F s), toWeightL1 (k + 1) (F s))) (Icc 0 T) t :=
      ((hΦ 0).continuous.comp_continuousOn ((Breakdown.SmoothFlow.continuousOn_toWeightL1_curve hF (k + 3)).prodMk
        (Breakdown.SmoothFlow.continuousOn_toWeightL1_curve hF (k + 1)))) t ht
    have hlim : Tendsto (fun s => ∫⁻ ξ, ‖powerTimeDerivSymbol α (F s) ξ -
        powerTimeDerivSymbol α (F t) ξ‖ₑ ∂weightL1Measure k) (𝓝[Icc 0 T] t) (𝓝 0) := by
      rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0] at hcont
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hDeq s hs, hDeq t ht, Lp.edist_toLp_toLp,
        eLpNorm_one_eq_lintegral_eNorm ((hDm s hs).sub (hDm t ht)).aestronglyMeasurable]
      rfl
    rw [Breakdown.SmoothFlow.toWeightL1_eq_toLp (hDm t ht)]
    exact hasDerivWithinAt_toLp_of_pointwise_coef (convex_Icc 0 T) ht
      (fun s hs => Breakdown.SmoothFlow.memLp_weightL1_of_curve hF k hs) hDm hder hvc hlim
      (fun s hs => Breakdown.SmoothFlow.toWeightL1_eq_toLp _)
  refine ⟨hderiv, fun k n => ?_⟩
  induction n generalizing k with
  | zero => exact contDiffOn_zero.mpr (Breakdown.SmoothFlow.continuousOn_toWeightL1_curve hF k)
  | succ n ih =>
    obtain ⟨Φ, hΦ, hΦeq⟩ := powerTimeDeriv_repr hα hα2 k
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT)]
    refine ⟨fun t ht => (hderiv k t ht).differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have heq : ∀ t ∈ Icc 0 T, derivWithin (fun τ => toWeightL1 k (F τ)) (Icc 0 T) t =
        Φ (toWeightL1 (k + 3) (F t), toWeightL1 (k + 1) (F t)) := by
      intro t ht
      rw [(hderiv k t ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
      obtain ⟨h, hh⟩ := hΦeq (F t) (Breakdown.SmoothFlow.memLp_weightL1_of_curve hF (k + 3) ht)
        (Breakdown.SmoothFlow.memLp_weightL1_of_curve hF (k + 1) ht)
      rw [Breakdown.SmoothFlow.toWeightL1_eq_toLp (Breakdown.SmoothFlow.memLp_weightL1_of_curve hF (k + 3) ht),
        Breakdown.SmoothFlow.toWeightL1_eq_toLp (Breakdown.SmoothFlow.memLp_weightL1_of_curve hF (k + 1) ht), hh, Breakdown.SmoothFlow.toWeightL1_eq_toLp h]
    exact ContDiffOn.congr ((hΦ n).comp_contDiffOn ((ih (k + 3)).prodMk (ih (k + 1)))) heq

end Breakdown.SmoothFlow

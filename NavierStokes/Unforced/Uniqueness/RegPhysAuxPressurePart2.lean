/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart1
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.LinearAlgebra.InnerProduct

/-!
# The bilinear pressure symbol as a bounded bilinear map on weighted `L¹` spaces

In `L¹((1 + |ξ|)ᵏ dξ)` the bilinear pressure symbol of `f` and `g` has norm at most nine times the
product of the norms of `f` and `g`. `Breakdown.SmoothFlow.exists_bilin_pressureSingle` turns it
into a continuous bilinear map on that space, for every `k`: its value on the classes of two
integrable symbols is the class of their bilinear pressure symbol times the first basis vector.
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure` uses the map to differentiate the pressure
symbol in time along a solution, and `NavierStokes.Unforced.CertTorus.WienerSolution` and
`NavierStokes.Unforced.Frac.RegPowerPressure` use it too.

## Motivation

To differentiate the pressure symbol in time along a solution, the bilinear expression that gives
it must be a continuous bilinear map. This module constructs that map. It serves the regularity
step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The bilinear pressure symbol of `f` and `g` is bounded at each frequency by nine times the
convolution of `|f|` and `|g|`, and the weighted integral of a convolution is at most the
product of the weighted integrals. So the norm in `L¹((1 + |ξ|)ᵏ dξ)` of the bilinear pressure
symbol is at most nine times the product of the norms of `f` and `g`. The expression does not
change when `f` or `g` change on null sets, and it is additive and real homogeneous in each
argument where the integrals converge, which is the case for almost every `ξ`. It therefore
defines a continuous bilinear map on classes. The scalar is carried by the first basis vector.

## Main results

* **construction** `Breakdown.SmoothFlow.exists_bilin_pressureSingle`: for every `k` there is a
  continuous bilinear map on `L¹((1 + |ξ|)ᵏ dξ)`, with values in the same space, whose value on
  the classes of two integrable symbols `f`, `g` is the class of the bilinear pressure symbol of
  `f` and `g` times the first basis vector.
* **general lemma** `Breakdown.SmoothFlow.PressureSingle.Internal.eLpNorm_pressureSingle_le`: the
  norm of that symbol in the weighted space is at most nine times the product of the norms of `f`
  and `g`.
* **general lemma** `Breakdown.SmoothFlow.PressureSingle.Internal.memLp_pressureSingle`: that symbol
  is integrable for the weight `k` when `f` and `g` are.
* **general lemma** `Breakdown.SmoothFlow.PressureSingle.Internal.pressureBilin_congr`: the bilinear
  pressure symbol does not change when `f` and `g` change on null sets.
* And 8 further lemmas on additivity, homogeneity and measurability.

## Relations

Uses the definitions and bounds of `NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart1`.
The construction is used by `NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure`,
`NavierStokes.Unforced.CertTorus.WienerSolution` and
`NavierStokes.Unforced.Frac.RegPowerPressure`.

## What stays open

Nothing: the map is constructed for every `k`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace PressureSingle.Internal

/-- The bilinear pressure symbol `pressureBilinSymbol f g ξ` does not change when `f` and `g` change
on null sets. -/
theorem pressureBilin_congr {f f' g g' : Space → Coef} (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g')
    (ξ : Space) : pressureBilinSymbol f g ξ = pressureBilinSymbol f' g' ξ := by
  unfold pressureBilinSymbol
  congr 1
  refine integral_congr_ae ?_
  have h2 : ∀ᵐ η ∂(volume : Measure Space), g (ξ - η) = g' (ξ - η) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume ξ).ae hg
  filter_upwards [hf, h2] with η h1 h2
  rw [h1, h2]

theorem pressureBilin_add_left {f f' g : Space → Coef} {ξ : Space}
    (h1 : Integrable (fun η => pressurePairTerm ξ (f η) (g (ξ - η))))
    (h2 : Integrable (fun η => pressurePairTerm ξ (f' η) (g (ξ - η)))) :
    pressureBilinSymbol (f + f') g ξ = pressureBilinSymbol f g ξ + pressureBilinSymbol f' g ξ := by
  unfold pressureBilinSymbol
  simp only [Pi.add_apply, pairTerm_add_left]
  rw [integral_add h1 h2, neg_add]

theorem pressureBilin_add_right {f g g' : Space → Coef} {ξ : Space}
    (h1 : Integrable (fun η => pressurePairTerm ξ (f η) (g (ξ - η))))
    (h2 : Integrable (fun η => pressurePairTerm ξ (f η) (g' (ξ - η)))) :
    pressureBilinSymbol f (g + g') ξ = pressureBilinSymbol f g ξ + pressureBilinSymbol f g' ξ := by
  unfold pressureBilinSymbol
  simp only [Pi.add_apply, pairTerm_add_right]
  rw [integral_add h1 h2, neg_add]

theorem pressureBilin_smul_left (r : ℝ) (f g : Space → Coef) (ξ : Space) :
    pressureBilinSymbol (r • f) g ξ = (r : ℂ) * pressureBilinSymbol f g ξ := by
  unfold pressureBilinSymbol
  simp only [Pi.smul_apply, pairTerm_smul_left]
  rw [integral_const_mul]
  ring

theorem pressureBilin_smul_right (r : ℝ) (f g : Space → Coef) (ξ : Space) :
    pressureBilinSymbol f (r • g) ξ = (r : ℂ) * pressureBilinSymbol f g ξ := by
  unfold pressureBilinSymbol
  simp only [Pi.smul_apply, pairTerm_smul_right]
  rw [integral_const_mul]
  ring

theorem measurable_freqDot {a : Space × Space → Space} {b : Space × Space → Coef} (ha : Measurable a)
    (hb : Measurable b) : Measurable (fun p => freqDot (a p) (b p)) := by
  unfold freqDot
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((by fun_prop : Continuous fun ξ : Space => ((ξ j : ℝ) : ℂ)).measurable.comp ha).mul
    ((by fun_prop : Continuous fun z : Coef => z j).measurable.comp hb)

theorem measurable_pairTerm_prod {f g : Space → Coef} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p : Space × Space => pressurePairTerm p.1 (f p.2) (g (p.1 - p.2))) := by
  have hc : Measurable (fun ξ : Space => (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp ((by fun_prop : Continuous fun ξ : Space => ‖ξ‖ ^ 2).measurable.inv)
  have h2 : Measurable (fun p : Space × Space => freqDot p.1 (f p.2) * freqDot p.1 (g (p.1 - p.2))) :=
    (measurable_freqDot measurable_fst (hf.comp measurable_snd)).mul
      (measurable_freqDot measurable_fst (hg.comp (measurable_fst.sub measurable_snd)))
  have h1 : Measurable (fun p : Space × Space => (((‖p.1‖ ^ 2)⁻¹ : ℝ) : ℂ)) := hc.comp measurable_fst
  unfold pressurePairTerm
  exact h1.mul h2

theorem aesm_pressureBilin {f g : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) : AEStronglyMeasurable (pressureBilinSymbol f g) volume := by
  have e : pressureBilinSymbol f g = pressureBilinSymbol (hf.mk f) (hg.mk g) :=
    funext (pressureBilin_congr hf.ae_eq_mk hg.ae_eq_mk)
  rw [e]
  unfold pressureBilinSymbol
  exact (measurable_pairTerm_prod hf.stronglyMeasurable_mk.measurable
    hg.stronglyMeasurable_mk.measurable).aestronglyMeasurable.integral_prod_right'.neg

/-- For `f`, `g` in `L¹((1 + |ξ|)ᵏ dξ)`, the norm in that space of `pressureBilinSymbol f g` is at
most nine times the product of the norms of `f` and `g`. Here `pressureBilinSymbol f g` is the
bilinear pressure symbol, taken times the first basis vector. -/
theorem eLpNorm_pressureSingle_le {k : ℕ} {f g : Space → Coef} (hf : MemLp f 1 (weightedVolume k))
    (hg : MemLp g 1 (weightedVolume k)) :
    eLpNorm (fun ξ => pressureBilinSymbol f g ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) 1
        (weightedVolume k) ≤
      9 * (eLpNorm f 1 (weightedVolume k) * eLpNorm g 1 (weightedVolume k)) := by
  have hmf := aesm_of_memLp hf
  have hmg := aesm_of_memLp hg
  rw [eLpNorm_eq ((aesm_pressureBilin hmf hmg).smul_const _), eLpNorm_eq hmf, eLpNorm_eq hmg]
  calc ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) *
        ‖pressureBilinSymbol f g ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)‖ₑ
      ≤ ∫⁻ ξ, 9 * (ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ∫⁻ η, ‖f η‖ₑ * ‖g (ξ - η)‖ₑ) := by
        refine lintegral_mono fun ξ => ?_
        rw [eNorm_smul, enorm_euclideanSpace_single_one, mul_one]
        calc _ ≤ ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * (9 * ∫⁻ η, ‖f η‖ₑ * ‖g (ξ - η)‖ₑ) := by
              gcongr
              exact enorm_pressureBilinSymbol_le f g ξ
          _ = _ := by ring
    _ = 9 * ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ∫⁻ η, ‖f η‖ₑ * ‖g (ξ - η)‖ₑ :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ _ := by
        gcongr
        exact lintegral_weight_conv_le k hmf.eNorm hmg.eNorm

/-- If `f` and `g` are in `L¹((1 + |ξ|)ᵏ dξ)`, so is the bilinear pressure symbol
`pressureBilinSymbol f g` times the first basis vector. -/
theorem memLp_pressureSingle {k : ℕ} {f g : Space → Coef} (hf : MemLp f 1 (weightedVolume k))
    (hg : MemLp g 1 (weightedVolume k)) :
    MemLp (fun ξ => pressureBilinSymbol f g ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) 1
      (weightedVolume k) :=
  (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (lt_of_le_of_lt (eLpNorm_pressureSingle_le hf hg)
    (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)))

end PressureSingle.Internal

open PressureSingle.Internal in
/-- For every `k` the bilinear pressure symbol defines a continuous bilinear map on
`L¹((1 + |ξ|)ᵏ dξ)`. There is a continuous bilinear `B` on `Lp Coef 1 (weightedVolume k)` such that,
for `f` and `g` integrable for `weightedVolume k`, `B` of their classes is the class of
`pressureBilinSymbol f g ξ` times the first basis vector. The proof defines `B` through
representatives, proves additivity for almost every `ξ` (`ae_conv_lt_top`, `pressureBilin_add_left`,
`pressureBilin_add_right`) and real homogeneity (`pressureBilin_smul_left`,
`pressureBilin_smul_right`), and takes the bound `9 ‖u‖ ‖v‖` from `eLpNorm_pressureSingle_le`. -/
theorem exists_bilin_pressureSingle (k : ℕ) :
    ∃ B : Lp Coef 1 (weightedVolume k) →L[ℝ] Lp Coef 1 (weightedVolume k) →L[ℝ]
        Lp Coef 1 (weightedVolume k),
      ∀ (f g : Space → Coef) (hf : MemLp f 1 (weightedVolume k)) (hg : MemLp g 1 (weightedVolume k)),
        ∃ h : MemLp (fun ξ => pressureBilinSymbol f g ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) 1
          (weightedVolume k), B (hf.toLp f) (hg.toLp g) = h.toLp _ := by
  let Bf : Lp Coef 1 (weightedVolume k) → Lp Coef 1 (weightedVolume k) →
      Lp Coef 1 (weightedVolume k) := fun u v =>
    (memLp_pressureSingle (Lp.memLp u) (Lp.memLp v)).toLp _
  have H1 : ∀ u u' v, Bf (u + u') v = Bf u v + Bf u' v := by
    intro u u' v
    simp only [Bf]
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ((weighted_ac k).ae_le ?_)
    have hadd := (volume_ac k).ae_le (Lp.coeFn_add u u')
    filter_upwards [ae_conv_lt_top (Lp.memLp u) (Lp.memLp v),
      ae_conv_lt_top (Lp.memLp u') (Lp.memLp v)] with ξ h1 h2
    rw [Pi.add_apply, pressureBilin_congr hadd (EventuallyEq.refl _ _) ξ,
      pressureBilin_add_left (integrable_pairTerm (aesm_of_memLp (Lp.memLp u))
        (aesm_of_memLp (Lp.memLp v)) h1) (integrable_pairTerm (aesm_of_memLp (Lp.memLp u'))
        (aesm_of_memLp (Lp.memLp v)) h2), add_smul]
  have H3 : ∀ u v v', Bf u (v + v') = Bf u v + Bf u v' := by
    intro u v v'
    simp only [Bf]
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ((weighted_ac k).ae_le ?_)
    have hadd := (volume_ac k).ae_le (Lp.coeFn_add v v')
    filter_upwards [ae_conv_lt_top (Lp.memLp u) (Lp.memLp v),
      ae_conv_lt_top (Lp.memLp u) (Lp.memLp v')] with ξ h1 h2
    rw [Pi.add_apply, pressureBilin_congr (EventuallyEq.refl _ _) hadd ξ,
      pressureBilin_add_right (integrable_pairTerm (aesm_of_memLp (Lp.memLp u))
        (aesm_of_memLp (Lp.memLp v)) h1) (integrable_pairTerm (aesm_of_memLp (Lp.memLp u))
        (aesm_of_memLp (Lp.memLp v')) h2), add_smul]
  have H2 : ∀ (r : ℝ) u v, Bf (r • u) v = r • Bf u v := by
    intro r u v
    simp only [Bf]
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ((weighted_ac k).ae_le ?_)
    have hs := (volume_ac k).ae_le (Lp.coeFn_smul r u)
    refine Eventually.of_forall fun ξ => ?_
    dsimp only
    rw [Pi.smul_apply, pressureBilin_congr hs (EventuallyEq.refl _ _) ξ, pressureBilin_smul_left,
      ← smul_assoc, Complex.real_smul]
  have H4 : ∀ (r : ℝ) u v, Bf u (r • v) = r • Bf u v := by
    intro r u v
    simp only [Bf]
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ((weighted_ac k).ae_le ?_)
    have hs := (volume_ac k).ae_le (Lp.coeFn_smul r v)
    refine Eventually.of_forall fun ξ => ?_
    dsimp only
    rw [Pi.smul_apply, pressureBilin_congr (EventuallyEq.refl _ _) hs ξ, pressureBilin_smul_right,
      ← smul_assoc, Complex.real_smul]
  let L := LinearMap.mk₂ ℝ Bf H1 H2 H3 H4
  have hbound : ∀ u v, ‖L u v‖ ≤ 9 * ‖u‖ * ‖v‖ := by
    intro u v
    simp only [L, LinearMap.mk₂_apply, Bf]
    rw [Lp.norm_toLp, Lp.norm_def u, Lp.norm_def v, mul_assoc,
      show (9 : ℝ) = (9 : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (Lp.eLpNorm_ne_top v)))
      (eLpNorm_pressureSingle_le (Lp.memLp u) (Lp.memLp v))
  refine ⟨L.mkContinuous₂ 9 hbound, fun f g hf hg => ⟨memLp_pressureSingle hf hg, ?_⟩⟩
  simp only [LinearMap.mkContinuous₂_apply, L, LinearMap.mk₂_apply, Bf]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [pressureBilin_congr ((volume_ac k).ae_le hf.coeFn_toLp) ((volume_ac k).ae_le hg.coeFn_toLp) ξ]

end Breakdown.SmoothFlow

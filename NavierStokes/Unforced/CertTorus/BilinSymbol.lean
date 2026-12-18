/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import NavierStokes.Unforced.FreqTr.BilinTestFormula
public import NavierStokes.Unforced.FreqTr.H1Consistency
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxDivFree
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxSymbol
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxTime
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# The Fourier symbol of the bilinear term at a smooth element

For `τ > 0` and a smooth element `u` of `X`, the Fourier symbol of the bilinear term `bilinX τ u u`
is, at almost every frequency `ξ`, `2π|ξ| heatSymbol τ ξ` times the nonlinear symbol
`nonlinSymbol (velSymbol u) ξ`. `Breakdown.FarField.bilinSymbolOfVelocity_holds` proves this
proposition, `BilinSymbol`, under the hypotheses `HomWiener` and `VelocityOfSymbol`.
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` uses it, and
`NavierStokes.Unforced.CertTorus.OrbitSmoothOfWindows` and
`NavierStokes.Unforced.CertTorus.PressureGradL2OfWiener` use its lemmas on `velSymbol`.

## Motivation

The bilinear term `bilinX τ` is defined by duality. The Duhamel formula on the Fourier side
needs its symbol: for a smooth `u`, the symbol of `bilinX τ u u` at the frequency `ξ` is
`2π|ξ| e^{-4π²τ|ξ|²}` times the nonlinear symbol of the velocity symbol of `u`. This is the
proposition `BilinSymbol`. The module proves it from two other propositions. It serves the
regularity of an orbit, a step of the proof that a weak profile gives a profile, which the
chain from a cell system to the statement on the torus uses (question `unforced`).

## The idea

An element `x` of `X` is a function `symX x` on the frequency side, and
`velSymbol x ξ = (2π|ξ|)⁻¹ symX x ξ` is the Fourier transform of its velocity. Call `u`
smooth if all its homogeneous Sobolev norms are finite. Then `velSymbol u` is integrable with
every weight `(1 + |ξ|)^k` (`HomWiener`), the velocity is the inverse Fourier transform of
`velSymbol u` (`VelocityOfSymbol`), and its partial derivatives are those of that field. So
the advection term `(v·∇)v` has the symbol `advectionSymbol (velSymbol u)`, a sum of
convolutions, which is integrable and square integrable. For `ψ` in `X` the definition gives
`⟨bilinX τ u u, ψ⟩ = -∫ ⟨(v·∇)v, phiX τ ψ⟩`. This is the inner product of `ψ` with minus
`heatDivFree τ` applied to `(v·∇)v`. The operator `heatDivFree τ` projects on divergence free
fields and multiplies by `2π|ξ| e^{-4π²τ|ξ|²}`. Reading its symbol gives the claim.

## Main results

* **all** `Breakdown.FarField.bilinSymbolOfVelocity_holds`: the proposition
  `BilinSymbolOfVelocity`, that is `HomWiener → VelocityOfSymbol → BilinSymbol`. Under the two
  hypotheses, for `τ > 0` and every smooth `u` (`IsSmoothX u`), for almost every `ξ`,
  `symX (bilinX τ u u) ξ = 2π|ξ| heatSymbol τ ξ · nonlinSymbol (velSymbol u) ξ`.
* **all** `Breakdown.FarField.Internal.BilinSymbolOfVelocity.velSymbol_ae`,
  `Breakdown.FarField.Internal.BilinSymbolOfVelocity.smul_velSymbol_ae`: for every `x` in `X`
  and almost every `ξ`, `velSymbol x ξ = (2π|ξ|)⁻¹ symX x ξ`.
* **all** `Breakdown.FarField.Internal.BilinSymbolOfVelocity.isSolenoidal_velSymbol`: for
  every `x`, `ξ · velSymbol x ξ = 0` and `velSymbol x (-ξ)` is the conjugate of
  `velSymbol x ξ`, at every `ξ`.
* **all** `Breakdown.FarField.Internal.BilinSymbolOfVelocity.memLp_weight_velSymbol`: under
  `HomWiener`, for a smooth `x` and every `k`, `velSymbol x` is integrable for the measure
  `(1 + |ξ|)^k dξ`.
* **all** `Breakdown.FarField.Internal.BilinSymbolOfVelocity.partialX_ae`: under `HomWiener`,
  for a smooth `x`, `partialX j x` is almost everywhere the partial derivative in the
  direction `j` of `physField (velSymbol x)`.
* **general lemma** `Breakdown.FarField.Internal.BilinSymbolOfVelocity.memLp_two_convC`: the
  convolution of an integrable function with a square integrable function is square
  integrable.
* **all** `Breakdown.FarField.Internal.BilinSymbolOfVelocity.bilinX_inner`: for `τ > 0`,
  `⟨bilinX τ u v, ψ⟩ = bilinForm τ u v ψ`.

There are 11 further lemmas, on measurability, on the symbol of a partial derivative, and on
the advection symbol.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.RegularStatements`. The
proof uses the test formula of `NavierStokes.Unforced.FreqTr.BilinTestFormula` and lemmas of
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxDivFree`,
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxSymbol` and
`NavierStokes.Unforced.Uniqueness.RegPhysAuxProduct`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`; three lemmas on `velSymbol` are used in
`NavierStokes.Unforced.CertTorus.OrbitSmoothOfWindows` and
`NavierStokes.Unforced.CertTorus.PressureGradL2OfWiener`.

## What stays open

Nothing: the implication is proved as stated. The formula is for smooth elements only. Its
hypotheses `HomWiener` and `VelocityOfSymbol` are proved in
`NavierStokes.Unforced.CertTorus.HomWiener` and
`NavierStokes.Unforced.CertTorus.VelocityOfSymbol`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal FourierTransform ComplexConjugate

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

namespace Internal.BilinSymbolOfVelocity

open SmoothFlow.Internal.RegIdentifyDivFree SmoothFlow.Internal.RegEmbed

theorem velSymbol_ae (x : X) : ∀ᵐ ξ ∂(volume : Measure Space),
    velSymbol x ξ = ((2 * π * ‖ξ‖)⁻¹ : ℝ) • symX x ξ := by
  filter_upwards [sig_ae x] with ξ h
  have e : (1 / 2 : ℝ) • (symX x ξ + conjVec (symX x (-ξ))) = symX x ξ := by
    rw [h.1, Freq.conjVec_conjVec, ← two_smul ℝ (symX x ξ), smul_smul]
    norm_num
  rw [velSymbol, e, divFreeC_eq_sub, h.2, sub_zero]

theorem smul_velSymbol_ae (x : X) : ∀ᵐ ξ ∂(volume : Measure Space),
    ((2 * π * ‖ξ‖ : ℝ) : ℂ) • velSymbol x ξ = symX x ξ := by
  filter_upwards [velSymbol_ae x, Measure.ae_ne volume 0] with ξ h hξ
  have hn : (2 * π * ‖ξ‖ : ℝ) ≠ 0 := by
    have := norm_pos_iff.2 hξ
    positivity
  rw [h, Complex.coe_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem aestronglyMeasurable_velSymbol (x : X) : AEStronglyMeasurable (velSymbol x) volume := by
  have hm : Measurable fun ξ : Space => ((2 * π * ‖ξ‖)⁻¹ : ℝ) := by fun_prop
  refine (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (x : L2C))).congr ?_
  filter_upwards [velSymbol_ae x] with ξ h
  rw [h]
  rfl

/-- If `HomWiener` holds, then for a smooth `x` (`IsSmoothX x`) and every `k`, `velSymbol x` is
integrable for the measure `(1 + |ξ|)^k dξ`. -/
theorem memLp_weight_velSymbol (hW : HomWiener) {x : X} (hx : IsSmoothX x) (k : ℕ) :
    MemLp (velSymbol x) 1 (weightL1Measure k) := by
  rw [memLp_weight_iff (aestronglyMeasurable_velSymbol x)]
  obtain ⟨C, hC⟩ := hW k
  refine lt_of_le_of_lt (hC x) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_lt_top.2 ⟨hx 0, hx (k + 1)⟩).ne

/-- For every `x`, `ξ · velSymbol x ξ = 0` and `velSymbol x (-ξ)` is the conjugate of
`velSymbol x ξ`, at every `ξ`. -/
theorem isSolenoidal_velSymbol (x : X) : IsSolenoidalSymbol (velSymbol x) := by
  intro ξ
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · rw [← Freq.inner_freqVec]
      unfold velSymbol
      rw [← Complex.coe_smul, inner_smul_right, inner_freqVec_divFreeC hξ, mul_zero]
  · have e : conjVec ((1 / 2 : ℝ) • (symX x ξ + conjVec (symX x (-ξ)))) =
        (1 / 2 : ℝ) • (symX x (-ξ) + conjVec (symX x ξ)) := by
      rw [map_smul, map_add, Freq.conjVec_conjVec, add_comm]
    unfold velSymbol
    rw [norm_neg, neg_neg, map_smul, ← SmoothFlow.conjVec_divFreeC_neg ξ, Freq.conjVec_conjVec, e]

theorem integrable_freq_smul (hW : HomWiener) {x : X} (hx : IsSmoothX x) (j : Fin 3) :
    Integrable (fun ξ => (2 * (π : ℂ) * Complex.I * ((ξ j : ℝ) : ℂ)) • velSymbol x ξ) volume :=
  SmoothFlow.Internal.ConvProduct.integrable_of_memLp_polyWeight
    (SmoothFlow.Internal.ConvProduct.memLp_freq_smul (k := 0) (memLp_weight_velSymbol hW hx 1) j)

theorem derivSymbol_ae (x : X) (j : Fin 3) :
    (fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (x : L2C) : Space → Coef) =ᵐ[volume]
      fun ξ => (2 * (π : ℂ) * Complex.I * ((ξ j : ℝ) : ℂ)) • velSymbol x ξ := by
  filter_upwards [Freq.Internal.H1Consistency.derivSymbol_ae Breakdown.Freq.fieldOpRealized j (x : L2C),
    smul_velSymbol_ae x, Measure.ae_ne volume 0] with ξ a b hξ
  rw [a]
  change derivSymbol j ξ • symX x ξ = _
  rw [← b, smul_smul]
  congr 1
  unfold derivSymbol
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
  push_cast
  field_simp

theorem memLp_two_freq_smul (x : X) (j : Fin 3) :
    MemLp (fun ξ => (2 * (π : ℂ) * Complex.I * ((ξ j : ℝ) : ℂ)) • velSymbol x ξ) 2 volume :=
  (Lp.memLp _).ae_eq (derivSymbol_ae x j)

/-- If `HomWiener` holds, then for a smooth `x`, `partialX j x` is almost everywhere the partial
derivative in the direction `j` of `physField (velSymbol x)`. -/
theorem partialX_ae (hW : HomWiener) {x : X} (hx : IsSmoothX x) (j : Fin 3) :
    (partialX j x : Space → Space) =ᵐ[volume] partialField (physField (velSymbol x)) j := by
  set h : Space → Coef := fun ξ => (2 * (π : ℂ) * Complex.I * ((ξ j : ℝ) : ℂ)) • velSymbol x ξ
    with hh
  have hpart : partialField (physField (velSymbol x)) j = physField h := by
    funext y
    unfold partialField
    rw [fderiv_physField_apply (memLp_weight_velSymbol hW hx 1)]
    simp only [inner_unit, hh]
  set m : L2C := fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (x : L2C) with hm
  have h2 : MemLp h 2 volume := memLp_two_freq_smul x j
  have hmeq : m = toLpOrZero 2 h := by
    apply Lp.ext
    filter_upwards [derivSymbol_ae x j, Freq.toLpOrZero_ae_eq h2] with ξ a b
    rw [a, b]
  have hre : (realPart (freqTrInvR m) : Space → Space) =ᵐ[volume]
      fun y => realVec ((freqTrInvR m : L2C) y) := ContinuousLinearMap.coeFn_compLpL _ _
  have e1 : partialX j x = realPart (freqTrInvR m) := rfl
  have e2 : freqTrInvR m = freqTrL2.symm m := rfl
  rw [hpart, e1]
  filter_upwards [hre, freqTrInv_ae (integrable_freq_smul hW hx j) h2] with y a b
  rw [a, e2, hmeq, ← b]
  rfl

theorem enorm_convC_sq_le {a b : Space → ℂ} (ha : Measurable fun η => ‖a η‖ₑ)
    (hb : Measurable fun η => ‖b η‖ₑ) (ξ : Space) :
    ‖convC a b ξ‖ₑ ^ 2 ≤ (∫⁻ η, ‖a η‖ₑ) * ∫⁻ η, ‖a η‖ₑ * ‖b (ξ - η)‖ₑ ^ 2 := by
  have h1 : ‖convC a b ξ‖ₑ ≤ ∫⁻ η, ‖a η‖ₑ * ‖b (ξ - η)‖ₑ := by
    unfold convC
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    simp only [eNorm_mul]
  have hs : Measurable fun η => ‖b (ξ - η)‖ₑ := hb.comp (measurable_const.sub measurable_id)
  have h2 := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
    (f := fun η => ‖a η‖ₑ * ‖b (ξ - η)‖ₑ ^ 2) (g := fun η => ‖a η‖ₑ)
    (ha.mul (hs.pow_const 2)).aemeasurable ha.aemeasurable (p := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have e : ∀ η, (‖a η‖ₑ * ‖b (ξ - η)‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ‖a η‖ₑ ^ (1 / 2 : ℝ) =
      ‖a η‖ₑ * ‖b (ξ - η)‖ₑ := by
    intro η
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show ‖a η‖ₑ * ‖b (ξ - η)‖ₑ ^ 2 * ‖a η‖ₑ = (‖a η‖ₑ * ‖b (ξ - η)‖ₑ) ^ 2 by ring, ennreal_sq_rpow_half]
  simp only [e] at h2
  calc ‖convC a b ξ‖ₑ ^ 2 ≤ (∫⁻ η, ‖a η‖ₑ * ‖b (ξ - η)‖ₑ) ^ 2 := by gcongr
    _ ≤ ((∫⁻ η, ‖a η‖ₑ * ‖b (ξ - η)‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ η, ‖a η‖ₑ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ η, ‖a η‖ₑ) * ∫⁻ η, ‖a η‖ₑ * ‖b (ξ - η)‖ₑ ^ 2 := by
        rw [mul_pow, rpow_half_sq, rpow_half_sq, mul_comm]

/-- The convolution of an integrable function with a square integrable function is square
integrable. -/
theorem memLp_two_convC {a b : Space → ℂ} (ha : Integrable a volume) (hb : MemLp b 2 volume) :
    MemLp (convC a b) 2 volume := by
  have ha1 := ha.aestronglyMeasurable
  have hb1 := hb.aestronglyMeasurable
  have hc : convC a b = convC (ha1.mk a) (hb1.mk b) :=
    funext fun ξ => SmoothFlow.convC_congr_ae ha1.ae_eq_mk hb1.ae_eq_mk ξ
  have ham := ha1.stronglyMeasurable_mk
  have hbm := hb1.stronglyMeasurable_mk
  have hA : ∫⁻ η, ‖ha1.mk a η‖ₑ < ⊤ := by
    have e : ∫⁻ η, ‖ha1.mk a η‖ₑ = ∫⁻ η, ‖a η‖ₑ :=
      lintegral_congr_ae (ha1.ae_eq_mk.mono fun η h => by simp only [h])
    rw [e]
    exact ha.hasFiniteIntegral
  have hB : ∫⁻ η, ‖hb1.mk b η‖ₑ ^ 2 < ⊤ := by
    have h2 := hb.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hb1] at h2
    have e : ∫⁻ η, ‖hb1.mk b η‖ₑ ^ 2 = ∫⁻ η, ‖b η‖ₑ ^ 2 :=
      lintegral_congr_ae (hb1.ae_eq_mk.mono fun η h => by simp only [h])
    rw [e]
    simpa using h2
  rw [hc]
  generalize ha1.mk a = a' at ham hA
  generalize hb1.mk b = b' at hbm hB
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (SmoothFlow.Internal.stronglyMeasurable_convC ham hbm).aestronglyMeasurable]
  have hα : Measurable fun η => ‖a' η‖ₑ := ham.measurable.eNorm
  have hβ : Measurable fun η => ‖b' η‖ₑ := hbm.measurable.eNorm
  have hP : Measurable (fun p : Space × Space => ‖a' p.2‖ₑ * ‖b' (p.1 - p.2)‖ₑ ^ 2) :=
    (hα.comp measurable_snd).mul ((hβ.comp (measurable_fst.sub measurable_snd)).pow_const 2)
  have hfin : ∫⁻ ξ, ‖convC a' b' ξ‖ₑ ^ 2 < ⊤ := by
    calc ∫⁻ ξ, ‖convC a' b' ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ, (∫⁻ η, ‖a' η‖ₑ) * ∫⁻ η, ‖a' η‖ₑ * ‖b' (ξ - η)‖ₑ ^ 2 :=
          lintegral_mono fun ξ => enorm_convC_sq_le hα hβ ξ
      _ = (∫⁻ η, ‖a' η‖ₑ) * ∫⁻ ξ, ∫⁻ η, ‖a' η‖ₑ * ‖b' (ξ - η)‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ hA.ne
      _ = (∫⁻ η, ‖a' η‖ₑ) * ∫⁻ η, ∫⁻ ξ, ‖a' η‖ₑ * ‖b' (ξ - η)‖ₑ ^ 2 := by
          rw [lintegral_lintegral_swap hP.aemeasurable]
      _ = (∫⁻ η, ‖a' η‖ₑ) * ∫⁻ η, ‖a' η‖ₑ * ∫⁻ ξ, ‖b' ξ‖ₑ ^ 2 := by
          congr 1
          refine lintegral_congr fun η => ?_
          have hm : Measurable fun ξ => ‖b' (ξ - η)‖ₑ ^ 2 :=
            (hβ.comp (measurable_id.sub_const η)).pow_const 2
          rw [lintegral_const_mul _ hm]
          congr 1
          exact lintegral_sub_right_eq_self (fun ξ => ‖b' ξ‖ₑ ^ 2) η
      _ = (∫⁻ η, ‖a' η‖ₑ) * ((∫⁻ η, ‖a' η‖ₑ) * ∫⁻ ξ, ‖b' ξ‖ₑ ^ 2) := by
          rw [lintegral_mul_const _ hα]
      _ < ⊤ := ENNReal.mul_lt_top hA (ENNReal.mul_lt_top hA hB)
  simpa using hfin

theorem memLp_two_advectionSymbol_of {f : Space → Coef} (hf : Integrable f volume)
    (hg : ∀ j : Fin 3,
      MemLp (fun η => (2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ)) • f η) 2 volume) :
    MemLp (advectionSymbol f) 2 volume := by
  have hc : ∀ i, MemLp (fun ξ => advectionSymbol f ξ i) 2 volume := by
    intro i
    have heq : (fun ξ => advectionSymbol f ξ i) = ∑ j, convC (fun η => f η j)
        (fun η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * f η i) := by
      funext ξ
      rw [SmoothFlow.Internal.ConvProduct.advectionSymbol_apply, Finset.sum_apply]
    rw [heq]
    refine memLp_finsetSum' _ fun j _ => memLp_two_convC ?_ ?_
    · exact (EuclideanSpace.proj j : Coef →L[ℂ] ℂ).integrable_comp hf
    · have := (EuclideanSpace.proj i : Coef →L[ℂ] ℂ).comp_memLp' (hg j)
      convert this using 1
      funext η
      simp [Function.comp, smul_eq_mul]
  have heq : advectionSymbol f = ∑ i, fun ξ =>
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (EuclideanSpace.single i (1 : ℂ)))
        (advectionSymbol f ξ i) := by
    funext ξ
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact memLp_finsetSum' _ fun i _ =>
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
      (EuclideanSpace.single i (1 : ℂ))).comp_memLp' (hc i)

theorem advectionSymbol_herm {f : Space → Coef} (hs : IsSolenoidalSymbol f) (ξ : Space) :
    advectionSymbol f (-ξ) = conjVec (advectionSymbol f ξ) := by
  ext i
  rw [SmoothFlow.Internal.conjVec_coord]
  simp only [advectionSymbol, advectionBilin, PiLp.toLp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ =>
    SmoothFlow.Internal.convC_neg_conj (fun η => ?_) (fun η => ?_) ξ
  · rw [(hs η).2, SmoothFlow.Internal.conjVec_coord]
  · rw [(hs η).2, SmoothFlow.Internal.conjVec_coord]
    simp [map_mul, Complex.conj_ofReal, map_ofNat]

/-- For `τ > 0`, `⟨bilinX τ u v, ψ⟩ = bilinForm τ u v ψ`. -/
theorem bilinX_inner {τ : ℝ} (hτ : 0 < τ) (u v ψ : X) :
    inner ℝ (bilinX τ u v) ψ = bilinForm τ u v ψ := by
  have h : 0 < τ ∧ ∃ B, BilinSpec τ B := ⟨hτ, bilin_holds.1 τ hτ⟩
  unfold bilinX
  rw [dite_eq_left h]
  exact h.2.choose_spec u v ψ

end Internal.BilinSymbolOfVelocity

open Internal.BilinSymbolOfVelocity SmoothFlow.Internal.RegEmbed SmoothFlow.Internal.RegIdentifyDivFree in
/-- The proposition `BilinSymbolOfVelocity`, that is `HomWiener → VelocityOfSymbol → BilinSymbol`.
Under the two hypotheses, for `τ > 0` and every smooth `u` (`IsSmoothX u`), for almost every `ξ`,
`symX (bilinX τ u u) ξ = 2π|ξ| heatSymbol τ ξ · nonlinSymbol (velSymbol u) ξ`. -/
theorem bilinSymbolOfVelocity_holds : BilinSymbolOfVelocity := by
  intro hW hV τ hτ u hu
  have hwt := memLp_weight_velSymbol hW hu
  have hs := isSolenoidal_velSymbol u
  have hA1 : Integrable (advectionSymbol (velSymbol u)) volume :=
    integrable_of_memLp_weight (memLp_advectionSymbol hwt 0)
  have hA2 : MemLp (advectionSymbol (velSymbol u)) 2 volume :=
    memLp_two_advectionSymbol_of (integrable_of_memLp_weight (hwt 0)) (memLp_two_freq_smul u)
  have hmem : MemLp (physField (advectionSymbol (velSymbol u))) 2 volume :=
    memLp_realVec_freqTrInv hA1 hA2
  have key : bilinX τ u u =
      -heatDivFree τ (toLpOrZero 2 (physField (advectionSymbol (velSymbol u)))) := by
    refine ext_inner_right ℝ fun ψ => ?_
    rw [bilinX_inner hτ, inner_neg_left,
      Freq.Internal.BilinTestFormula.heatDivFree_inner Breakdown.Freq.fieldOpRealized hτ, bilinForm,
      MeasureTheory.L2.inner_def]
    have ht : trilinear u u (phiX τ ψ) = ∫ y, inner ℝ
        ((toLpOrZero 2 (physField (advectionSymbol (velSymbol u))) : Space → Space) y)
        ((phiX τ ψ : Space → Space) y) := by
      unfold trilinear
      refine integral_congr_ae ?_
      filter_upwards [hV u hu, ae_all_iff.2 (partialX_ae hW hu), Freq.toLpOrZero_coe hmem]
        with y hy hp ha
      rw [ha, ← advectionAt_physField hwt hs y, Breakdown.Freq.Internal.BilinH1.advectionAt_eq_sum, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hy, hp j, real_inner_smul_left]
    rw [ht]
    ring
  have hL := coe_heatDivFree_physField Breakdown.Freq.fieldOpRealized (memLp_one_iff_integrable.2 hA1) hA2
    (advectionSymbol_herm hs) hτ
  have hn := Lp.coeFn_neg
    ((heatDivFree τ (toLpOrZero 2 (physField (advectionSymbol (velSymbol u)))) : X) : L2C)
  unfold symX
  rw [key]
  filter_upwards [hL, hn] with ξ h1 h2
  have h3 : (((-heatDivFree τ (toLpOrZero 2 (physField (advectionSymbol (velSymbol u)))) : X) :
      L2C) : Space → Coef) ξ =
      -(((heatDivFree τ (toLpOrZero 2 (physField (advectionSymbol (velSymbol u)))) : X) : L2C) :
        Space → Coef) ξ := h2
  rw [h3, h1, nonlinSymbol, smul_neg]
  rfl

end Breakdown.FarField

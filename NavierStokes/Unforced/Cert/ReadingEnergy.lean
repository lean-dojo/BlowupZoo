/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.SliceFields
public import NavierStokes.Unforced.Cert.PeriodIntegral
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# Energy, gradient norm and pin values of a reading

A certificate measures a perturbation by integrals over a period and `ℝ³`, while the fixed point
measures `u` in `XX` by norms on the Fourier side. `Breakdown.Cert.readingEnergyHolds_of` derives
from `GraphClosedHolds` that the two agree for every reading `(v, G, H)` of `u`: for an admissible
weight `w`, `weightedEnergy w G H = energyW w u`, and `∫₀¹∫ matSq G = ‖gradCLM u‖²`. The pin values
`pinValue χ G` are integrals of `pinSlice` over the circle. `Breakdown.certificate_orbit_proved`
passes it to the assembly, where `ProductBoundHolds`, `DataHolds` and other nodes assume it.

## Motivation

A certificate measures a perturbation by integrals of its fields over a period and `ℝ³`: the
weighted energy, the `L²` norm of the gradient, the pin values. The fixed point measures an
element `u` of `XX` by norms on the Fourier side. This module shows that the two agree for
every reading of `u`. It is a tool of the fixed point of a certificate
(question `unforced`), used in the chains certificate, cell and fractional.

## The idea

A reading `(v, G, H)` of `u` has, at almost every time, the velocity of the slice, a weak
gradient `G` of it, and a second derivative `H` whose trace is minus the second part of the
slice in physical space. A weak gradient is determined almost everywhere, so the columns of
`G` are the partial derivatives `partialX j` of the gradient part. By the Plancherel
identity `∫ ∑ⱼ |∂ⱼv|² = ‖gradPart‖²` and `∫ |tr H|² = ‖secondPart‖²` at that time. Integrating
over a period gives the three identities.

## Main results

* **all** `Breakdown.Cert.readingEnergyHolds_of`: from `GraphClosedHolds`, the proposition
  `ReadingEnergyHolds`. For a measurable weight with `0 < w₀ ≤ w ≤ C` and every reading
  `(v, G, H)` of `u`: `weightedEnergy w G H = energyW w u`; the integral of `matSq G` over a
  period and `ℝ³` is `‖gradCLM u‖²`; and for every field `χ` of matrices that is measurable,
  of period one and square integrable over a period, `pinValue χ G` is the integral over the
  circle of `pinSlice (χ t) (gradPart (u t))`.
* **all** `Breakdown.Cert.Internal.ReadingEnergy.energy_part`,
  `Breakdown.Cert.Internal.ReadingEnergy.matNorm_part`,
  `Breakdown.Cert.Internal.ReadingEnergy.pin_part`: the three identities one by one.
* **all** `Breakdown.Cert.Internal.ReadingEnergy.column_ae`: under `GraphClosedHolds`, if `f`
  is almost everywhere the velocity of the gradient part of `q` and `G` is a weak gradient of
  `f`, then the column `j` of `G` is `partialX j (gradPart q)` almost everywhere.
* **all** `Breakdown.Cert.Internal.ReadingEnergy.integral_sum_partialX`,
  `Breakdown.Cert.Internal.ReadingEnergy.trace_integral`: `∫ ∑ⱼ |partialX j x|² = ‖x‖²` for
  `x` in `X`; if `tr Hs = -toPhysH x` almost everywhere, then `∫ |tr Hs|² = ‖x‖²`.

The other 17 public declarations are steps of these proofs.

## Relations

The module uses `Breakdown.Cert.slice_fields` and the lemmas of
`NavierStokes.Unforced.Cert.PeriodIntegral`. `Breakdown.Cert.GraphClosedHolds` is supplied by
`NavierStokes.Unforced.Cert.Main` from `Breakdown.Cert.halfSsp_of_xbar`.
`Breakdown.Cert.ReadingEnergyHolds` is a hypothesis of `Breakdown.Cert.productBoundHolds_of`,
`Breakdown.Cert.dataHolds_of`, `Breakdown.Cert.coerciveBorderedHolds_of`,
`Breakdown.Cert.supBoundHolds_of`, `Breakdown.Cert.heldMetricHolds_of` and
`Breakdown.Cert.heldNonzeroHolds_of`. Single lemmas are used by
`NavierStokes.Unforced.Cert.SpaceModulus`, `NavierStokes.Unforced.Cert.HeldMetric`,
`NavierStokes.Unforced.Cert.HeldNonzero` and `NavierStokes.Unforced.CertCell.InstancePairByParts`.

The module uses the shared lemmas `Breakdown.col_ae` of `NavierStokes.Unforced.Space.Measure`,
`Breakdown.Cert.norm_sq_gradCLM` and `Breakdown.Cert.norm_sq_secondCLM` of
`NavierStokes.Unforced.Cert.Basic`, and `Breakdown.continuous_entrySq` and
`Breakdown.continuous_secondDerivTrace` of `NavierStokes.Unforced.Cert.StatementLemmas`.

## What stays open

`GraphClosedHolds` is a hypothesis here; `NavierStokes.Unforced.Cert.HalfOrderGraphMem` proves
it. The identities are for a given reading; that a reading exists is `ReadingExistsHolds`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.ReadingEnergy

open Internal.SliceFields

/-- If `GraphClosedHolds`, the columns of a weak gradient `G` of the velocity of `gradPart q` are
the fields `partialX j (gradPart q)`, almost everywhere. More exactly, `q` is in `XBar` and `G` is a
weak gradient of an `f` that is almost everywhere `velocity (gradPart q)`. `GraphClosedHolds` says
that the second part of every `q` in `XBar` is `2π|ξ|` times its gradient part in frequency
(`IsHalfSspOf`). -/
theorem column_ae (hg : GraphClosedHolds) (q : XBar) {f : Space → Space}
    {G : Space → (Space →L[ℝ] Space)}
    (hf : f =ᵐ[volume] (velocity (gradPart q) : Space → Space)) (hG : IsWeakGradient f G) (j : Fin 3) :
    (fun y => G y (unitVector j)) =ᵐ[volume] (partialX j (gradPart q) : Space → Space) := by
  obtain ⟨G', -, hw, -, -, -, hcol, -⟩ := slice_fields (gradPart q) (secondPart q) (hg q)
  exact (col_ae hG hw hf j).trans (hcol j)

theorem matSq_ae (hg : GraphClosedHolds) (q : XBar) {f : Space → Space}
    {G : Space → (Space →L[ℝ] Space)}
    (hf : f =ᵐ[volume] (velocity (gradPart q) : Space → Space)) (hG : IsWeakGradient f G) :
    (fun y => matSq (G y)) =ᵐ[volume]
      fun y => ∑ j : Fin 3, ‖(partialX j (gradPart q) : Space → Space) y‖ ^ 2 := by
  filter_upwards [ae_all_iff.2 (column_ae hg q hf hG)] with y hy
  simp only [matSq, hy]

theorem integrable_sum_partialX (x : Freq.X) :
    Integrable (fun y => ∑ j : Fin 3, ‖(partialX j x : Space → Space) y‖ ^ 2) volume :=
  integrable_finsetSum _ fun j _ => integrable_norm_sq_L2R (partialX j x)

theorem integral_sum_partialX (x : Freq.X) :
    ∫ y, ∑ j : Fin 3, ‖(partialX j x : Space → Space) y‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [integral_finsetSum _ fun j _ => integrable_norm_sq_L2R (partialX j x)]
  simp only [Breakdown.Freq.Internal.BilinCompact.integral_sq_norm]
  exact sum_norm_partialX_sq x

theorem norm_toPhysH (x : HBar) : ‖toPhysH x‖ = ‖x‖ :=
  norm_toPhys_of_mem_sig (x : L2C) x.2

theorem trace_integral {Hs : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (x : HBar)
    (h : (fun y => secondDerivTrace (Hs y)) =ᵐ[volume] fun y => -(toPhysH x : Space → Space) y) :
    Integrable (fun y => ‖secondDerivTrace (Hs y)‖ ^ 2) volume ∧
      ∫ y, ‖secondDerivTrace (Hs y)‖ ^ 2 = ‖x‖ ^ 2 := by
  have h2 : (fun y => ‖secondDerivTrace (Hs y)‖ ^ 2) =ᵐ[volume]
      fun y => ‖(toPhysH x : Space → Space) y‖ ^ 2 := by
    filter_upwards [h] with y hy
    rw [hy, norm_neg]
  refine ⟨(integrable_norm_sq_L2R (toPhysH x)).congr h2.symm, ?_⟩
  rw [integral_congr_ae h2, Breakdown.Freq.Internal.BilinCompact.integral_sq_norm, norm_toPhysH]

theorem weight_bound {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀) :
    ∃ C, 0 ≤ C ∧ ∀ y, 0 ≤ w y ∧ w y ≤ C := by
  obtain ⟨h0, -, hlow, C, hC⟩ := hw
  exact ⟨C, (h0.le.trans (hlow 0)).trans (hC 0), fun y => ⟨h0.le.trans (hlow y), hC y⟩⟩

theorem integrable_weighted {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀) {s : Space → ℝ}
    (hs : Integrable s volume) : Integrable (fun y => w y * s y) volume := by
  obtain ⟨C, -, hC⟩ := weight_bound hw
  refine hs.bdd_mul (c := C) hw.2.1.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hC y).1]
  exact (hC y).2

theorem sliceWeightedGrad_nonneg {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀) (x : Freq.X) :
    0 ≤ sliceWeightedGrad w x := by
  obtain ⟨C, -, hC⟩ := weight_bound hw
  exact integral_nonneg fun y => mul_nonneg (hC y).1 (Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem sliceWeightedGrad_le {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀) :
    ∃ C, 0 ≤ C ∧ ∀ x : Freq.X, sliceWeightedGrad w x ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := weight_bound hw
  refine ⟨C, hC0, fun x => ?_⟩
  rw [← integral_sum_partialX x, ← integral_const_mul]
  refine integral_mono (integrable_weighted hw (integrable_sum_partialX x))
    ((integrable_sum_partialX x).const_mul C) fun y => ?_
  exact mul_le_mul_of_nonneg_right (hC y).2 (Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem toReal_periodLIntegral {f : ℝ → Space → ℝ} (hper : IsTimePeriodic f)
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) volume) {A B : UnitAddCircle → ℝ}
    (hA : ∀ t, 0 ≤ A t) (hB : Integrable B volume) (hAB : ∀ᵐ t, A t ≤ B t)
    (hae : ∀ᵐ σ : ℝ, ∫⁻ y, ENNReal.ofReal (f σ y) = ENNReal.ofReal (A σ)) :
    Integrable A volume ∧ (periodLIntegral f).toReal = ∫ t, A t := by
  obtain ⟨F, hF, hFm⟩ := aestronglyMeasurable_lift_of_periodic f hper hm
  have hΨ : AEMeasurable (fun t => ∫⁻ y, ENNReal.ofReal (F t y)) volume := by
    have h1 := hFm.aemeasurable.ennreal_ofReal
    rw [Measure.volume_eq_prod] at h1
    exact h1.lintegral_prod_right'
  have hPer : periodLIntegral f = ∫⁻ t, ∫⁻ y, ENNReal.ofReal (F t y) := by
    rw [← lintegral_Icc_coe_addCircle (fun t => ∫⁻ y, ENNReal.ofReal (F t y))]
    unfold periodLIntegral
    refine lintegral_congr fun σ => lintegral_congr fun y => ?_
    rw [hF]
  have hΨA : ∀ᵐ t : UnitAddCircle, ∫⁻ y, ENNReal.ofReal (F t y) = ENNReal.ofReal (A t) := by
    refine (ae_coe_iff (fun t => ∫⁻ y, ENNReal.ofReal (F t y) = ENNReal.ofReal (A t))).2 ?_
    filter_upwards [hae] with σ hσ
    simp only [hF]
    exact hσ
  have hAm : AEStronglyMeasurable A volume := by
    refine hΨ.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [hΨA] with t ht
    rw [ht, ENNReal.toReal_ofReal (hA t)]
  have hAi : Integrable A volume := by
    refine hB.mono' hAm ?_
    filter_upwards [hAB] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hA t)]
    exact ht
  refine ⟨hAi, ?_⟩
  rw [hPer, lintegral_congr_ae hΨA, ← ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ hA),
    ENNReal.toReal_ofReal (integral_nonneg hA)]

theorem slice_energy (hg : GraphClosedHolds) {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀)
    (q : XBar) {f : Space → Space} {Gs : Space → (Space →L[ℝ] Space)}
    {Hs : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hf : f =ᵐ[volume] (velocity (gradPart q) : Space → Space)) (hG : IsWeakGradient f Gs)
    (hH : (fun y => secondDerivTrace (Hs y)) =ᵐ[volume] fun y => -(toPhysH (secondPart q) : Space → Space) y) :
    ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (Hs y)‖ ^ 2 + w y * matSq (Gs y)) =
      ENNReal.ofReal (‖secondPart q‖ ^ 2 + sliceWeightedGrad w (gradPart q)) := by
  obtain ⟨hti, hte⟩ := trace_integral _ hH
  have hwi := integrable_weighted hw (integrable_sum_partialX (gradPart q))
  have hwe : (fun y => w y * matSq (Gs y)) =ᵐ[volume] fun y => w y * ∑ j : Fin 3,
      ‖(partialX j (gradPart q) : Space → Space) y‖ ^ 2 := by
    filter_upwards [matSq_ae hg q hf hG] with y hy
    exact congrArg (fun s => w y * s) hy
  have hwi' : Integrable (fun y => w y * matSq (Gs y)) volume := hwi.congr hwe.symm
  have hnn : 0 ≤ᵐ[volume] fun y => ‖secondDerivTrace (Hs y)‖ ^ 2 + w y * matSq (Gs y) := by
    obtain ⟨C, -, hC⟩ := weight_bound hw
    exact ae_of_all _ fun y => add_nonneg (sq_nonneg _)
      (mul_nonneg (hC y).1 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hsum : Integrable (fun y => ‖secondDerivTrace (Hs y)‖ ^ 2 + w y * matSq (Gs y)) volume :=
    hti.add hwi'
  have hI : ∫ y, (‖secondDerivTrace (Hs y)‖ ^ 2 + w y * matSq (Gs y)) =
      ‖secondPart q‖ ^ 2 + sliceWeightedGrad w (gradPart q) :=
    calc ∫ y, (‖secondDerivTrace (Hs y)‖ ^ 2 + w y * matSq (Gs y))
        = (∫ y, ‖secondDerivTrace (Hs y)‖ ^ 2) + ∫ y, w y * matSq (Gs y) := integral_add hti hwi'
      _ = ‖secondPart q‖ ^ 2 + ∫ y, w y * ∑ j : Fin 3,
          ‖(partialX j (gradPart q) : Space → Space) y‖ ^ 2 :=
        congrArg₂ (· + ·) hte (integral_congr_ae hwe)
      _ = ‖secondPart q‖ ^ 2 + sliceWeightedGrad w (gradPart q) := rfl
  exact (ofReal_integral_eq_lintegral_ofReal hsum hnn).symm.trans (congrArg ENNReal.ofReal hI)

theorem slice_matNorm (hg : GraphClosedHolds) (q : XBar) {f : Space → Space}
    {Gs : Space → (Space →L[ℝ] Space)}
    (hf : f =ᵐ[volume] (velocity (gradPart q) : Space → Space)) (hG : IsWeakGradient f Gs) :
    ∫⁻ y, ENNReal.ofReal (matSq (Gs y)) = ENNReal.ofReal (‖gradPart q‖ ^ 2) := by
  have h4 := matSq_ae hg q hf hG
  have hi : Integrable (fun y => matSq (Gs y)) volume := (integrable_sum_partialX _).congr h4.symm
  have hnn : 0 ≤ᵐ[volume] fun y => matSq (Gs y) :=
    ae_of_all _ fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have he : ∫ y, matSq (Gs y) = ‖gradPart q‖ ^ 2 :=
    (integral_congr_ae h4).trans (integral_sum_partialX _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, he]

theorem periodic_matSq {G : GradField} (hG : IsTimePeriodic G) :
    IsTimePeriodic (fun σ y => matSq (G σ y)) := fun σ y => by simp only [hG σ y]

theorem energy_part (h : GraphClosedHolds) {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀)
    {u : XX} {v : VelField} {G : GradField} {H : SecondField} (hr : IsReadingOf u v G H) :
    weightedEnergy w G H = energyW w u := by
  have hGm : AEStronglyMeasurable (fun z : ℝ × Space => matSq (G z.1 z.2)) volume :=
    continuous_entrySq.comp_aestronglyMeasurable hr.measurable_gradient
  obtain ⟨C, hC0, hC⟩ := sliceWeightedGrad_le hw
  have hwm : AEStronglyMeasurable (fun z : ℝ × Space => w z.2) volume :=
    (hw.2.1.comp measurable_snd).aestronglyMeasurable
  have hTm : AEStronglyMeasurable (fun z : ℝ × Space => ‖secondDerivTrace (H z.1 z.2)‖ ^ 2) volume :=
    (continuous_secondDerivTrace.comp_aestronglyMeasurable hr.measurable_second).norm.pow 2
  have hBi : Integrable (fun t => ‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2 +
      C * ‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2) volume :=
    (integrable_secondSq u).add ((integrable_gradSq u).const_mul C)
  have hper : IsTimePeriodic (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) :=
    fun σ y => by simp only [hr.periodic_second σ y, hr.periodic_gradient σ y]
  have hae : ∀ᵐ σ : ℝ, ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y)) =
      ENNReal.ofReal (‖secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2 +
        sliceWeightedGrad w (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle)))) := by
    filter_upwards [hr.velocity_eq, hr.weak_gradient, hr.trace_eq] with σ h1 h2 h3
    exact slice_energy h hw _ h1 h2 h3
  have key := toReal_periodLIntegral
    (A := fun t => ‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2 +
      sliceWeightedGrad w (gradPart ((u : UnitAddCircle → XBar) t))) hper (hTm.add (hwm.mul hGm))
    (fun t => add_nonneg (sq_nonneg _) (sliceWeightedGrad_nonneg hw _)) hBi
    (ae_of_all _ fun t => add_le_add_right (hC _) _) hae
  have hSi : Integrable (fun t => sliceWeightedGrad w (gradPart ((u : UnitAddCircle → XBar) t))) volume :=
    (key.1.sub (integrable_secondSq u)).congr (ae_of_all _ fun t => by simp)
  exact key.2.trans ((integral_add (integrable_secondSq u) hSi).trans
    (congrArg (· + ∫ t, sliceWeightedGrad w (gradPart ((u : UnitAddCircle → XBar) t)))
      (norm_sq_secondCLM u).symm))

theorem matNorm_part (h : GraphClosedHolds)
    {u : XX} {v : VelField} {G : GradField} {H : SecondField} (hr : IsReadingOf u v G H) :
    (periodLIntegral (fun σ y => matSq (G σ y))).toReal = ‖gradCLM u‖ ^ 2 := by
  have hGm : AEStronglyMeasurable (fun z : ℝ × Space => matSq (G z.1 z.2)) volume :=
    continuous_entrySq.comp_aestronglyMeasurable hr.measurable_gradient
  have hae : ∀ᵐ σ : ℝ, ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) =
      ENNReal.ofReal (‖gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))‖ ^ 2) := by
    filter_upwards [hr.velocity_eq, hr.weak_gradient] with σ h1 h2
    exact slice_matNorm h _ h1 h2
  have key := toReal_periodLIntegral (A := fun t => ‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2)
    (periodic_matSq hr.periodic_gradient) hGm
    (fun t => sq_nonneg _) (integrable_gradSq u) (ae_of_all _ fun t => le_rfl) hae
  exact key.2.trans (norm_sq_gradCLM u).symm

theorem pin_part (h : GraphClosedHolds)
    {u : XX} {v : VelField} {G : GradField} {H : SecondField} (hr : IsReadingOf u v G H)
    (χ : ℝ → Space → (Space →L[ℝ] Space)) :
    pinValue χ G = ∫ t, pinSlice (χ (circleRep t)) (gradPart (sliceOf u t)) := by
  have hcols : ∀ᵐ σ : ℝ, ∀ j : Fin 3, (fun y => G σ y (unitVector j)) =ᵐ[volume]
      (partialX j (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space) := by
    filter_upwards [hr.velocity_eq, hr.weak_gradient] with σ h1 h2
    exact column_ae h _ h1 h2
  unfold pinValue
  rw [← integral_Icc_coe_addCircle]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [hcols, Measure.ae_ne volume (1 : ℝ)] with σ h1 h2 hσ
  have hIco : σ ∈ Ico (0 : ℝ) (0 + 1) := ⟨hσ.1, by rw [zero_add]; exact lt_of_le_of_ne hσ.2 h2⟩
  have hrep : circleRep (σ : UnitAddCircle) = σ := by
    unfold circleRep
    rw [AddCircle.equivIco_coe_eq hIco]
  rw [hrep]
  unfold pinSlice matInner sliceOf
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 h1] with y hy
  simp only [hy]

end Internal.ReadingEnergy

open Internal.ReadingEnergy

/-- Under `GraphClosedHolds`, the energy, the gradient norm and the pin values of a reading are
those computed from `u`. Precisely, `ReadingEnergyHolds`: for an admissible weight `w` and a reading
`(v, G, H)` of `u` in `XX`, `weightedEnergy w G H = energyW w u`, the integral of `matSq G` over a
period and `ℝ³` is `‖gradCLM u‖²`, and `pinValue χ G = ∫ t, pinSlice (χ (circleRep t)) (gradPart
(sliceOf u t))` for every measurable `χ` of period one that is square integrable over a period. The
proof is the triple of `energy_part`, `matNorm_part` and `pin_part`, one for each identity. -/
theorem readingEnergyHolds_of (h : GraphClosedHolds) : ReadingEnergyHolds :=
  fun _ _ hw _ _ _ _ hr => ⟨energy_part h hw hr, matNorm_part h hr, fun χ _ _ _ => pin_part h hr χ⟩

end Breakdown.Cert

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
public import NavierStokes.Unforced.Cert.HeldLimit
import PDE.Analysis.Complex.Definitions
import PDE.Analysis.LinearAlgebra.InnerProduct
import PDE.Analysis.LinearAlgebra.LinearMap
import PDE.Analysis.Topology.Compactness
import PDE.Analysis.Topology.Limits

/-!
# Limits of held solutions along a sequence of parameters, extended certificate

The multiplier `κ(q)` of the held solution must be continuous in the parameter `q`, and continuity
follows from a compactness statement. `Breakdown.Cert.extendedHeldLimitHolds_of` derives it from ten
node propositions: for an extended certificate, held solutions `(fₙ, κₙ)` at parameters `pₙ → q`
have a subsequence along which `κₙ` converges to the multipliers of a held solution at `q`. Only the
multipliers converge, and nothing is said about convergence of `fₙ` in norm.
`Breakdown.extended_certificate_orbit_proved` passes it to the chain, where
`Breakdown.Cert.extendedMultiplierContinuityHolds_of` consumes it.

## Motivation

The last step of the fixed point argument needs the multiplier `κ(q)` of the held solution to
be continuous in the parameter `q`. Continuity follows from a compactness statement: held
solutions at parameters `pₙ → q` have a subsequence whose multipliers converge to the
multipliers of a held solution at `q`. This module proves that statement for an extended
certificate. It serves the fixed point argument that leads from an extended certificate to a
weak profile (question `unforced`); the chains certificate and cell reach it.

## The idea

Let `(fₙ, κₙ)` be held solutions at `pₙ` in `d.params` with `pₙ → q`. The size bounds and the
equation bound `fₙ` in `HH` and `κₙ` in `ℝᵏ`, so a subsequence has `fₙ ⇀ f₀` weakly and
`κₙ → κ₀`. The periods stay in a compact interval of positive numbers, so
`freeInv (d.period pₙ) fₙ` converges weakly to `freeInv (d.period q) f₀`, and by local
compactness the term `productH u u` converges against test fields along a further subsequence.
The convection operator and the defect are continuous in the parameter, so the equation passes
to the limit against every test field, and test fields are dense. The symmetric right sides
form a closed subspace, the pin map has finite rank, and the weighted size and the gradient
supremum are weakly lower semicontinuous; hence `(f₀, κ₀)` is a held solution at `q`.

## Main results

* **all** `Breakdown.Cert.extendedHeldLimitHolds_of`: the proposition `ExtendedHeldLimitHolds`.
  For every extended certificate `d`, every sequence `pₙ` in `d.params` that converges to a
  point `q` of `d.params`, and held solutions `(fₙ, κₙ)` at `pₙ`, there are a strictly
  increasing `φ` and a held solution `(f₀, κ₀)` at `q` with `κ_{φ(n)} → κ₀`. Hypotheses:
  `PeriodContinuityHolds`, `LocalCompactnessHolds`, `ExtendedConvectionContinuityHolds`,
  `ExtendedDataContinuityHolds`, `ProductPairingHolds`, `ProductBoundHolds`, `FreeInvHolds`,
  `ExtendedDataHolds`, `ReadingExistsHolds`, `TestDenseHolds`.

This is the only declaration of the module.

## Relations

The proof uses the lemmas of `NavierStokes.Unforced.Cert.HeldLimit`, among them
`Breakdown.Cert.Internal.HeldLimit.tendsto_inner_productH`,
`Breakdown.Cert.Internal.HeldLimit.sizeZ_le_of_weak` and
`Breakdown.Cert.Internal.HeldLimit.supGrad_le_of_weak`, and the weak compactness of bounded
sequences, `PDE.Analysis.exists_subseq_tendsto_inner_of_norm_le` of
`PDE.Analysis.Topology.Compactness`.
`Breakdown.extended_certificate_orbit_proved` passes the theorem to the assembly, where
`Breakdown.Cert.extendedMultiplierContinuityHolds_of` consumes it.

## What stays open

The ten propositions are hypotheses here; other modules prove them. The theorem gives
convergence of the multipliers along a subsequence only, and it does not say that `fₙ`
converges in norm.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal Topology NNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

open Internal.HeldLimit in
/-- Held solutions at parameters `pₙ → q` have a subsequence whose multipliers converge to those of
a held solution at `q`. This is `ExtendedHeldLimitHolds` for an extended certificate, derived from
ten node propositions. The proof bounds `fₙ` and `κₙ` through the equation and the size bounds,
extracts a weakly convergent subsequence with `exists_subseq_tendsto_inner_of_norm_le` of PDEAtlas,
and passes the equation to the limit against test fields, where the nonlinear term converges by
`tendsto_inner_productH` and the size and sup bounds survive by `sizeZ_le_of_weak` and
`supGrad_le_of_weak`. -/
theorem extendedHeldLimitHolds_of (h1 : PeriodContinuityHolds) (h2 : LocalCompactnessHolds)
    (h3 : ExtendedConvectionContinuityHolds) (h4 : ExtendedDataContinuityHolds)
    (h5 : ProductPairingHolds) (h6 : ProductBoundHolds) (h9 : FreeInvHolds)
    (h11 : ExtendedDataHolds) (h12 : ReadingExistsHolds) (h13 : TestDenseHolds) :
    ExtendedHeldLimitHolds := by
  -- Take parameters `p n` in `d.params` that tend to `q`, and held solutions `f n`, `κ n` at `p n`
  -- (`hsol`).
  intro k d hd p q hp hq hpq f κ hsol
  have hwpos : ∀ y, 0 ≤ d.weightFn y := fun y => hd.weight_pos.le.trans (hd.weightFn_lower y)
  have hadm : IsAdmissibleWeight d.weightFn d.weight :=
    ⟨hd.weight_pos, hd.weightFn_measurable, hd.weightFn_lower, d.weightMax, hd.weightFn_upper⟩
  have hS0 := hd.supBound_pos.le
  have hB0 := hd.sizeBound_nonneg
  -- The bounds of `hsol` give `‖freeInv (d.period (p n)) (f n)‖ ≤ d.supBound + 2 * d.sizeBound`
  -- (`hub`) and `vecNorm (κ n) ≤ 2 * d.sizeBound` (`hvκ`).
  have hsupfin : ∀ n, supGrad (freeInv (d.period (p n)) (f n)) < ⊤ :=
    fun n => lt_of_le_of_lt (hsol n).sup ENNReal.ofReal_lt_top
  have hsupR : ∀ n, (supGrad (freeInv (d.period (p n)) (f n))).toReal ≤ d.supBound :=
    fun n => ENNReal.toReal_le_of_le_ofReal hS0 (hsol n).sup
  have hE : ∀ n, Real.sqrt (energyW d.weightFn (freeInv (d.period (p n)) (f n))) ≤
      2 * d.sizeBound :=
    fun n => (sqrt_energyW_le_sizeZ _ _ (κ n)).trans (hsol n).size
  have hsec : ∀ n, ‖secondCLM (freeInv (d.period (p n)) (f n))‖ ≤ 2 * d.sizeBound := by
    intro n
    calc ‖secondCLM (freeInv (d.period (p n)) (f n))‖
        = Real.sqrt (‖secondCLM (freeInv (d.period (p n)) (f n))‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (energyW d.weightFn (freeInv (d.period (p n)) (f n))) :=
          Real.sqrt_le_sqrt (secondCLM_sq_le hwpos _)
      _ ≤ _ := hE n
  have hgr : ∀ n, ‖gradCLM (freeInv (d.period (p n)) (f n))‖ ≤ d.supBound :=
    fun n => (gradCLM_norm_le _ (hsupfin n)).trans (hsupR n)
  have hub : ∀ n, ‖freeInv (d.period (p n)) (f n)‖ ≤ d.supBound + 2 * d.sizeBound :=
    fun n => (norm_XX_le _).trans (add_le_add (hgr n) (hsec n))
  have hvκ : ∀ n, vecNorm (κ n) ≤ 2 * d.sizeBound :=
    fun n => (vecNorm_le_sizeZ hwpos _ _).trans (hsol n).size
  -- The convection operators at `p n` converge to the one at `q` (`hconvT`), so a constant `Cc`
  -- bounds them, and the equation bounds `‖f n‖` (`hfb`).
  have hpw : Tendsto p atTop (𝓝[d.params] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hpq, Eventually.of_forall hp⟩
  have hconvT : Tendsto (fun n => convection d.toCertificateData (p n)) atTop
      (𝓝 (convection d.toCertificateData q)) :=
    ((h3 d hd) q hq).tendsto.comp hpw
  obtain ⟨Cc, hCc0, hCc⟩ := exists_norm_clm_apply_le_of_tendsto _ _ hconvT
  have hag : 0 ≤ supBoundFactor d.weight := by
    unfold supBoundFactor
    positivity
  have hfb : ∀ n, ‖f n‖ ≤ Cc * (d.supBound + 2 * d.sizeBound) + d.actuatorBound * (2 * d.sizeBound)
      + supBoundFactor d.weight * (2 * d.sizeBound) * d.supBound + d.defectMax := by
    intro n
    have hD := h11 d hd (p n) (hp n)
    have e1 : ‖convection d.toCertificateData (p n) (freeInv (d.period (p n)) (f n))‖ ≤
        Cc * (d.supBound + 2 * d.sizeBound) :=
      (hCc n _).trans (mul_le_mul_of_nonneg_left (hub n) hCc0)
    have e2 : ‖actuatorH d.toCertificateData (κ n)‖ ≤ d.actuatorBound * (2 * d.sizeBound) :=
      (hD.2.2.2.2.1 (κ n)).trans (mul_le_mul_of_nonneg_left (hvκ n) hd.actuatorBound_nonneg)
    have e3 : ‖productH (freeInv (d.period (p n)) (f n)) (freeInv (d.period (p n)) (f n))‖ ≤
        supBoundFactor d.weight * (2 * d.sizeBound) * d.supBound :=
      ((h6 _ _ hadm _ _ (hsupfin n)).2.2).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hE n) hag)
        (hsupR n) ENNReal.toReal_nonneg (mul_nonneg hag (by linarith)))
    have e4 : ‖d.defectH (p n)‖ ≤ d.defectMax := hD.2.2.1.trans (hd.defect_le _ (hp n))
    exact (norm_le_of_add_eq_zero (hsol n).equation).trans
      (add_le_add (add_le_add (add_le_add e1 e2) e3) e4)
  -- Subsequences: `s1` makes `f n` converge weakly to `f₀`, `s2` makes `κ n` converge to `κ₀`, `s3`
  -- makes the product terms converge against test fields.
  obtain ⟨s1, f₀, hs1, -, hw1⟩ := exists_subseq_tendsto_inner_of_norm_le f _ hfb
  obtain ⟨κ₀, -, s2, hs2, hκ2⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : Fin k → ℝ)) (r := 2 * d.sizeBound))
    (x := fun n => κ (s1 n))
    (fun n => mem_closedBall_zero_iff.2 ((norm_le_vecNorm _).trans (hvκ (s1 n))))
  have hsub : insert q (Set.range p) ⊆ d.params :=
    Set.insert_subset_iff.2 ⟨hq, Set.range_subset_iff.2 hp⟩
  obtain ⟨pm, hpm, hmin⟩ := hpq.isCompact_insert_range.exists_isMinOn
    (Set.insert_nonempty q (Set.range p)) (hd.period_continuous.mono hsub)
  have hpa : ∀ n, d.period (p n) ∈ Set.Icc (d.period pm) d.periodMax :=
    fun n => ⟨isMinOn_iff.1 hmin _ (Set.mem_insert_of_mem _ (Set.mem_range_self n)),
      hd.period_le _ (hp n)⟩
  have hPt : Tendsto (fun n => d.period (p n)) atTop (𝓝 (d.period q)) :=
    (hd.period_continuous q hq).tendsto.comp hpw
  obtain ⟨s3, hs3, hprod⟩ := tendsto_inner_productH h1 h2 h5 h9 h12 (d.period pm) d.periodMax
    d.supBound (hd.period_pos pm (hsub hpm)) (fun n => d.period (p (s1 (s2 n)))) (d.period q)
    (fun n => f (s1 (s2 n))) f₀ (fun n => hpa _) (hPt.comp (hs1.comp hs2).tendsto_atTop) _
    (fun n => hfb _) (fun y => (hw1 y).comp hs2.tendsto_atTop) (fun n => (hsol _).sup)
  -- Along `s1 (s2 (s3 n))` the fields `freeInv (d.period (p n)) (f n)` converge weakly to
  -- `freeInv (d.period q) f₀` (`hwu`, from the hypothesis `h1`).
  have hs : StrictMono (fun n => s1 (s2 (s3 n))) := hs1.comp (hs2.comp hs3)
  have hwf : ∀ y, Tendsto (fun n => inner ℝ (f (s1 (s2 (s3 n)))) y) atTop (𝓝 (inner ℝ f₀ y)) :=
    fun y => ((hw1 y).comp hs2.tendsto_atTop).comp hs3.tendsto_atTop
  have hκ : Tendsto (fun n => κ (s1 (s2 (s3 n)))) atTop (𝓝 κ₀) := hκ2.comp hs3.tendsto_atTop
  have hps : Tendsto (fun n => p (s1 (s2 (s3 n)))) atTop (𝓝[d.params] q) :=
    hpw.comp hs.tendsto_atTop
  have hwu : ∀ y, Tendsto (fun n => inner ℝ (freeInv (d.period (p (s1 (s2 (s3 n)))))
      (f (s1 (s2 (s3 n))))) y) atTop (𝓝 (inner ℝ (freeInv (d.period q) f₀) y)) :=
    h1 (fun n => d.period (p (s1 (s2 (s3 n))))) (d.period q) (fun n => f (s1 (s2 (s3 n)))) f₀
      (hd.period_pos q hq) (fun n => hd.period_pos _ (hp _)) (hPt.comp hs.tendsto_atTop)
      ⟨_, fun n => hfb _⟩ hwf
  -- The pair `f₀`, `κ₀` is a held solution at `q`, in five parts. First part: `f₀` lies in
  -- `invariantHH d.symmetries`, a closed convex set.
  refine ⟨fun n => s1 (s2 (s3 n)), hs, f₀, κ₀, ⟨?_, ?_, ?_, ?_, ?_⟩, hκ⟩
  · exact mem_of_weak_limit (invariantHH d.symmetries : Set HH) (Submodule.convex _)
      (isClosed_invariant _) (fun n => f (s1 (s2 (s3 n)))) (fun n => (hsol _).invariant) f₀ hwf
  -- Second part, the equation: the hypothesis `h13` reduces it to test fields, where its five terms
  -- converge (`hA`, `hB`, `hC`, `hprod`, `hDf`).
  · apply h13
    intro g hg
    have hA := hwf (testInHH g)
    have hB := tendsto_inner_clm_apply (fun n => convection d.toCertificateData (p (s1 (s2 (s3 n)))))
      (convection d.toCertificateData q) _ _ _ (hconvT.comp hs.tendsto_atTop) (fun n => hub _) hwu
      (testInHH g)
    have hC : Tendsto (fun n => inner ℝ (actuatorH d.toCertificateData (κ (s1 (s2 (s3 n)))))
        (testInHH g)) atTop (𝓝 (inner ℝ (actuatorH d.toCertificateData κ₀) (testInHH g))) :=
      (((actuatorH d.toCertificateData).continuous.tendsto κ₀).comp hκ).inner tendsto_const_nhds
    have hDf : Tendsto (fun n => inner ℝ (d.defectH (p (s1 (s2 (s3 n))))) (testInHH g)) atTop
        (𝓝 (inner ℝ (d.defectH q) (testInHH g))) :=
      (((h4 d hd).2 g hg) q hq).tendsto.comp hps
    exact inner_sum_eq_zero_of_tendsto (testInHH g) (fun n => f (s1 (s2 (s3 n))))
      (fun n => convection d.toCertificateData (p (s1 (s2 (s3 n))))
        (freeInv (d.period (p (s1 (s2 (s3 n))))) (f (s1 (s2 (s3 n))))))
      (fun n => actuatorH d.toCertificateData (κ (s1 (s2 (s3 n)))))
      (fun n => productH (freeInv (d.period (p (s1 (s2 (s3 n))))) (f (s1 (s2 (s3 n)))))
        (freeInv (d.period (p (s1 (s2 (s3 n))))) (f (s1 (s2 (s3 n))))))
      (fun n => d.defectH (p (s1 (s2 (s3 n))))) _ _ _ _ _ hA hB hC (hprod g hg) hDf
      (fun n => (hsol _).equation)
  -- Parts three to five: the pin map passes to the weak limit (`d.targetGap` is continuous by
  -- hypothesis `h4`), as do the bounds on size and `supGrad`.
  · have ha := tendsto_clm_of_weak (pinMap d.toCertificateData) _ _ hwu
    have hb : Tendsto (fun n => d.targetGap (p (s1 (s2 (s3 n))))) atTop (𝓝 (d.targetGap q)) :=
      ((h4 d hd).1 q hq).tendsto.comp hps
    exact tendsto_nhds_unique ha (hb.congr fun n => (hsol _).pins.symm)
  · exact sizeZ_le_of_weak hadm _ _ _ _ hwu hκ _ (fun n => (hsol _).size)
  · exact supGrad_le_of_weak _ _ _ hwu (fun n => (hsol _).sup)

end Breakdown.Cert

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
public import NavierStokes.Unforced.Cert.HeldLimitReadings
public import NavierStokes.Unforced.Cert.HeldLimitProducts
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.LinearAlgebra.InnerProduct
public import PDE.Analysis.LinearAlgebra.LinearMap
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.Topology.Compactness
public import PDE.Analysis.Topology.Limits

/-!
# Limits of held solutions along a sequence of parameters, first form of a certificate

Held solutions at parameters `pₙ → q` have a subsequence whose multipliers converge to the
multipliers of a held solution at `q`. The main result is `Breakdown.Cert.heldLimitHolds_of`: for
the first form of a certificate it derives this statement, `HeldLimitHolds`, from thirteen
propositions taken as hypotheses, among them `LocalCompactnessHolds`.
`Breakdown.certificate_orbit_proved` passes it to the assembly, where
`Breakdown.Cert.multiplierContinuityHolds_of` uses it for the continuity of the multiplier in the
parameter. `NavierStokes.Unforced.Cert.ExtendedHeldLimit` reuses
`Breakdown.Cert.Internal.HeldLimit.tendsto_inner_productH`.

## Motivation

The multiplier `κ(p)` of the held solution has to be continuous in the parameter `p`, because
the last step of the fixed point argument looks for a zero of `p ↦ d.multiplier p + κ(p)`.
Continuity follows from a compactness statement: held solutions at parameters `pₙ → q` have a
subsequence whose multipliers converge to the multipliers of a held solution at `q`. This
module proves that statement for the first form of a certificate, with the functional analysis
that the extended form reuses. It serves the fixed point argument that leads from a
certificate to a weak profile (question `unforced`); the chains certificate and cell reach it.

## The idea

Held solutions `(fₙ, κₙ)` at `pₙ` are bounded by the size bounds and the equation, so a
subsequence has `fₙ ⇀ f₀` weakly in `HH` and `κₙ → κ₀`. The linear terms of the equation
converge weakly, because the convection operator is continuous in the parameter in norm and
the defect is continuous against test fields. The nonlinear term `(u·∇)u` is a product of two
weakly convergent factors; local compactness gives, along a further subsequence, convergence
of the velocity and of the gradient in `L²` of a period times a ball, which suffices against a
test field. So the limit satisfies the equation against every test field, and test fields are
dense in `HH`. The constraints survive the weak limit: the symmetric right sides form a closed
subspace, the pin map has finite rank, the weighted size is a norm, and the bound of the
gradient supremum defines a closed convex set.

## Main results

* **all** `Breakdown.Cert.heldLimitHolds_of`: the proposition `HeldLimitHolds`. For every
  certificate `d` of the first form, every sequence `pₙ` in `d.box` that converges to `q` in
  `d.box`, and held solutions `(fₙ, κₙ)` at `pₙ`, there are a strictly increasing `φ` and a
  held solution `(f₀, κ₀)` at `q` with `κ_{φ(n)} → κ₀`. Hypotheses: `PeriodContinuityHolds`,
  `LocalCompactnessHolds`, `ConvectionContinuityHolds`, `DataContinuityHolds`,
  `ProductPairingHolds`, `ProductBoundHolds`, `HeldMetricHolds`, `InvarianceHolds`,
  `FreeInvHolds`, `ConvectionHolds`, `DataHolds`, `ReadingExistsHolds`, `TestDenseHolds`; the
  proof does not use `HeldMetricHolds`, `InvarianceHolds` and `ConvectionHolds`.
* **all** `Breakdown.Cert.Internal.HeldLimit.tendsto_inner_productH`: let the periods `Pₙ` lie
  in `[a, b]` with `a > 0` and converge to `P₀`, let `fₙ` be bounded with `fₙ ⇀ f₀` weakly, and
  let the gradient suprema of `uₙ = freeInv Pₙ fₙ` be at most `S`. Then along a subsequence
  `⟨productH uₙ uₙ, testInHH φ⟩ → ⟨productH u₀ u₀, testInHH φ⟩` for every test field `φ`.
  Hypotheses: `PeriodContinuityHolds`, `LocalCompactnessHolds`, `ProductPairingHolds`,
  `FreeInvHolds`, `ReadingExistsHolds`.
* **general lemma** `Breakdown.Cert.Internal.HeldLimit.sizeZ_le_of_weak`,
  `Breakdown.Cert.Internal.HeldLimit.supGrad_le_of_weak`: if `uₙ ⇀ u₀` weakly in `XX` and
  `κₙ → κ₀`, a common bound of `sizeZ w uₙ κₙ` (for an admissible weight) or of `supGrad uₙ`
  holds for the limit.
* **general lemma** `Breakdown.Cert.Internal.HeldLimit.tendsto_integral_apply`: if measurable
  periodic velocities and gradients converge locally (`IsLocalReadingLimit`), then
  `∫ ⟨Gₙ vₙ, φ⟩ → ∫ ⟨G₀ v₀, φ⟩` for every test field `φ`.

The other 47 public declarations write the weighted energy as a sum of squared norms of
bounded operators, show that a ball of `L^∞` is closed and convex in `L²`, and prove
elementary inequalities.

## Relations

The module uses `PDE.Analysis.exists_subseq_tendsto_inner_of_norm_le` of
`PDE.Analysis.Topology.Compactness` for weak limits of bounded sequences,
`NavierStokes.Unforced.Cert.HeldLimitReadings` for the local convergence of readings and
`NavierStokes.Unforced.Cert.HeldLimitProducts` for the limit of products.
`Breakdown.certificate_orbit_proved` passes the theorem to the assembly, where
`Breakdown.Cert.multiplierContinuityHolds_of` consumes it.
`Breakdown.Cert.extendedHeldLimitHolds_of` reuses 15 of the lemmas for the extended form.

The module uses the shared lemmas `PDE.Analysis.tendsto_inner_clm_apply` and
`PDE.Analysis.tendsto_clm_of_weak` of `PDE.Analysis.Topology.Limits`, and
`PDE.Analysis.inner_sum_eq_zero_of_tendsto` and `PDE.Analysis.quadratic_le_of_weak` of
`PDE.Analysis.LinearAlgebra.InnerProduct`.

## What stays open

The propositions are hypotheses here; other modules prove them. The theorem gives convergence
of the multipliers along a subsequence only, and it does not say that `fₙ` converges in norm.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal Topology NNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.HeldLimit

theorem weighted_integral_nonneg {w : Space → ℝ} (hw : ∀ y, 0 ≤ w y) (u : XX) :
    0 ≤ ∫ t, sliceWeightedGrad w (gradPart ((u : UnitAddCircle → XBar) t)) := by
  apply integral_nonneg
  intro t
  apply integral_nonneg
  intro y
  exact mul_nonneg (hw y) (Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem secondCLM_sq_le {w : Space → ℝ} (hw : ∀ y, 0 ≤ w y) (u : XX) :
    ‖secondCLM u‖ ^ 2 ≤ energyW w u := by
  have h := weighted_integral_nonneg hw u
  unfold energyW
  linarith

theorem gradCLM_norm_le (u : XX) (h : supGrad u < ⊤) : ‖gradCLM u‖ ≤ (supGrad u).toReal := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨by rw [AddCircle.measure_univ]; simp⟩
  exact norm_compLpL_le_toReal_eLpNorm_top gradPart u h

theorem supGrad_le_of_weak (S : ℝ) (u : ℕ → XX) (u₀ : XX)
    (hw : ∀ y, Tendsto (fun n => inner ℝ (u n) y) atTop (𝓝 (inner ℝ u₀ y)))
    (hS : ∀ n, supGrad (u n) ≤ ENNReal.ofReal S) : supGrad u₀ ≤ ENNReal.ofReal S := by
  rw [supGrad_eq]
  exact eLpNorm_top_le_of_weak_limit gradCLM _ u u₀ hw fun n => by
    rw [← supGrad_eq]
    exact hS n

def weightedVolume (w : Space → ℝ) : Measure Space :=
  volume.withDensity (fun y => ((w y).toNNReal : ℝ≥0∞))

theorem weightedVolume_le {w : Space → ℝ} {C : ℝ} (hC : ∀ y, w y ≤ C) :
    weightedVolume w ≤ ENNReal.ofReal C • volume := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [weightedVolume, withDensity_apply _ hs, smul_apply, smul_eq_mul,
    ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun y _ => ENNReal.ofReal_le_ofReal (hC y)

theorem memLp_weighted {w : Space → ℝ} {C : ℝ} (hC : ∀ y, w y ≤ C) (g : L2R) :
    MemLp (g : Space → Space) 2 (weightedVolume w) :=
  (Lp.memLp g).of_measure_le_smul ENNReal.ofReal_ne_top (weightedVolume_le hC)

theorem ae_weighted {w : Space → ℝ} {P : Space → Prop} (h : ∀ᵐ y, P y) :
    ∀ᵐ y ∂(weightedVolume w), P y :=
  (withDensity_absolutelyContinuous _ _).ae_le h

def weightedLin {w : Space → ℝ} {C : ℝ} (hC : ∀ y, w y ≤ C) :
    L2R →ₗ[ℝ] Lp Space 2 (weightedVolume w) where
  toFun g := (memLp_weighted hC g).toLp g
  map_add' g h := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_weighted (Lp.coeFn_add g h))
  map_smul' a g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_weighted (Lp.coeFn_smul a g))

theorem weightedLin_norm_le {w : Space → ℝ} {C : ℝ} (hC : ∀ y, w y ≤ C) (g : L2R) :
    ‖weightedLin hC g‖ ≤ (ENNReal.ofReal C ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * ‖g‖ := by
  change ‖(memLp_weighted hC g).toLp g‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top g)) ?_
  calc eLpNorm (g : Space → Space) 2 (weightedVolume w)
      ≤ eLpNorm (g : Space → Space) 2 (ENNReal.ofReal C • volume) :=
        eLpNorm_mono_measure _ (weightedVolume_le hC)
    _ = _ := by rw [eLpNorm_smul_measure_of_ne_top (by simp) _ _ (Lp.aestronglyMeasurable g)]; rfl

def weightedCLM {w : Space → ℝ} {C : ℝ} (hC : ∀ y, w y ≤ C) :
    L2R →L[ℝ] Lp Space 2 (weightedVolume w) :=
  (weightedLin hC).mkContinuous _ (weightedLin_norm_le hC)

theorem weightedCLM_norm_sq {w : Space → ℝ} (hw0 : ∀ y, 0 ≤ w y) (hwm : Measurable w) {C : ℝ}
    (hC : ∀ y, w y ≤ C) (g : L2R) :
    ‖weightedCLM hC g‖ ^ 2 = ∫ y, w y * ‖(g : Space → Space) y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have e : (weightedCLM hC g : Space → Space) =ᵐ[weightedVolume w] (g : Space → Space) :=
    MemLp.coeFn_toLp (memLp_weighted hC g)
  rw [integral_congr_ae (g := fun y => ‖(g : Space → Space) y‖ ^ 2)
    (e.mono fun y hy => by simp only [hy, real_inner_self_eq_norm_sq])]
  rw [weightedVolume, integral_withDensity_eq_integral_smul (hwm.real_toNNReal)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hw0 y), smul_eq_mul]

theorem sliceWeightedGrad_eq {w : Space → ℝ} (hwm : Measurable w) {C : ℝ} (hC : ∀ y, w y ≤ C)
    (hw0 : ∀ y, 0 ≤ w y) (h : Freq.X) :
    sliceWeightedGrad w h = ∑ j : Fin 3, ‖weightedCLM hC (partialX j h)‖ ^ 2 := by
  unfold sliceWeightedGrad
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => Freq.integrable_weight_mul_sq hwm hC hw0 _]
  exact Finset.sum_congr rfl fun j _ => (weightedCLM_norm_sq hw0 hwm hC _).symm

def weightedGradPart {w : Space → ℝ} {C : ℝ} (hC : ∀ y, w y ≤ C) (j : Fin 3) :
    XBar →L[ℝ] Lp Space 2 (weightedVolume w) :=
  (weightedCLM hC).comp ((partialX j).comp gradPart)

theorem weighted_slice_eq {w : Space → ℝ} (hwm : Measurable w) {C : ℝ} (hC : ∀ y, w y ≤ C)
    (hw0 : ∀ y, 0 ≤ w y) (q : XBar) :
    sliceWeightedGrad w (gradPart q) = ∑ j : Fin 3, ‖weightedGradPart hC j q‖ ^ 2 :=
  sliceWeightedGrad_eq hwm hC hw0 _

theorem weighted_integral_eq {w : Space → ℝ} (hwm : Measurable w) {C : ℝ} (hC : ∀ y, w y ≤ C)
    (hw0 : ∀ y, 0 ≤ w y) (u : XX) :
    ∫ t, sliceWeightedGrad w (gradPart ((u : UnitAddCircle → XBar) t)) =
      ∑ j : Fin 3, ‖(weightedGradPart hC j).compLpL 2 volume u‖ ^ 2 := by
  calc ∫ t, sliceWeightedGrad w (gradPart ((u : UnitAddCircle → XBar) t))
      = ∫ t, ∑ j : Fin 3, ‖weightedGradPart hC j ((u : UnitAddCircle → XBar) t)‖ ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun t => weighted_slice_eq hwm hC hw0 _)
    _ = _ := integral_sum_norm_sq_compLpL_fin_three (weightedGradPart hC) u

theorem energyW_eq {w : Space → ℝ} (hwm : Measurable w) {C : ℝ} (hC : ∀ y, w y ≤ C)
    (hw0 : ∀ y, 0 ≤ w y) (v : XX) : energyW w v = ‖secondCLM v‖ ^ 2 +
      ∑ j : Fin 3, ‖(weightedGradPart hC j).compLpL 2 volume v‖ ^ 2 :=
  congrArg (fun x => ‖secondCLM v‖ ^ 2 + x) (weighted_integral_eq hwm hC hw0 v)

/-- A common bound of the weighted size `sizeZ` passes to a weak limit. If `uₙ ⇀ u₀` weakly in `XX`,
`κₙ → κ₀`, the weight `w` is admissible and `sizeZ w uₙ κₙ ≤ B` for every `n`, then
`sizeZ w u₀ κ₀ ≤ B`. The proof writes the weighted energy as a sum of squared norms of bounded
operators (`energyW_eq`) and applies the general lemma `sqrt_quadratic_le_of_weak`. -/
theorem sizeZ_le_of_weak {k : ℕ} {w : Space → ℝ} {w₀ : ℝ} (hw : IsAdmissibleWeight w w₀)
    (u : ℕ → XX) (u₀ : XX) (κ : ℕ → Fin k → ℝ) (κ₀ : Fin k → ℝ)
    (hu : ∀ y, Tendsto (fun n => inner ℝ (u n) y) atTop (𝓝 (inner ℝ u₀ y)))
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (B : ℝ) (hB : ∀ n, sizeZ w (u n) (κ n) ≤ B) :
    sizeZ w u₀ κ₀ ≤ B := by
  obtain ⟨hw₀, hwm, hlow, C, hC⟩ := hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => hw₀.le.trans (hlow y)
  have hE := energyW_eq hwm hC hw0
  have hB' : ∀ n, Real.sqrt (‖secondCLM (u n)‖ ^ 2 +
      ∑ j : Fin 3, ‖(weightedGradPart hC j).compLpL 2 volume (u n)‖ ^ 2 + ∑ i, κ n i ^ 2) ≤ B :=
    fun n => by
      rw [← hE]
      exact hB n
  have h := sqrt_quadratic_le_of_weak secondCLM (fun j => (weightedGradPart hC j).compLpL 2 volume)
    u u₀ hu κ κ₀ hκ B hB'
  rw [← hE] at h
  exact h

theorem periodBallLIntegral_mono {R : ℝ} {f g : ℝ → Space → ℝ} (h : ∀ σ y, f σ y ≤ g σ y) :
    periodBallLIntegral R f ≤ periodBallLIntegral R g := by
  unfold periodBallLIntegral
  exact lintegral_mono fun σ => lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h σ y)

theorem sq_component_le (x : Space) (j : Fin 3) : ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x j) 2

/-- Local convergence of `v` and `G` gives convergence of `∫ vⱼ ⟨G eⱼ, φ⟩` for every test field `φ`.
For measurable fields `vₙ`, `Gₙ` of period one in time with `IsLocalReadingLimit v G v₀ G₀` and an
index `j`, the functions `(vₙ)ⱼ ⟨gradColumn (G n) j, φ⟩` are integrable for large `n`, the limit
function is integrable, and the integrals over `ℝ × ℝ³` converge. The proof is
`scalar_product_integral_tendsto` applied to `sₙ = (vₙ)ⱼ` and `cₙ = gradColumn (G n) j`, where
`sq_component_le` bounds a component by the whole vector. -/
theorem column_integral_tendsto (v : ℕ → VelField) (G : ℕ → GradField) (v₀ : VelField)
    (G₀ : GradField)
    (hv : ∀ n, AEStronglyMeasurable (fun z : ℝ × Space => v n z.1 z.2) volume)
    (hG : ∀ n, AEStronglyMeasurable (fun z : ℝ × Space => G n z.1 z.2) volume)
    (hv₀ : AEStronglyMeasurable (fun z : ℝ × Space => v₀ z.1 z.2) volume)
    (hG₀ : AEStronglyMeasurable (fun z : ℝ × Space => G₀ z.1 z.2) volume)
    (hpv : ∀ n, IsTimePeriodic (v n)) (hpG : ∀ n, IsTimePeriodic (G n))
    (hpv₀ : IsTimePeriodic v₀) (hpG₀ : IsTimePeriodic G₀)
    (hloc : IsLocalReadingLimit v G v₀ G₀)
    (φ : ℝ → Space → Space) (hφ : IsSpaceTimeTestField φ) (j : Fin 3) :
    (∀ᶠ n in atTop, Integrable (fun z : ℝ × Space =>
      (v n z.1 z.2) j * inner ℝ (gradColumn (G n) j z.1 z.2) (φ z.1 z.2))) ∧
    Integrable (fun z : ℝ × Space => (v₀ z.1 z.2) j * inner ℝ (gradColumn G₀ j z.1 z.2) (φ z.1 z.2)) ∧
    Tendsto (fun n => ∫ z : ℝ × Space,
      (v n z.1 z.2) j * inner ℝ (gradColumn (G n) j z.1 z.2) (φ z.1 z.2)) atTop
      (𝓝 (∫ z : ℝ × Space, (v₀ z.1 z.2) j * inner ℝ (gradColumn G₀ j z.1 z.2) (φ z.1 z.2))) :=
  scalar_product_integral_tendsto (fun n σ y => (v n σ y) j) (fun n => gradColumn (G n) j)
    (fun σ y => (v₀ σ y) j) (gradColumn G₀ j)
    (fun n => (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable (hv n))
    (fun n => (ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp_aestronglyMeasurable (hG n))
    ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hv₀)
    ((ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp_aestronglyMeasurable hG₀)
    (fun n σ y => by simp only [hpv n σ y]) (fun n σ y => by simp only [gradColumn, hpG n σ y])
    (fun σ y => by simp only [hpv₀ σ y]) (fun σ y => by simp only [gradColumn, hpG₀ σ y])
    (fun R hR => lt_of_le_of_lt (periodBallLIntegral_mono fun σ y => sq_component_le _ j)
      (hloc R hR).1)
    (fun R hR => (hloc R hR).2.1 j)
    (fun R hR => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hloc R hR).2.2.1
      (fun _ => zero_le) (fun n => periodBallLIntegral_mono fun σ y => by
        have := sq_component_le (v n σ y - v₀ σ y) j
        simpa only [PiLp.sub_apply] using this))
    (fun R hR => (hloc R hR).2.2.2 j) φ hφ

theorem inner_apply_eq_sum (A : Space →L[ℝ] Space) (x w : Space) :
    inner ℝ (A x) w = ∑ j : Fin 3, x j * inner ℝ (A (unitVector j)) w := by
  rw [clm_expand A x, sum_inner]
  exact Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _

/-- If `vₙ` and `Gₙ` converge locally, then `∫ ⟨Gₙ vₙ, φ⟩ → ∫ ⟨G₀ v₀, φ⟩` for every test field `φ`.
The fields are measurable and of period one in time, and the local convergence is
`IsLocalReadingLimit v G v₀ G₀`. The proof expands `⟨G v, φ⟩` as the sum over `j` of `vⱼ ⟨G eⱼ, φ⟩`
(`inner_apply_eq_sum`) and applies `column_integral_tendsto` to each term. -/
theorem tendsto_integral_apply (v : ℕ → VelField) (G : ℕ → GradField) (v₀ : VelField)
    (G₀ : GradField)
    (hv : ∀ n, AEStronglyMeasurable (fun z : ℝ × Space => v n z.1 z.2) volume)
    (hG : ∀ n, AEStronglyMeasurable (fun z : ℝ × Space => G n z.1 z.2) volume)
    (hv₀ : AEStronglyMeasurable (fun z : ℝ × Space => v₀ z.1 z.2) volume)
    (hG₀ : AEStronglyMeasurable (fun z : ℝ × Space => G₀ z.1 z.2) volume)
    (hpv : ∀ n, IsTimePeriodic (v n)) (hpG : ∀ n, IsTimePeriodic (G n))
    (hpv₀ : IsTimePeriodic v₀) (hpG₀ : IsTimePeriodic G₀)
    (hloc : IsLocalReadingLimit v G v₀ G₀)
    (φ : ℝ → Space → Space) (hφ : IsSpaceTimeTestField φ) :
    Tendsto (fun n => ∫ z : ℝ × Space, inner ℝ (G n z.1 z.2 (v n z.1 z.2)) (φ z.1 z.2)) atTop
      (𝓝 (∫ z : ℝ × Space, inner ℝ (G₀ z.1 z.2 (v₀ z.1 z.2)) (φ z.1 z.2))) := by
  have hc := fun j => column_integral_tendsto v G v₀ G₀ hv hG hv₀ hG₀ hpv hpG hpv₀ hpG₀ hloc φ hφ j
  have hall : ∀ᶠ n in atTop, ∀ j : Fin 3, Integrable (fun z : ℝ × Space =>
      (v n z.1 z.2) j * inner ℝ (gradColumn (G n) j z.1 z.2) (φ z.1 z.2)) :=
    eventually_all.2 fun j => (hc j).1
  have e : (fun n => ∑ j : Fin 3, ∫ z : ℝ × Space,
      (v n z.1 z.2) j * inner ℝ (gradColumn (G n) j z.1 z.2) (φ z.1 z.2)) =ᶠ[atTop]
      fun n => ∫ z : ℝ × Space, inner ℝ (G n z.1 z.2 (v n z.1 z.2)) (φ z.1 z.2) := by
    filter_upwards [hall] with n hn
    rw [← integral_finsetSum _ fun j _ => hn j]
    exact (integral_congr_ae (Eventually.of_forall fun z => inner_apply_eq_sum _ _ _)).symm
  have e₀ : ∫ z : ℝ × Space, inner ℝ (G₀ z.1 z.2 (v₀ z.1 z.2)) (φ z.1 z.2) =
      ∑ j : Fin 3, ∫ z : ℝ × Space,
        (v₀ z.1 z.2) j * inner ℝ (gradColumn G₀ j z.1 z.2) (φ z.1 z.2) := by
    rw [← integral_finsetSum _ fun j _ => (hc j).2.1]
    exact integral_congr_ae (Eventually.of_forall fun z => inner_apply_eq_sum _ _ _)
  rw [e₀]
  exact (tendsto_finsetSum _ fun j _ => (hc j).2.2).congr' e

/-- Local convergence of the readings gives convergence of the nonlinear term against a test field.
For `uₙ = freeInv (P (ψ n)) (f (ψ n))` and `u₀ = freeInv P₀ f₀` with finite `supGrad`, if the
readings of `uₙ` converge locally to the reading of `u₀`, then `⟨productH uₙ uₙ, testInHH φ⟩ →
⟨productH u₀ u₀, testInHH φ⟩` for every test field `φ`. The proof turns both sides into integrals of
`⟨G v, φ⟩` over `ℝ × ℝ³` by the hypothesis `ProductPairingHolds`, takes measurability and
periodicity of the readings from the hypothesis `ReadingExistsHolds`, and applies
`tendsto_integral_apply`. -/
theorem tendsto_inner_productH_of_local (h5 : ProductPairingHolds) (h12 : ReadingExistsHolds)
    (P : ℕ → ℝ) (P₀ : ℝ) (f : ℕ → HH) (f₀ : HH) (ψ : ℕ → ℕ)
    (hSn : ∀ n, supGrad (freeInv (P (ψ n)) (f (ψ n))) < ⊤) (hS₀ : supGrad (freeInv P₀ f₀) < ⊤)
    (hloc : IsLocalReadingLimit (fun n => (readingOf (freeInv (P (ψ n)) (f (ψ n)))).1)
      (fun n => (readingOf (freeInv (P (ψ n)) (f (ψ n)))).2.1) (readingOf (freeInv P₀ f₀)).1
      (readingOf (freeInv P₀ f₀)).2.1)
    (φ : ℝ → Space → Space) (hφ : IsSpaceTimeTestField φ) :
    Tendsto (fun n => inner ℝ (productH (freeInv (P (ψ n)) (f (ψ n)))
        (freeInv (P (ψ n)) (f (ψ n)))) (testInHH φ)) atTop
      (𝓝 (inner ℝ (productH (freeInv P₀ f₀) (freeInv P₀ f₀)) (testInHH φ))) := by
  have e : ∀ n, inner ℝ (productH (freeInv (P (ψ n)) (f (ψ n))) (freeInv (P (ψ n)) (f (ψ n))))
      (testInHH φ) = ∫ z : ℝ × Space,
        inner ℝ ((readingOf (freeInv (P (ψ n)) (f (ψ n)))).2.1 z.1 z.2
          ((readingOf (freeInv (P (ψ n)) (f (ψ n)))).1 z.1 z.2)) (φ z.1 z.2) :=
    fun n => h5 _ _ (hSn n) φ hφ
  have e₀ : inner ℝ (productH (freeInv P₀ f₀) (freeInv P₀ f₀)) (testInHH φ) =
      ∫ z : ℝ × Space, inner ℝ ((readingOf (freeInv P₀ f₀)).2.1 z.1 z.2
        ((readingOf (freeInv P₀ f₀)).1 z.1 z.2)) (φ z.1 z.2) := h5 _ _ hS₀ φ hφ
  have r := fun n => isReadingOf_readingOf h12 (freeInv (P (ψ n)) (f (ψ n)))
  have r₀ := isReadingOf_readingOf h12 (freeInv P₀ f₀)
  have key : Tendsto (fun n => inner ℝ (productH (freeInv (P (ψ n)) (f (ψ n)))
      (freeInv (P (ψ n)) (f (ψ n)))) (testInHH φ)) atTop
      (𝓝 (∫ z : ℝ × Space, inner ℝ ((readingOf (freeInv P₀ f₀)).2.1 z.1 z.2
        ((readingOf (freeInv P₀ f₀)).1 z.1 z.2)) (φ z.1 z.2))) := by
    refine Tendsto.congr (fun n => (e n).symm) ?_
    exact tendsto_integral_apply (fun n => (readingOf (freeInv (P (ψ n)) (f (ψ n)))).1)
      (fun n => (readingOf (freeInv (P (ψ n)) (f (ψ n)))).2.1) (readingOf (freeInv P₀ f₀)).1
      (readingOf (freeInv P₀ f₀)).2.1 (fun n => (r n).measurable_velocity)
      (fun n => (r n).measurable_gradient) r₀.measurable_velocity r₀.measurable_gradient
      (fun n => (r n).periodic_velocity) (fun n => (r n).periodic_gradient)
      r₀.periodic_velocity r₀.periodic_gradient hloc φ hφ
  exact (congrArg (fun x : ℝ => Tendsto (fun n => inner ℝ (productH (freeInv (P (ψ n)) (f (ψ n)))
    (freeInv (P (ψ n)) (f (ψ n)))) (testInHH φ)) atTop (𝓝 x)) e₀).mpr key

/-- Along a subsequence the nonlinear term of `uₙ = freeInv Pₙ fₙ` converges against every test
field. Under five hypotheses such as `LocalCompactnessHolds`, if `Pₙ` lies in `[a, b]` with `a > 0`
and converges to `P₀`, `fₙ` is bounded with `fₙ ⇀ f₀` weakly in `HH`, and `supGrad uₙ ≤ S`, then
`⟨productH uₙ uₙ, testInHH φ⟩ → ⟨productH u₀ u₀, testInHH φ⟩` along one subsequence for all test
fields `φ`, where `u₀ = freeInv P₀ f₀`. The proof takes the subsequence from
`reading_tendsto_local`, bounds `supGrad u₀` by `supGrad_le_of_weak`, and applies
`tendsto_inner_productH_of_local`. -/
theorem tendsto_inner_productH (h1 : PeriodContinuityHolds) (h2 : LocalCompactnessHolds)
    (h5 : ProductPairingHolds) (h9 : FreeInvHolds) (h12 : ReadingExistsHolds) (a b S : ℝ)
    (ha : 0 < a) (P : ℕ → ℝ) (P₀ : ℝ) (f : ℕ → HH) (f₀ : HH) (hP : ∀ n, P n ∈ Set.Icc a b)
    (hP₀ : Tendsto P atTop (𝓝 P₀)) (C : ℝ) (hC : ∀ n, ‖f n‖ ≤ C)
    (hw : ∀ y, Tendsto (fun n => inner ℝ (f n) y) atTop (𝓝 (inner ℝ f₀ y)))
    (hS : ∀ n, supGrad (freeInv (P n) (f n)) ≤ ENNReal.ofReal S) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ φ, IsSpaceTimeTestField φ →
      Tendsto (fun n => inner ℝ (productH (freeInv (P (ψ n)) (f (ψ n)))
          (freeInv (P (ψ n)) (f (ψ n)))) (testInHH φ)) atTop
        (𝓝 (inner ℝ (productH (freeInv P₀ f₀) (freeInv P₀ f₀)) (testInHH φ))) := by
  have hP₀a : P₀ ∈ Set.Icc a b :=
    isClosed_Icc.mem_of_tendsto hP₀ (Eventually.of_forall hP)
  have hwu : ∀ y, Tendsto (fun n => inner ℝ (freeInv (P n) (f n)) y) atTop
      (𝓝 (inner ℝ (freeInv P₀ f₀) y)) :=
    h1 P P₀ f f₀ (ha.trans_le hP₀a.1) (fun n => ha.trans_le (hP n).1) hP₀ ⟨C, hC⟩ hw
  have hS₀ : supGrad (freeInv P₀ f₀) < ⊤ :=
    lt_of_le_of_lt (supGrad_le_of_weak S _ _ hwu hS) ENNReal.ofReal_lt_top
  exact (reading_tendsto_local h1 h2 h9 h12 a b ha P P₀ f f₀ hP hP₀ C hC hw).imp fun ψ h =>
    ⟨h.1, tendsto_inner_productH_of_local h5 h12 P P₀ f f₀ ψ
      (fun n => lt_of_le_of_lt (hS (ψ n)) ENNReal.ofReal_lt_top) hS₀ h.2⟩

end Internal.HeldLimit

open Internal.HeldLimit in
theorem heldLimitHolds_of (h1 : PeriodContinuityHolds) (h2 : LocalCompactnessHolds)
    (h3 : ConvectionContinuityHolds) (h4 : DataContinuityHolds) (h5 : ProductPairingHolds)
    (h6 : ProductBoundHolds) (_h7 : HeldMetricHolds) (_h8 : InvarianceHolds) (h9 : FreeInvHolds)
    (_h10 : ConvectionHolds) (h11 : DataHolds) (h12 : ReadingExistsHolds) (h13 : TestDenseHolds) :
    HeldLimitHolds := by
  intro k d hd p q hp hq hpq f κ hsol
  have hwpos : ∀ y, 0 ≤ d.weightFn y := fun y => hd.weight_pos.le.trans (hd.weightFn_lower y)
  have hadm : IsAdmissibleWeight d.weightFn d.weight :=
    ⟨hd.weight_pos, hd.weightFn_measurable, hd.weightFn_lower, d.weightMax, hd.weightFn_upper⟩
  have hS0 := hd.supBound_pos.le
  have hB0 := hd.sizeBound_nonneg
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
  have hpw : Tendsto p atTop (𝓝[d.box] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hpq, Eventually.of_forall hp⟩
  have hconvT : Tendsto (fun n => convection d (p n)) atTop (𝓝 (convection d q)) :=
    ((h3 d hd) q hq).tendsto.comp hpw
  obtain ⟨Cc, hCc0, hCc⟩ := exists_norm_clm_apply_le_of_tendsto _ _ hconvT
  have hag : 0 ≤ supBoundFactor d.weight := by
    unfold supBoundFactor
    positivity
  have hfb : ∀ n, ‖f n‖ ≤ Cc * (d.supBound + 2 * d.sizeBound) + d.actuatorBound * (2 * d.sizeBound)
      + supBoundFactor d.weight * (2 * d.sizeBound) * d.supBound + d.defectMax := by
    intro n
    have hD := h11 d hd (p n) (hp n)
    have e1 : ‖convection d (p n) (freeInv (d.period (p n)) (f n))‖ ≤
        Cc * (d.supBound + 2 * d.sizeBound) :=
      (hCc n _).trans (mul_le_mul_of_nonneg_left (hub n) hCc0)
    have e2 : ‖actuatorH d (κ n)‖ ≤ d.actuatorBound * (2 * d.sizeBound) :=
      (hD.2.2.2.1 (κ n)).trans (mul_le_mul_of_nonneg_left (hvκ n) hd.actuatorBound_nonneg)
    have e3 : ‖productH (freeInv (d.period (p n)) (f n)) (freeInv (d.period (p n)) (f n))‖ ≤
        supBoundFactor d.weight * (2 * d.sizeBound) * d.supBound :=
      ((h6 _ _ hadm _ _ (hsupfin n)).2.2).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hE n) hag)
        (hsupR n) ENNReal.toReal_nonneg (mul_nonneg hag (by linarith)))
    have e4 : ‖defectH d (p n)‖ ≤ d.defectMax := hD.2.1.trans (hd.defect_le _ (hp n))
    exact (norm_le_of_add_eq_zero (hsol n).equation).trans
      (add_le_add (add_le_add (add_le_add e1 e2) e3) e4)
  obtain ⟨s1, f₀, hs1, -, hw1⟩ := exists_subseq_tendsto_inner_of_norm_le f _ hfb
  obtain ⟨κ₀, -, s2, hs2, hκ2⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : Fin k → ℝ)) (r := 2 * d.sizeBound))
    (x := fun n => κ (s1 n))
    (fun n => mem_closedBall_zero_iff.2 ((norm_le_vecNorm _).trans (hvκ (s1 n))))
  obtain ⟨pm, hpm, hmin⟩ := (show IsCompact d.box from isCompact_Icc).exists_isMinOn ⟨q, hq⟩
    hd.period_continuous
  have hpa : ∀ n, d.period (p n) ∈ Set.Icc (d.period pm) d.periodMax :=
    fun n => ⟨isMinOn_iff.1 hmin _ (hp n), hd.period_le _ (hp n)⟩
  have hPt : Tendsto (fun n => d.period (p n)) atTop (𝓝 (d.period q)) :=
    (hd.period_continuous q hq).tendsto.comp hpw
  obtain ⟨s3, hs3, hprod⟩ := tendsto_inner_productH h1 h2 h5 h9 h12 (d.period pm) d.periodMax
    d.supBound (hd.period_pos pm hpm) (fun n => d.period (p (s1 (s2 n)))) (d.period q)
    (fun n => f (s1 (s2 n))) f₀ (fun n => hpa _) (hPt.comp (hs1.comp hs2).tendsto_atTop) _
    (fun n => hfb _) (fun y => (hw1 y).comp hs2.tendsto_atTop) (fun n => (hsol _).sup)
  have hs : StrictMono (fun n => s1 (s2 (s3 n))) := hs1.comp (hs2.comp hs3)
  have hwf : ∀ y, Tendsto (fun n => inner ℝ (f (s1 (s2 (s3 n)))) y) atTop (𝓝 (inner ℝ f₀ y)) :=
    fun y => ((hw1 y).comp hs2.tendsto_atTop).comp hs3.tendsto_atTop
  have hκ : Tendsto (fun n => κ (s1 (s2 (s3 n)))) atTop (𝓝 κ₀) := hκ2.comp hs3.tendsto_atTop
  have hps : Tendsto (fun n => p (s1 (s2 (s3 n)))) atTop (𝓝[d.box] q) :=
    hpw.comp hs.tendsto_atTop
  have hwu : ∀ y, Tendsto (fun n => inner ℝ (freeInv (d.period (p (s1 (s2 (s3 n)))))
      (f (s1 (s2 (s3 n))))) y) atTop (𝓝 (inner ℝ (freeInv (d.period q) f₀) y)) :=
    h1 (fun n => d.period (p (s1 (s2 (s3 n))))) (d.period q) (fun n => f (s1 (s2 (s3 n)))) f₀
      (hd.period_pos q hq) (fun n => hd.period_pos _ (hp _)) (hPt.comp hs.tendsto_atTop)
      ⟨_, fun n => hfb _⟩ hwf
  refine ⟨fun n => s1 (s2 (s3 n)), hs, f₀, κ₀, ⟨?_, ?_, ?_, ?_, ?_⟩, hκ⟩
  · exact mem_of_weak_limit (invariantHH d.symmetries : Set HH) (Submodule.convex _)
      (isClosed_invariant _) (fun n => f (s1 (s2 (s3 n)))) (fun n => (hsol _).invariant) f₀ hwf
  · apply h13
    intro g hg
    have hA := hwf (testInHH g)
    have hB := tendsto_inner_clm_apply (fun n => convection d (p (s1 (s2 (s3 n)))))
      (convection d q) _ _ _ (hconvT.comp hs.tendsto_atTop) (fun n => hub _) hwu (testInHH g)
    have hC : Tendsto (fun n => inner ℝ (actuatorH d (κ (s1 (s2 (s3 n))))) (testInHH g)) atTop
        (𝓝 (inner ℝ (actuatorH d κ₀) (testInHH g))) :=
      (((actuatorH d).continuous.tendsto κ₀).comp hκ).inner tendsto_const_nhds
    have hDf : Tendsto (fun n => inner ℝ (defectH d (p (s1 (s2 (s3 n))))) (testInHH g)) atTop
        (𝓝 (inner ℝ (defectH d q) (testInHH g))) :=
      (((h4 d hd).2 g hg) q hq).tendsto.comp hps
    exact inner_sum_eq_zero_of_tendsto (testInHH g) (fun n => f (s1 (s2 (s3 n))))
      (fun n => convection d (p (s1 (s2 (s3 n))))
        (freeInv (d.period (p (s1 (s2 (s3 n))))) (f (s1 (s2 (s3 n))))))
      (fun n => actuatorH d (κ (s1 (s2 (s3 n)))))
      (fun n => productH (freeInv (d.period (p (s1 (s2 (s3 n))))) (f (s1 (s2 (s3 n)))))
        (freeInv (d.period (p (s1 (s2 (s3 n))))) (f (s1 (s2 (s3 n))))))
      (fun n => defectH d (p (s1 (s2 (s3 n))))) _ _ _ _ _ hA hB hC (hprod g hg) hDf
      (fun n => (hsol _).equation)
  · have ha := tendsto_clm_of_weak (pinMap d) _ _ hwu
    have hb : Tendsto (fun n => targetGap d (p (s1 (s2 (s3 n))))) atTop (𝓝 (targetGap d q)) :=
      ((h4 d hd).1 q hq).tendsto.comp hps
    exact tendsto_nhds_unique ha (hb.congr fun n => (hsol _).pins.symm)
  · exact sizeZ_le_of_weak hadm _ _ _ _ hwu hκ _ (fun n => (hsol _).size)
  · exact supGrad_le_of_weak _ _ _ hwu (fun n => (hsol _).sup)

end Breakdown.Cert

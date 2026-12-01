/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstancePairStatements
public import NavierStokes.Unforced.FracCell.ReductionLossRotationLeaves
public import NavierStokes.Unforced.Cert.ReadingEnergy
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# Integration by parts of the trace of a weak second derivative against a bounded field

Actuators are bounded fields with bounded support and a weak gradient, but not smooth, so
integration by parts against them needs mollifiers. The main result is
`Breakdown.CertCell.InstancePair.Internal.ByPartsMollify.trace_pairing_by_parts`: `∫
⟨-secondDerivTrace (H0 y), f y⟩ = ∫ matInner (G0 y) (Df y)` for such an `f` with weak gradient `Df`.
Here `Df`, `G0` and `secondDerivTrace H0` are square integrable, and `H0` gives the weak gradient of
each column of `G0`. `NavierStokes.Unforced.CertCell.InstancePairByParts` uses it at almost every
time.

## Motivation

For a perturbation with weak gradient `G` and weak second derivative `H`, and a field `f`
with a weak gradient, is `∫ ⟨-tr H, f⟩ = ∫ ⟨G, ∇f⟩`? The actuators are such fields: bounded,
with bounded support, but not smooth. The module proves the identity at one time. It serves
the pair surrogate of the cell layer (question `unforced`), and the pin charge of an adjoint
field uses its lemmas too.

## The idea

For a smooth field `φ` with compact support the identity is the definition of the weak
gradient of each column of `G`, applied to each component of `φ` and summed. A bounded field
`f` with bounded support and square integrable weak gradient `Df` is approximated by its
convolutions `φ_n` with a sequence of mollifiers. These are smooth with compact support,
their derivative is the convolution of `Df`, and they converge to `f`, with their
derivatives converging to `Df`, in `L²`. Both sides of the identity are continuous for this
convergence, because `tr H` and `G` are square integrable.

## Main results

* **general lemma**
  `Breakdown.CertCell.InstancePair.Internal.ByPartsMollify.trace_pairing_by_parts`: let `f` be
  bounded with bounded support and weak gradient `Df`, with `Df` square integrable; let each column
  of `G0` have the weak gradient given by `H0`, with `G0` and `secondDerivTrace H0` square
  integrable. Then `∫ ⟨-secondDerivTrace (H0 y), f y⟩ dy = ∫ matInner (G0 y) (Df y) dy`.
* **general lemma** `Breakdown.CertCell.InstancePair.Internal.ByPartsMollify.trace_pairing_test`:
  the identity for a smooth `φ` with compact support, with `fderiv φ` in place of `Df`.
* **general lemma**
  `Breakdown.CertCell.InstancePair.Internal.ByPartsMollify.tendsto_integral_inner`: if `u_n → g` in
  `L²` and `a` is in `L²`, then `∫ ⟨a, u_n⟩ → ∫ ⟨a, g⟩`.
* **general lemma**
  `Breakdown.CertCell.InstancePair.Internal.ByPartsMollify.memLp_two_of_lintegral`,
  `Breakdown.CertCell.InstancePair.Internal.ByPartsMollify.column_memLp`: a measurable field whose
  squared norm has a finite integral is in `L²`; so is each column of a matrix field with `matSq`
  integrable.

There are 6 further lemmas, on components of a field and on local integrability.

## Relations

The mollifiers and the derivative of a convolution come from the library for fractional
dissipation, through the import `NavierStokes.Unforced.FracCell.ReductionLossRotationLeaves`;
continuity lemmas come from `NavierStokes.Unforced.Cert.ReadingEnergy`. The main lemma is used in
`NavierStokes.Unforced.CertCell.InstancePairByParts`; other lemmas are used in
`NavierStokes.Unforced.CellReduction.AdjointPinChargeParts` and
`NavierStokes.Unforced.CellReduction.AdjointPinCharge`.

The module uses the shared lemma `Breakdown.coord_by_parts` of
`NavierStokes.Unforced.Space.Calculus`.

## What stays open

Nothing: the lemma is proved as stated, for fields on `ℝ³` at one time.
-/

@[expose] public section

open scoped ENNReal ContDiff
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstancePair

namespace Internal.ByPartsMollify

theorem memLp_two_of_lintegral {u : Space → Space} (hm : AEStronglyMeasurable u volume)
    (h : ∫⁻ y, ENNReal.ofReal (‖u y‖ ^ 2) < ⊤) : MemLp u 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hm).2 ⟨hm.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => by positivity)]
  exact h

theorem column_memLp {A : Space → (Space →L[ℝ] Space)} (j : Fin 3)
    (hm : AEStronglyMeasurable (fun y => A y (unitVector j)) volume)
    (hA : ∫⁻ y, ENNReal.ofReal (matSq (A y)) < ⊤) : MemLp (fun y => A y (unitVector j)) 2 volume := by
  refine memLp_two_of_lintegral hm (lt_of_le_of_lt (lintegral_mono fun y => ?_) hA)
  refine ENNReal.ofReal_le_ofReal ?_
  unfold matSq
  exact Finset.single_le_sum (f := fun i => ‖A y (unitVector i)‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j)

/-- If `u n → g` in `L²` and `a` is in `L²`, then `∫ y, ⟨a y, u n y⟩ → ∫ y, ⟨a y, g y⟩`. -/
theorem tendsto_integral_inner {u : ℕ → Space → Space} {g a : Space → Space}
    (hu : ∀ n, MemLp (u n) 2 volume) (hg : MemLp g 2 volume) (ha : MemLp a 2 volume)
    (h : Tendsto (fun n => eLpNorm (fun x => u n x - g x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, inner ℝ (a y) (u n y)) atTop (𝓝 (∫ y, inner ℝ (a y) (g y))) := by
  have hL : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hg.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine h.congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hu n).coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [Pi.sub_apply, h1, h2]
  have ht := (tendsto_const_nhds (x := ha.toLp a)).inner (𝕜 := ℝ) hL
  have e : ∀ (w : Space → Space) (hw : MemLp w 2 volume),
      inner ℝ (ha.toLp a) (hw.toLp w) = ∫ y, inner ℝ (a y) (w y) := by
    intro w hw
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hw.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  rw [e g hg] at ht
  exact ht.congr fun n => e (u n) (hu n)

theorem integrable_coord_smul {F : Space → Space} (hF : LocallyIntegrable F volume) {ψ : Space → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (k : Fin 3) :
    Integrable (fun y => ψ y * F y k) volume := by
  have h := (hF.integrable_smul_left_of_hasCompactSupport hψ hψc)
  have h2 := (EuclideanSpace.proj k : Space →L[ℝ] ℝ).integrable_comp h
  refine h2.congr (Eventually.of_forall fun y => ?_)
  simp


/-- Integration by parts of the trace of `H0` against a smooth `φ` with compact support. If each
column `fun y => G0 y (unitVector j)` has the weak gradient `fun y => (H0 y).flip (unitVector j)`,
then `∫ y, inner ℝ (secondDerivTrace (H0 y)) (φ y) = -∑ j : Fin 3, ∫ y, inner ℝ (G0 y (unitVector
j)) (fderiv ℝ φ y (unitVector j))`. -/
theorem trace_pairing_test {G0 : Space → (Space →L[ℝ] Space)} {H0 : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hG : ∀ j, IsWeakGradient (fun y => G0 y (unitVector j)) (fun y => (H0 y).flip (unitVector j)))
    {φ : Space → Space} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ y, inner ℝ (secondDerivTrace (H0 y)) (φ y) =
      -∑ j : Fin 3, ∫ y, inner ℝ (G0 y (unitVector j)) (fderiv ℝ φ y (unitVector j)) := by
  have hI1 : ∀ j k, Integrable (fun y => φ y k * H0 y (unitVector j) (unitVector j) k) volume := fun j k =>
    integrable_coord_smul (diag_locallyIntegrable hG j) (coord_smooth hφ k).continuous
      (coord_hasCompactSupport hφc k) k
  have hdc : ∀ j k, Continuous (fun y => fderiv ℝ φ y (unitVector j) k) := fun j k =>
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.comp
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdcs : ∀ j k, HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j) k) := fun j k =>
    (hφc.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] Space => L (unitVector j) k) (by simp)
  have hI2 : ∀ j k, Integrable (fun y => fderiv ℝ φ y (unitVector j) k * G0 y (unitVector j) k) volume :=
    fun j k => integrable_coord_smul (hG j).1 (hdc j k) (hdcs j k) k
  have e1 : ∀ y, inner ℝ (secondDerivTrace (H0 y)) (φ y) =
      ∑ j, ∑ k, φ y k * H0 y (unitVector j) (unitVector j) k := by
    intro y
    simp only [secondDerivTrace, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.mul_sum]
  have e2 : ∀ j y, inner ℝ (G0 y (unitVector j)) (fderiv ℝ φ y (unitVector j)) =
      ∑ k, fderiv ℝ φ y (unitVector j) k * G0 y (unitVector j) k := by
    intro j y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [e1, e2]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hI1 j k), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => hI1 j k), integral_finsetSum _ (fun k _ => hI2 j k),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => coord_by_parts hG hφ hφc j k


/-- For a bounded `f` with bounded support, `∫ y, inner ℝ (-secondDerivTrace (H0 y)) (f y) = ∫ y,
matInner (G0 y) (Df y)`. Here `f` has the weak gradient `Df`, and each column
`fun y => G0 y (unitVector j)` has the weak gradient `fun y => (H0 y).flip (unitVector j)`. The
functions `matSq (Df y)`, `matSq (G0 y)` and `‖secondDerivTrace (H0 y)‖ ^ 2` have finite integrals.
-/
theorem trace_pairing_by_parts {f : Space → Space} {Df : Space → (Space →L[ℝ] Space)}
    {G0 : Space → (Space →L[ℝ] Space)} {H0 : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hf : IsWeakGradient f Df) {B R : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (hR : ∀ y, R < ‖y‖ → f y = 0)
    (hDf : ∫⁻ y, ENNReal.ofReal (matSq (Df y)) < ⊤)
    (hG : ∀ j, IsWeakGradient (fun y => G0 y (unitVector j)) (fun y => (H0 y).flip (unitVector j)))
    (hGf : ∫⁻ y, ENNReal.ofReal (matSq (G0 y)) < ⊤)
    (hH : ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H0 y)‖ ^ 2) < ⊤) :
    ∫ y, inner ℝ (-secondDerivTrace (H0 y)) (f y) = ∫ y, matInner (G0 y) (Df y) := by
  obtain ⟨ρ, hρs, hρc, hρ1, hρL⟩ := CellCert.Reduction.rotationMollifier
  have hout : ∀ y, y ∉ Metric.closedBall (0 : Space) R → f y = 0 := fun y hy =>
    hR y (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy)
  have hfcs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) hout
  have hfL : MemLp f 2 volume := by
    have htop : MemLp f ⊤ volume := memLp_top_of_bound hf.1.aestronglyMeasurable B (Eventually.of_forall hB)
    exact htop.mono_exponent_of_measure_support_ne_top hout measure_closedBall_lt_top.ne le_top
  set φ : ℕ → Space → Space := fun n => convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume with hφdef
  have hφs : ∀ n, ContDiff ℝ ∞ (φ n) := fun n => (hρc n).contDiff_convolution_left _ (hρs n) hf.1
  have hφc : ∀ n, HasCompactSupport (φ n) := fun n => (hρc n).convolution _ hfcs
  have hcol : ∀ j, LocallyIntegrable (fun y => Df y (unitVector j)) volume :=
    locallyIntegrable_column hf.2.1
  have hweak : SteadyCert.IsWeakGradientOf f Df := by
    intro ψ hψ j
    rw [hf.2.2 ψ ⟨hψ.1, hψ.2⟩ j, neg_neg]
  have hder : ∀ n y j, fderiv ℝ (φ n) y (unitVector j) =
      convolution (ρ n) (fun z => Df z (unitVector j)) (ContinuousLinearMap.lsmul ℝ ℝ) volume y := by
    intro n y j
    have h := CellCert.Reduction.convGradient (ρ n) (hρs n) (hρc n) (hρ1 n) f Df hf.1 hcol hweak Set.univ
      MeasurableSet.univ y (Set.subset_univ _) j
    simpa only [Set.indicator_univ] using h
  have hφL : ∀ n, MemLp (φ n) 2 volume := fun n => (hφs n).continuous.memLp_of_hasCompactSupport (hφc n)
  have hdL : ∀ n j, MemLp (convolution (ρ n) (fun z => Df z (unitVector j))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume) 2 volume := by
    intro n j
    have e : convolution (ρ n) (fun z => Df z (unitVector j)) (ContinuousLinearMap.lsmul ℝ ℝ) volume =
        fun y => fderiv ℝ (φ n) y (unitVector j) := funext fun y => (hder n y j).symm
    rw [e]
    exact (((hφs n).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (((hφc n).fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] Space => L (unitVector j)) (by simp))
  have hDfL : ∀ j, MemLp (fun y => Df y (unitVector j)) 2 volume := fun j =>
    column_memLp j (hcol j).aestronglyMeasurable hDf
  have hGL : ∀ j, MemLp (fun y => G0 y (unitVector j)) 2 volume := fun j =>
    column_memLp j (hG j).1.aestronglyMeasurable hGf
  have hTm : AEStronglyMeasurable (fun y => secondDerivTrace (H0 y)) volume := by
    have e : (fun y => secondDerivTrace (H0 y)) = fun y => ∑ j, H0 y (unitVector j) (unitVector j) := rfl
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (diag_locallyIntegrable hG j).aestronglyMeasurable
  have hTL : MemLp (fun y => secondDerivTrace (H0 y)) 2 volume := memLp_two_of_lintegral hTm hH
  have ha := tendsto_integral_inner hφL hfL hTL (hρL f hfL)
  have hb : ∀ j, Tendsto (fun n => ∫ y, inner ℝ (G0 y (unitVector j))
      (convolution (ρ n) (fun z => Df z (unitVector j)) (ContinuousLinearMap.lsmul ℝ ℝ) volume y)) atTop
      (𝓝 (∫ y, inner ℝ (G0 y (unitVector j)) (Df y (unitVector j)))) :=
    fun j => tendsto_integral_inner (fun n => hdL n j) (hDfL j) (hGL j) (hρL _ (hDfL j))
  have hsum := (tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ => hb j).neg
  have heq : ∀ n, ∫ y, inner ℝ (secondDerivTrace (H0 y)) (φ n y) = -∑ j, ∫ y, inner ℝ (G0 y (unitVector j))
      (convolution (ρ n) (fun z => Df z (unitVector j)) (ContinuousLinearMap.lsmul ℝ ℝ) volume y) := by
    intro n
    rw [trace_pairing_test hG (hφs n) (hφc n)]
    simp only [hder]
  have hlim := tendsto_nhds_unique ha (hsum.congr fun n => (heq n).symm)
  have hfi : ∀ y, matInner (G0 y) (Df y) = ∑ j, inner ℝ (G0 y (unitVector j)) (Df y (unitVector j)) :=
    fun y => rfl
  simp_rw [inner_neg_left, hfi]
  rw [integral_neg, hlim, neg_neg,
    integral_finsetSum _ fun j _ => MeasureTheory.integrable_inner_of_memLp_two (hGL j) (hDfL j)]

end Internal.ByPartsMollify

end InstancePair

end CertCell

end Breakdown

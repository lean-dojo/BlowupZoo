/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.LocalCompactness
import PDE.Analysis.MeasureTheory.StronglyMeasurable.Product
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.Topology.Limits

/-!
# Local strong convergence of the fields read off weakly convergent solutions

Weak convergence and local compactness give local strong convergence of the velocities and gradients
of free solutions. The main result is `Breakdown.Cert.Internal.HeldLimit.reading_tendsto_local`:
under four hypotheses such as `LocalCompactnessHolds`, if `Pₙ → P₀` and `fₙ ⇀ f₀` weakly, a
subsequence of the readings of `freeInv Pₙ fₙ` converges locally to the reading of `freeInv P₀ f₀`.
Here `Pₙ` lies in `[a, b]` with `a > 0`, `fₙ` is bounded, and locally means in `L²` of a period
times every ball (`Breakdown.Cert.Internal.HeldLimit.IsLocalReadingLimit`).
`NavierStokes.Unforced.Cert.HeldLimit` uses it for the nonlinear term.

## Motivation

In the limit of held solutions the right sides converge only weakly, while the nonlinear term
needs strong convergence of the velocity and of the gradient, at least locally. The free
problem gains regularity, so a bounded sequence of solutions is compact in `L²` of a period
times a ball. This module turns that compactness and the weak convergence into local strong
convergence to the right limit. It serves the continuity of the multiplier in the fixed point
argument that leads from a certificate to a weak profile (question `unforced`); the chains
certificate and cell reach it.

## The idea

For a fixed radius `R`, the velocity read off an element `u` of `XX`, restricted to a period
times the ball `B_R`, depends linearly on `u` and is bounded in `L²` by a constant times
`‖u‖`; the same holds for each column of the gradient. So each of these is a bounded linear
operator from `XX` to `L²` of a period times `B_R`. If `uₙ ⇀ u₀` weakly and the images of `uₙ`
form a Cauchy sequence, the images converge in norm, and the limit is the image of `u₀`
because a bounded operator maps weakly convergent sequences to weakly convergent ones. For
`uₙ = freeInv Pₙ fₙ` with `Pₙ → P₀` and `fₙ ⇀ f₀`, weak convergence of `uₙ` is the continuity
of the free inverse in the period, and the Cauchy property along a subsequence is the local
compactness.

## Main results

* **definition** `Breakdown.Cert.Internal.HeldLimit.IsLocalReadingLimit`: for every `R > 0` the
  limit velocity and the columns of the limit gradient are square integrable over a period
  times `B_R`, and the velocities and the columns of the gradients converge to them in that
  `L²`.
* **all** `Breakdown.Cert.Internal.HeldLimit.reading_tendsto_local`: let `Pₙ` lie in `[a, b]`
  with `a > 0` and converge to `P₀`, and let `fₙ` be bounded in `HH` with `fₙ ⇀ f₀` weakly.
  Then along a subsequence the readings of `freeInv Pₙ fₙ` converge locally to the reading of
  `freeInv P₀ f₀`. Hypotheses: `PeriodContinuityHolds`, `LocalCompactnessHolds`,
  `FreeInvHolds`, `ReadingExistsHolds`.
* **all** `Breakdown.Cert.Internal.HeldLimit.isLocalReadingLimit_of`: if `uₙ ⇀ u₀` weakly in
  `XX` and the readings of `uₙ` are a Cauchy sequence in `L²` of a period times every ball,
  they converge locally to the reading of `u₀`. Hypothesis: `ReadingExistsHolds`.
* **definition** `Breakdown.Cert.Internal.HeldLimitReadings.IsLocalFamily`: a family of fields
  `ρ(u)` on `ℝ × ℝ³`, indexed by a real inner product space, that is measurable, additive and
  homogeneous in `u` almost everywhere, with `∫ |ρ(u)|² ≤ K ‖u‖²` over a period times `B_R`.
* **general lemma** `Breakdown.Cert.Internal.HeldLimitReadings.IsLocalFamily.tendsto`: for a local
  family, weak convergence `uₙ ⇀ u₀` and the Cauchy property of `ρ(uₙ)` give
  `∫ |ρ(uₙ) - ρ(u₀)|² → 0` over a period times `B_R`.
* **all** `Breakdown.Cert.Internal.HeldLimitReadings.velocity_family`,
  `Breakdown.Cert.Internal.HeldLimitReadings.column_family`: the velocity and each column of
  the gradient of `readingOf u` are local families. Hypothesis: `ReadingExistsHolds`.

The other 17 public declarations build the bounded operator of a local family and the measure
of a period times a ball.

## Relations

The module imports `NavierStokes.Unforced.Cert.LocalCompactness`. The two hypotheses on the
free problem are `Breakdown.Cert.PeriodContinuityHolds` and
`Breakdown.Cert.LocalCompactnessHolds`, stated in `NavierStokes.Unforced.Cert.Nodes`.
`NavierStokes.Unforced.Cert.HeldLimit` uses `reading_tendsto_local` for the nonlinear term, and
`NavierStokes.Unforced.Cert.ExtendedInvariance` uses `ae_prod_of_ae_ae`.

The module uses the shared lemmas `PDE.Analysis.tendsto_clm_apply_of_cauchySeq_of_weak` of
`PDE.Analysis.Topology.Limits`.

The module uses the shared lemmas `MeasureTheory.ae_eq_prod_of_ae_eq_sections` of
`PDE.Analysis.MeasureTheory.StronglyMeasurable.Product`.

## What stays open

The four propositions are hypotheses here; other modules prove them without any assumption on
a certificate. The convergence is along a subsequence and local in space.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.HeldLimitReadings

def ballMeasure (R : ℝ) : Measure (ℝ × Space) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Metric.closedBall (0 : Space) R))

theorem aestronglyMeasurable_ball {E : Type*} [TopologicalSpace E] {R : ℝ} {F : ℝ × Space → E}
    (hF : AEStronglyMeasurable F volume) : AEStronglyMeasurable F (ballMeasure R) := by
  rw [ballMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hF.restrict

theorem ae_ball {R : ℝ} {F G : ℝ × Space → Space} (hF : AEStronglyMeasurable F volume)
    (hG : AEStronglyMeasurable G volume) (h : ∀ᵐ σ : ℝ, ∀ᵐ y : Space, F (σ, y) = G (σ, y)) :
    F =ᵐ[ballMeasure R] G := by
  have hF' := aestronglyMeasurable_ball (R := R) hF
  have hG' := aestronglyMeasurable_ball (R := R) hG
  unfold ballMeasure at hF' hG' ⊢
  exact MeasureTheory.ae_eq_prod_of_ae_eq_sections hF' hG' ((ae_restrict_of_ae h).mono fun σ hσ => ae_restrict_of_ae hσ)

theorem periodBallLIntegral_eq (R : ℝ) (F : ℝ → Space → Space)
    (hF : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) :
    periodBallLIntegral R (fun σ y => ‖F σ y‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖F z.1 z.2‖ ^ 2) ∂ballMeasure R := by
  have hm : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (‖F z.1 z.2‖ ^ 2)) (ballMeasure R) :=
    ((aestronglyMeasurable_ball hF).norm.pow 2).aemeasurable.ennreal_ofReal
  unfold ballMeasure at hm ⊢
  rw [lintegral_prod _ hm]
  rfl

theorem memLp_of_lintegral (R : ℝ) (F : ℝ → Space → Space)
    (hF : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hfin : periodBallLIntegral R (fun σ y => ‖F σ y‖ ^ 2) < ⊤) :
    MemLp (fun z : ℝ × Space => F z.1 z.2) 2 (ballMeasure R) := by
  have hF' := aestronglyMeasurable_ball (R := R) hF
  refine (memLp_two_iff_integrable_sq_norm hF').2 ⟨hF'.norm.pow 2, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg _)).2 ?_
  have e := periodBallLIntegral_eq R F hF
  rw [e] at hfin
  exact hfin

/-- A family of fields `ρ u` on `ℝ × ℝ³`, indexed by `u` in a real inner product space, that is
linear in `u` and bounded in `L²` over a period times `B_R`. That is, each `ρ u` is measurable, `ρ`
is additive and homogeneous in `u` almost everywhere, and `∫ |ρ u|² ≤ K ‖u‖²` over a period times
`B_R`, with `K ≥ 0`. -/
structure IsLocalFamily {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R K : ℝ)
    (ρ : E → ℝ → Space → Space) : Prop where
  nonneg : 0 ≤ K
  measurable : ∀ u, AEStronglyMeasurable (fun z : ℝ × Space => ρ u z.1 z.2) volume
  bound : ∀ u, periodBallLIntegral R (fun σ y => ‖ρ u σ y‖ ^ 2) ≤ ENNReal.ofReal (‖u‖ ^ 2 * K)
  add : ∀ u u', ∀ᵐ σ : ℝ, ∀ᵐ y : Space, ρ (u + u') σ y = ρ u σ y + ρ u' σ y
  smul : ∀ (c : ℝ) u, ∀ᵐ σ : ℝ, ∀ᵐ y : Space, ρ (c • u) σ y = c • ρ u σ y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R K : ℝ}
  {ρ : E → ℝ → Space → Space}

theorem IsLocalFamily.memLp (h : IsLocalFamily R K ρ) (u : E) :
    MemLp (fun z : ℝ × Space => ρ u z.1 z.2) 2 (ballMeasure R) :=
  memLp_of_lintegral R (ρ u) (h.measurable u) (lt_of_le_of_lt (h.bound u) ENNReal.ofReal_lt_top)

theorem IsLocalFamily.ofReal_norm_sq (h : IsLocalFamily R K ρ) (u : E) :
    ENNReal.ofReal (‖(h.memLp u).toLp _‖ ^ 2) = periodBallLIntegral R (fun σ y => ‖ρ u σ y‖ ^ 2) := by
  refine (lintegral_ofReal_norm_sq_Lp ((h.memLp u).toLp _)).symm.trans
    ((lintegral_congr_ae ?_).trans (periodBallLIntegral_eq R (ρ u) (h.measurable u)).symm)
  filter_upwards [(h.memLp u).coeFn_toLp] with z hz
  rw [hz]

theorem IsLocalFamily.norm_le (h : IsLocalFamily R K ρ) (u : E) :
    ‖(h.memLp u).toLp _‖ ≤ Real.sqrt K * ‖u‖ := by
  have h1 : ENNReal.ofReal (‖(h.memLp u).toLp _‖ ^ 2) ≤ ENNReal.ofReal (‖u‖ ^ 2 * K) :=
    (h.ofReal_norm_sq u).trans_le (h.bound u)
  have hK := h.nonneg
  have hle : ‖(h.memLp u).toLp _‖ ^ 2 ≤ ‖u‖ ^ 2 * K :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  calc ‖(h.memLp u).toLp _‖ = Real.sqrt (‖(h.memLp u).toLp _‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖u‖ ^ 2 * K) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt K * ‖u‖ := by rw [mul_comm, Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _)]

def IsLocalFamily.lin (h : IsLocalFamily R K ρ) : E →ₗ[ℝ] Lp Space 2 (ballMeasure R) where
  toFun u := (h.memLp u).toLp _
  map_add' u u' := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _
      (ae_ball (h.measurable _) ((h.measurable u).add (h.measurable u')) (h.add u u'))
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _
      (ae_ball (h.measurable _) ((h.measurable u).const_smul c) (h.smul c u))

theorem IsLocalFamily.lin_apply (h : IsLocalFamily R K ρ) (u : E) :
    h.lin u = (h.memLp u).toLp _ := rfl

theorem IsLocalFamily.lin_norm_le (h : IsLocalFamily R K ρ) (u : E) :
    ‖h.lin u‖ ≤ Real.sqrt K * ‖u‖ := by
  rw [h.lin_apply u]
  exact h.norm_le u

def IsLocalFamily.clm (h : IsLocalFamily R K ρ) : E →L[ℝ] Lp Space 2 (ballMeasure R) :=
  h.lin.mkContinuous (Real.sqrt K) fun u => h.lin_norm_le u

theorem IsLocalFamily.clm_apply (h : IsLocalFamily R K ρ) (u : E) :
    h.clm u = (h.memLp u).toLp _ :=
  (LinearMap.mkContinuous_apply _ _ _ _).trans (h.lin_apply u)

theorem IsLocalFamily.clm_ae (h : IsLocalFamily R K ρ) (u : E) :
    (h.clm u : ℝ × Space → Space) =ᵐ[ballMeasure R] fun z => ρ u z.1 z.2 := by
  rw [h.clm_apply u]
  exact (h.memLp u).coeFn_toLp

theorem IsLocalFamily.ofReal_norm_sub_sq (h : IsLocalFamily R K ρ) (u u' : E) :
    ENNReal.ofReal (‖h.clm u - h.clm u'‖ ^ 2) =
      periodBallLIntegral R (fun σ y => ‖ρ u σ y - ρ u' σ y‖ ^ 2) := by
  refine (lintegral_ofReal_norm_sq_Lp (h.clm u - h.clm u')).symm.trans
    ((lintegral_congr_ae ?_).trans (periodBallLIntegral_eq R (fun σ y => ρ u σ y - ρ u' σ y)
      ((h.measurable u).sub (h.measurable u'))).symm)
  have e : ((h.clm u - h.clm u' : Lp Space 2 (ballMeasure R)) : ℝ × Space → Space)
      =ᵐ[ballMeasure R] (fun z => ρ u z.1 z.2) - fun z => ρ u' z.1 z.2 :=
    (Lp.coeFn_sub (h.clm u) (h.clm u')).trans ((h.clm_ae u).sub (h.clm_ae u'))
  exact e.mono fun z hz => congrArg (fun x : Space => ENNReal.ofReal (‖x‖ ^ 2)) hz

/-- A local family maps a weakly convergent sequence with Cauchy images to a convergent sequence. If
`uₙ ⇀ u₀` weakly in a real Hilbert space and `ρ(uₙ)` is a Cauchy sequence for `periodBallNorm R`,
then `∫ |ρ(uₙ) - ρ(u₀)|² → 0` over a period times the ball `B_R`. The proof views `ρ` as the bounded
operator `IsLocalFamily.clm` into `L²` of that set, where the images form a Cauchy sequence, and
`tendsto_clm_apply_of_cauchySeq_of_weak` identifies their limit with the image of `u₀`. -/
theorem IsLocalFamily.tendsto [CompleteSpace E] (h : IsLocalFamily R K ρ) (u : ℕ → E) (u₀ : E)
    (hw : ∀ y, Tendsto (fun n => inner ℝ (u n) y) atTop (𝓝 (inner ℝ u₀ y)))
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      periodBallNorm R (fun σ y => ρ (u m) σ y - ρ (u n) σ y) < ε) :
    Tendsto (fun n => periodBallLIntegral R (fun σ y => ‖ρ (u n) σ y - ρ u₀ σ y‖ ^ 2)) atTop
      (𝓝 0) := by
  have hdist : ∀ m n, dist (h.clm (u m)) (h.clm (u n)) =
      periodBallNorm R (fun σ y => ρ (u m) σ y - ρ (u n) σ y) := fun m n => by
    rw [dist_eq_norm, periodBallNorm, ← h.ofReal_norm_sub_sq, ENNReal.toReal_ofReal (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hcs : CauchySeq fun n => h.clm (u n) :=
    Metric.cauchySeq_iff.2 fun ε hε => (hc ε hε).imp fun N hN m hm n hn => by
      rw [hdist]
      exact hN m hm n hn
  have ht := tendsto_clm_apply_of_cauchySeq_of_weak h.clm u u₀ hw hcs
  have hn : Tendsto (fun n => ‖h.clm (u n) - h.clm u₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ht
  have h0 : Tendsto (fun n => ENNReal.ofReal (‖h.clm (u n) - h.clm u₀‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((0 : ℝ) ^ 2))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hn.pow 2)
  rw [show ENNReal.ofReal ((0 : ℝ) ^ 2) = 0 by simp] at h0
  exact h0.congr fun n => h.ofReal_norm_sub_sq _ _

theorem add_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : Freq.X →L[ℝ] Lp (α := Space) Space p)
    (w w' w'' : ℝ → Space → Space) (u u' : XX)
    (h : ∀ᵐ σ : ℝ, w σ =ᵐ[volume]
      (L (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space))
    (h' : ∀ᵐ σ : ℝ, w' σ =ᵐ[volume]
      (L (gradPart ((u' : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space))
    (h'' : ∀ᵐ σ : ℝ, w'' σ =ᵐ[volume]
      (L (gradPart (((u + u' : XX) : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space)) :
    ∀ᵐ σ : ℝ, ∀ᵐ y : Space, w'' σ y = w σ y + w' σ y := by
  have hs : ∀ᵐ σ : ℝ, ((u + u' : XX) : UnitAddCircle → XBar) (σ : UnitAddCircle) =
      (u : UnitAddCircle → XBar) σ + (u' : UnitAddCircle → XBar) σ :=
    (ae_coe_iff (fun t => ((u + u' : XX) : UnitAddCircle → XBar) t =
      (u : UnitAddCircle → XBar) t + (u' : UnitAddCircle → XBar) t)).1 (Lp.coeFn_add u u')
  have hsum : ∀ᵐ σ : ℝ, (fun y => w σ y + w' σ y) =ᵐ[volume]
      (L (gradPart (((u + u' : XX) : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space) := by
    filter_upwards [h, h', hs] with σ a b c
    rw [c, map_add, map_add]
    exact (a.add b).trans (Lp.coeFn_add _ _).symm
  filter_upwards [hsum, h''] with σ a b
  filter_upwards [a, b] with y a b
  exact b.trans a.symm

theorem smul_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : Freq.X →L[ℝ] Lp (α := Space) Space p)
    (w w'' : ℝ → Space → Space) (c : ℝ) (u : XX)
    (h : ∀ᵐ σ : ℝ, w σ =ᵐ[volume]
      (L (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space))
    (h'' : ∀ᵐ σ : ℝ, w'' σ =ᵐ[volume]
      (L (gradPart (((c • u : XX) : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space)) :
    ∀ᵐ σ : ℝ, ∀ᵐ y : Space, w'' σ y = c • w σ y := by
  have hs : ∀ᵐ σ : ℝ, ((c • u : XX) : UnitAddCircle → XBar) (σ : UnitAddCircle) =
      c • (u : UnitAddCircle → XBar) σ :=
    (ae_coe_iff (fun t => ((c • u : XX) : UnitAddCircle → XBar) t =
      c • (u : UnitAddCircle → XBar) t)).1 (Lp.coeFn_smul c u)
  have hsc : ∀ᵐ σ : ℝ, (fun y => c • w σ y) =ᵐ[volume]
      (L (gradPart (((c • u : XX) : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space) := by
    filter_upwards [h, hs] with σ a d
    rw [d, map_smul, map_smul]
    exact (a.const_smul c).trans (Lp.coeFn_smul _ _).symm
  filter_upwards [hsc, h''] with σ a b
  filter_upwards [a, b] with y a b
  exact b.trans a.symm

theorem velocity_family (h12 : ReadingExistsHolds) (R : ℝ) :
    IsLocalFamily R (volume (Metric.closedBall (0 : Space) R)).toReal
      (fun u => (readingOf u).1) where
  nonneg := ENNReal.toReal_nonneg
  measurable u := (isReadingOf_readingOf h12 u).measurable_velocity
  bound u := Internal.LocalCompactness.period_velocity_le R _ u
    (isReadingOf_readingOf h12 u).velocity_eq
  add u u' := add_ae velocity _ _ _ u u'
    (isReadingOf_readingOf h12 u).velocity_eq
    (isReadingOf_readingOf h12 u').velocity_eq
    (isReadingOf_readingOf h12 (u + u')).velocity_eq
  smul c u := smul_ae velocity _ _ c u
    (isReadingOf_readingOf h12 u).velocity_eq
    (isReadingOf_readingOf h12 (c • u)).velocity_eq

theorem column_family (h12 : ReadingExistsHolds) (R : ℝ) (j : Fin 3) :
    IsLocalFamily R 1 (fun u => gradColumn (readingOf u).2.1 j) where
  nonneg := zero_le_one
  measurable u := (ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp_aestronglyMeasurable
    (isReadingOf_readingOf h12 u).measurable_gradient
  bound u := by
    rw [mul_one]
    exact Internal.LocalCompactness.period_column_le R j _ u
      (Internal.LocalCompactness.reading_column_ae (isReadingOf_readingOf h12 u) j)
  add u u' := add_ae (partialX j) _ _ _ u u'
    (Internal.LocalCompactness.reading_column_ae (isReadingOf_readingOf h12 u) j)
    (Internal.LocalCompactness.reading_column_ae (isReadingOf_readingOf h12 u') j)
    (Internal.LocalCompactness.reading_column_ae
      (isReadingOf_readingOf h12 (u + u')) j)
  smul c u := smul_ae (partialX j) _ _ c u
    (Internal.LocalCompactness.reading_column_ae (isReadingOf_readingOf h12 u) j)
    (Internal.LocalCompactness.reading_column_ae
      (isReadingOf_readingOf h12 (c • u)) j)

end Internal.HeldLimitReadings

namespace Internal.HeldLimit

/-- The property that the velocities `v n` and the gradients `G n` converge to `v₀` and `G₀` in `L²`
over a period times every ball `B_R`. That is, for every `R > 0`, `v₀` and the columns of `G₀` are
square integrable there, and the integrals of `|v n - v₀|²` and of the squared differences of the
columns of `G n` and `G₀` tend to zero. -/
def IsLocalReadingLimit (v : ℕ → VelField) (G : ℕ → GradField) (v₀ : VelField)
    (G₀ : GradField) : Prop :=
  ∀ R > 0,
    periodBallLIntegral R (fun σ y => ‖v₀ σ y‖ ^ 2) < ⊤ ∧
    (∀ j, periodBallLIntegral R (fun σ y => ‖gradColumn G₀ j σ y‖ ^ 2) < ⊤) ∧
    Tendsto (fun n => periodBallLIntegral R (fun σ y => ‖v n σ y - v₀ σ y‖ ^ 2)) atTop (𝓝 0) ∧
    ∀ j, Tendsto (fun n => periodBallLIntegral R
      (fun σ y => ‖gradColumn (G n) j σ y - gradColumn G₀ j σ y‖ ^ 2)) atTop (𝓝 0)

/-- Locally Cauchy readings of a weakly convergent sequence converge locally to the reading of its
limit. Under `ReadingExistsHolds`, if `uₙ ⇀ u₀` weakly in `XX` and the velocities and the gradient
columns of `readingOf (u n)` are Cauchy sequences for `periodBallNorm R` for every `R > 0`, then
`IsLocalReadingLimit` holds with the limit `readingOf u₀`. The proof applies the bound of a local
family and `IsLocalFamily.tendsto` to `velocity_family` and to `column_family`. -/
theorem isLocalReadingLimit_of (h12 : ReadingExistsHolds) (u : ℕ → XX) (u₀ : XX)
    (hw : ∀ y, Tendsto (fun n => inner ℝ (u n) y) atTop (𝓝 (inner ℝ u₀ y)))
    (hc : ∀ R > 0, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      periodBallNorm R (fun σ y => (readingOf (u m)).1 σ y - (readingOf (u n)).1 σ y) < ε ∧
      ∀ j, periodBallNorm R (fun σ y => gradColumn (readingOf (u m)).2.1 j σ y
        - gradColumn (readingOf (u n)).2.1 j σ y) < ε) :
    IsLocalReadingLimit (fun n => (readingOf (u n)).1) (fun n => (readingOf (u n)).2.1)
      (readingOf u₀).1 (readingOf u₀).2.1 := fun R hR =>
  ⟨lt_of_le_of_lt ((Internal.HeldLimitReadings.velocity_family h12 R).bound u₀)
      ENNReal.ofReal_lt_top,
    fun j => lt_of_le_of_lt ((Internal.HeldLimitReadings.column_family h12 R j).bound u₀)
      ENNReal.ofReal_lt_top,
    (Internal.HeldLimitReadings.velocity_family h12 R).tendsto u u₀ hw
      fun ε hε => (hc R hR ε hε).imp fun _ hN m hm n hn => (hN m hm n hn).1,
    fun j => (Internal.HeldLimitReadings.column_family h12 R j).tendsto u u₀ hw
      fun ε hε => (hc R hR ε hε).imp fun _ hN m hm n hn => (hN m hm n hn).2 j⟩

/-- Along a subsequence the readings of `freeInv Pₙ fₙ` converge locally to the reading of
`freeInv P₀ f₀`. Here `Pₙ` lies in `[a, b]` with `a > 0` and converges to `P₀`, `fₙ` is bounded in
`HH` with `fₙ ⇀ f₀` weakly, and `PeriodContinuityHolds`, `LocalCompactnessHolds`, `FreeInvHolds` and
`ReadingExistsHolds` are hypotheses. The proof takes the subsequence and the Cauchy property from
`LocalCompactnessHolds`, the weak convergence of `freeInv Pₙ fₙ` from `PeriodContinuityHolds`, and
applies `isLocalReadingLimit_of`. -/
theorem reading_tendsto_local (h1 : PeriodContinuityHolds) (h2 : LocalCompactnessHolds)
    (_h9 : FreeInvHolds) (h12 : ReadingExistsHolds) (a b : ℝ) (ha : 0 < a)
    (P : ℕ → ℝ) (P₀ : ℝ) (f : ℕ → HH) (f₀ : HH) (hP : ∀ n, P n ∈ Set.Icc a b)
    (hP₀ : Tendsto P atTop (𝓝 P₀)) (C : ℝ) (hC : ∀ n, ‖f n‖ ≤ C)
    (hw : ∀ y, Tendsto (fun n => inner ℝ (f n) y) atTop (𝓝 (inner ℝ f₀ y))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      IsLocalReadingLimit (fun n => (readingOf (freeInv (P (ψ n)) (f (ψ n)))).1)
        (fun n => (readingOf (freeInv (P (ψ n)) (f (ψ n)))).2.1) (readingOf (freeInv P₀ f₀)).1
        (readingOf (freeInv P₀ f₀)).2.1 := by
  have hP₀a : P₀ ∈ Set.Icc a b := isClosed_Icc.mem_of_tendsto hP₀ (Eventually.of_forall hP)
  exact (h2 a b ha P f hP ⟨C, hC⟩).imp fun ψ hψ => ⟨hψ.1,
    isLocalReadingLimit_of h12 (fun n => freeInv (P (ψ n)) (f (ψ n))) (freeInv P₀ f₀)
      (h1 (fun n => P (ψ n)) P₀ (fun n => f (ψ n)) f₀ (ha.trans_le hP₀a.1)
        (fun n => ha.trans_le (hP (ψ n)).1) (hP₀.comp hψ.1.tendsto_atTop) ⟨C, fun n => hC (ψ n)⟩
        fun y => (hw y).comp hψ.1.tendsto_atTop) hψ.2⟩

end Internal.HeldLimit

end Breakdown.Cert

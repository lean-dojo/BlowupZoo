/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeStatements
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape
public import PDE.Analysis.Topology.Continuity

/-!
# Key fields of type two away from the origin: one derivative and a Lipschitz gradient on shells

A key field of type two (angular wavenumber zero) is built from a stream function and a swirl, which
are splines in the chart, and from the origin profile. Under four hypotheses on splines and on the
origin profile, `Breakdown.CertCell.GivenShape.typeTwoKey_offOrigin_of` shows that it is
continuously differentiable on `{0}ᶜ`, with a Lipschitz gradient on every shell `0 < ρ ≤ ‖y‖ ≤ R`.
`Breakdown.CertCell.GivenShape.typeTwoKeySmooth_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` joins it with the result in a ball around the
origin.

## Motivation

Each key field is asked to be continuously differentiable with a gradient that is Lipschitz
on balls. For a key of type two (angular wavenumber zero) the field is built from a stream
function and a swirl, which are splines in the chart, and from the origin profile. This
module proves the regularity on the complement of the origin. It serves the shape step of
the cell layer (question `unforced`).

## The idea

`GradSlopeOn s f` says that `f` is continuously differentiable on the open set `s` and that
its gradient is locally Lipschitz on `s`. The class is closed under sums, products, bilinear
maps and compositions, and contains every function that is twice continuously differentiable
on `s`. The key field is `keyPhase · (c₀ r̂ + c₁ p̂ + c₂ â)`, where the `cᵢ` are explicit
functions of the chart pair `(t, x)`: they contain the amplitude splines and their first
derivatives, the weight, the origin profile with its first derivative, and the phase slope.
On the band `|t| < 1` each of them is in the class: joined splines are continuously
differentiable with a gradient that is Lipschitz on bounded sets, and the origin profile is
twice continuously differentiable for `t < 1`, with a second derivative that is Lipschitz on
`[-R, R]` for every `R < 1`. The chart pair maps `ℝ³ \ {0}` into the band and is twice
continuously differentiable there. For a key of type two the phase has no angular part and is
twice continuously differentiable on all of `ℝ³`, and the frame vectors are twice
continuously differentiable off the origin. So the key field is in the class on `ℝ³ \ {0}`,
and on a closed shell `ρ ≤ ‖y‖ ≤ R`, which is compact, its gradient is Lipschitz.

## Main results

* **all** `Breakdown.CertCell.GivenShape.typeTwoKey_offOrigin_of`: assume
  `JoinedSplineSmooth`, `SplineDerivatives`, `JoinedSplineGradSlopeBound` and
  `OriginProfileSmooth`. For valid shape parameters `P`, valid field data `D`, a key `κ` in
  `D.keys` with `κ.label.1 = 0` and every `σ`, `keyVector P κ (D.amp κ) σ` is continuously
  differentiable on `{0}ᶜ`, and for all `0 < ρ` and `R` its derivative is Lipschitz on the
  shell `ρ ≤ ‖y‖ ≤ R`.
* **definition** `Breakdown.CertCell.GivenShape.Internal.GradSlopeOn`: the class above.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.gradSlope_of_two`,
  `Breakdown.CertCell.GivenShape.Internal.gradSlope_add`,
  `Breakdown.CertCell.GivenShape.Internal.gradSlope_mul`,
  `Breakdown.CertCell.GivenShape.Internal.gradSlope_comp`,
  `Breakdown.CertCell.GivenShape.Internal.gradSlope_slopeBound_of_compact`: twice
  continuously differentiable functions are in the class; it is closed under sums, products
  and compositions; on a compact subset the gradient is Lipschitz.
* **definition** `Breakdown.CertCell.GivenShape.Internal.compZero`,
  `Breakdown.CertCell.GivenShape.Internal.compOne`,
  `Breakdown.CertCell.GivenShape.Internal.compTwo`: the three reduced components of a type
  two key with the derivatives carried out.
* **all** `Breakdown.CertCell.GivenShape.Internal.keyVector_eq`: under the hypotheses on the
  splines and the origin profile, `keyVector P κ A σ` is `keyPhase` times the combination of
  `compZero`, `compOne`, `compTwo` at `chartPair P y` with the three frame vectors.
* **all** `Breakdown.CertCell.GivenShape.Internal.amplitude_gs`: the three components are in
  the class `GradSlopeOn` on the band `chartBand`.

And 34 further declarations: the remaining rules of the class and of locally Lipschitz maps,
the band and the chart pair, the regularity of the chart pair, the frame vectors, the weight,
the phase slope and the splines, and the three identities for the reduced components.

## Relations

The four hypotheses are propositions of `NavierStokes.Unforced.CertCell.ShapeStatements`,
proved in the spline modules and in `NavierStokes.Unforced.CertCell.ShapeOriginProfile`. The
theorem is one of the two inputs of `Breakdown.CertCell.GivenShape.typeTwoKeySmooth_of`
(`NavierStokes.Unforced.CertCell.ShapeTypeTwoSmooth`); they are combined in
`Breakdown.CertCell.GivenShape.typeTwoKeySmooth_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

The module uses the shared lemma `Breakdown.CertCell.GivenShape.keyPhase_cd` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape`.

## What stays open

The four facts on splines and on the origin profile are hypotheses here; the library proves
them. Nothing is said at the origin; that is the subject of
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOrigin`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

section Generic

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The class of the functions `f` that are continuously differentiable on the set `s` and whose
gradient is locally Lipschitz on `s`. -/
def GradSlopeOn (s : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ 1 f s ∧ LocallyLipschitzOn s (fderiv ℝ f)

theorem gradSlope_of_two {s : Set E} (hs : IsOpen s) {f : E → F} (hf : ContDiffOn ℝ 2 f s) :
    GradSlopeOn s f := by
  refine ⟨hf.of_le (by norm_num), ?_⟩
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y) s := hf.fderiv_of_isOpen hs (by norm_num)
  exact locallyLipschitzOn_of_contDiffOn_of_isOpen hs h1

theorem gradSlope_add {s : Set E} (hs : IsOpen s) {f g : E → F} (hf : GradSlopeOn s f)
    (hg : GradSlopeOn s g) : GradSlopeOn s (fun y => f y + g y) := by
  refine ⟨hf.1.add hg.1, locallyLipschitzOn_congr (hf.2.add hg.2) fun y hy => ?_⟩
  have df := (hf.1.differentiableOn one_ne_zero y hy).differentiableAt (hs.mem_nhds hy)
  have dg := (hg.1.differentiableOn one_ne_zero y hy).differentiableAt (hs.mem_nhds hy)
  exact (fderiv_add df dg).symm

theorem gradSlope_bilin {s : Set E} (hs : IsOpen s) (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G}
    (hf : GradSlopeOn s f) (hg : GradSlopeOn s g) : GradSlopeOn s (fun y => B (f y) (g y)) := by
  refine ⟨(B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1, ?_⟩
  have h1 := locallyLipschitzOn_bilin_apply (B.precompR E) (locallyLipschitzOn_of_contDiffOn_of_isOpen hs hf.1) hg.2
  have h2 := locallyLipschitzOn_bilin_apply (B.precompL E) hf.2 (locallyLipschitzOn_of_contDiffOn_of_isOpen hs hg.1)
  refine locallyLipschitzOn_congr (h1.add h2) fun y hy => ?_
  have df := (hf.1.differentiableOn one_ne_zero y hy).differentiableAt (hs.mem_nhds hy)
  have dg := (hg.1.differentiableOn one_ne_zero y hy).differentiableAt (hs.mem_nhds hy)
  exact (B.fderiv_of_bilinear df dg).symm

theorem gradSlope_comp {s : Set E} {t : Set F} (hs : IsOpen s) (ht : IsOpen t) {g : F → G} {c : E → F}
    (hg : GradSlopeOn t g) (hc : GradSlopeOn s c) (hst : MapsTo c s t) :
    GradSlopeOn s (fun y => g (c y)) := by
  refine ⟨hg.1.comp hc.1 hst, ?_⟩
  have h1 := locallyLipschitzOn_bilin_apply (ContinuousLinearMap.compL ℝ E F G)
    (locallyLipschitzOn_comp_of_mapsTo hg.2 (locallyLipschitzOn_of_contDiffOn_of_isOpen hs hc.1) hst) hc.2
  refine locallyLipschitzOn_congr h1 fun y hy => ?_
  have dc := (hc.1.differentiableOn one_ne_zero y hy).differentiableAt (hs.mem_nhds hy)
  have dg := (hg.1.differentiableOn one_ne_zero (c y) (hst hy)).differentiableAt (ht.mem_nhds (hst hy))
  rw [show (fun y => g (c y)) = g ∘ c from rfl, fderiv_comp y dg dc]
  rfl

theorem gradSlope_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {s : Set E} (hs : IsOpen s)
    {f g : E → A} (hf : GradSlopeOn s f) (hg : GradSlopeOn s g) : GradSlopeOn s (fun y => f y * g y) :=
  gradSlope_bilin hs (ContinuousLinearMap.mul ℝ A) hf hg

theorem gradSlope_smul {s : Set E} (hs : IsOpen s) {f : E → ℂ} {g : E → F} [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (hf : GradSlopeOn s f) (hg : GradSlopeOn s g) :
    GradSlopeOn s (fun y => f y • g y) :=
  gradSlope_bilin hs (ContinuousLinearMap.lsmul ℝ ℂ) hf hg

theorem gradSlope_neg {s : Set E} (hs : IsOpen s) {f : E → F} (hf : GradSlopeOn s f) :
    GradSlopeOn s (fun y => -f y) := by
  have h := gradSlope_comp hs isOpen_univ
    (gradSlope_of_two isOpen_univ (-ContinuousLinearMap.id ℝ F).contDiff.contDiffOn) hf (mapsTo_univ _ _)
  simpa using h

theorem gradSlope_const {s : Set E} (hs : IsOpen s) (a : F) : GradSlopeOn s (fun _ => a) :=
  gradSlope_of_two hs contDiffOn_const

theorem gradSlope_ofReal {s : Set E} (hs : IsOpen s) {f : E → ℝ} (hf : GradSlopeOn s f) :
    GradSlopeOn s (fun y => (f y : ℂ)) :=
  gradSlope_comp hs isOpen_univ (gradSlope_of_two isOpen_univ Complex.ofRealCLM.contDiff.contDiffOn) hf
    (mapsTo_univ _ _)

theorem gradSlope_slopeBound_of_compact {s K : Set E} {f : E → F} (hf : GradSlopeOn s f) (hK : IsCompact K)
    (hKs : K ⊆ s) : ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ f) K :=
  (hf.2.mono hKs).exists_lipschitzOnWith_of_compact hK

theorem gradSlope_mono {s t : Set E} {f : E → F} (hf : GradSlopeOn t f) (hst : s ⊆ t) : GradSlopeOn s f :=
  ⟨hf.1.mono hst, hf.2.mono hst⟩

end Generic

section Chart

open CellCert.GivenFields (Spline weightPoly radialScale heightDeriv heightRatio radialVec polarVecQ azimVecQ qOf)

def chartBand : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo (-1) 1

theorem chartBand_open : IsOpen chartBand := isOpen_Ioo.preimage continuous_fst

def chartPair (P : ShapeParams) (y : Space) : ℝ × ℝ := (chartCoord P y, heightRatio y)

theorem chartCoord_mem (P : ShapeParams) (hL : 0 < P.chartLength) (y : Space) :
    chartCoord P y ∈ Ioo (-1 : ℝ) 1 := by
  have hd : 0 < ‖y‖ + P.chartLength := by positivity
  have h0 : 0 ≤ chartCoord P y := div_nonneg (norm_nonneg _) hd.le
  refine ⟨by linarith, ?_⟩
  show ‖y‖ / (‖y‖ + P.chartLength) < 1
  rw [div_lt_one hd]
  linarith

theorem polar_cdAt {y : Space} (hy : y ≠ 0) (i : Fin 3) : ContDiffAt ℝ 2 (fun y => polarVecQ y i) y := by
  have hh := CellCert.GivenFields.height2 hy
  fin_cases i
  · simpa [polarVecQ, mul_div_assoc] using hh.mul (ratio_cdAt hy 0)
  · simpa [polarVecQ, mul_div_assoc] using hh.mul (ratio_cdAt hy 1)
  · simpa [polarVecQ, qOf] using (contDiffAt_const.sub (hh.pow 2)).neg

theorem azim_cdAt {y : Space} (hy : y ≠ 0) (i : Fin 3) : ContDiffAt ℝ 2 (fun y => azimVecQ y i) y := by
  fin_cases i
  · simpa [azimVecQ, neg_div] using (ratio_cdAt hy 1).neg
  · simpa [azimVecQ] using ratio_cdAt hy 0
  · simpa [azimVecQ] using (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Space => (0 : ℝ)) y)

theorem vecC_cd {v : Space → Fin 3 → ℝ} (h : ∀ y : Space, y ≠ 0 → ∀ i, ContDiffAt ℝ 2 (fun y => v y i) y) :
    ContDiffOn ℝ 2 (fun y => fun i => ((v y i : ℝ) : ℂ)) {0}ᶜ :=
  contDiffOn_pi.2 fun i y hy => (Complex.ofRealCLM.contDiff.contDiffAt.comp y (h y hy i)).contDiffWithinAt

theorem chartPair_cd (P : ShapeParams) (hL : 0 < P.chartLength) : ContDiffOn ℝ 2 (chartPair P) {0}ᶜ := by
  intro y hy
  have hy' : y ≠ 0 := hy
  have hn : ContDiffAt ℝ 2 (fun y : Space => ‖y‖) y := contDiffAt_norm ℝ hy'
  have hne : ‖y‖ + P.chartLength ≠ 0 := by positivity
  have hT : ContDiffAt ℝ 2 (chartCoord P) y := hn.div (hn.add contDiffAt_const) hne
  exact (hT.prodMk (CellCert.GivenFields.height2 hy')).contDiffWithinAt

theorem weightPoly_cd (a b : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (weightPoly a b) := by
  show ContDiff ℝ n (fun t : ℝ => ((t ^ a * (1 - t) ^ b : ℝ) : ℂ))
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow a).mul ((contDiff_const.sub contDiff_id).pow b))

theorem phaseSlope_cd (P : ShapeParams) (hP : IsShapeParams P) : ContDiffOn ℝ 2 (phaseSlope P) (Iio 1) := by
  obtain ⟨δ, hδ, hf⟩ := hP.phase.smooth
  have hdf : ContDiffOn ℝ 2 (deriv P.radialPhase) (Ioi (-δ)) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hcr : ContDiffOn ℝ 2 (chartRadius P) (Iio 1) := by
    intro t ht
    have hne : 1 - t ≠ 0 := by have : t < 1 := ht; linarith
    exact ((contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) hne).contDiffWithinAt
  have hcr2 : ContDiffOn ℝ 2 (fun t => chartRadius P t ^ 2) (Iio 1) := hcr.pow 2
  have hc : ContDiffOn ℝ 2 (fun t => deriv P.radialPhase (chartRadius P t ^ 2)) (Iio 1) :=
    hdf.comp hcr2 fun t _ => show -δ < chartRadius P t ^ 2 by nlinarith [sq_nonneg (chartRadius P t)]
  exact (contDiffOn_const.mul hcr2).mul hc

end Chart

section Amplitude

open CellCert.GivenFields (Spline weightPoly radialScale heightDeriv heightRatio radialVec polarVecQ azimVecQ qOf)

theorem spline_cd (hsm : JoinedSplineSmooth) {a b : ℕ} {S : Spline} (hS : IsJoinedSpline a b S) (ha : 1 ≤ a)
    (hb : 1 ≤ b) : ContDiff ℝ 1 (fun z : ℝ × ℝ => S.evalHalf z.1 z.2) :=
  (hsm a b S hS).of_le (le_min (by exact_mod_cast ha) (by exact_mod_cast hb))

theorem spline_gs (hsm : JoinedSplineSmooth) (hsl : JoinedSplineGradSlopeBound) {a b : ℕ} {S : Spline}
    (hS : IsJoinedSpline a b S) (ha : 1 ≤ a) (hb : 1 ≤ b) (s : Set (ℝ × ℝ)) :
    GradSlopeOn s (fun z : ℝ × ℝ => S.evalHalf z.1 z.2) := by
  refine gradSlope_mono (t := univ) ⟨(spline_cd hsm hS ha hb).contDiffOn, ?_⟩ (subset_univ s)
  intro z _
  obtain ⟨L, hL⟩ := hsl a b S hS ha hb (‖z‖ + 1)
  refine ⟨L, _, mem_nhdsWithin_of_mem_nhds ?_, hL⟩
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds (by simp)) Metric.ball_subset_closedBall

theorem slice_second (hsm : JoinedSplineSmooth) {a b : ℕ} {S : Spline} (hS : IsJoinedSpline a b S) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (t x : ℝ) : DifferentiableAt ℝ (fun x' => S.evalHalf t x') x :=
  ((spline_cd hsm hS ha hb).differentiable one_ne_zero (t, x)).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)

theorem slice_first (hsm : JoinedSplineSmooth) {a b : ℕ} {S : Spline} (hS : IsJoinedSpline a b S) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (t x : ℝ) : DifferentiableAt ℝ (fun t' => S.evalHalf t' x) t :=
  by
    have h := ((spline_cd hsm hS ha hb).differentiable one_ne_zero (t, x)).comp
      (f := fun t' : ℝ => ((t', x) : ℝ × ℝ)) t (differentiableAt_id.prodMk (differentiableAt_const x))
    exact h

theorem originDeriv_gs (g : OriginProfile) (hg : ContDiffOn ℝ 2 g.eval (Iio 1) ∧
    ∀ R : ℝ, R < 1 → ∃ L : NNReal, LipschitzOnWith L (deriv (deriv g.eval)) (Icc (-R) R)) :
    GradSlopeOn (Ioo (-1 : ℝ) 1) (deriv g.eval) := by
  have h1 : ContDiffOn ℝ 1 (deriv g.eval) (Iio 1) := hg.1.deriv_of_isOpen isOpen_Iio (by norm_num)
  refine ⟨h1.mono Ioo_subset_Iio_self, ?_⟩
  have hdd : LocallyLipschitzOn (Ioo (-1 : ℝ) 1) (deriv (deriv g.eval)) := by
    intro t ht
    have h3 : |t| < 1 := abs_lt.2 ⟨ht.1, ht.2⟩
    have h4 := neg_abs_le t
    have h5 := le_abs_self t
    obtain ⟨L, hL⟩ := hg.2 ((|t| + 1) / 2) (by linarith)
    refine ⟨L, _, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ?_ ?_), hL⟩ <;> linarith
  refine locallyLipschitzOn_congr (locallyLipschitzOn_comp_of_lipschitzWith (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).lipschitzWith hdd) fun t _ => ?_
  simp [toSpanSingleton_deriv]

def compZero (P : ShapeParams) (A : KeyAmp) (z : ℝ × ℝ) : ℂ :=
  -(weightPoly 1 A.highOrder z.1 * ((((-(2 * z.2)) : ℝ) : ℂ) * streamValue P A z.1 z.2 +
      polarFactor z.2 * (A.axisCoef * ((P.origin.eval z.1 : ℝ) : ℂ) + (xDerivSpline A.stream).evalHalf z.1 z.2)))

def compOne (P : ShapeParams) (j : ℤ) (A : KeyAmp) (z : ℝ × ℝ) : ℂ :=
  -((((z.1 * (1 - z.1)) : ℝ) : ℂ) * (deriv (weightPoly 1 A.highOrder) z.1 * streamValue P A z.1 z.2 +
        weightPoly 1 A.highOrder z.1 * (A.axisCoef * ((deriv P.origin.eval z.1 * z.2 : ℝ) : ℂ) +
          (tDerivSpline A.stream).evalHalf z.1 z.2)) +
      Complex.I * ((((j : ℝ) * phaseSlope P z.1) : ℝ) : ℂ) * (weightPoly 1 A.highOrder z.1 * streamValue P A z.1 z.2) +
      2 * (weightPoly 1 A.highOrder z.1 * streamValue P A z.1 z.2))

def compTwo (A : KeyAmp) (z : ℝ × ℝ) : ℂ := weightPoly 1 A.highOrder z.1 * A.swirl.evalHalf z.1 z.2

theorem reduced_zero (hsm : JoinedSplineSmooth) (hder : SplineDerivatives) (P : ShapeParams) (κ : FieldKey)
    (A : KeyAmp) (h2 : κ.label.1 = 0) (hS : IsJoinedSpline 2 2 A.stream) (t x : ℝ) :
    reducedComps P κ A t x 0 = compZero P A (t, x) := by
  have hΨ : HasDerivAt (fun x' => A.stream.evalHalf t x') ((xDerivSpline A.stream).evalHalf t x) x := by
    rw [← ((hder 2 2 A.stream hS).2 (by norm_num)).2 t x]
    exact (slice_second hsm hS (by norm_num) (by norm_num) t x).hasDerivAt
  have h1 : HasDerivAt (fun x' : ℝ => ((P.origin.eval t * x' : ℝ) : ℂ)) ((P.origin.eval t : ℝ) : ℂ) x := by
    simpa using ((hasDerivAt_id x).const_mul (P.origin.eval t)).ofReal_comp
  have hsv : HasDerivAt (fun x' => streamValue P A t x')
      (A.axisCoef * ((P.origin.eval t : ℝ) : ℂ) + (xDerivSpline A.stream).evalHalf t x) x :=
    (h1.const_mul A.axisCoef).add hΨ
  have hq : HasDerivAt (fun x' : ℝ => 1 - x' ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have hpf : HasDerivAt polarFactor (((-(2 * x)) : ℝ) : ℂ) x := hq.ofReal_comp
  have hprod : HasDerivAt (fun x' => polarFactor x' * streamValue P A t x') _ x := hpf.mul hsv
  simp only [reducedComps, ite_eq_left h2, Matrix.cons_val_zero, heightDeriv, hprod.deriv, compZero]

theorem reduced_one (hsm : JoinedSplineSmooth) (hder : SplineDerivatives) (P : ShapeParams) (κ : FieldKey)
    (A : KeyAmp) (h2 : κ.label.1 = 0) (hS : IsJoinedSpline 2 2 A.stream)
    (hg : ContDiffOn ℝ 2 P.origin.eval (Iio 1)) (t x : ℝ) (ht : t < 1) :
    reducedComps P κ A t x 1 = compOne P κ.phaseIndex A (t, x) := by
  have hΨ : HasDerivAt (fun t' => A.stream.evalHalf t' x) ((tDerivSpline A.stream).evalHalf t x) t := by
    rw [← ((hder 2 2 A.stream hS).1 (by norm_num)).2 t x]
    exact (slice_first hsm hS (by norm_num) (by norm_num) t x).hasDerivAt
  have hgd : HasDerivAt P.origin.eval (deriv P.origin.eval t) t :=
    ((hg.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Iio.mem_nhds ht)).hasDerivAt
  have hsv : HasDerivAt (fun t' => streamValue P A t' x)
      (A.axisCoef * ((deriv P.origin.eval t * x : ℝ) : ℂ) + (tDerivSpline A.stream).evalHalf t x) t :=
    ((hgd.mul_const x).ofReal_comp.const_mul A.axisCoef).add hΨ
  have hp : HasDerivAt (weightPoly 1 A.highOrder) (deriv (weightPoly 1 A.highOrder) t) t :=
    ((weightPoly_cd 1 A.highOrder (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hprod : HasDerivAt (fun t' => weightPoly 1 A.highOrder t' * streamValue P A t' x) _ t := hp.mul hsv
  simp only [reducedComps, ite_eq_left h2, Matrix.cons_val_one, Matrix.cons_val_zero, shiftedScale, radialScale,
    hprod.deriv, compOne]

theorem reduced_two (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (h2 : κ.label.1 = 0) (t x : ℝ) :
    reducedComps P κ A t x 2 = compTwo A (t, x) := by
  simp [reducedComps, h2, compTwo]

end Amplitude

section Assembly

open CellCert.GivenFields (Spline weightPoly radialScale heightDeriv heightRatio radialVec polarVecQ azimVecQ qOf)

/-- If `JoinedSplineSmooth` and `SplineDerivatives` hold, `keyVector P κ A σ` for a key of type two
is `keyPhase` times a combination of the three frame vectors. The coefficients are `compZero`,
`compOne` and `compTwo` at `chartPair P y`. The key has `κ.label.1 = 0`, the chart length of `P` is
positive, the spline `stream` of `A` is a joined spline of orders `(2, 2)`, and the origin profile
is twice continuously differentiable for `t < 1`. -/
theorem keyVector_eq (hsm : JoinedSplineSmooth) (hder : SplineDerivatives) (P : ShapeParams) (κ : FieldKey)
    (A : KeyAmp) (σ : ℝ) (hL : 0 < P.chartLength) (h2 : κ.label.1 = 0) (hS : IsJoinedSpline 2 2 A.stream)
    (hg : ContDiffOn ℝ 2 P.origin.eval (Iio 1)) :
    keyVector P κ A σ = fun y => keyPhase P κ σ y • (compZero P A (chartPair P y) • CellCert.GivenFields.radialC y +
      compOne P κ.phaseIndex A (chartPair P y) • CellCert.GivenFields.polarC y + compTwo A (chartPair P y) • CellCert.GivenFields.azimC y) := by
  funext y i
  have ht : chartCoord P y < 1 := (chartCoord_mem P hL y).2
  simp only [keyVector, reduced_zero hsm hder P κ A h2 hS, reduced_one hsm hder P κ A h2 hS hg _ _ ht,
    reduced_two P κ A h2, Pi.smul_apply, Pi.add_apply, smul_eq_mul, CellCert.GivenFields.radialC, CellCert.GivenFields.polarC, CellCert.GivenFields.azimC, chartPair]

/-- If three propositions on joined splines hold, `compZero P A`, `compOne P j A` and `compTwo A`
are in the class `GradSlopeOn` on the band `chartBand`. The propositions are `JoinedSplineSmooth`,
`SplineDerivatives` and `JoinedSplineGradSlopeBound`. Here `P` are valid shape parameters, the
splines `stream` and `swirl` of `A` are joined splines of orders `(2, 2)` and `(1, 1)`, and the
origin profile is twice continuously differentiable for `t < 1` with a second derivative that is
Lipschitz on `[-R, R]` for every `R < 1`. -/
theorem amplitude_gs (hsm : JoinedSplineSmooth) (hder : SplineDerivatives) (hsl : JoinedSplineGradSlopeBound)
    (P : ShapeParams) (hP : IsShapeParams P) (j : ℤ) (A : KeyAmp) (hS : IsJoinedSpline 2 2 A.stream)
    (hG : IsJoinedSpline 1 1 A.swirl)
    (hg : ContDiffOn ℝ 2 P.origin.eval (Iio 1) ∧
      ∀ R : ℝ, R < 1 → ∃ L : NNReal, LipschitzOnWith L (deriv (deriv P.origin.eval)) (Icc (-R) R)) :
    GradSlopeOn chartBand (compZero P A) ∧ GradSlopeOn chartBand (compOne P j A) ∧
      GradSlopeOn chartBand (compTwo A) := by
  have hV := chartBand_open
  have hfst : MapsTo (fun z : ℝ × ℝ => z.1) chartBand (Ioo (-1) 1) := fun z hz => hz
  have hfst' : MapsTo (fun z : ℝ × ℝ => z.1) chartBand (Iio 1) := fun z hz => (hz : z.1 ∈ Ioo (-1 : ℝ) 1).2
  have smooth : ∀ {f : ℝ × ℝ → ℂ}, ContDiffOn ℝ 2 f chartBand → GradSlopeOn chartBand f :=
    fun h => gradSlope_of_two hV h
  have hw : GradSlopeOn chartBand (fun z : ℝ × ℝ => weightPoly 1 A.highOrder z.1) :=
    smooth ((weightPoly_cd 1 A.highOrder (n := 2)).comp contDiff_fst).contDiffOn
  have hwd : GradSlopeOn chartBand (fun z : ℝ × ℝ => deriv (weightPoly 1 A.highOrder) z.1) := by
    have h : ContDiff ℝ 2 (deriv (weightPoly 1 A.highOrder)) :=
      (contDiff_succ_iff_deriv.1 (weightPoly_cd 1 A.highOrder (n := 2 + 1))).2.2
    exact smooth (h.comp contDiff_fst).contDiffOn
  have hge : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => P.origin.eval z.1) chartBand :=
    hg.1.comp contDiff_fst.contDiffOn hfst'
  have hgeC : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => ((P.origin.eval z.1 : ℝ) : ℂ)) chartBand :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hge
  have hsnd : ContDiff ℝ 2 (fun z : ℝ × ℝ => z.2) := contDiff_snd
  have hΨ := spline_gs hsm hsl hS (by norm_num) (by norm_num) chartBand
  have hΨx := spline_gs hsm hsl ((hder 2 2 A.stream hS).2 (by norm_num)).1 (by norm_num) (by norm_num) chartBand
  have hΨt := spline_gs hsm hsl ((hder 2 2 A.stream hS).1 (by norm_num)).1 (by norm_num) (by norm_num) chartBand
  have hGs := spline_gs hsm hsl hG (by norm_num) (by norm_num) chartBand
  have hαx : GradSlopeOn chartBand (fun z : ℝ × ℝ => A.axisCoef * ((P.origin.eval z.1 * z.2 : ℝ) : ℂ)) :=
    smooth (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hge.mul hsnd.contDiffOn)))
  have hsv : GradSlopeOn chartBand (fun z : ℝ × ℝ => streamValue P A z.1 z.2) := gradSlope_add hV hαx hΨ
  have hq : GradSlopeOn chartBand (fun z : ℝ × ℝ => (((-(2 * z.2)) : ℝ) : ℂ)) :=
    smooth (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hsnd).neg).contDiffOn
  have hpf : GradSlopeOn chartBand (fun z : ℝ × ℝ => polarFactor z.2) :=
    smooth (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hsnd.pow 2))).contDiffOn
  have hαg : GradSlopeOn chartBand (fun z : ℝ × ℝ => A.axisCoef * ((P.origin.eval z.1 : ℝ) : ℂ)) :=
    smooth (contDiffOn_const.mul hgeC)
  have h0 : GradSlopeOn chartBand (fun z : ℝ × ℝ => -(weightPoly 1 A.highOrder z.1 *
      ((((-(2 * z.2)) : ℝ) : ℂ) * streamValue P A z.1 z.2 + polarFactor z.2 *
        (A.axisCoef * ((P.origin.eval z.1 : ℝ) : ℂ) + (xDerivSpline A.stream).evalHalf z.1 z.2)))) :=
    gradSlope_neg hV (gradSlope_mul hV hw (gradSlope_add hV (gradSlope_mul hV hq hsv)
      (gradSlope_mul hV hpf (gradSlope_add hV hαg hΨx))))
  have hgd : GradSlopeOn chartBand (fun z : ℝ × ℝ => deriv P.origin.eval z.1) :=
    gradSlope_comp hV isOpen_Ioo (originDeriv_gs P.origin hg) (gradSlope_of_two hV contDiff_fst.contDiffOn) hfst
  have hαd : GradSlopeOn chartBand (fun z : ℝ × ℝ => A.axisCoef * ((deriv P.origin.eval z.1 * z.2 : ℝ) : ℂ)) :=
    gradSlope_mul hV (gradSlope_const hV _)
      (gradSlope_ofReal hV (gradSlope_mul hV hgd (gradSlope_of_two hV hsnd.contDiffOn)))
  have htt : GradSlopeOn chartBand (fun z : ℝ × ℝ => (((z.1 * (1 - z.1)) : ℝ) : ℂ)) :=
    smooth (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_const.sub contDiff_fst))).contDiffOn
  have hps : GradSlopeOn chartBand (fun z : ℝ × ℝ => Complex.I * ((((j : ℝ) * phaseSlope P z.1) : ℝ) : ℂ)) :=
    smooth (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul ((phaseSlope_cd P hP).comp contDiff_fst.contDiffOn hfst'))))
  have hws := gradSlope_mul hV hw hsv
  have h1 : GradSlopeOn chartBand (fun z : ℝ × ℝ => -((((z.1 * (1 - z.1)) : ℝ) : ℂ) *
      (deriv (weightPoly 1 A.highOrder) z.1 * streamValue P A z.1 z.2 +
        weightPoly 1 A.highOrder z.1 * (A.axisCoef * ((deriv P.origin.eval z.1 * z.2 : ℝ) : ℂ) +
          (tDerivSpline A.stream).evalHalf z.1 z.2)) +
      Complex.I * ((((j : ℝ) * phaseSlope P z.1) : ℝ) : ℂ) * (weightPoly 1 A.highOrder z.1 * streamValue P A z.1 z.2) +
      2 * (weightPoly 1 A.highOrder z.1 * streamValue P A z.1 z.2))) :=
    gradSlope_neg hV (gradSlope_add hV (gradSlope_add hV
      (gradSlope_mul hV htt (gradSlope_add hV (gradSlope_mul hV hwd hsv)
        (gradSlope_mul hV hw (gradSlope_add hV hαd hΨt))))
      (gradSlope_mul hV hps hws)) (gradSlope_mul hV (gradSlope_const hV _) hws))
  exact ⟨h0, h1, gradSlope_mul hV hw hGs⟩

end Assembly

end Internal

open CellCert.GivenFields (Spline heightRatio radialVec polarVecQ azimVecQ)

open Internal in
/-- A type two key field is `C¹` off the origin, with a Lipschitz gradient on every shell
`0 < ρ ≤ ‖y‖ ≤ R`. The hypotheses are the four facts on splines and on the origin profile, valid `P`
and `D`, and a key `κ ∈ D.keys` with `κ.label.1 = 0`. The proof writes the field with `keyVector_eq`
as the phase times three components along the frame vectors, puts every factor in the class
`GradSlopeOn` on `{0}ᶜ`, and uses that a shell is compact (`gradSlope_slopeBound_of_compact`). -/
theorem typeTwoKey_offOrigin_of (hsm : JoinedSplineSmooth) (hder : SplineDerivatives)
    (hsl : JoinedSplineGradSlopeBound) (hor : OriginProfileSmooth) (P : ShapeParams) (D : TimeFieldData)
    (κ : FieldKey) (σ : ℝ) (hP : IsShapeParams P) (hD : IsTimeFieldData D) (hκ : κ ∈ D.keys)
    (h2 : κ.label.1 = 0) :
    ContDiffOn ℝ 1 (keyVector P κ (D.amp κ) σ) {0}ᶜ ∧ ∀ ρ R : ℝ, 0 < ρ → ∃ L : NNReal,
      LipschitzOnWith L (fderiv ℝ (keyVector P κ (D.amp κ) σ)) {y | ρ ≤ ‖y‖ ∧ ‖y‖ ≤ R} := by
  have hU : IsOpen ({0}ᶜ : Set Space) := isOpen_compl_singleton
  have hL := hP.chartLength_pos
  have hS := hD.stream_class κ hκ h2
  have hG := hD.swirl_class κ hκ h2
  have hg := hor P.origin hP.origin
  obtain ⟨h0, h1, h2'⟩ := amplitude_gs hsm hder hsl P hP κ.phaseIndex (D.amp κ) hS hG hg
  have hch : GradSlopeOn {0}ᶜ (chartPair P) := gradSlope_of_two hU (chartPair_cd P hL)
  have hmap : MapsTo (chartPair P) {0}ᶜ chartBand := fun y _ => chartCoord_mem P hL y
  have hfr : ∀ {v : Space → Fin 3 → ℝ}, (∀ y : Space, y ≠ 0 → ∀ i, ContDiffAt ℝ 2 (fun y => v y i) y) →
      GradSlopeOn {0}ᶜ (fun y => fun i => ((v y i : ℝ) : ℂ)) := fun h => gradSlope_of_two hU (vecC_cd h)
  have hR : GradSlopeOn {0}ᶜ CellCert.GivenFields.radialC := hfr fun y hy i => ratio_cdAt hy i
  have hQ : GradSlopeOn {0}ᶜ CellCert.GivenFields.polarC := hfr fun y hy i => polar_cdAt hy i
  have hA : GradSlopeOn {0}ᶜ CellCert.GivenFields.azimC := hfr fun y hy i => azim_cdAt hy i
  have hΦ : GradSlopeOn {0}ᶜ (keyPhase P κ σ) :=
    gradSlope_of_two hU (keyPhase_cd P hP κ σ h2).contDiffOn
  have hall := gradSlope_smul hU hΦ (gradSlope_add hU (gradSlope_add hU
    (gradSlope_smul hU (gradSlope_comp hU chartBand_open h0 hch hmap) hR)
    (gradSlope_smul hU (gradSlope_comp hU chartBand_open h1 hch hmap) hQ))
    (gradSlope_smul hU (gradSlope_comp hU chartBand_open h2' hch hmap) hA))
  rw [keyVector_eq hsm hder P κ (D.amp κ) σ hL h2 hS hg.1]
  refine ⟨hall.1, fun ρ R hρ => gradSlope_slopeBound_of_compact hall ?_ ?_⟩
  · refine (isCompact_closedBall (0 : Space) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) ?_
    intro y hy
    exact mem_closedBall_zero_iff.2 hy.2
  · intro y hy h0y
    have h0y' : y = 0 := h0y
    subst h0y'
    have h3 : ρ ≤ ‖(0 : Space)‖ := hy.1
    rw [norm_zero] at h3
    linarith

end GivenShape

end CertCell

end Breakdown

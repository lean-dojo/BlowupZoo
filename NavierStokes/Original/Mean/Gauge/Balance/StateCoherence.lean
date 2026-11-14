/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Physical.ResidualNaturality
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean

/-!
# Chart naturality of the moving-gauge pressure reconstruction

A chart map on the universal cover scales the radius, acts linearly on the slow variables and
by a covering map on the torus. When the primitive gauge data of two gauges correspond under
such a map, the recomputed pressure and the retained cutoff alias of one state are the pullbacks
of those of the other. The hypotheses only transport the primitive gauge data and the incoming
state on whole radial and torus fibers; the pressure and the alias are recomputed from their
integral definitions. The last section checks the hypotheses for the similarity gauge between
two bands, which is the chart compatibility of Section 8.7.

## Main definitions

* `chartEquiv`: the chart map on the universal cover.
* `pressureAlias`: the scalar pressure alias of the moving gauge.
* `GaugeOn`: two gauges correspond under a chart map on a slow region.
* `bandScale`, `bandSlowEquiv`, `bandChartEquiv`: the chart map between two bands.

## Main results

* `reconstructState_on`: pressure reconstruction commutes with the chart map.
* `pressureAlias_on`, `pressureAliasState_on`: the pressure alias transports under the chart map.
* `similarityGaugeOn`: the similarity gauge satisfies `GaugeOn` for the band chart maps.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 8.7: the agreement of the pressure reconstruction between charts.
-/

namespace NavierStokes.GaugeStateCoherence

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open PhysicalResidualNaturality


variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The invertible map on the universal cover. -/
noncomputable def chartEquiv (l : ℝ) (hl : l ≠ 0) (P : S ≃L[ℝ] T) (k : ℕ) :
    PressureStream.Lift S ≃L[ℝ] PressureStream.Lift T :=
  (PhysicalResidualNaturality.scalarEquiv ℝ l hl).prodCongr
    (P.prodCongr (CommonCoverSolve.coverPower k))

/-- The chart map scales the radius by `l`, applies `P` to the slow variable and the `k`-fold
cover map to the torus variable. -/
@[simp] theorem chartEquiv_apply (l : ℝ) (hl : l ≠ 0) (P : S ≃L[ℝ] T) (k : ℕ)
    (z : PressureStream.Lift S) :
    chartEquiv l hl P k z = (l * z.1, (P z.2.1, TemporalMeanUpdate.coverMap k z.2.2)) := by
  simp only [chartEquiv, ContinuousLinearEquiv.prodCongr_apply,
    PhysicalResidualNaturality.scalarEquiv_apply, smul_eq_mul,
    MeanChartCompatibility.coverMap_eq_coverPower]

/-- Pulling back along the cover is composition with the chart map, times the factor `u`. -/
theorem coverPull_eq (l : ℝ) (hl : l ≠ 0) (P : S ≃L[ℝ] T) (k : ℕ)
    (u : ℝ) (f : PressureStream.Lift T → ℝ) (z : PressureStream.Lift S) :
    MeanChartCompatibility.coverPull l P.toContinuousLinearMap k u f z =
      u * f (chartEquiv l hl P k z) := by
  rw [chartEquiv_apply]
  rfl

/-! ## Whole-fiber locality of the gauge operators -/

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The pressure source at a point depends only on the input on the same radial and torus
fiber. -/
private theorem pressureSource_fiberLocal (a b : ℝ) (hab : a < b) (ell : S → ℝ) :
    PhysicalMeanDomain.FiberLocal (VariableGaugeMean.pressureSource a b hab ell) := by
  intro f g s he r Y
  unfold VariableGaugeMean.pressureSource
  rw [he r Y, show PressureStream.pressureMass f s = PressureStream.pressureMass g s from
    PhysicalMeanDomain.liftedPressureMass_fiberLocal f g s he r Y]

/-- The mean pressure depends on the profile parameters only through their values. -/
private theorem meanPressure_congr_profile {d a b d' a' b' : ℝ} {hab : a < b} {hab' : a' < b'}
    (hd : d = d') (ha : a = a') (hb : b = b') (M : ℝ) (ell : S → ℝ)
    (v : Plane) (f : PressureStream.Lift S → ℝ) :
    VariableGaugeMean.meanPressure d a b M hab ell v f =
      VariableGaugeMean.meanPressure d' a' b' M hab' ell v f := by grind

/-- The scalar whose negative is the radial component of `pressureAliasState`. -/
noncomputable def pressureAlias (d a b M : ℝ) (hab : a < b) (ell : S → ℝ)
    (v : Plane) (f : PressureStream.Lift S → ℝ) : PressureStream.Lift S → ℝ :=
  VariableGaugeMean.compactAlias d a b M ell v
    (VariableGaugeMean.pressureSource a b hab ell f)

/-- On a fiber where the length `ell` is positive, the moving pressure alias is the fixed alias
with endpoints `ell a` and `ell b`. -/
private theorem pressureAlias_eq_fixed {a b : ℝ} (hab : a < b) (d M : ℝ) (ell : S → ℝ)
    (v : Plane) (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S)
    (hl : 0 < ell z.2.1) :
    pressureAlias d a b M hab ell v f z =
      PressureStream.pressureAlias d (ell z.2.1 * a) (ell z.2.1 * b) M
        (mul_lt_mul_of_pos_left hab hl) v f z :=
  PhysicalMeanDomain.physicalAlias_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b) M v
    _ _ z.2.1 (fun r Y ↦ VariableGaugeMean.pressureSource_eq_fixed hab ell f
      (r, (z.2.1, Y)) hl) z.1 z.2.2

/-- The fixed pressure alias depends on its endpoints only through their values. -/
private theorem pressureAlias_congr_endpoints {a b a' b' : ℝ} {hab : a < b} {hab' : a' < b'}
    (ha : a = a') (hb : b = b') (d M : ℝ) (v : Plane)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) :
    PressureStream.pressureAlias d a b M hab v f z =
      PressureStream.pressureAlias d a' b' M hab' v f z := by grind

/-! ## Recomputed pressure from transported primitive data -/

/-- Two gauges correspond under the chart map on the slow set `V`: they have the same profile
endpoints and exponent, positive lengths related by the factor `l`, and matching radial
transport vectors. Only primitive gauge data are compared. -/
structure GaugeOn (V : Set S) (l : ℝ) (P : S →L[ℝ] T) (k : ℕ)
    (g : VariableGaugeMean.GaugeData S) (r : VariableGaugeMean.GaugeData T)
    (n nr : ℕ) : Prop where
  /-- The reference and source radial gauges use the same exponent. -/
  exponent : r.radial.exponent = g.radial.exponent
  /-- The reference and source radial gauges use the same normalized inner radius. -/
  inner : r.radial.inner = g.radial.inner
  /-- The reference and source radial gauges use the same normalized outer radius. -/
  outer : r.radial.outer = g.radial.outer
  /-- The source gauge length is positive on the comparison region. -/
  positive : ∀ s ∈ V, 0 < g.length n s
  /-- The reference gauge length pulled back to the source is `l` times the source length. -/
  length : ∀ s ∈ V, r.length nr (P s) = l * g.length n s
  /-- The radial gauge directions satisfy the scaled cover-map frequency identity. -/
  frequency : g.radial.frequency n • TemporalMeanUpdate.coverMap k g.radial.radialDirection =
    (r.radial.frequency nr * l ^ g.radial.exponent) • r.radial.radialDirection

/-- A fiber-local operator transports a scalar identity under the chart map when, at every
point of the region, its value on the cover pullback is `c` times the target at the image. -/
theorem scalarOn_of_fiberLocal {l : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ) {u c : ℝ}
    {F : (PressureStream.Lift S → ℝ) → PressureStream.Lift S → ℝ}
    {g : PressureStream.Lift T → ℝ} {V : Set S}
    {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
    (hF : PhysicalMeanDomain.FiberLocal F)
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u f fr)
    (hpull : ∀ z ∈ PhysicalMeanDomain.slowDomain V,
      F (MeanChartCompatibility.coverPull l P.toContinuousLinearMap k u fr) z =
        c * g (l * z.1, (P z.2.1, TemporalMeanUpdate.coverMap k z.2.2))) :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c (F f) g := by
  intro z hz
  have hfiber (r : ℝ) (Y : Plane) : f (r, (z.2.1, Y)) =
      MeanChartCompatibility.coverPull l P.toContinuousLinearMap k u fr (r, (z.2.1, Y)) := by
    rw [coverPull_eq l hl.ne' P k]
    exact he _ hz
  rw [hF _ _ z.2.1 hfiber z.1 z.2.2, chartEquiv_apply]
  exact hpull z hz

/-- The mean pressure transports under the chart map, with the scalar factor divided by `l`,
when the frequencies and the lengths match. -/
private theorem meanPressure_on {l : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    {a b d M N u : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (v w : Plane) (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    (ell : S → ℝ) (ell' : T → ℝ) {V : Set S} {U : Set T} (hU : IsOpen U)
    (hmap : MapsTo P V U) (hpos : ∀ s ∈ V, 0 < ell s)
    (hlen : ∀ s ∈ V, ell' (P s) = l * ell s)
    {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u f fr)
    (hf : ContDiffOn ℝ ∞ fr (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U fr)
    (hs : VariableGaugeMean.SupportedGauge a b ell' U fr) :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) (u / l)
      (VariableGaugeMean.meanPressure d a b M hab ell v f)
      (VariableGaugeMean.meanPressure d a b N hab ell' w fr) :=
  scalarOn_of_fiberLocal (F := VariableGaugeMean.meanPressure d a b M hab ell v) hl P k
    (fun f g s hfg ↦ VariableGaugeMean.compactPrimitive_fiberLocal d a b M ell v _ _ s
      (pressureSource_fiberLocal a b hab ell f g s hfg)) he
    fun z hz ↦ VariableGaugeMean.meanPressure_coverPull hl ha hab hd P.toContinuousLinearMap
      k M N u v w hshift ell ell' hU hf hp hs z (hmap hz) (hpos _ hz) (hlen _ hz)

/-- Reconstructing the pressure commutes with the chart map on the region. -/
theorem reconstructState_on {l c : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    {V : Set S} {U : Set T} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
    (g : VariableGaugeMean.GaugeData S) (gr : VariableGaugeMean.GaugeData T)
    (C : CorrectionState.Context (PressureStream.Lift S))
    (Cr : CorrectionState.Context (PressureStream.Lift T))
    (s : CorrectionState.State (PressureStream.Lift S))
    (r : CorrectionState.State (PressureStream.Lift T)) (n nr : ℕ)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hg : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
    (H : StateOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l s r n nr)
    (G : ContextOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l C Cr n nr)
    (hf : ContDiffOn ℝ ∞ (r.gr Cr nr) (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U (r.gr Cr nr))
    (hs : VariableGaugeMean.SupportedGauge gr.radial.inner gr.radial.outer (gr.length nr) U
        (r.gr Cr nr)) :
    StateOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l
      (VariableGaugeMean.reconstructState g C s)
          (VariableGaugeMean.reconstructState gr Cr r) n nr := by
  refine ⟨H.mean, ?_, H.oscillation, H.oscillatoryPressure, H.baseError, H.gaussian, H.aliasError⟩
  have hgr := H.gr G (PhysicalMeanDomain.slowDomain_open hV) hl.ne'
  have hsup : VariableGaugeMean.SupportedGauge g.radial.inner g.radial.outer (gr.length nr) U
      (r.gr Cr nr) := by
    simpa only [hg.inner, hg.outer] using hs
  have ht := meanPressure_on hl P k ha g.radial.inner_lt_outer hd
    g.radial.radialDirection gr.radial.radialDirection hg.frequency (g.length n) (gr.length nr)
    hU hmap hg.positive hg.length hgr hf hp hsup
  have hfactor : c * c * l / l = c * c := mul_div_cancel_right₀ (c*c) hl.ne'
  change ScalarOn _ _ _ (VariableGaugeMean.meanPressure _ _ _ _ _ _ _ _)
    (VariableGaugeMean.meanPressure _ _ _ _ _ _ _ _)
  rw [meanPressure_congr_profile (hab' := g.radial.inner_lt_outer) hg.exponent hg.inner hg.outer
    (gr.radial.frequency nr) (gr.length nr) gr.radial.radialDirection (r.gr Cr nr)]
  exact ht.reweight hfactor

/-! ## The retained pressure alias has the residual units -/

/-- The fixed pressure alias is fiber local. -/
private theorem fixedPressureAlias_fiberLocal (d a b M : ℝ) (hab : a < b) (v : Plane) :
    PhysicalMeanDomain.FiberLocal (S := S) (PressureStream.pressureAlias d a b M hab v) := by
  intro f g s he r Y
  exact PhysicalMeanDomain.physicalAlias_fiberLocal d a b M v _ _ s
    (PhysicalMeanDomain.pressureSource_fiberLocal a b hab f g s he) r Y

/-- The moving pressure alias vanishes at nonpositive radius. -/
private theorem pressureAlias_zero_of_nonpositive {a b d : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (M : ℝ) (ell : S → ℝ) (v : Plane) (f : PressureStream.Lift S → ℝ)
    (z : PressureStream.Lift S) (hl : 0 < ell z.2.1) (hz : z.1 ≤ 0) :
    pressureAlias d a b M hab ell v f z = 0 := by
  by_contra hn
  have hh := RadialPullback.physicalAlias_supported (mul_pos hl ha)
    (mul_lt_mul_of_pos_left hab hl) hd M ((0 : S), v)
    (VariableGaugeMean.pressureSource a b hab ell f) hn
  exact (not_lt_of_ge (hh.1.trans hz)) (mul_pos hl ha)

/-- The moving pressure alias depends on the profile parameters only through their values. -/
private theorem pressureAlias_congr_profile {d a b d' a' b' : ℝ} {hab : a < b} {hab' : a' < b'}
    (hd : d = d') (ha : a = a') (hb : b = b') (M : ℝ) (ell : S → ℝ)
    (v : Plane) (f : PressureStream.Lift S → ℝ) :
    pressureAlias d a b M hab ell v f = pressureAlias d' a' b' M hab' ell v f := by grind

/-- Naturality of the variable-gauge alias, including all nonpositive
radii where the cutoff makes both sides vanish. -/
private theorem pressureAlias_coverPull {l a b d : ℝ} (hl : 0 < l) (ha : 0 < a)
    (hab : a < b) (hd : 0 < d) (P : S →L[ℝ] T) (k : ℕ) (M N u : ℝ)
    (v w : Plane) (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    (ell : S → ℝ) (ell' : T → ℝ) {U : Set T} (hU : IsOpen U)
    {f : PressureStream.Lift T → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U f) (hs : VariableGaugeMean.SupportedGauge a b ell' U f)
    (z : PressureStream.Lift S) (hz : P z.2.1 ∈ U) (hzl : 0 < ell z.2.1)
    (hell : ell' (P z.2.1) = l * ell z.2.1) :
    pressureAlias d a b M hab ell v (MeanChartCompatibility.coverPull l P k u f) z =
      u * pressureAlias d a b N hab ell' w f
        (MeanChartCompatibility.chartLinear l (P.prodMap (TemporalMeanUpdate.coverMap k)) z) := by
  have hzl' : 0 < ell' (P z.2.1) := by rw [hell]; exact mul_pos hl hzl
  by_cases hr : 0 ≤ z.1
  · let g := PhysicalMeanDomain.freezeSlow (P z.2.1) f
    have hg : ContDiff ℝ ∞ g := VariableGaugeMean.freezeSlow_contDiff hU hz hf
    have hgp : PressureStream.TorusPeriodicLift g := by
      intro r _ Y j
      exact hp r (P z.2.1) hz Y j
    have hgs : RadialAlias.RadiallySupported (l * (ell z.2.1 * a)) (l * (ell z.2.1 * b)) g := by
      intro p hne
      have h := hs (p.1, (P z.2.1, p.2.2)) hz hne
      rw [hell] at h
      simp only [mul_assoc] at h
      exact h
    have he (r : ℝ) (Y : Plane) : g (r, (P z.2.1, Y)) = f (r, (P z.2.1, Y)) := rfl
    have hscaleA : l * (ell z.2.1 * a) = ell' (P z.2.1) * a := by rw [hell]; ring
    have hscaleB : l * (ell z.2.1 * b) = ell' (P z.2.1) * b := by rw [hell]; ring
    have ht := MeanChartCompatibility.pressureAlias_coverPull hl (mul_pos hzl ha)
      (mul_lt_mul_of_pos_left hab hzl) hd P k M N u v w hshift hg hgp hgs z hr
    have hleft : PressureStream.pressureAlias d (ell z.2.1 * a) (ell z.2.1 * b) M
        (mul_lt_mul_of_pos_left hab hzl) v (MeanChartCompatibility.coverPull l P k u g) z =
      PressureStream.pressureAlias d (ell z.2.1 * a) (ell z.2.1 * b) M
        (mul_lt_mul_of_pos_left hab hzl) v (MeanChartCompatibility.coverPull l P k u f) z :=
      fixedPressureAlias_fiberLocal d _ _ M _ v
        (MeanChartCompatibility.coverPull l P k u g) (MeanChartCompatibility.coverPull l P k u f)
        z.2.1 (fun _ _ ↦ rfl) z.1 z.2.2
    rw [pressureAlias_eq_fixed hab d M ell v _ z hzl,
      pressureAlias_eq_fixed hab d N ell' w f _ hzl']
    change _ = u * PressureStream.pressureAlias d (l * (ell z.2.1 * a))
      (l * (ell z.2.1 * b)) N _ w g
        (MeanChartCompatibility.chartLinear l (P.prodMap (TemporalMeanUpdate.coverMap k)) z) at ht
    rw [hleft] at ht
    rw [pressureAlias_congr_endpoints
        (hab' := mul_lt_mul_of_pos_left hab hzl') hscaleA hscaleB] at ht
    exact ht.trans (congrArg (fun t : ℝ ↦ u * t)
      (fixedPressureAlias_fiberLocal d (ell' (P z.2.1) * a)
        (ell' (P z.2.1) * b) N (mul_lt_mul_of_pos_left hab hzl') w g f (P z.2.1) he
        (l * z.1) (TemporalMeanUpdate.coverMap k z.2.2)))
  · have hzr : z.1 ≤ 0 := (lt_of_not_ge hr).le
    rw [pressureAlias_zero_of_nonpositive ha hab hd M ell v _ z hzl hzr,
      pressureAlias_zero_of_nonpositive ha hab hd N ell' w f _ hzl'
        (mul_nonpos_of_nonneg_of_nonpos hl.le hzr), mul_zero]

/-- The moving pressure alias transports under the chart map. -/
private theorem pressureAlias_on {l : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    {a b d M N u : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (v w : Plane) (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    (ell : S → ℝ) (ell' : T → ℝ) {V : Set S} {U : Set T} (hU : IsOpen U)
    (hmap : MapsTo P V U) (hpos : ∀ s ∈ V, 0 < ell s)
    (hlen : ∀ s ∈ V, ell' (P s) = l * ell s)
    {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u f fr)
    (hf : ContDiffOn ℝ ∞ fr (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U fr)
    (hs : VariableGaugeMean.SupportedGauge a b ell' U fr) :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u
      (pressureAlias d a b M hab ell v f) (pressureAlias d a b N hab ell' w fr) :=
  scalarOn_of_fiberLocal (F := pressureAlias d a b M hab ell v) hl P k
    (fun f g s hfg ↦ PhysicalMeanDomain.physicalAlias_fiberLocal d (ell s * a) (ell s * b) M v
      _ _ s (pressureSource_fiberLocal a b hab ell f g s hfg)) he
    fun z hz ↦ pressureAlias_coverPull hl ha hab hd P.toContinuousLinearMap
      k M N u v w hshift ell ell' hU hf hp hs z (hmap hz) (hpos _ hz) (hlen _ hz)

/-- Every component of the pressure-alias state transports under the chart map. -/
theorem pressureAliasState_on {l c : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) (k : ℕ)
    {V : Set S} {U : Set T} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
    (g : VariableGaugeMean.GaugeData S) (gr : VariableGaugeMean.GaugeData T)
    (C : CorrectionState.Context (PressureStream.Lift S))
    (Cr : CorrectionState.Context (PressureStream.Lift T))
    (s : CorrectionState.State (PressureStream.Lift S))
    (r : CorrectionState.State (PressureStream.Lift T)) (n nr : ℕ)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hg : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
    (H : StateOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l s r n nr)
    (G : ContextOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l C Cr n nr)
    (hf : ContDiffOn ℝ ∞ (r.gr Cr nr) (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U (r.gr Cr nr))
    (hs : VariableGaugeMean.SupportedGauge gr.radial.inner gr.radial.outer (gr.length nr) U
        (r.gr Cr nr)) :
    ∀ z ∈ PhysicalMeanDomain.slowDomain V, ∀ theta i,
      VariableGaugeMean.pressureAliasState g C s n (z, theta) i =
        (c*c*l) * VariableGaugeMean.pressureAliasState gr Cr r nr
          (chartEquiv l hl.ne' P k z, theta) i := by
  have hgr := H.gr G (PhysicalMeanDomain.slowDomain_open hV) hl.ne'
  have hsup : VariableGaugeMean.SupportedGauge g.radial.inner g.radial.outer (gr.length nr) U
      (r.gr Cr nr) := by
    simpa only [hg.inner, hg.outer] using hs
  have ht := pressureAlias_on hl P k ha g.radial.inner_lt_outer hd
    g.radial.radialDirection gr.radial.radialDirection hg.frequency (g.length n) (gr.length nr)
    hU hmap hg.positive hg.length hgr hf hp hsup
  have heq := pressureAlias_congr_profile (hab := gr.radial.inner_lt_outer)
      (hab' := g.radial.inner_lt_outer)
    hg.exponent hg.inner hg.outer (gr.radial.frequency nr) (gr.length nr) gr.radial.radialDirection
        (r.gr Cr nr)
  intro z hz theta i
  have he := ht z hz
  rw [← heq] at he
  fin_cases i
  · change -pressureAlias _ _ _ _ _ _ _ _ z = (c*c*l) * -pressureAlias _ _ _ _ _ _ _ _ _
    rw [he]
    ring
  · change (0 : ℝ) = (c*c*l) * 0
    simp
  · change (0 : ℝ) = (c*c*l) * 0
    simp

/-! ## The similarity gauge in two bands -/

/-- The radial scale `(Q_n / Q_m)^(1/2)` between bands `n` and `m`. -/
noncomputable def bandScale (n m : ℕ) : ℝ :=
  (ChartScales.Q n / ChartScales.Q m) ^ (1 / 2 : ℝ)

/-- The band scale is positive. -/
theorem bandScale_pos (n m : ℕ) : 0 < bandScale n m :=
  Real.rpow_pos_of_pos (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) _

/-- The velocity scale `(Q_n / Q_m)^A` between bands `n` and `m`. -/
noncomputable def bandVelocityScale (h : ℝ) (n m : ℕ) : ℝ :=
  (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.A h

/-- The slow map between bands `n` and `m`: `T` is scaled by `Q_n / Q_m` and `Z` by its power
`D`. The slow coordinates are ordered `(T, Z)`, as in the moving mean gauge. -/
noncomputable def bandSlowEquiv (h : ℝ) (n m : ℕ) : Plane ≃L[ℝ] Plane :=
  (PhysicalResidualNaturality.scalarEquiv ℝ (ChartScales.Q n / ChartScales.Q m)
    (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)).ne').prodCongr
  (PhysicalResidualNaturality.scalarEquiv ℝ
    ((ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h)
    (Real.rpow_pos_of_pos (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) _).ne')

/-- The band slow map scales `T` by `Q_n / Q_m` and `Z` by its power `D`. -/
@[simp] theorem bandSlowEquiv_apply (h : ℝ) (n m : ℕ) (s : Plane) :
    bandSlowEquiv h n m s =
      ((ChartScales.Q n / ChartScales.Q m) * s.1,
        (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h * s.2) := rfl

/-- The chart map between bands `n` and `m`. -/
noncomputable def bandChartEquiv (h : ℝ) (n m k : ℕ) :
    PressureStream.Lift Plane ≃L[ℝ] PressureStream.Lift Plane :=
  chartEquiv (bandScale n m) (bandScale_pos n m).ne' (bandSlowEquiv h n m) k

/-- The band chart map in coordinates. -/
@[simp] theorem bandChartEquiv_apply (h : ℝ) (n m k : ℕ) (z : PressureStream.Lift Plane) :
    bandChartEquiv h n m k z =
      (bandScale n m * z.1, (bandSlowEquiv h n m z.2.1, TemporalMeanUpdate.coverMap k z.2.2)) :=
  chartEquiv_apply _ _ _ _ _

/-- The slow length `q` scales by the band scale under the band slow map. -/
theorem qLength_bandSlowEquiv {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (n m : ℕ) {s : Plane} (hs : 0 < s.1) :
    VariableGaugeMean.qLength (2*h) (bandSlowEquiv h n m s) =
      bandScale n m * VariableGaugeMean.qLength (2*h) s := by
  change Real.sqrt (SimilarityCoordinates.coordinateQ (2*h)
      ((ChartScales.Q n / ChartScales.Q m) * s.1,
        (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h * s.2)) = _
  rw [SimilarityHomogeneity.coordinateQ_scale_h hh hh1
    (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) hs,
    Real.sqrt_mul (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)).le]
  rw [Real.sqrt_eq_rpow]
  rfl

/-- The similarity gauge satisfies all primitive transport laws with the
band scales and common-index gap. -/
theorem similarityGaugeOn {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (d a b M : ℝ) (hab : a < b) (index : ℕ → ℕ) (n m k : ℕ)
    (hi : index n + k = index m) {V : Set Plane} (hV : ∀ s ∈ V, 0 < s.1) :
    GaugeOn V (bandScale n m) (bandSlowEquiv h n m).toContinuousLinearMap k
      (VariableGaugeMean.similarityGauge h d a b M hab index)
      (VariableGaugeMean.similarityGauge h d a b M hab index) n m := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro s hs
    exact VariableGaugeMean.qLength_pos (by linarith) (by linarith) (hV s hs)
  · intro s hs
    exact qLength_bandSlowEquiv hh hh1 n m (hV s hs)
  · change MeanChartCompatibility.radialFrequency h n (index n) d M •
      TemporalMeanUpdate.coverMap k (TorusInverse.vector .radial) =
      (MeanChartCompatibility.radialFrequency h m (index m) d M * bandScale n m ^ d) •
        TorusInverse.vector .radial
    have hp : bandScale n m ^ d = ChartScales.Q n ^ (d / 2) / ChartScales.Q m ^ (d / 2) := by
      unfold bandScale
      rw [← Real.rpow_mul (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)).le,
        show (1 / 2 : ℝ) * d = d / 2 by ring]
      exact Real.div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le (d / 2)
    rw [MeanChartCompatibility.coverMap_radial, smul_smul]
    congr 1
    -- Moving from band `n` to band `m` trades `Λ^k` for the band scale to the power `d`.
    rw [MeanChartCompatibility.radialFrequency, MeanChartCompatibility.radialFrequency, hp, ← hi,
      pow_add]
    field_simp [(Real.rpow_pos_of_pos (ChartScales.Q_pos m) (d / 2)).ne']

/-- The band scale as a ratio power. -/
theorem bandScale_eq_ratioPower (n m : ℕ) :
    bandScale n m = PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q m) (1/2) :=
  Real.div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le _

/-- The band velocity scale as a ratio power. -/
theorem bandVelocityScale_eq_ratioPower (h : ℝ) (n m : ℕ) :
    bandVelocityScale h n m =
      PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q m)
          (CoordinateAlgebra.A h) :=
  Real.div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le _

/-! ## Support, on the same moving shell -/

end

end NavierStokes.GaugeStateCoherence

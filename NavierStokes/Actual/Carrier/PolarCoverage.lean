/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Uniform.ResidualJetBounds
import NavierStokes.Actual.Initial.Initialization

/-!
# Polar graph coverage of the active annulus

Take a point `w` of the active cone and a band `n` with `q ≤ Q n < 2 q`, where
`q = physicalQ h w`. Then the scaled radial coordinate lies in the annulus
`[inner, outer]`, and every polar chart graph through it lands in `nativeDomain` and in
the closure of the lifted strip. The native domain allows every positive radius over the
slow region. The weighted strip is reached through its closure at the two radial endpoints.

## Main definitions

* `active`: the active cone.
* `inner`, `outer`: the endpoints of the annulus.
* `nativeDomain`: the lift of the domain points with positive radius.

## Main results

* `scaledRadial_mem_annulus`: the scaled radial coordinate lies in the annulus.
* `polarGraph_mem_nativeDomain`: each polar chart graph lands in the native domain.
* `polarGraph_mem_closure`: each polar chart graph lands in the closure of the lifted strip.
-/

open NavierStokes.PhysicalMeanJetBounds (Point)
open NavierStokes.PhysicalResidualJetBounds (Cylinder)

noncomputable section

namespace NavierStokes.SelectedPolarCoverage

open Set Function Filter ProblemStatement CorrectionInitialization
open PhysicalWaveSum PhysicalGraphBounds PhysicalMeanJetBounds
open scoped Topology

/-- The active cone: space-time points whose slow chart radius lies between the active
endpoints. -/
noncomputable def active : Set SpaceTime :=
  {w | (SlowBorelBase.cartesianChart SelectedPrimary.h w).2.1 ∈
    Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
      (NominalConeAssembly.activeRight SelectedPrimary.nominal)}

/-- The inner radius of the annulus, a quarter of the left target radius. -/
noncomputable def inner : ℝ :=
  PrimaryTargetBounds.leftRadius SelectedPrimary.nominal / 4

/-- The outer radius of the annulus, twice the right target radius. -/
noncomputable def outer : ℝ :=
  2 * PrimaryTargetBounds.rightRadius SelectedPrimary.nominal

/-- The lift of the domain points with positive radius. -/
noncomputable def nativeDomain : Set Cylinder :=
  HarmonicResidual.liftDomain
    (SelectedInitialization.geometry.domain ∩ {x : Point | 0 < x.1})

/-- The inner radius is positive. -/
theorem inner_pos : 0 < inner :=
  div_pos (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal) (by norm_num)

/-- The native domain is open. -/
theorem nativeDomain_open : IsOpen nativeDomain :=
  HarmonicResidual.liftDomain_open
    (SelectedInitialization.geometry.domain_open.inter
      (isOpen_lt continuous_const continuous_fst))

/-- The preterminal exterior of the active cone is open. -/
theorem exterior_open : IsOpen {w : SpaceTime | w ∈ preterminal ∧ w ∉ active} :=
  BaseResidual.chartedDomain_isOpen SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half
    (show IsOpen {p : ℝ × ℝ | p.1 ∉ Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
      (NominalConeAssembly.activeRight SelectedPrimary.nominal)} from
      (isClosed_Icc.preimage continuous_fst).isOpen_compl)

/-! ## Scale identities for any profile -/

/-- The radius of the graph point is nonnegative. -/
theorem graph_radius_nonneg (h : ℝ) (n d : ℕ) (w : SpaceTime) :
    0 ≤ (graph h n d w).1 := by
  rw [graph_radius]
  exact PolarCharts.radius_nonneg _

/-- Half the squared profile radius of the graph point is the slow chart radius of `w`. -/
theorem graph_profileRadius_sq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (n d : ℕ) {w : SpaceTime} (hw : w ∈ preterminal) :
    ((graph h n d w).1 /
      VariableGaugeMean.qLength (2 * h) (graph h n d w).2.1) ^ 2 / 2 =
        (SlowBorelBase.cartesianChart h w).2.1 := by
  have hq := physicalQ_pos hh hh1 hw
  have hQ := ChartScales.Q_pos n
  have hqc : 0 < SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1 := by
    rw [graph_q_eq hh hh1 n d hw]
    exact div_pos hq hQ
  change ((graph h n d w).1 /
    Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1)) ^ 2 / 2 = _
  have hsq : (graph h n d w).1 ^ 2 = (w.2 0 ^ 2 + w.2 1 ^ 2) / ChartScales.Q n := by
    rw [graph_radius, PolarCharts.radius_sq]
    have hs : (ChartScales.Q n ^ (-(1 / 2 : ℝ))) ^ 2 = (ChartScales.Q n)⁻¹ := by
      rw [← Real.rpow_mul_natCast hQ.le]
      norm_num [Real.rpow_neg_one]
    change (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * w.2 0) ^ 2 +
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * w.2 1) ^ 2 = _
    calc
      _ = (ChartScales.Q n ^ (-(1 / 2 : ℝ))) ^ 2 * (w.2 0 ^ 2 + w.2 1 ^ 2) := by ring
      _ = _ := by rw [hs]; ring
  rw [div_pow, Real.sq_sqrt hqc.le, hsq, graph_q_eq hh hh1 n d hw]
  change ((w.2 0 ^ 2 + w.2 1 ^ 2) / ChartScales.Q n /
    (physicalQ h w / ChartScales.Q n)) / 2 =
      ((w.2 0 ^ 2 + w.2 1 ^ 2) / 2) / physicalQ h w
  rw [div_div_div_cancel_right₀ hQ.ne']
  ring

/-- On the active cone, the profile radius of the graph point lies between the target radii. -/
theorem graph_profileRadius_mem {F : OutgoingProfile.Profile}
    (W : NominalProfile.Witness F) (n d : ℕ) {w : SpaceTime}
    (hw : w ∈ preterminal)
    (hactive : (SlowBorelBase.cartesianChart F.data.h w).2.1 ∈
      Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :
    (graph F.data.h n d w).1 /
      VariableGaugeMean.qLength (2 * F.data.h) (graph F.data.h n d w).2.1 ∈
        Icc (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) := by
  have hsq := graph_profileRadius_sq F.data.h_pos F.data.h_lt_half n d hw
  have hr := div_nonneg (graph_radius_nonneg F.data.h n d w)
    (graph_length_pos F.data.h_pos F.data.h_lt_half n d hw).le
  have ha := PrimaryTargetBounds.leftRadius_pos W
  have hb := PrimaryTargetBounds.rightRadius_pos W
  have hasq : PrimaryTargetBounds.leftRadius W ^ 2 =
      2 * NominalConeAssembly.activeLeft W :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos W).le)
  have hbsq : PrimaryTargetBounds.rightRadius W ^ 2 =
      2 * NominalConeAssembly.activeRight W :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (LeadingStressWeights.activeRight_pos W).le)
  constructor
  · apply (sq_le_sq₀ ha.le hr).mp
    nlinarith [hactive.1]
  · apply (sq_le_sq₀ hr hb.le).mp
    nlinarith [hactive.2]

/-! ## The selected band lies in the native slow window -/

/-- For such a band, the graph point lies in the domain. -/
private theorem graph_mem_domain (n d : ℕ) {w : SpaceTime} (hw : w ∈ preterminal)
    (hqQ : physicalQ SelectedPrimary.h w ≤ ChartScales.Q n)
    (hQq : ChartScales.Q n < 2 * physicalQ SelectedPrimary.h w) :
    graph SelectedPrimary.h n d w ∈ SelectedInitialization.geometry.domain := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  change 0 < (graph SelectedPrimary.h n d w).2.1.1 ∧ SimilarityCoordinates.coordinateQ
    (2 * SelectedPrimary.h) (graph SelectedPrimary.h n d w).2.1 ∈ Ioo (1 / 2 : ℝ) 2
  refine ⟨graph_time_pos _ n d hw, ?_⟩
  rw [graph_q_eq hh hh1 n d hw]
  have hQ := ChartScales.Q_pos n
  exact ⟨(lt_div_iff₀ hQ).mpr (by linarith), (div_lt_iff₀ hQ).mpr (by linarith)⟩

/-- If `q` and `Q n` agree up to a factor two and the profile radius of the graph point lies
between the target radii, then the scaled radial coordinate lies in the annulus. -/
theorem scaledRadial_mem_annulus_of_profileRadius (n : ℕ) {w : SpaceTime}
    (hw : w ∈ preterminal)
    (hlo : physicalQ SelectedPrimary.h w / 2 ≤ ChartScales.Q n)
    (hhi : ChartScales.Q n ≤ 2 * physicalQ SelectedPrimary.h w)
    (hr : (graph SelectedPrimary.h n 0 w).1 /
      VariableGaugeMean.qLength (2 * SelectedPrimary.h) (graph SelectedPrimary.h n 0 w).2.1 ∈
        Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    scaledRadial n w ∈ annulus inner outer := by
  have hell := graph_length_pos SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half n 0 hw
  have hlen := graph_length_bounds SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half n 0 hw hlo hhi
  have hloR := (le_div_iff₀ hell).mp hr.1
  have hhiR := (div_le_iff₀ hell).mp hr.2
  have ha := PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal
  have hb := PrimaryTargetBounds.rightRadius_pos SelectedPrimary.nominal
  have hRlo : PrimaryTargetBounds.leftRadius SelectedPrimary.nominal / 2 ≤
      (graph SelectedPrimary.h n 0 w).1 := by nlinarith [hlen.1]
  have hRhi : (graph SelectedPrimary.h n 0 w).1 ≤
      2 * PrimaryTargetBounds.rightRadius SelectedPrimary.nominal := by nlinarith [hlen.2]
  rw [graph_radius] at hRlo hRhi
  refine ⟨?_, ?_⟩
  · simpa only [outer, Metric.mem_closedBall, dist_zero_right] using
      (PolarCharts.norm_le_radius (scaledRadial n w)).trans hRhi
  · change PrimaryTargetBounds.leftRadius SelectedPrimary.nominal / 4 ≤ ‖scaledRadial n w‖
    linarith only [hRlo, PolarCharts.radius_le_two_norm (scaledRadial n w)]

/-- On the active cone and for such a band, the scaled radial coordinate lies in the annulus. -/
theorem scaledRadial_mem_annulus (n : ℕ) {w : SpaceTime} (hw : w ∈ preterminal)
    (hactive : w ∈ active)
    (hqQ : physicalQ SelectedPrimary.h w ≤ ChartScales.Q n)
    (hQq : ChartScales.Q n < 2 * physicalQ SelectedPrimary.h w) :
    scaledRadial n w ∈ annulus inner outer := by
  have hlo : physicalQ SelectedPrimary.h w / 2 ≤ ChartScales.Q n := by linarith
  exact scaledRadial_mem_annulus_of_profileRadius n hw hlo hQq.le
    (graph_profileRadius_mem SelectedPrimary.nominal n 0 hw hactive)

/-- Each polar chart graph through the annulus lands in the native domain. -/
theorem polarGraph_mem_nativeDomain (j : PolarCharts.Index) (n d : ℕ)
    {w : SpaceTime} (hw : w ∈ preterminal) (hactive : w ∈ active)
    (hqQ : physicalQ SelectedPrimary.h w ≤ ChartScales.Q n)
    (hQq : ChartScales.Q n < 2 * physicalQ SelectedPrimary.h w)
    (hj : scaledRadial n w ∈ PolarCharts.chartDomain inner j) :
    PhysicalResidualJetBounds.polarGraph inner SelectedPrimary.h j n d w ∈ nativeDomain := by
  rw [PhysicalResidualJetBounds.polarGraph_eq_meanGraph inner_pos SelectedPrimary.h j n d hj]
  have hr := graph_profileRadius_mem SelectedPrimary.nominal n d hw hactive
  have hell := graph_length_pos SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half n d hw
  exact ⟨⟨graph_mem_domain n d hw hqQ hQq,
    (mul_pos (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal) hell).trans_le
      ((le_div_iff₀ hell).mp hr.1)⟩, Set.mem_univ _⟩

/-- Each polar chart graph through the annulus lands in the closure of the lifted strip. -/
theorem polarGraph_mem_closure (j : PolarCharts.Index) (n d : ℕ)
    {w : SpaceTime} (hw : w ∈ preterminal) (hactive : w ∈ active)
    (hqQ : physicalQ SelectedPrimary.h w ≤ ChartScales.Q n)
    (hQq : ChartScales.Q n < 2 * physicalQ SelectedPrimary.h w)
    (hj : scaledRadial n w ∈ PolarCharts.chartDomain inner j) :
    PhysicalResidualJetBounds.polarGraph inner SelectedPrimary.h j n d w ∈
      closure (HarmonicResidual.liftDomain SelectedInitialization.geometry.strip.domain) := by
  rw [PhysicalResidualJetBounds.polarGraph_eq_meanGraph inner_pos SelectedPrimary.h j n d hj]
  let G := SelectedInitialization.geometry
  set x := graph SelectedPrimary.h n d w
  have hx : x ∈ G.domain := graph_mem_domain n d hw hqQ hQq
  have hr : (LocalSignedRequest.profileMap G.coord x).1 ∈ Icc G.patch.a G.patch.b :=
    graph_profileRadius_mem SelectedPrimary.nominal n d hw hactive
  -- The segment `r ↦ (r * ℓ, x.2)` over the open patch interval stays in the strip, and `x`
  -- is its value at the closed endpoint `x.1 / ℓ`.
  let ell := Real.sqrt (MeanRankUpdate.chartQ G.coord x)
  have hell : 0 < ell := Real.sqrt_pos.mpr (G.region.chartQ_pos hx)
  let f : ℝ → Point := fun r ↦ (r * ell, x.2)
  have hf : Continuous f := (continuous_id.mul continuous_const).prodMk continuous_const
  have hmaps : MapsTo f (Ioo G.patch.a G.patch.b) G.strip.domain := by
    intro r hr
    apply (LocalSignedRequest.movingStrip_domain G.region G.patch.a G.patch.b
      G.leftWeight G.rightWeight G.patch.a_pos G.left_pos G.right_pos G.epsilon G.slow
      G.epsilon_pos G.epsilon_le_one G.slow_ge_one (f r)).mpr
    refine ⟨hx, ?_⟩
    change r * ell / ell ∈ Ioo G.patch.a G.patch.b
    simpa only [mul_div_cancel_right₀ _ hell.ne'] using hr
  have hrcl : x.1 / ell ∈ closure (Ioo G.patch.a G.patch.b) := by
    rw [closure_Ioo G.patch.a_lt_b.ne]
    exact hr
  have hfcl := hf.continuousAt.continuousWithinAt.mem_closure hrcl hmaps
  have hfx : f (x.1 / ell) = x := by grind
  rw [hfx] at hfcl
  exact (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt.mem_closure hfcl
    (fun y hy ↦ ⟨hy, Set.mem_univ _⟩)

end NavierStokes.SelectedPolarCoverage

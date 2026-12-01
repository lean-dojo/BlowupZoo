/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Local.RankDefect
import NavierStokes.Waves.Primary.Bounds.ResidualClass
import NavierStokes.Waves.Primary.Bounds.MaterialDefect
import NavierStokes.Original.Torus.Residual.TZ
import NavierStokes.Original.Waves.Primary.Bounds.TargetBounds
import NavierStokes.Base.Bounds.AllBandJets
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The correction context of the slow base

The native slow order is `(T,Z)`. The explicit linear map `slowCoordinates` converts to the
`(R,(Z,T))` order used by the physical base charts. Every field uses one fixed final profile,
coefficient family, and schedule.
-/

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.BaseContextAssembly

open Set Function Filter WeightedClasses
open scoped ContDiff Topology BigOperators EuclideanSpace

/-- The lifted correction point `(R, ((T, Z), w))`, with `w` an auxiliary plane. -/
abbrev Point := PressureStream.Lift Plane

/-- The native band index of band `n`. -/
noncomputable def commonIndex (h : ℝ) (n : ℕ) : ℕ := ChartScales.nativeIndex h n

/-- The slow scale `max 1 S_n`. -/
noncomputable def slowScale (n : ℕ) : ℝ := max 1 (ChartScales.S n)

/-- The slow scale is at least `1`. -/
theorem one_le_slowScale (n : ℕ) : 1 ≤ slowScale n := le_max_left _ _

/-- Reconstruction data on the radial interval `(a, b)` with the radial exponent of `h`. -/
noncomputable def reconstruction (h a b : ℝ) (hab : a < b) :
    CorrectionState.ReconstructionData where
  exponent := ChartScales.radialExponent h
  inner := a
  outer := b
  inner_lt_outer := hab
  frequency n := ChartScales.Lambda ^ commonIndex h n *
    ChartScales.Q n ^ (ChartScales.radialExponent h / 2)
  radialDirection := TorusInverse.vector .radial

/-- The correction operators of the graph reconstruction on `(a, b)`. -/
noncomputable def operators (h a b : ℝ) (hab : a < b) : MeanIncrementBounds.Operators Point :=
  CorrectionState.graphOperators (reconstruction h a b hab) (ChartScales.epsilon h)
    (fun n ↦ ChartScales.Tg ^ commonIndex h n * ChartScales.Q n ^ (1 + h))
    ((0, 1), 0) ((1, 0), 0) (TorusInverse.vector .temporal)

/-- The fixed `TZ -> ZT` permutation, discarding auxiliary variables. -/
noncomputable def slowCoordinates : Point →L[ℝ] Slow where
  toFun x := (x.1, (x.2.1.2, x.2.1.1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk (continuous_snd.fst.snd.prodMk continuous_snd.fst.fst)

/-- `slowCoordinates` sends `(R, ((T, Z), w))` to `(R, (Z, T))`. -/
@[simp] theorem slowCoordinates_apply (x : Point) :
    slowCoordinates x = (x.1, (x.2.1.2, x.2.1.1)) := rfl

/-- `slowCoordinates` has norm at most `1`. -/
theorem slowCoordinates_norm_le : ‖slowCoordinates‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp only [slowCoordinates_apply, one_mul, Prod.norm_def]
  exact max_le_max le_rfl ((max_comm _ _).le.trans (le_max_left _ _))

/-- The physical space-time point of a correction point in band `n`. -/
noncomputable def physicalPoint (h : ℝ) (n : ℕ) (x : Point) : ProblemStatement.SpaceTime :=
  BaseChartJets.bandPoint h (ChartScales.Q n) (slowCoordinates x)

/-- For `T > 0` the physical point lies before time `1`. -/
theorem physicalPoint_time (h : ℝ) (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) :
    (physicalPoint h n x).1 < 1 := BaseChartJets.bandPoint_time (ChartScales.Q_pos n) hT

/-- The physical point is smooth in the correction point. -/
theorem physicalPoint_smooth (h : ℝ) (n : ℕ) : ContDiff ℝ ∞ (physicalPoint h n) := by
  change ContDiff ℝ ∞ (fun x : Point ↦
    (1 - ChartScales.Q n * x.2.1.1,
      !₂[Real.sqrt (ChartScales.Q n) * x.1, 0,
        ChartScales.Q n ^ CoordinateAlgebra.D h * x.2.1.2]))
  apply ContDiff.prodMk
  · exact contDiff_const.sub (contDiff_const.mul contDiff_snd.fst.fst)
  · apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun x : Point ↦ Real.sqrt (ChartScales.Q n) * x.1)
      exact contDiff_const.mul contDiff_fst
    · change ContDiff ℝ ∞ (fun _ : Point ↦ (0 : ℝ))
      exact contDiff_const
    · change ContDiff ℝ ∞ (fun x : Point ↦ ChartScales.Q n ^ CoordinateAlgebra.D h * x.2.1.2)
      exact contDiff_const.mul contDiff_snd.fst.snd

section OperatorBounds

/-- The time coefficients are uniformly bounded and the radial coefficients are at most
`C ε_n^{-κ}`. -/
private theorem coefficients_uniform (h : ℝ) (hh : 0 ≤ h) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, ‖ChartScales.timeCoefficient h n‖ ≤ C ∧
      ‖ChartScales.radialCoefficient h n‖ ≤ C * ChartScales.epsilon h n ^ (-ChartScales.kappa) := by
  let C := 1 + ∑ i ∈ Finset.range 4,
    (‖ChartScales.timeCoefficient h i‖ + ‖ChartScales.radialCoefficient h i‖)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hpow : 1 ≤ ChartScales.epsilon h n ^ (-ChartScales.kappa) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (ChartScales.epsilon_pos h n)
      (ChartScales.epsilon_le_one h hh n) (by norm_num [ChartScales.kappa])
  rcases lt_or_ge n 4 with hn | hn
  · have hs := Finset.single_le_sum (fun i (_ : i ∈ Finset.range 4) ↦
      add_nonneg (norm_nonneg (ChartScales.timeCoefficient h i))
        (norm_nonneg (ChartScales.radialCoefficient h i))) (Finset.mem_range.mpr hn)
    have hs' := hs.trans (le_add_of_nonneg_left zero_le_one)
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hs',
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hs').trans
        (le_mul_of_one_le_right (by linarith) hpow)⟩
  · have hSn : 1 ≤ ChartScales.S n := by
      have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
      dsimp [ChartScales.S]
      nlinarith
    have htp := ChartScales.timeCoefficient_pos h n
    have ht : ChartScales.timeCoefficient h n ≤ 1 :=
      (ChartScales.timeCoefficient_bounds h hh hn).2.trans
          (div_le_one_of_le₀ hSn (zero_le_one.trans hSn))
    rw [Real.norm_eq_abs, abs_of_pos htp, Real.norm_eq_abs,
      abs_of_pos (ChartScales.radialCoefficient_pos h n), ChartScales.radialCoefficient_eq]
    exact ⟨by linarith, (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_one htp.le ht ChartScales.rho_pos.le).trans hC)
      (Real.rpow_nonneg (ChartScales.epsilon_pos h n).le _)).trans_eq (mul_comm _ _)⟩

/-- The moving strip over a slow region with radial window `(a, b)` and edge constants
`cL`, `cR`. -/
noncomputable def movingStrip {h : ℝ} (hh : 0 ≤ h) (U : LocalSignedRequest.SlowRegion (2 * h))
    (a b cL cR : ℝ) (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR) : StripData Point :=
  LocalSignedRequest.movingStripData U a b cL cR ha hcL hcR
    (ChartScales.epsilon h) slowScale (ChartScales.epsilon_pos h)
    (ChartScales.epsilon_le_one h hh) one_le_slowScale

/-- A smooth function of the radius on a bounded radial range is an unweighted class of
order `0`. -/
theorem radial_unweighted {s : StripData Point} {a b : ℝ}
    (hr : ∀ x ∈ s.domain, x.1 ∈ Icc a b) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    UnweightedClass s 0 (fun _ x ↦ g x.1) := by
  apply unweighted_of_finiteJetBounds _ _ (hg.comp contDiff_fst).contDiffOn
  intro m
  obtain ⟨C, _, hC⟩ := WeightedRadialPrimitive.cutoff_finiteJet_bound
    (E := Plane × Plane) a b g hg m
  exact ⟨C, fun j hj x hx ↦ hC j hj x (hr x hx)⟩

/-- On the moving strip the radius lies in `[√qlo a, √qhi b]`. -/
theorem movingStrip_radial_bounds {h : ℝ} (hh : 0 ≤ h)
    (U : LocalSignedRequest.SlowRegion (2 * h))
    (a b cL cR : ℝ) (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    {x : Point} (hx : x ∈ (movingStrip hh U a b cL cR ha hcL hcR).domain) :
    x.1 ∈ Icc (Real.sqrt U.qlo * a) (Real.sqrt U.qhi * b) :=
  LocalSignedRequest.moving_radial_bounds U ha hx.1 hx.2.1

/-- The correction operators satisfy the operator bounds on the moving strip with exponent `κ`. -/
theorem operator_bounds {h : ℝ} (hh : 0 ≤ h) (U : LocalSignedRequest.SlowRegion (2 * h))
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) :
    MeanIncrementBounds.OperatorBounds (movingStrip hh U a b cL cR ha hcL hcR)
      (operators h a b hab) ChartScales.kappa := by
  let s := movingStrip hh U a b cL cR ha hcL hcR
  have hmin : 0 < Real.sqrt U.qlo * a := mul_pos (Real.sqrt_pos.mpr U.qlo_pos) ha
  have hr : ∀ x ∈ s.domain, x.1 ∈ Icc (Real.sqrt U.qlo * a) (Real.sqrt U.qhi * b) :=
    fun _ hx ↦ movingStrip_radial_bounds hh U a b cL cR ha hcL hcR hx
  have hpos {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
      UnweightedClass s 0 (fun _ x ↦ g x.1) := by
    have hext : ContDiff ℝ ∞ (g ∘ TerminalEdgeFactor.positiveExtension (Real.sqrt U.qlo * a)) :=
      contDiffOn_univ.mp (hg.comp (TerminalEdgeFactor.positiveExtension_contDiff _).contDiffOn
        fun x _ ↦ TerminalEdgeFactor.positiveExtension_pos hmin x)
    refine MeanIncrementBounds.class_congr (radial_unweighted hr hext) fun _ x hx ↦ ?_
    simp only [comp_apply, TerminalEdgeFactor.positiveExtension_eq hmin (hr x hx).1]
  obtain ⟨C, hC, hb⟩ := coefficients_uniform h hh
  refine ⟨rfl, ?_, ?_, ?_, ?_, by norm_num [ChartScales.kappa], ?_⟩
  · change UnweightedClass s 0
      (fun _ x ↦ RadialPullback.radialJacobian (ChartScales.radialExponent h) x.1)
    refine hpos fun x hx ↦ ?_
    exact (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hx.ne')).contDiffWithinAt
  · exact hpos (contDiffOn_id.inv fun x hx ↦ hx.ne')
  · exact ⟨C, zero_le_one.trans hC, 0, fun n ↦ by simp only [pow_zero, mul_one]; exact (hb n).2⟩
  · exact ⟨C, zero_le_one.trans hC, 0, fun n ↦ by
      simp only [Real.rpow_zero, pow_zero, mul_one]; exact (hb n).1⟩
  · intro x _
    change WeightedRadialPrimitive.zeta cL cR _ _ ≤ 1
    unfold WeightedRadialPrimitive.zeta
    exact (mul_le_mul (FlatCutoff.edge_le_one hcL.le _)
      (FlatCutoff.edge_le_one hcR.le _) (FlatCutoff.edge_nonneg _ _) zero_le_one).trans_eq (by simp)

end OperatorBounds

section NativeGeometry

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

/-- The moving strip of the final base on its primary radial window. -/
noncomputable def nativeStrip (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    StripData Point :=
  movingStrip F.data.h_pos.le U (PrimaryTargetBounds.leftRadius W)
      (PrimaryTargetBounds.rightRadius W)
    (AnnularSlowBase.edgeExponent W / 4) 1 (PrimaryTargetBounds.leftRadius_pos W)
    (div_pos (AnnularSlowBase.edgeExponent_pos W) (by norm_num)) zero_lt_one

/-- Membership in the native strip: slow point in `U` and profile radius in the primary window. -/
theorem nativeStrip_mem (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) (x : Point) :
    x ∈ (nativeStrip W U).domain ↔ x.2.1 ∈ U.carrier ∧
      PrimaryTargetBounds.profileRadius F.data.h (slowCoordinates x) ∈
        Ioo (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) := by
  rw [nativeStrip, movingStrip, LocalSignedRequest.movingStrip_domain]
  rw [PrimaryTargetBounds.profileRadius]
  change (_ ∧ _) ↔ (_ ∧ x.1 / Real.sqrt
    (BaseChartJets.normalizedCoordinates F.data.h (PrimaryTargetBounds.meanPoint x)).1 ∈ _)
  rw [PrimaryTargetBounds.meanPoint_scalar]
  rfl

/-- Native strip points have positive radius. -/
theorem nativeStrip_radius (U : LocalSignedRequest.SlowRegion (2 * F.data.h))
    {x : Point} (hx : x ∈ (nativeStrip W U).domain) : 0 < x.1 := by
  have hr := movingStrip_radial_bounds F.data.h_pos.le U _ _ _ _
    (PrimaryTargetBounds.leftRadius_pos W)
    (div_pos (AnnularSlowBase.edgeExponent_pos W) (by norm_num)) zero_lt_one hx
  exact (mul_pos (Real.sqrt_pos.mpr U.qlo_pos) (PrimaryTargetBounds.leftRadius_pos W)).trans_le hr.1

/-- Native strip points have positive time. -/
theorem nativeStrip_time (U : LocalSignedRequest.SlowRegion (2 * F.data.h))
    {x : Point} (hx : x ∈ (nativeStrip W U).domain) : 0 < x.2.1.1 :=
  U.time_pos _ ((nativeStrip_mem W U x).mp hx).1

/-- Native strip points map into the active annulus. -/
theorem nativeStrip_active (U : LocalSignedRequest.SlowRegion (2 * F.data.h))
    {x : Point} (hx : x ∈ (nativeStrip W U).domain) :
    (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).2 ∈
        AnnularSlowBase.annulus W := by
  have hT := nativeStrip_time W U hx
  have hr := ((nativeStrip_mem W U x).mp hx).2
  have hpos := PrimaryTargetBounds.profileRadius_pos (F := F) (p := slowCoordinates x)
    hT (nativeStrip_radius W U hx)
  have he := PrimaryTargetBounds.profileRadius_sq (F := F) (p := slowCoordinates x) hT
  have ha : (PrimaryTargetBounds.leftRadius W)^2 = 2 * NominalConeAssembly.activeLeft W :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos W).le)
  have hb : (PrimaryTargetBounds.rightRadius W)^2 = 2 * NominalConeAssembly.activeRight W :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (LeadingStressWeights.activeRight_pos W).le)
  have hls := sq_lt_sq' (by linarith [PrimaryTargetBounds.leftRadius_pos W]) hr.1
  have hrs := sq_lt_sq' (by linarith [PrimaryTargetBounds.rightRadius_pos W]) hr.2
  have heta := BaseChartJets.normalizedCoordinates_eta F.data.h_pos F.data.h_lt_half
    (p := slowCoordinates x) hT
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · exact ⟨(abs_lt.mp heta).1.le, (abs_lt.mp heta).2.le⟩

/-- On the native strip the strip weight is the final base weight. -/
theorem nativeStrip_weight (U : LocalSignedRequest.SlowRegion (2 * F.data.h))
    {x : Point} (hx : x ∈ (nativeStrip W U).domain) :
    (nativeStrip W U).zeta x = AnnularSlowBase.weight W
      (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).2 := by
  change (LocalSignedRequest.movingStripData U _ _ _ _ _ _ _ _ _ _ _ _).zeta x = _
  rw [PrimaryTargetBounds.movingStripData_zeta]
  exact PrimaryTargetBounds.movingWeight_eq W (nativeStrip_time W U hx) (nativeStrip_radius W U hx)

/-- Insert zero auxiliary variables, retaining the explicit coordinate order. -/
noncomputable def insertSlow : Slow →L[ℝ] Point where
  toFun p := (p.1, ((p.2.2, p.2.1), 0))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  cont :=
      continuous_fst.prodMk ((continuous_snd.snd.prodMk continuous_snd.fst).prodMk continuous_const)

/-- `slowCoordinates` inverts `insertSlow`. -/
theorem slowCoordinates_insertSlow (p : Slow) : slowCoordinates (insertSlow p) = p := rfl

/-- The slow points whose insertion lies in the native strip. -/
noncomputable def slowCarrier (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) : Set Slow :=
  insertSlow ⁻¹' (nativeStrip W U).domain

/-- The slow carrier is open. -/
theorem slowCarrier_open (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    IsOpen (slowCarrier W U) := (nativeStrip W U).isOpen_domain.preimage insertSlow.continuous

/-- The phase domain with the slow carrier in every band. -/
noncomputable def phaseDomain (U : LocalSignedRequest.SlowRegion (2 * F.data.h))
    (ι : Type*) : PhaseJetBounds.Domain ι Slow :=
  BaseChartJets.oneDomain ι (fun _ ↦ slowCarrier W U) (fun _ ↦ slowCarrier_open W U)

/-- `slowCoordinates` maps the native strip into the slow carrier. -/
theorem slowCoordinates_maps (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    MapsTo slowCoordinates (nativeStrip W U).domain (slowCarrier W U) := by
  intro x hx
  apply (nativeStrip_mem W U _).mpr
  exact (nativeStrip_mem W U x).mp hx

/-- The lower radius `√qlo` times the left primary radius. -/
noncomputable def geometryRadius (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) : ℝ :=
  Real.sqrt U.qlo * PrimaryTargetBounds.leftRadius W

/-- The upper time bound `max 1 qhi + 1`. -/
noncomputable def geometryUpper (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) : ℝ :=
  max 1 U.qhi + 1

/-- A common bound for the chart geometry of the region. -/
noncomputable def geometryBound (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) : ℝ :=
  max 1 (max (Real.sqrt (max 1 U.qhi) * PrimaryTargetBounds.rightRadius W)
    (max ((max 1 U.qhi) ^ CoordinateAlgebra.D F.data.h) (max 1 U.qhi)))

/-- The geometry radius is positive. -/
theorem geometryRadius_pos (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    0 < geometryRadius W U :=
        mul_pos (Real.sqrt_pos.mpr U.qlo_pos) (PrimaryTargetBounds.leftRadius_pos W)

/-- The upper time bound is positive. -/
theorem geometryUpper_pos (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    0 < geometryUpper U := by dsimp [geometryUpper]; linarith [le_max_left (1 : ℝ) U.qhi]

/-- The geometry bound is at least `1`. -/
theorem one_le_geometryBound (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    1 ≤ geometryBound W U := le_max_left _ _

/-- The phase domain satisfies the chart geometry bounds. -/
theorem native_geometry (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) (ι : Type*) :
    BaseChartJets.GeometryBounds (phaseDomain W U ι) F.data.h (geometryRadius W U)
      (geometryBound W U) (U.qlo / 2) (geometryUpper U)
      (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) := by
  have hT {p : Slow} (hp : p ∈ slowCarrier W U) : 0 < p.2.2 := nativeStrip_time W U hp
  have hqm {p : Slow} (hp : p ∈ slowCarrier W U) :
      (BaseChartJets.normalizedCoordinates F.data.h p).1 ∈ Icc U.qlo U.qhi := by
    rw [BaseChartJets.normalizedCoordinates_eq]
    exact U.q_mem _ ((nativeStrip_mem W U _).mp hp).1
  have hr {p : Slow} (hp : p ∈ slowCarrier W U) :
      p.1 ∈ Icc (geometryRadius W U) (Real.sqrt U.qhi * PrimaryTargetBounds.rightRadius W) :=
    movingStrip_radial_bounds F.data.h_pos.le U _ _ _ _ (PrimaryTargetBounds.leftRadius_pos W)
      (div_pos (AnnularSlowBase.edgeExponent_pos W) (by norm_num)) zero_lt_one hp
  refine ⟨fun _ _ hp ↦ hT hp, fun _ _ hp ↦ (hr hp).1, ?_, ?_, ?_⟩
  · intro i p hp
    have ht := hT hp
    have hq := hqm hp
    have hqp := U.qlo_pos.trans_le hq.1
    have hqM := hq.2.trans (le_max_right (1 : ℝ) U.qhi)
    rw [BaseChartJets.normalizedCoordinates_eq] at hqp hqM
    have hD : 0 ≤ CoordinateAlgebra.D F.data.h := by
      unfold CoordinateAlgebra.D; linarith [F.data.h_lt_half]
    have heta := BaseChartJets.normalizedCoordinates_eta F.data.h_pos F.data.h_lt_half ht
    rw [BaseChartJets.normalizedCoordinates_eq] at heta
    change |p.2.1 / SimilarityHomogeneity.chartQ F.data.h p ^ ((1-2*F.data.h)/2)| < 1 at heta
    have hd : (1 - 2 * F.data.h) / 2 = CoordinateAlgebra.D F.data.h := by
      unfold CoordinateAlgebra.D; ring
    rw [hd, abs_div, abs_of_pos (Real.rpow_pos_of_pos hqp _),
        div_lt_one (Real.rpow_pos_of_pos hqp _)] at heta
    have hz : |p.2.1| ≤ (max 1 U.qhi) ^ CoordinateAlgebra.D F.data.h :=
      heta.le.trans (Real.rpow_le_rpow hqp.le hqM hD)
    have hspec :=
        SimilarityCoordinates.coordinateQ_spec (show 0 < 2*F.data.h by linarith [F.data.h_pos])
      (show 2*F.data.h < 1 by linarith [F.data.h_lt_half]) (p := (p.2.2, p.2.1)) ht
    have htq : p.2.2 ≤ SimilarityHomogeneity.chartQ F.data.h p := by
      have hn := mul_nonneg (sq_nonneg p.2.1) (Real.rpow_nonneg hspec.1.le (2*F.data.h))
      change p.2.2 ≤ SimilarityCoordinates.coordinateQ (2*F.data.h) (p.2.2, p.2.1)
      have he := hspec.2
      dsimp [SimilarityCoordinates.forwardScalar] at he
      linarith
    have hR := (hr hp).2.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (le_max_right (1 : ℝ) U.qhi)) (PrimaryTargetBounds.rightRadius_pos W).le)
    change max |p.1| (max |p.2.1| |p.2.2|) ≤ geometryBound W U
    have hpR : 0 < p.1 := nativeStrip_radius W U hp
    rw [abs_of_pos hpR, abs_of_pos ht]
    exact (max_le_max hR (max_le_max hz (htq.trans hqM))).trans (le_max_right _ _)
  · intro i p hp
    have hq := hqm hp
    exact ⟨by
        linarith [U.qlo_pos, hq.1], by
        dsimp [geometryUpper]; linarith [hq.2, le_max_right (1 : ℝ) U.qhi]⟩
  · intro i p hp
    exact (nativeStrip_active W U hp).1

end NativeGeometry

/-- Polynomial jets on the slow carrier pull back to unweighted classes of order `0`. -/
theorem unweighted_polynomial_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : StripData Point) {D : PhaseJetBounds.Domain ℕ Slow} {f : ℕ → Slow → E}
    (hf : PhaseJetBounds.PolynomialJets (BaseChartJets.unitScale D) f)
    (hmap : ∀ n, MapsTo slowCoordinates s.domain (D.carrier n)) :
    UnweightedClass s 0 (fun n x ↦ f n (slowCoordinates x)) := by
  refine ⟨fun _ _ _ ↦ zero_le_one, fun n ↦
      (hf.smooth n).comp slowCoordinates.contDiff.contDiffOn (hmap n), ?_⟩
  intro m
  obtain ⟨C, hC, hb⟩ := BaseChartJets.polynomial_unit_bound hf m
  refine ⟨C, zero_le_one.trans hC, 0, fun n x hx j hj ↦ ?_⟩
  have hjet := JetBounds.norm_jet_comp_linear (D.isOpen n) (hf.smooth n)
    slowCoordinates (hmap n hx) j
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (f n) (slowCoordinates x)‖ * ‖slowCoordinates‖ ^ j := hjet
    _ ≤ C * 1 := mul_le_mul (hb n j hj _ (hmap n hx))
      (pow_le_one₀ (norm_nonneg _) slowCoordinates_norm_le) (by positivity) (zero_le_one.trans hC)
    _ = _ := by simp only [majorant, Real.rpow_zero, pow_zero, mul_one]

/-- Envelope jets with weights `ε_n^α` pull back to unweighted classes of order `α`. -/
private theorem envelope_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : StripData Point) {D : PhaseJetBounds.Domain ℕ Slow} {f : ℕ → Slow → E}
    {w : ℕ → ℝ}
    (hf : PrimaryPulseBounds.EnvelopeJets (BaseChartJets.unitScale D) (fun n _ ↦ w n) f)
    (hmap : ∀ n, MapsTo slowCoordinates s.domain (D.carrier n)) {alpha : ℝ}
    (hw : ∀ n, w n = s.epsilon n ^ alpha) :
    UnweightedClass s alpha (fun n x ↦ f n (slowCoordinates x)) := by
  refine ⟨fun _ _ _ ↦ zero_le_one, fun n ↦
      (hf.smooth n).comp slowCoordinates.contDiff.contDiffOn (hmap n), ?_⟩
  intro m
  obtain ⟨C, hC, hb⟩ := BaseChartJets.envelope_unit_bound hf m
  refine ⟨C, zero_le_one.trans hC, 0, fun n x hx j hj ↦ ?_⟩
  have hjet := JetBounds.norm_jet_comp_linear (D.isOpen n) (hf.smooth n)
    slowCoordinates (hmap n hx) j
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (f n) (slowCoordinates x)‖ * ‖slowCoordinates‖ ^ j := hjet
    _ ≤ (C * w n) * 1 := mul_le_mul (hb n _ (hmap n hx) j hj)
      (pow_le_one₀ (norm_nonneg _) slowCoordinates_norm_le) (by positivity)
      (mul_nonneg (zero_le_one.trans hC) (hf.nonneg n _ (hmap n hx)))
    _ = _ := by simp only [majorant, pow_zero, mul_one, hw]

section Fields

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)

/-- The radial base velocity in band `n`, rescaled by `Q_n^A`. -/
noncomputable def radialBase (n : ℕ) (x : Point) : ℝ :=
  ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
    AnnularSlowBase.velocity H v upper B (physicalPoint F.data.h n x) 0

/-- The base frequency in band `n`. -/
noncomputable def frequencyBase (n : ℕ) (x : Point) : ℝ :=
  BaseChartJets.frequency (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
    (AnnularSlowBase.coefficients H v) (ChartScales.Q n) (slowCoordinates x)

/-- The axial base velocity in band `n`. -/
noncomputable def axialBase (n : ℕ) (x : Point) : ℝ :=
  BaseChartJets.axial (AnnularSlowBase.scales H v upper B) F.data.h
    (AnnularSlowBase.coefficients H v) (ChartScales.Q n) (slowCoordinates x)

/-- The base triple: radial, angular `R × frequency`, and axial. -/
noncomputable def base : MeanIncrementBounds.Triple Point where
  radial := radialBase H v upper B
  angular n x := x.1 * frequencyBase H v upper B n x
  axial := axialBase H v upper B

/-- The physical base stress in band `n`, rescaled by `Q_n^{2A}`. -/
noncomputable def rawStress (n : ℕ) (x : Point) : ℝ × ℝ :=
  let p := AxisymmetricFields.profilePoint (physicalPoint F.data.h n x).1
    (physicalPoint F.data.h n x).2
  ChartScales.Q n ^ (2 * CoordinateAlgebra.A F.data.h) •
    (SlowBorelBase.baseStressTheta (AnnularSlowBase.scales H v upper B) F.data.h
        W.axis.normalization
      (AnnularSlowBase.coefficients H v) p,
     SlowBorelBase.baseStressAxial (AnnularSlowBase.scales H v upper B) F.data.h
         W.axis.normalization
      (AnnularSlowBase.coefficients H v) p)

/-- The physical stress on positive radius, extended by zero to the other
half-line. Its inner zero region makes this extension smooth. -/
noncomputable def virtualStress (n : ℕ) (x : Point) : ℝ × ℝ :=
  if 0 < x.1 then rawStress H v upper B n x else 0

/-- For positive radius the virtual stress is the raw stress. -/
@[simp] theorem virtualStress_eq_raw (n : ℕ) {x : Point} (hR : 0 < x.1) :
    virtualStress H v upper B n x = rawStress H v upper B n x := by
  simp only [virtualStress, ite_eq_left hR]

/-- For nonpositive radius the virtual stress is zero. -/
@[simp] theorem virtualStress_eq_zero (n : ℕ) {x : Point} (hR : x.1 ≤ 0) :
    virtualStress H v upper B n x = 0 := by
  simp only [virtualStress, ite_eq_right (not_lt.mpr hR)]

/-- The correction context of the final base on the radial window `(a, b)`. -/
noncomputable def context (a b : ℝ) (hab : a < b) : CorrectionState.Context Point where
  operators := operators F.data.h a b hab
  base := base H v upper B
  virtualTheta n x := (virtualStress H v upper B n x).1
  virtualAxial n x := (virtualStress H v upper B n x).2

/-- The axial base is the rescaled axial physical velocity. -/
theorem axialBase_physical (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) :
    axialBase H v upper B n x = ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
      AnnularSlowBase.velocity H v upper B (physicalPoint F.data.h n x) 2 :=
  BaseChartJets.axial_eq_normalized_velocity (AnnularSlowBase.scales_strictMono H v upper B)
    F.data.h_pos F.data.h_lt_half (ChartScales.Q_pos n) (AnnularSlowBase.coefficients_smooth H v) hT

/-- The angular base is the rescaled angular physical velocity. -/
theorem angularBase_physical (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) (hR : 0 < x.1) :
    (base H v upper B).angular n x = ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
      AnnularSlowBase.velocity H v upper B (physicalPoint F.data.h n x) 1 := by
  have he := BaseChartJets.frequency_eq_normalized_velocity
    (AnnularSlowBase.scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
        (ChartScales.Q_pos n)
    (AnnularSlowBase.coefficients_smooth H v) (C := W.axis.normalization)
        (p := slowCoordinates x) hT
        hR
  change x.1 * BaseChartJets.frequency _ _ _ _ _ _ = _
  rw [he]
  change x.1 * (_ / x.1) = _
  simp only [AnnularSlowBase.velocity, physicalPoint, slowCoordinates_apply]
  field_simp

/-- Each rescaled physical velocity component is smooth for `T > 0`. -/
theorem physicalComponent_smoothAt (n : ℕ) (i : Fin 3) {x : Point} (hT : 0 < x.2.1.1) :
    ContDiffAt ℝ ∞ (fun y ↦ ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
      AnnularSlowBase.velocity H v upper B (physicalPoint F.data.h n y) i) x := by
  have hu := (AnnularSlowBase.velocity_smooth H v upper B).contDiffAt
    (BaseResidual.past_isOpen.mem_nhds
      (show physicalPoint F.data.h n x ∈ BaseResidual.past from
        ⟨physicalPoint_time F.data.h n hT, mem_univ _⟩))
  exact contDiffAt_const.mul
      ((EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
    (hu.comp x (physicalPoint_smooth F.data.h n).contDiffAt))

/-- The base triple is smooth on the positive domain. -/
theorem base_smooth (U : Set Plane) (hT : ∀ p ∈ U, 0 < p.1) :
    MeanIncrementBounds.SmoothTriple (LocalRankDefect.positiveDomain U) (base H v upper B) := by
  have hs (n : ℕ) (i : Fin 3) :
      ContDiffOn ℝ ∞ (fun y ↦ ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
        AnnularSlowBase.velocity H v upper B (physicalPoint F.data.h n y) i)
        (LocalRankDefect.positiveDomain U) :=
    fun x hx ↦ (physicalComponent_smoothAt H v upper B n i (hT x.2.1 hx.2)).contDiffWithinAt
  refine ⟨fun n ↦ hs n 0, fun n ↦ ?_, fun n ↦ ?_⟩
  · exact (hs n 1).congr (fun x hx ↦ angularBase_physical H v upper B n (hT x.2.1 hx.2) hx.1)
  · exact (hs n 2).congr (fun x hx ↦ axialBase_physical H v upper B n (hT x.2.1 hx.2))

/-- The final base satisfies the chart jet estimates on the phase domain. -/
private theorem native_estimates (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    BaseChartJets.Estimates (phaseDomain W U ℕ) ChartScales.Q (AnnularSlowBase.scales H v upper B)
      F.data.h W.axis.normalization (AnnularSlowBase.coefficients H v) :=
  AllBandBaseJets.slowBase_estimates H v upper B (geometryRadius_pos W U) (one_le_geometryBound W U)
    (div_pos U.qlo_pos (by norm_num)) (NominalConeAssembly.activeLeft_pos W)
    (le_max_right _ _) (native_geometry W U ℕ) ChartScales.Q ChartScales.Q_pos ChartScales.Q_le_one

/-- The base frequency is an unweighted class of order `0`. -/
theorem frequencyBase_unweighted (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    UnweightedClass (nativeStrip W U) 0 (frequencyBase H v upper B) :=
  unweighted_polynomial_pullback (nativeStrip W U) (native_estimates H v upper B U).frequency_jets
    (fun _ ↦ slowCoordinates_maps W U)

/-- The axial base is an unweighted class of order `0`. -/
theorem axialBase_unweighted (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    UnweightedClass (nativeStrip W U) 0 (axialBase H v upper B) :=
  unweighted_polynomial_pullback (nativeStrip W U) (native_estimates H v upper B U).axial_jets
    (fun _ ↦ slowCoordinates_maps W U)

/-- The radial base is an unweighted class of order `1`. -/
theorem radialBase_unweighted (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    UnweightedClass (nativeStrip W U) 1 (radialBase H v upper B) := by
  have hr := AllBandBaseJets.slowBase_radial_envelope H v upper B (geometryRadius_pos W U)
    (one_le_geometryBound W U) (div_pos U.qlo_pos (by norm_num))
    (NominalConeAssembly.activeLeft_pos W) (le_max_right _ _) (native_geometry W U ℕ)
    ChartScales.Q ChartScales.Q_pos ChartScales.Q_le_one
  exact envelope_pullback (nativeStrip W U) hr (fun _ ↦ slowCoordinates_maps W U)
    (fun n ↦ by rw [Real.rpow_one]; rfl)

/-- The base triple satisfies the base bounds on the native strip. -/
theorem base_bounds (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) :
    MeanIncrementBounds.BaseBounds (nativeStrip W U) (base H v upper B) := by
  refine ⟨radialBase_unweighted H v upper B U, ?_, axialBase_unweighted H v upper B U⟩
  have hr : UnweightedClass (nativeStrip W U) 0 (fun _ (x : Point) ↦ x.1) :=
    radial_unweighted (fun _ hx ↦ movingStrip_radial_bounds F.data.h_pos.le U _ _ _ _
      (PrimaryTargetBounds.leftRadius_pos W)
      (div_pos (AnnularSlowBase.edgeExponent_pos W) (by norm_num)) zero_lt_one hx) contDiff_id
  have he := hr.mul (frequencyBase_unweighted H v upper B U)
  simp only [zero_add, mul_one] at he
  exact he

/-- The raw stress is smooth on the slow domain. -/
private theorem rawStress_smooth (U : Set Plane) (hT : ∀ p ∈ U, 0 < p.1) (n : ℕ) :
    ContDiffOn ℝ ∞ (rawStress H v upper B n) (PhysicalMeanDomain.slowDomain U) := by
  let P : Point → SlowBorelBase.Chart := fun x ↦ AxisymmetricFields.profilePoint
    (physicalPoint F.data.h n x).1 (physicalPoint F.data.h n x).2
  have hP : ContDiff ℝ ∞ P :=
    AxisymmetricFields.contDiff_profilePoint.comp (physicalPoint_smooth F.data.h n)
  intro x hx
  have ht : (P x).1 < 1 := physicalPoint_time F.data.h n (hT x.2.1 hx)
  have htheta :=
      SlowBorelBase.physicalProfile_smoothAt (AnnularSlowBase.scales_strictMono H v upper B)
    F.data.h_pos F.data.h_lt_half (SlowBorelBase.bundleComponent_smooth
      (AnnularSlowBase.coefficients_smooth H v) W.axis.normalization 3)
          (-CoordinateAlgebra.A F.data.h - 1 / 2) ht
  have haxial :=
      SlowBorelBase.physicalProfile_smoothAt (AnnularSlowBase.scales_strictMono H v upper B)
    F.data.h_pos F.data.h_lt_half (SlowBorelBase.bundleComponent_smooth
      (AnnularSlowBase.coefficients_smooth H v) W.axis.normalization 4)
          (-CoordinateAlgebra.A F.data.h - 1 / 2) ht
  exact ((contDiffAt_const (c := (ChartScales.Q n ^ (2 * CoordinateAlgebra.A F.data.h) : ℝ))).smul
      ((htheta.comp x hP.contDiffAt).prodMk
    (haxial.comp x hP.contDiffAt))).contDiffWithinAt

/-- The raw stress is `ε_n q^{-A - 1/2}` times the normalized stress. -/
private theorem rawStress_normalized (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) :
    rawStress H v upper B n x =
      (ChartScales.epsilon F.data.h n *
        (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).1 ^
          (-CoordinateAlgebra.A F.data.h - 1 / 2)) •
      AnnularSlowBase.normalizedStress H v upper B
        (SlowBorelBase.scaleMap (ChartScales.Q n)
          (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x))) := by
  have hq := BaseChartJets.normalizedCoordinates_q_pos F.data.h_pos F.data.h_lt_half
    (p := slowCoordinates x) hT
  have he := AnnularSlowBase.physical_stress_eq_normalized H v upper B
    (p :=
        AxisymmetricFields.profilePoint (physicalPoint F.data.h n x).1
          (physicalPoint F.data.h n x).2)
    (physicalPoint_time F.data.h n hT)
  have hc := BaseChartJets.bandPoint_chart F.data.h_pos F.data.h_lt_half (ChartScales.Q_pos n)
    (p := slowCoordinates x) hT
  change SlowBorelBase.physicalChart F.data.h
    (AxisymmetricFields.profilePoint (physicalPoint F.data.h n x).1 (physicalPoint F.data.h n x).2)
        = _ at hc
  rw [hc] at he
  change ChartScales.Q n ^ (2 * CoordinateAlgebra.A F.data.h) • _ = _
  rw [he, smul_smul]
  congr 1
  simp only [SlowBorelBase.scaleMap_apply]
  rw [Real.mul_rpow (ChartScales.Q_pos n).le hq.le, ← mul_assoc,
    ← Real.rpow_add (ChartScales.Q_pos n)]
  have hex : 2 * CoordinateAlgebra.A F.data.h + (-CoordinateAlgebra.A F.data.h - 1 / 2) =
      F.data.h := by
    unfold CoordinateAlgebra.A
    ring
  rw [hex]
  rfl

/-- Near the axis the raw stress vanishes on a neighborhood. -/
private theorem rawStress_zero_near_axis (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) (hR : x.1 = 0) :
    rawStress H v upper B n =ᶠ[𝓝 x] 0 := by
  have hc := (BaseChartJets.normalizedCoordinates_smoothAt F.data.h_pos F.data.h_lt_half
    (p := slowCoordinates x) hT).comp x slowCoordinates.contDiff.contDiffAt
  have hzero : (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).2.1 = 0 := by
    rw [BaseChartJets.normalizedCoordinates_eq]
    simp [SimilarityHomogeneity.chartX, SimilarityCoordinates.coordinateX,
      slowCoordinates_apply, hR]
  have hx : (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).2.1 <
      NominalConeAssembly.activeLeft W := by rw [hzero]; exact NominalConeAssembly.activeLeft_pos W
  filter_upwards [(isOpen_lt continuous_const continuous_snd.fst.fst).mem_nhds hT,
    hc.snd.fst.continuousAt.eventually (Iio_mem_nhds hx)] with y hy hY
  rw [Pi.zero_apply, rawStress_normalized H v upper B n hy]
  exact smul_eq_zero_of_right _ (AnnularSlowBase.normalizedStress_zero_left H v upper B _ hY.le)

/-- The virtual stress is smooth on the slow domain. -/
theorem virtualStress_smooth (U : Set Plane) (hT : ∀ p ∈ U, 0 < p.1) (n : ℕ) :
    ContDiffOn ℝ ∞ (virtualStress H v upper B n) (PhysicalMeanDomain.slowDomain U) := by
  intro x hx
  by_cases hR : 0 < x.1
  · have he : virtualStress H v upper B n =ᶠ[𝓝 x] rawStress H v upper B n := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hR] with y hy
      exact virtualStress_eq_raw H v upper B n hy
    exact (rawStress_smooth H v upper B U hT n x hx).congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds
  · have he : virtualStress H v upper B n =ᶠ[𝓝 x] 0 := by
      rcases lt_or_eq_of_le (le_of_not_gt hR) with hneg | hzero
      · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hneg] with y hy
        exact virtualStress_eq_zero H v upper B n hy.le
      · filter_upwards [rawStress_zero_near_axis H v upper B n (hT x.2.1 hx) hzero] with y hy
        simp only [virtualStress]
        split_ifs <;> simp_all only [Pi.zero_apply]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

/-- For positive radius the virtual stress is `ε_n q^{-A - 1/2}` times the normalized stress. -/
theorem virtualStress_normalized (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) (hR : 0 < x.1) :
    virtualStress H v upper B n x =
      (ChartScales.epsilon F.data.h n *
        (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).1 ^
          (-CoordinateAlgebra.A F.data.h - 1 / 2)) •
      AnnularSlowBase.normalizedStress H v upper B
        (SlowBorelBase.scaleMap (ChartScales.Q n)
          (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x))) := by
  rw [virtualStress_eq_raw H v upper B n hR, rawStress_normalized H v upper B n hT]

/-- Both virtual stress components have moving support in the primary window: where the
virtual stress is nonzero, the profile radius lies in `[leftRadius, rightRadius]`. -/
theorem virtualStress_movingSupport (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) (n : ℕ) :
    LocalSignedRequest.MovingSupport (PrimaryTargetBounds.leftRadius W)
        (PrimaryTargetBounds.rightRadius W)
      (2 * F.data.h) U.carrier (fun x ↦ (virtualStress H v upper B n x).1) ∧
    LocalSignedRequest.MovingSupport (PrimaryTargetBounds.leftRadius W)
        (PrimaryTargetBounds.rightRadius W)
      (2 * F.data.h) U.carrier (fun x ↦ (virtualStress H v upper B n x).2) := by
  have hsupp {x : Point} (hx : x.2.1 ∈ U.carrier) (hn : virtualStress H v upper B n x ≠ 0) :
      (LocalSignedRequest.profileMap (2 * F.data.h) x).1 ∈
        Icc (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) := by
    have hR : 0 < x.1 := by
      by_contra hh
      exact hn (virtualStress_eq_zero H v upper B n (le_of_not_gt hh))
    have hT := U.time_pos _ hx
    have hX : (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).2.1 ∈
        Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) := by
      by_contra hh
      apply hn
      have he := abs_lt.mp (BaseChartJets.normalizedCoordinates_eta F.data.h_pos F.data.h_lt_half
        (p := slowCoordinates x) hT)
      rw [virtualStress_normalized H v upper B n hT hR]
      exact smul_eq_zero_of_right _
        (AnnularSlowBase.normalizedStress_zero_outside H v upper B _ hh ⟨he.1.le, he.2.le⟩)
    have hpos := PrimaryTargetBounds.profileRadius_pos (F := F) (p := slowCoordinates x) hT hR
    have he := PrimaryTargetBounds.profileRadius_sq (F := F) (p := slowCoordinates x) hT
    have ha : (PrimaryTargetBounds.leftRadius W)^2 = 2 * NominalConeAssembly.activeLeft W :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos W).le)
    have hb : (PrimaryTargetBounds.rightRadius W)^2 = 2 * NominalConeAssembly.activeRight W :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (LeadingStressWeights.activeRight_pos W).le)
    have hrad : PrimaryTargetBounds.profileRadius F.data.h (slowCoordinates x) ∈
        Icc (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) := by
      constructor
      · nlinarith [PrimaryTargetBounds.leftRadius_pos W, hX.1]
      · nlinarith [PrimaryTargetBounds.rightRadius_pos W, hX.2]
    change x.1 / Real.sqrt (MeanRankUpdate.chartQ (2 * F.data.h) x) ∈ _
    rw [← PrimaryTargetBounds.meanPoint_scalar (F := F) x]
    exact hrad
  constructor <;> intro x hx hn <;> apply hsupp hx <;>
    intro he <;> simp only [he, Prod.fst_zero, Prod.snd_zero, ne_eq, not_true_eq_false] at hn

/-- The leading virtual stress, from the leading stress pair. -/
noncomputable def leadingVirtualStress (n : ℕ) (x : Point) : ℝ × ℝ :=
  if 0 < x.1 then
    (ChartScales.epsilon F.data.h n *
      (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).1 ^
        (-CoordinateAlgebra.A F.data.h - 1/2)) •
      BaseResidual.stressPair (AnnularSlowBase.coefficients H v) 0
        (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).2
  else 0

/-- For positive radius the leading virtual stress is `ε_n q^{-A - 1/2}` times the
leading stress pair. -/
theorem leadingVirtualStress_eq (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) (hR : 0 < x.1) :
    leadingVirtualStress H v n x =
      (ChartScales.epsilon F.data.h n *
        (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).1 ^
          (-CoordinateAlgebra.A F.data.h - 1/2)) •
      AnnularSlowBase.leadingStress v
          (BaseChartJets.normalizedCoordinates F.data.h (slowCoordinates x)).2 := by
  rw [leadingVirtualStress, ite_eq_left hR]
  congr 1
  apply AnnularSlowBase.leading_stress_eq H v
  · have hp := PrimaryTargetBounds.profileRadius_sq (F := F) (p := slowCoordinates x) hT
    rw [← hp]
    positivity
  · exact (BaseChartJets.normalizedCoordinates_eta F.data.h_pos F.data.h_lt_half
      (p := slowCoordinates x) hT).le

/-- The radial base in slow coordinates. -/
noncomputable def radialSlow (n : ℕ) (p : Slow) : ℝ :=
  BaseRadialJets.radial (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
    (AnnularSlowBase.coefficients H v) (ChartScales.Q n) p

/-- The slow radial base is smooth for positive `T`. -/
theorem radialSlow_smoothAt (n : ℕ) {p : Slow} (hp : 0 < p.2.2) :
    ContDiffAt ℝ ∞ (radialSlow H v upper B n) p :=
  (physicalComponent_smoothAt H v upper B n 0 (x := insertSlow p) hp).comp p
    insertSlow.contDiff.contDiffAt

/-- The correction context on the primary radial window. -/
noncomputable def nativeContext : CorrectionState.Context Point :=
  context H v upper B (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W)
    (PrimaryTargetBounds.radii_ordered W)

end Fields

end NavierStokes.BaseContextAssembly

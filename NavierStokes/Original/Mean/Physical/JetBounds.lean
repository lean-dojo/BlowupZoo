/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Physical.LocalCopyBounds
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Physical jets of coherent mean fields

A mean correction of Section 8 is computed band by band in the chart coordinates `(T, Z)`, but it
represents one physical field. That coherence gives Cartesian space-time jet bounds of the kind used
in the proof of Lemma 9.8.

The band graph `graph h n d` is the common-cover cylindrical graph with slow order `(T, Z)`;
`graph_eq_physicalToChartTZ` identifies it with `VariableGaugeMean.physicalToChartTZ`. At every
physical point a comparable dyadic band is selected (`exists_comparable_band`), and the field is
estimated through the germ of that single band (`CoherentFamily.field_germ` and
`bandField_jet_bound`), so no sum over bands appears. The loss `loss degree m` is the graph loss
of (9.19) plus one plus the physical rescaling degree. The angular Cartesian frame is attached
before the graph is differentiated, so the angular velocity and the azimuthal stream potential
have the same loss. The last section obtains native jets from a moving two-edge mean class.

## Main definitions

* `graph`: the common-cover band graph.
* `bandField`, `bandAngularField`: a band coefficient pulled back along the graph and rescaled,
  and its product with the angular direction.
* `loss`: the power of `q` lost by `m` derivatives.
* `CoherentFamily`: native band coefficients with one physical field that agrees with each of
  them on its chart; `CoherentFamily.field` and `CoherentFamily.angularField` are its fields.
* `NativeSupport`, `NativeJets`: support and jet hypotheses on the native coefficients.

## Main results

* `exists_comparable_band`: every small `q` is comparable to some `Q n`.
* `bandField_jet_bound`, `bandAngularField_jet_bound`: Cartesian jets of band fields.
* `CoherentFamily.field_germ`, `CoherentFamily.angularField_germ`: on a chart, the physical field
  agrees with the band field as a germ.
* `NativeJets.of_movingMeanClass`: a moving two-edge mean class supplies native jets.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 9.8: the Cartesian jets of the mean fields, with the losses (9.19).
-/

open NavierStokes.PhysicalGraphBounds (LiftPoint)

noncomputable section

namespace NavierStokes.PhysicalMeanJetBounds

open Set Function Filter ProblemStatement PhysicalWaveSum LocalPhysicalCopyBounds
open scoped Topology ContDiff BigOperators

/-- The lifted cylindrical point `(r, ((T, Z), y))` on which mean coefficients live. -/
abbrev Point := PressureStream.Lift Plane

/-- The unscaled physical cylindrical point of `w`, with the auxiliary graph coordinate. -/
noncomputable def physicalPoint (h : ℝ) (w : SpaceTime) : Point :=
  (PhysicalClassBounds.cartesianRadius (PhysicalGraphBounds.radialProjection w),
    ((1 - w.1, w.2 2), PhysicalGraphBounds.radialProfile (ChartScales.radialExponent h)
      (PhysicalGraphBounds.radialProjection w) + w.1 • PhysicalGraphBounds.timeDirection))

/-- A bounded-gap common-cover graph, in the mean-field coordinate order. -/
noncomputable def graph (h : ℝ) (n d : ℕ) : SpaceTime → Point :=
  PhysicalClassBounds.cylindricalMap ∘ commonLift h n d

/-- The Cartesian radius is positively homogeneous. -/
theorem cartesianRadius_smul {c : ℝ} (hc : 0 ≤ c) (y : Plane) :
    PhysicalClassBounds.cartesianRadius (c • y) = c * PhysicalClassBounds.cartesianRadius y := by
  unfold PhysicalClassBounds.cartesianRadius
  change Real.sqrt ((c * y.1) ^ 2 + (c * y.2) ^ 2) = c * Real.sqrt (y.1 ^ 2 + y.2 ^ 2)
  rw [show (c * y.1) ^ 2 + (c * y.2) ^ 2 = c ^ 2 * (y.1 ^ 2 + y.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Unfolding of the variable-gauge chart map on a lifted point. -/
theorem physicalToChartTZ_apply (h : ℝ) (n i : ℕ) (p : Point) :
    VariableGaugeMean.physicalToChartTZ h n i p =
      (MeanChartCompatibility.chartScale n * p.1,
        ((ChartScales.Q n ^ (-1 : ℝ) * p.2.1.1,
          ChartScales.Q n ^ (-CoordinateAlgebra.D h) * p.2.1.2),
          TemporalMeanUpdate.coverMap i p.2.2)) := rfl

/-- The band graph is the variable-gauge chart map applied to the physical point. The
cover index is the native index minus the common-cover gap. -/
theorem graph_eq_physicalToChartTZ (h : ℝ) (n d : ℕ)
    (hd : d ≤ ChartScales.nativeIndex h n) (w : SpaceTime) :
    graph h n d w = VariableGaugeMean.physicalToChartTZ h n
      (ChartScales.nativeIndex h n - d) (physicalPoint h w) := by
  have haux := congrArg Prod.snd (commonLift_formula h n d hd w)
  change (CommonCoverSolve.coverPower d).symm (PhysicalGraphBounds.nativeGraph h n w) = _ at haux
  rw [graph, Function.comp_apply, PhysicalClassBounds.cylindricalMap_commonLift,
    physicalToChartTZ_apply, physicalPoint]
  apply Prod.ext
  · change PhysicalClassBounds.cartesianRadius
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) • PhysicalGraphBounds.radialProjection w) = _
    exact cartesianRadius_smul (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _).le _
  · apply Prod.ext
    · ext <;> simp only [Real.rpow_neg_one, div_eq_mul_inv]
      ring
    · rw [haux, MeanChartCompatibility.coverMap_eq_coverPower, CommonCoverSolve.coverPower_apply]

/-- The band graph is smooth at every point whose scaled radial projection lies in an
annulus away from the axis. -/
theorem graph_smoothAt {a b : ℝ} (ha : 0 < a) (h : ℝ) (n d : ℕ)
    {w : SpaceTime} (hw : PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b) :
    ContDiffAt ℝ ∞ (graph h n d) w := by
  have hx := PhysicalClassBounds.commonLift_mem_cylindricalDomain ha h n d w hw
  exact ((PhysicalClassBounds.cylindricalMap_smooth ha).contDiffAt
    ((PhysicalClassBounds.cylindricalDomain_open a b).mem_nhds hx)).comp w
      (commonLift_smoothAt h n d (PhysicalGraphBounds.scaledRadial_ne_zero
        (PhysicalGraphBounds.annulus_axisFree ha hw)))

/-! ## Selection of a comparable dyadic band -/

/-- The band scale is `Q n = (1/2)^n`. -/
private theorem Q_eq_half_pow (n : ℕ) : ChartScales.Q n = (1 / 2 : ℝ) ^ n := by
  change (2 : ℝ) ^ (-(n : ℝ)) = _
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp only [one_div, inv_pow]

/-- Every sufficiently small positive physical scale has a comparable
band above any prescribed cutoff.  No summation over bands is introduced. -/
theorem exists_comparable_band (N : ℕ) {q : ℝ} (hq : 0 < q) (hsmall : q ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ q ≤ ChartScales.Q n ∧ ChartScales.Q n < 2 * q := by
  have hQN := ChartScales.Q_pos N
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hq hQN) ((div_le_one hQN).mpr hsmall)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hQ : ChartScales.Q (N + k) = ChartScales.Q N * (1 / 2) ^ k := by
    simp only [Q_eq_half_pow, pow_add]
  refine ⟨N + k, Nat.le_add_right _ _, ?_, ?_⟩
  · rw [hQ]
    exact (div_le_iff₀ hQN).mp hhi |>.trans_eq (mul_comm _ _)
  · have hh := (lt_div_iff₀ hQN).mp hlo
    rw [pow_succ] at hh
    rw [hQ]
    nlinarith

/-! ## The local, nonoscillatory graph estimate -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The common stripped graph bound of `LocalPhysicalCopyBounds`, for inputs that are only
smooth near the lifted point. -/
theorem common_stripped_physical_bound_local {h a b : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (Δ m : ℕ) (g e A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ d : ℕ, d ≤ Δ →
      ∀ w : SpaceTime, PhysicalGraphBounds.scaledRadial n w ∈
        PhysicalGraphBounds.annulus a b → |w.1| ≤ 1 →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ f : LiftPoint → E, SmoothNear f (commonLift h n d w) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i f (commonLift h n d w)‖ ≤
        A * ChartScales.Q n ^ g * ChartScales.S n ^ e) →
      ‖iteratedFDeriv ℝ m (f ∘ commonLift h n d) w‖ ≤
        C * q ^ (g - (PhysicalGraphBounds.graphLoss m + 1)) := by
  obtain ⟨C, hC, hb⟩ := common_stripped_physical_bound (E := E) (b := b)
    hh hh1 ha Δ m g e A hA
  refine ⟨C, hC, ?_⟩
  intro n hn d hd w hann ht q hq hlo hhi f hf hjet
  obtain ⟨F, hF, he⟩ := hf.exists_global_germ
  have haxis := PhysicalGraphBounds.scaledRadial_ne_zero
    (PhysicalGraphBounds.annulus_axisFree ha hann)
  have he' := he.comp_tendsto (commonLift_smoothAt h n d haxis).continuousAt
  rw [(he'.iteratedFDeriv ℝ m).eq_of_nhds]
  apply hb n hn d hd w hann ht q hq hlo hhi F hF
  intro i hi
  rw [← (he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hjet i hi

/-- The band coefficient `f` pulled back along the band graph and rescaled by
`Q n ^ (-degree)`. -/
noncomputable def bandField (h : ℝ) (n d : ℕ) (degree : ℝ) (f : Point → E) : SpaceTime → E :=
  fun w ↦ (ChartScales.Q n ^ (-degree)) • f (graph h n d w)

/-- The power of `q` lost by `m` Cartesian derivatives of a band field of the given
physical degree. -/
noncomputable def loss (degree : ℝ) (m : ℕ) : ℝ :=
  PhysicalGraphBounds.graphLoss m + 1 + degree

/-- The jets of a global germ `F` of `f` at the band graph point, composed with the cylindrical
map, are at most `m! (A Q_n^gain S_n^e) B^m` at the common lift, where `A Q_n^gain S_n^e` bounds the
jets of `f` and `B ≥ 1` bounds the positive jets of the cylindrical map. -/
private theorem germ_comp_jet_bound {h a b : ℝ} (ha : 0 < a) {n d : ℕ} (hn : 4 ≤ n)
    {w : SpaceTime} (hann : PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b)
    (m : ℕ) {gain e A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hBj : ∀ x ∈ PhysicalClassBounds.cylindricalDomain a b, ∀ j, 1 ≤ j → j ≤ m →
      ‖iteratedFDeriv ℝ j PhysicalClassBounds.cylindricalMap x‖ ≤ B)
    {f F : Point → E} (hF : ContDiff ℝ ∞ F) (he : f =ᶠ[𝓝 (graph h n d w)] F)
    (hjet : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (graph h n d w)‖ ≤
      A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) :
    ∀ i ≤ m, ‖iteratedFDeriv ℝ i (F ∘ PhysicalClassBounds.cylindricalMap) (commonLift h n d w)‖ ≤
      (m.factorial : ℝ) * (A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) * B ^ m := by
  have hx := PhysicalClassBounds.commonLift_mem_cylindricalDomain ha h n d w hann
  have hqN := ChartScales.Q_pos n
  have hSN := ChartScales.S_pos (show 1 ≤ n by omega)
  have hab : 0 ≤ A * ChartScales.Q n ^ gain * ChartScales.S n ^ e := by positivity
  have hFjet : ∀ i ≤ m, ‖iteratedFDeriv ℝ i F (graph h n d w)‖ ≤
      A * ChartScales.Q n ^ gain * ChartScales.S n ^ e := by
    intro i hi
    rw [← (he.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hjet i hi
  exact PhysicalClassBounds.composition_jet_bound hF
    (PhysicalClassBounds.cylindricalDomain_open a b) (PhysicalClassBounds.cylindricalMap_smooth ha)
    hx m hab hB hFjet (hBj _ hx)

/-- Cartesian jets of a band field. The cylindrical map and the common-cover graph are
differentiated with their own jet bounds; the input needs only local smoothness. -/
theorem bandField_jet_bound {h a b : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (Δ m : ℕ) (gain degree e A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ d : ℕ, d ≤ Δ →
      ∀ w : SpaceTime, PhysicalGraphBounds.scaledRadial n w ∈
        PhysicalGraphBounds.annulus a b → |w.1| ≤ 1 →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ f : Point → E, SmoothNear f (graph h n d w) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i f (graph h n d w)‖ ≤
        A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) →
      ‖iteratedFDeriv ℝ m (bandField h n d degree f) w‖ ≤
        C * q ^ (gain - loss degree m) := by
  obtain ⟨B, hB, hBj⟩ := PhysicalClassBounds.cylindricalMap_positiveJets (b := b) ha m
  let A' : ℝ := (m.factorial : ℝ) * A * B ^ m
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  obtain ⟨C, hC, hb⟩ := common_stripped_physical_bound_local (E := E) (b := b)
    hh hh1 ha Δ m (gain - degree) e A' hA'
  refine ⟨C, hC, ?_⟩
  intro n hn d hd w hann ht q hq hlo hhi f hf hjet
  obtain ⟨F, hF, he⟩ := hf.exists_global_germ
  have hx := PhysicalClassBounds.commonLift_mem_cylindricalDomain ha h n d w hann
  have hg : ContDiffOn ℝ ∞ (F ∘ PhysicalClassBounds.cylindricalMap)
      (PhysicalClassBounds.cylindricalDomain a b) :=
    hF.comp_contDiffOn (PhysicalClassBounds.cylindricalMap_smooth ha)
  let u : LiftPoint → E := fun x ↦ (ChartScales.Q n ^ (-degree)) • F
    (PhysicalClassBounds.cylindricalMap x)
  have hu : SmoothNear u (commonLift h n d w) :=
    SmoothNear.of_open (PhysicalClassBounds.cylindricalDomain_open a b)
      (hg.const_smul _) hx
  have he' : bandField h n d degree f =ᶠ[𝓝 w] u ∘ commonLift h n d := by
    filter_upwards [he.comp_tendsto (graph_smoothAt ha h n d hann).continuousAt] with z hz
    exact congrArg (fun v ↦ (ChartScales.Q n ^ (-degree)) • v) hz
  rw [(he'.iteratedFDeriv ℝ m).eq_of_nhds]
  have hbound := hb n hn d hd w hann ht q hq hlo hhi u hu
  have hqN := ChartScales.Q_pos n
  have hcomp := germ_comp_jet_bound ha hn hann m hA hB hBj hF he hjet
  have huc : ∀ i ≤ m, ‖iteratedFDeriv ℝ i u (commonLift h n d w)‖ ≤
      A' * ChartScales.Q n ^ (gain - degree) * ChartScales.S n ^ e := by
    intro i hi
    have hnear := hg.contDiffAt ((PhysicalClassBounds.cylindricalDomain_open a b).mem_nhds hx)
    change ‖iteratedFDeriv ℝ i (fun x ↦ (ChartScales.Q n ^ (-degree)) •
      (F ∘ PhysicalClassBounds.cylindricalMap) x) (commonLift h n d w)‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hnear.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)),
      norm_smul (ChartScales.Q n ^ (-degree))
        (iteratedFDeriv ℝ i (F ∘ PhysicalClassBounds.cylindricalMap) (commonLift h n d w)),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hqN (-degree)).le]
    calc
      _ ≤ ChartScales.Q n ^ (-degree) * ((m.factorial : ℝ) *
          (A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) * B ^ m) :=
        mul_le_mul_of_nonneg_left (hcomp i hi) (Real.rpow_pos_of_pos hqN _).le
      _ = _ := by dsimp [A']; rw [Real.rpow_sub hqN, Real.rpow_neg hqN.le]; ring
  convert! hbound huc using 1
  congr 2
  unfold loss
  ring

/-! ## The normalized slow coordinate along the graph -/

/-- The physical slow coordinate `q` is the similarity coordinate at `(1 - t, z)`. -/
private theorem physicalQ_eq (h : ℝ) (w : SpaceTime) :
    physicalQ h w = SimilarityCoordinates.coordinateQ (2 * h) (1 - w.1, w.2 2) := rfl

/-- The slow coordinates of the band graph are `((1 - t) / Q n, Q n ^ (-D h) z)`. -/
theorem graph_slow (h : ℝ) (n d : ℕ) (w : SpaceTime) :
    (graph h n d w).2.1 =
      ((1 - w.1) / ChartScales.Q n, ChartScales.Q n ^ (-CoordinateAlgebra.D h) * w.2 2) := by
  rw [graph, Function.comp_apply, PhysicalClassBounds.cylindricalMap_commonLift]

/-- The slow coordinates of the band graph depend continuously on the point. -/
theorem graph_slow_continuous (h : ℝ) (n d : ℕ) :
    Continuous (fun w ↦ (graph h n d w).2.1) := by
  simp_rw [graph_slow]
  exact ((continuous_const.sub continuous_fst).div_const _).prodMk
    (continuous_const.mul ((AxisymmetricFields.projection 2).continuous.comp continuous_snd))

/-- The radial coordinate of the band graph is the polar radius of the scaled radial
projection. -/
theorem graph_radius (h : ℝ) (n d : ℕ) (w : SpaceTime) :
    (graph h n d w).1 = PolarCharts.radius (PhysicalGraphBounds.scaledRadial n w) := by
  rw [graph, Function.comp_apply, PhysicalClassBounds.cylindricalMap_commonLift]
  rfl

/-- Before the terminal time the slow time coordinate of the band graph is positive. -/
theorem graph_time_pos (h : ℝ) (n d : ℕ) {w : SpaceTime} (hw : w ∈ preterminal) :
    0 < (graph h n d w).2.1.1 := by
  rw [graph_slow]
  exact div_pos (sub_pos.mpr hw) (ChartScales.Q_pos n)

/-- Along the band graph the chart slow coordinate is `q / Q n`. -/
theorem graph_q_eq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (n d : ℕ)
    {w : SpaceTime} (hw : w ∈ preterminal) :
    SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1 = physicalQ h
      w / ChartScales.Q n := by
  rw [graph_slow, physicalQ_eq]
  have hp : ChartScales.Q n ^ (-CoordinateAlgebra.D h) =
      (ChartScales.Q n)⁻¹ ^ CoordinateAlgebra.D h := by
    rw [Real.rpow_neg (ChartScales.Q_pos n).le, Real.inv_rpow (ChartScales.Q_pos n).le]
  have he := SimilarityHomogeneity.coordinateQ_scale_h (z := w.2 2) hh hh1
    (inv_pos.mpr (ChartScales.Q_pos n)) (sub_pos.mpr hw)
  simpa only [hp, div_eq_mul_inv, mul_comm] using he

/-- The slow length `qLength` is positive along the band graph. -/
theorem graph_length_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (n d : ℕ)
    {w : SpaceTime} (hw : w ∈ preterminal) :
    0 < VariableGaugeMean.qLength (2 * h) (graph h n d w).2.1 :=
  VariableGaugeMean.qLength_pos (by linarith) (by linarith) (graph_time_pos h n d hw)

/-- When `Q n` is within a factor two of `q`, the slow length along the band graph lies in
`[1/2, 2]`. -/
theorem graph_length_bounds {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (n d : ℕ)
    {w : SpaceTime} (hw : w ∈ preterminal)
    (hlo : physicalQ h w / 2 ≤ ChartScales.Q n) (hhi : ChartScales.Q n ≤ 2 * physicalQ h w) :
    1 / 2 ≤ VariableGaugeMean.qLength (2 * h) (graph h n d w).2.1 ∧
      VariableGaugeMean.qLength (2 * h) (graph h n d w).2.1 ≤ 2 := by
  have hQ := ChartScales.Q_pos n
  have hq := physicalQ_pos hh hh1 hw
  have hlow : (1 / 4 : ℝ) ≤ physicalQ h w / ChartScales.Q n := by
    apply (le_div_iff₀ hQ).mpr
    nlinarith
  have hhigh : physicalQ h w / ChartScales.Q n ≤ (4 : ℝ) := by
    apply (div_le_iff₀ hQ).mpr
    nlinarith
  change 1 / 2 ≤ Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1) ∧ _
  rw [graph_q_eq hh hh1 n d hw]
  constructor
  · exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact hlow)
  · change Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1) ≤ 2
    rw [graph_q_eq hh hh1 n d hw]
    exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; exact hhigh)

/-! ## One physical field represented in all valid bands -/

/-- Native band coefficients together with one physical lifted field that agrees with each
rescaled coefficient on its chart. -/
structure CoherentFamily (h degree : ℝ) (N Δ : ℕ) (U : Set Plane)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The native coefficient of band `n`, in chart coordinates. -/
  native : ℕ → Point → E
  /-- The physical field, as a function of lifted points. -/
  physical : Point → E
  /-- Band `n` is read on the cover `gap n` levels below its native one. -/
  gap : ℕ → ℕ
  /-- The chart gap is uniformly bounded on every late band. -/
  gap_le : ∀ n ≥ N, gap n ≤ Δ
  /-- The chart gap is at most the native chart index on every late band. -/
  gap_native : ∀ n ≥ N, gap n ≤ ChartScales.nativeIndex h n
  /-- The physical field equals the chart coefficient times the prescribed band-scale power. -/
  coherent : ∀ n ≥ N, ∀ z : Point, 0 < z.2.1.1 →
    (VariableGaugeMean.physicalToChartTZ h n (ChartScales.nativeIndex h n - gap n) z).2.1 ∈ U →
    physical z = (ChartScales.Q n ^ (-degree)) •
      native n (VariableGaugeMean.physicalToChartTZ h n (ChartScales.nativeIndex h n - gap n) z)

/-- The physical field of a coherent family as a function of space-time. -/
noncomputable def CoherentFamily.field {h degree : ℝ} {N Δ : ℕ} {U : Set Plane}
    (D : CoherentFamily h degree N Δ U E) : SpaceTime → E := D.physical ∘ physicalPoint h

variable {h degree a b : ℝ} {N Δ : ℕ} {U : Set Plane}

/-- On a chart, the physical field equals the band field of that chart. -/
theorem CoherentFamily.field_eq (D : CoherentFamily h degree N Δ U E)
    (n : ℕ) (hn : N ≤ n) {w : SpaceTime} (hw : w ∈ preterminal)
    (hU : (graph h n (D.gap n) w).2.1 ∈ U) :
    D.field w = bandField h n (D.gap n) degree (D.native n) w := by
  have he := D.coherent n hn (physicalPoint h w) (sub_pos.mpr hw)
    (by simpa only [← graph_eq_physicalToChartTZ h n (D.gap n) (D.gap_native n hn)] using hU)
  simpa only [CoherentFamily.field, Function.comp_apply, bandField,
    ← graph_eq_physicalToChartTZ h n (D.gap n) (D.gap_native n hn)] using he

/-- The physical field and the band field agree as germs on a chart. -/
theorem CoherentFamily.field_germ (D : CoherentFamily h degree N Δ U E)
    (hU : IsOpen U) (n : ℕ) (hn : N ≤ n) {w : SpaceTime} (hw : w ∈ preterminal)
    (hu : (graph h n (D.gap n) w).2.1 ∈ U) :
    D.field =ᶠ[𝓝 w] bandField h n (D.gap n) degree (D.native n) := by
  filter_upwards [preterminal_open.mem_nhds hw,
    (graph_slow_continuous h n (D.gap n)).continuousAt (hU.mem_nhds hu)] with y hy hys
  exact D.field_eq n hn hy hys

/-- The native coefficients are supported in the moving annulus
`qLength * a ≤ r ≤ qLength * b`. For real coefficients this is the `SupportedGauge`
condition. -/
def NativeSupport (h a b : ℝ) (N : ℕ) (U : Set Plane)
    (f : ℕ → Point → E) : Prop :=
  ∀ n ≥ N, ∀ z, z.2.1 ∈ U → f n z ≠ 0 →
    z.1 ∈ Icc (VariableGaugeMean.qLength (2 * h) z.2.1 * a)
      (VariableGaugeMean.qLength (2 * h) z.2.1 * b)

/-- On the topological support of the physical field the ratio of radius to slow length
lies in `[a, b]`. -/
theorem CoherentFamily.native_ratio_on_tsupport (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hU : IsOpen U)
    (hs : NativeSupport h a b N U D.native) (n : ℕ) (hn : N ≤ n)
    {w : SpaceTime} (hw : w ∈ preterminal) (hu : (graph h n (D.gap n) w).2.1 ∈ U)
    (hts : w ∈ tsupport D.field) :
    (graph h n (D.gap n) w).1 /
      VariableGaugeMean.qLength (2 * h) (graph h n (D.gap n) w).2.1 ∈ Icc a b := by
  let V : Set SpaceTime := preterminal ∩ (fun y ↦ (graph h n (D.gap n) y).2.1) ⁻¹' U
  have hV : IsOpen V := preterminal_open.inter (hU.preimage (graph_slow_continuous h n (D.gap n)))
  have hr : Continuous fun w ↦ (graph h n (D.gap n) w).1 := by
    simp_rw [graph_radius]
    exact PolarCharts.radius_continuous.comp (PhysicalGraphBounds.scaledRadial n).continuous
  have hℓ : ContDiffAt ℝ ∞ (VariableGaugeMean.qLength (2 * h)) (graph h n (D.gap n) w).2.1 :=
    (VariableGaugeMean.qLength_contDiffOn (by linarith) (by linarith)).contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (graph_time_pos h n _ hw))
  have hℓ' : ContinuousAt (fun z ↦ VariableGaugeMean.qLength (2 * h)
      (graph h n (D.gap n) z).2.1) w :=
    hℓ.continuousAt.tendsto.comp (graph_slow_continuous h n (D.gap n)).continuousAt
  have hcont := hr.continuousAt.div hℓ' (graph_length_pos hh hh1 n (D.gap n) hw).ne'
  apply closed_property_on_tsupport hV (show w ∈ V from ⟨hw, hu⟩) hcont isClosed_Icc ?_ hts
  intro y hy hne
  have hnative : D.native n (graph h n (D.gap n) y) ≠ 0 := by
    intro he
    apply hne
    rw [D.field_eq n hn hy.1 hy.2, bandField, he, smul_zero]
  have hb := hs n hn _ hy.2 hnative
  have hell := graph_length_pos hh hh1 n (D.gap n) hy.1
  exact ⟨(le_div_iff₀ hell).mpr (by simpa only [mul_comm] using hb.1),
    (div_le_iff₀ hell).mpr (by simpa only [mul_comm] using hb.2)⟩

/-- Native moving-annulus support gives a fixed Cartesian chart annulus at every supported
physical point with a comparable band. -/
theorem CoherentFamily.annulus_on_tsupport (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hU : IsOpen U)
    (hs : NativeSupport h a b N U D.native) (n : ℕ) (hn : N ≤ n)
    {w : SpaceTime} (hw : w ∈ preterminal) (hu : (graph h n (D.gap n) w).2.1 ∈ U)
    (hlo : physicalQ h w / 2 ≤ ChartScales.Q n) (hhi : ChartScales.Q n ≤ 2 * physicalQ h w)
    (hts : w ∈ tsupport D.field) :
    PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus (a / 4) (2 * b) := by
  have hratio := D.native_ratio_on_tsupport hh hh1 hU hs n hn hw hu hts
  have hab : a ≤ b := hratio.1.trans hratio.2
  have hell := graph_length_pos hh hh1 n (D.gap n) hw
  have hlen := graph_length_bounds hh hh1 n (D.gap n) hw hlo hhi
  have hloR := (le_div_iff₀ hell).mp hratio.1
  have hhiR := (div_le_iff₀ hell).mp hratio.2
  have haR : a / 2 ≤ (graph h n (D.gap n) w).1 := by nlinarith [hlen.1]
  have hbR : (graph h n (D.gap n) w).1 ≤ 2 * b := by nlinarith [hlen.2]
  rw [graph_radius] at haR hbR
  refine ⟨?_, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using
      (PolarCharts.norm_le_radius _).trans hbR
  · change a / 4 ≤ ‖PhysicalGraphBounds.scaledRadial n w‖
    linarith only [haR, PolarCharts.radius_le_two_norm (PhysicalGraphBounds.scaledRadial n w)]

/-- Band-independent native jets, after absorbing the flat weight, with power
`Q n ^ gain` and polynomial losses in `S n`. -/
def NativeJets (N : ℕ) (U : Set Plane) (gain : ℝ)
    (f : ℕ → Point → E) : Prop :=
  ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∃ e : ℕ, ∀ n ≥ N, ∀ z, z.2.1 ∈ U → ∀ j ≤ m,
    ‖iteratedFDeriv ℝ j (f n) z‖ ≤ A * ChartScales.Q n ^ gain * ChartScales.S n ^ e

/-- The open physical region on which the local native hypotheses imply smoothness,
including the zero neighborhood at the spatial axis. -/
noncomputable def physicalDomain (h : ℝ) (N : ℕ) : Set SpaceTime :=
  {w | w ∈ preterminal ∧ physicalQ h w < ChartScales.Q N}

/-! ## The Cartesian angular frame -/

/-- The Cartesian unit angular direction, with the usual totalized value at the axis. Axis
regularity comes from the supported coefficient. -/
noncomputable def angularVector (y : Plane) : ℝ^3 :=
  (-y.2 / PhysicalClassBounds.cartesianRadius y) • coordinateVector 0 +
    (y.1 / PhysicalClassBounds.cartesianRadius y) • coordinateVector 1

/-- The angular direction is smooth away from the axis. -/
theorem angularVector_smooth :
    ContDiffOn ℝ ∞ angularVector {y : Plane | y ≠ 0} := by
  have hr := PhysicalClassBounds.cartesianRadius_smooth
  have hn : ∀ y : Plane, y ≠ 0 →
      PhysicalClassBounds.cartesianRadius y ≠ 0 := by
    intro y hy
    exact (Real.sqrt_pos.2 (PhysicalGraphBounds.sum_sq_pos hy)).ne'
  exact (((contDiffOn_snd.neg).div hr hn).smul contDiffOn_const).add
    ((contDiffOn_fst.div hr hn).smul contDiffOn_const)

/-- The angular direction is invariant under positive scaling. -/
private theorem angularVector_smul {c : ℝ} (hc : 0 < c) (y : Plane) :
    angularVector (c • y) = angularVector y := by
  unfold angularVector
  rw [cartesianRadius_smul hc.le]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, neg_mul_eq_mul_neg,
    mul_div_mul_left _ _ hc.ne']

/-- The band field times the angular direction. This is the angular velocity when
`degree = A h` and the azimuthal stream potential when `degree = A h - 1/2`. -/
noncomputable def bandAngularField (h : ℝ) (n d : ℕ) (degree : ℝ)
    (f : Point → ℝ) : VelocityField :=
  fun w ↦ bandField h n d degree f w • angularVector (PhysicalGraphBounds.radialProjection w)

/-- Cartesian jets of a band angular field. The angular direction is attached before the
graph is differentiated, so it costs no additional power of `q`. -/
theorem bandAngularField_jet_bound {h a b : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (Δ m : ℕ) (gain degree e A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ d : ℕ, d ≤ Δ →
      ∀ w : SpaceTime, PhysicalGraphBounds.scaledRadial n w ∈
        PhysicalGraphBounds.annulus a b → |w.1| ≤ 1 →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ f : Point → ℝ, SmoothNear f (graph h n d w) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i f (graph h n d w)‖ ≤
        A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) →
      ‖iteratedFDeriv ℝ m (bandAngularField h n d degree f) w‖ ≤
        C * q ^ (gain - loss degree m) := by
  obtain ⟨B, hB, hBj⟩ := PhysicalClassBounds.cylindricalMap_positiveJets (b := b) ha m
  have hVs : ContDiffOn ℝ ∞ (angularVector ∘ PhysicalGraphBounds.liftXY)
      (PhysicalClassBounds.cylindricalDomain a b) :=
    angularVector_smooth.comp PhysicalGraphBounds.liftXY.contDiff.contDiffOn
      (fun _ hx ↦ PhysicalClassBounds.cylindricalDomain_axisFree ha hx)
  -- The angular frame has uniform jets on the padded annulus.
  obtain ⟨V, hV, hVa⟩ := JetBounds.compact_jet_bound
    PhysicalGraphBounds.axisFree_open angularVector_smooth
    (PhysicalGraphBounds.isCompact_annulus (a / 2) (b + 1))
    (PhysicalGraphBounds.annulus_axisFree (half_pos ha)) m
  have hVj : ∀ x ∈ PhysicalClassBounds.cylindricalDomain a b, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (angularVector ∘ PhysicalGraphBounds.liftXY) x‖ ≤ V := by
    intro x hx j hj
    have hann : PhysicalGraphBounds.liftXY x ∈
        PhysicalGraphBounds.annulus (a / 2) (b + 1) :=
      ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2.le, hx.1.le⟩
    exact (JetBounds.norm_jet_comp_linear PhysicalGraphBounds.axisFree_open
      angularVector_smooth PhysicalGraphBounds.liftXY
      (PhysicalClassBounds.cylindricalDomain_axisFree ha hx) j).trans
      ((mul_le_mul (hVa j hj _ hann)
        (pow_le_one₀ (norm_nonneg _) PhysicalGraphBounds.norm_liftXY_le)
        (by positivity) (zero_le_one.trans hV)).trans_eq (mul_one V))
  let A' : ℝ := (2 : ℝ) ^ m * ((m.factorial : ℝ) * A * B ^ m) * V
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  obtain ⟨C, hC, hb⟩ := common_stripped_physical_bound_local (E := ℝ^3) (b := b)
    hh hh1 ha Δ m (gain - degree) e A' hA'
  refine ⟨C, hC, ?_⟩
  intro n hn d hd w hann ht q hq hlo hhi f hf hjet
  obtain ⟨F, hF, he⟩ := hf.exists_global_germ
  have hx := PhysicalClassBounds.commonLift_mem_cylindricalDomain ha h n d w hann
  have hg : ContDiffOn ℝ ∞ (F ∘ PhysicalClassBounds.cylindricalMap)
      (PhysicalClassBounds.cylindricalDomain a b) :=
    hF.comp_contDiffOn (PhysicalClassBounds.cylindricalMap_smooth ha)
  let v : LiftPoint → ℝ^3 := fun x ↦ F (PhysicalClassBounds.cylindricalMap x) •
    angularVector (PhysicalGraphBounds.liftXY x)
  have hv : ContDiffOn ℝ ∞ v (PhysicalClassBounds.cylindricalDomain a b) :=
    hg.smul hVs
  let u : LiftPoint → ℝ^3 := fun x ↦ (ChartScales.Q n ^ (-degree)) • v x
  have hu : SmoothNear u (commonLift h n d w) :=
    SmoothNear.of_open (PhysicalClassBounds.cylindricalDomain_open a b)
      (hv.const_smul _) hx
  have he' : bandAngularField h n d degree f =ᶠ[𝓝 w] u ∘ commonLift h n d := by
    filter_upwards [he.comp_tendsto (graph_smoothAt ha h n d hann).continuousAt] with z hz
    change (ChartScales.Q n ^ (-degree) * f (graph h n d z)) •
      angularVector (PhysicalGraphBounds.radialProjection z) =
        ChartScales.Q n ^ (-degree) • (F (graph h n d z) •
          angularVector (PhysicalGraphBounds.liftXY (commonLift h n d z)))
    rw [PhysicalClassBounds.liftXY_commonLift,
      show angularVector (PhysicalGraphBounds.scaledRadial n z) =
        angularVector (PhysicalGraphBounds.radialProjection z) from
        angularVector_smul (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) _]
    change f (graph h n d z) = F (graph h n d z) at hz
    simp only [hz, smul_smul]
  rw [(he'.iteratedFDeriv ℝ m).eq_of_nhds]
  have hbound := hb n hn d hd w hann ht q hq hlo hhi u hu
  have hqN := ChartScales.Q_pos n
  have hcomp := germ_comp_jet_bound ha hn hann m hA hB hBj hF he hjet
  have huc : ∀ i ≤ m, ‖iteratedFDeriv ℝ i u (commonLift h n d w)‖ ≤
      A' * ChartScales.Q n ^ (gain - degree) * ChartScales.S n ^ e := by
    intro i hi
    have hnear := hv.contDiffAt ((PhysicalClassBounds.cylindricalDomain_open a b).mem_nhds hx)
    change ‖iteratedFDeriv ℝ i (fun x ↦ (ChartScales.Q n ^ (-degree)) • v x)
      (commonLift h n d w)‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hnear.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)),
      norm_smul (ChartScales.Q n ^ (-degree)) (iteratedFDeriv ℝ i v (commonLift h n d w)),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hqN (-degree)).le]
    have hprod := Core.norm_iteratedFDeriv_smul_le_of_bounds
      (hg.contDiffAt ((PhysicalClassBounds.cylindricalDomain_open a b).mem_nhds hx))
      (hVs.contDiffAt ((PhysicalClassBounds.cylindricalDomain_open a b).mem_nhds hx))
      (Core.natCast_le_infty i) hi hcomp (hVj _ hx)
    calc
      _ ≤ ChartScales.Q n ^ (-degree) * ((2 : ℝ) ^ m * ((m.factorial : ℝ) *
          (A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) * B ^ m) * V) :=
        mul_le_mul_of_nonneg_left hprod (Real.rpow_pos_of_pos hqN _).le
      _ = _ := by dsimp [A']; rw [Real.rpow_sub hqN, Real.rpow_neg hqN.le]; ring
  convert! hbound huc using 1
  congr 2
  unfold loss
  ring

/-- The Cartesian vector field of a coherent scalar family along the angular direction. It
is used both for the angular velocity and for the stream potential. -/
noncomputable def CoherentFamily.angularField
    (D : CoherentFamily h degree N Δ U ℝ) : VelocityField :=
  fun w ↦ D.field w • angularVector (PhysicalGraphBounds.radialProjection w)

/-- On a chart, the angular field agrees with the band angular field as a germ. -/
theorem CoherentFamily.angularField_germ (D : CoherentFamily h degree N Δ U ℝ)
    (hU : IsOpen U) (n : ℕ) (hn : N ≤ n) {w : SpaceTime} (hw : w ∈ preterminal)
    (hu : (graph h n (D.gap n) w).2.1 ∈ U) :
    D.angularField =ᶠ[𝓝 w] bandAngularField h n (D.gap n) degree (D.native n) := by
  filter_upwards [D.field_germ hU n hn hw hu] with z hz
  exact congrArg (fun v ↦ v • angularVector (PhysicalGraphBounds.radialProjection z)) hz

/-- Off the support of the scalar field, the angular field vanishes near the point. -/
theorem CoherentFamily.angularField_zero_germ (D : CoherentFamily h degree N Δ U ℝ)
    {w : SpaceTime} (hw : w ∉ tsupport D.field) :
    D.angularField =ᶠ[𝓝 w] fun _ ↦ 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hw] with z hz
  change D.field z = 0 at hz
  change D.field z • _ = _
  simp only [hz, zero_smul]

/-! ## Moving-weight mean classes -/

/-- A moving two-edge mean class supplies native jets. The only extra regularity is the
supported extension across the edges on the slow region. -/
theorem NativeJets.of_movingMeanClass {h α a b cL cR : ℝ}
    (R : LocalSignedRequest.SlowRegion (2 * h)) (ha : 0 < a)
    (hcL : 0 < cL) (hcR : 0 < cR) (ε L : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain R.carrier))
    (hs : ∀ n, VariableGaugeMean.SupportedGauge a b (VariableGaugeMean.qLength (2 * h))
      R.carrier (f n))
    (hclass : WeightedClasses.MeanClass
      (LocalSignedRequest.movingStripData R a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (N : ℕ) (hεnative : ∀ n ≥ N, ε n = ChartScales.epsilon h n)
    {C : ℝ} {p : ℕ} (hC : 1 ≤ C) (hpoly : ∀ n ≥ N, L n ≤ C * ChartScales.S n ^ p) :
    NativeJets N R.carrier (h * α) f := by
  have hj :=
    VariableGaugeMean.meanClass_moving_localBandJets R ha hcL hcR ε L hε hεone hL hf hs hclass
  intro m
  obtain ⟨A, hA, e, hb⟩ := hj m
  refine ⟨A * C ^ e, mul_nonneg hA (pow_nonneg (zero_le_one.trans hC) _), p * e, ?_⟩
  intro n hn x hx j hjm
  have hQ := ChartScales.Q_pos n
  have hpow : ε n ^ α = ChartScales.Q n ^ (h * α) := by
    rw [hεnative n hn, ChartScales.epsilon, ← Real.rpow_mul (ChartScales.Q_pos n).le]
  calc
    _ ≤ A * ε n ^ α * L n ^ e := hb n x hx j hjm
    _ ≤ A * ε n ^ α * (C * ChartScales.S n ^ p) ^ e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hL n)) (hpoly n hn) e)
        (mul_nonneg hA (by rw [hpow]; positivity))
    _ = _ := by rw [hpow, mul_pow, ← pow_mul]; ring

end NavierStokes.PhysicalMeanJetBounds

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Uniform.HarmonicInteraction
import NavierStokes.Iteration.Endpoint.TerminalExtensions
import NavierStokes.Iteration.Uniform.PolarGraph
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Physical jets of the finite-state residual

The residual of a finite correction state is computed in the polar charts of the rounded carrier, as
a sum of harmonic blocks, the mean residual and the excluded errors. Jet bounds for those
chart-level pieces give bounds on the Cartesian space-time derivatives of the physical residual
`R(u, p)`, which is the residual estimate (9.18) of Lemma 9.8. Phase regularity is needed only on
the support of each coefficient.

## Main definitions

* `NativeBounds`: the uniform-in-band estimate `‖D^j f(x)‖ ≤ A Q_n^(gain - loss m) S_n^p` for a
  family of chart fields.
* `cartesianPull`: the Cartesian field of a band built from a chart field.
* `SupportedPhaseBounds`: phase bounds required only on the support of the amplitude.
* `residual`, `physicalLoss`: the Navier–Stokes residual and its derivative loss.
* `ChartIdentity`, `StateRealization`: the identification of the physical residual with the
  chart residual, and the primitive properties of a state that give it.

## Main results

* `cartesianPull_jet_bound`: pulling a native bound back along the polar graph costs the loss
  `PhysicalMeanJetBounds.loss`.
* `NativeBounds.add`, `NativeBounds.sum`, `NativeBounds.map`, `NativeBounds.mode`,
  `NativeBounds.window_sum`: closure of native bounds under sums, linear maps, harmonic modes and
  label-window sums.
* `block_nativeBounds`: native bounds for a harmonic block.
* `StateRealization.chartIdentity`: a state realization identifies the physical residual with the
  pull-back of the chart residual.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 9.8: the residual bound (9.18), from the chart pieces of the residual.
-/

open NavierStokes.PhysicalGraphBounds (LiftPoint)
open NavierStokes.PhysicalMeanJetBounds (Point)

noncomputable section

namespace NavierStokes.PhysicalResidualJetBounds

open Set Function Filter ProblemStatement WeightedClasses LabelSumBounds
open LocalPhysicalCopyBounds PhysicalWaveSum
open scoped Topology ContDiff BigOperators

/-- A meridian point together with the angle: coordinates of the lifted domain. -/
abbrev Cylinder := Point × ℝ
/-- Cartesian component vectors in `ℝ³`, before they are turned into a `ℝ^3` vector. -/
abbrev Components := Fin 3 → ℝ

/-! ## Local harmonic calculus -/

/-- A constant shift of the phase costs nothing: only positive phase jets
are needed, even when the phase value itself is unbounded. -/
private theorem character_positive_jet_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Φ : E → ℝ} {x : E} (hΦ : SmoothNear Φ x) (m : ℕ) {c B M : ℝ}
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hc : |c| ≤ M)
    (hΦb : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i Φ x‖ ≤ B) :
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (PhysicalGraphBounds.character c ∘ Φ) x‖ ≤
      (m.factorial : ℝ) * M ^ m * B ^ m := by
  obtain ⟨G, hG, he⟩ := hΦ.exists_global_germ
  intro k hk
  rw [((he.fun_comp (PhysicalGraphBounds.character c)).iteratedFDeriv ℝ k).eq_of_nhds]
  have hb := norm_iteratedFDeriv_comp_le (PhysicalGraphBounds.character_smooth c) hG
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k) x (C := M ^ m) (D := B)
    (fun i hi ↦ by
      rw [PhysicalGraphBounds.norm_character_jet]
      exact (pow_le_pow_left₀ (abs_nonneg _) hc i).trans
        (pow_le_pow_right₀ hM (hi.trans hk)))
    (fun i hi hik ↦ by
      rw [← (he.iteratedFDeriv ℝ i).eq_of_nhds]
      exact (hΦb i hi (hik.trans hk)).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hB hi))
  apply hb.trans
  have hfac : (k.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hk
  exact mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity))
    (pow_le_pow_right₀ hB hk) (by positivity) (by positivity)

/-! ## Residual scaling and Cartesian components -/

/-- The linear map sending a component vector `(v₀, v₁, v₂)` to the vector of `ℝ^3` with
those coordinates. -/
noncomputable def vectorMap : Components →L[ℝ] ℝ^3 :=
  (ContinuousLinearMap.proj (0 : Fin 3)).smulRight (coordinateVector 0) +
    (ContinuousLinearMap.proj (1 : Fin 3)).smulRight (coordinateVector 1) +
    (ContinuousLinearMap.proj (2 : Fin 3)).smulRight (coordinateVector 2)

/-- Evaluation of `vectorMap`. -/
@[simp] theorem vectorMap_apply (v : Components) (i : Fin 3) : vectorMap v i = v i := by
  fin_cases i <;> simp [vectorMap, coordinateVector]

/-- The scaling degree `2A(h) + 1/2` of the Navier–Stokes residual in the band variables:
the chart residual is `Q^residualDegree h` times the physical residual in the rotating
frame. -/
noncomputable def residualDegree (h : ℝ) : ℝ := 2 * CoordinateAlgebra.A h + 1 / 2

/-- Inverting the residual scaling: if the chart components are
`a = Q^residualDegree h · frame(-θ) R`, then `R = Q^(-residualDegree h) · frame(θ) a`. -/
theorem physical_vector_of_components {Q : ℝ} (hQ : 0 < Q) (h θ : ℝ)
    (a : Components) (R : ℝ^3)
    (ha : ∀ i, a i = Q ^ residualDegree h * CylindricalResidual.frame (-θ) R i) :
    R = Q ^ (-residualDegree h) • CylindricalResidual.frame θ (vectorMap a) := by
  have he : vectorMap a = Q ^ residualDegree h • CylindricalResidual.frame (-θ) R := by
    ext i
    simpa only [vectorMap_apply, PiLp.smul_apply, smul_eq_mul] using ha i
  rw [he, map_smul, CylindricalResidual.frame_inverse', smul_smul,
    ← Real.rpow_add hQ]
  simp

/-! ## The polar common graph and the rotating Cartesian basis -/

/-- The isometry regrouping `(plane, (slow-fast pair, plane))` as a point of `Cylinder`. -/
noncomputable def polarAssoc :
    (Plane × ((ℝ × ℝ) × Plane)) ≃ₗᵢ[ℝ] Cylinder where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change max (max ‖x.1.1‖ ‖x.2‖) ‖x.1.2‖ = max (max ‖x.1.1‖ ‖x.1.2‖) ‖x.2‖
    simp only [Prod.norm_def]
    ac_rfl

/-- The polar chart `j` of the carrier applied to the plane part of a lifted point, with
the slow and fast variables carried along. -/
noncomputable def polarLift (a : ℝ) (j : PolarCharts.Index) (x : LiftPoint) : Cylinder :=
  polarAssoc (PolarCharts.chart a j (PhysicalGraphBounds.liftXY x), PhysicalClassBounds.slowFast x)

/-- The polar graph of band `n` with cover gap `d`: the common lift of a space-time point
followed by the polar chart `j`. Chart fields are evaluated along this map. -/
noncomputable def polarGraph (a h : ℝ) (j : PolarCharts.Index) (n d : ℕ) : SpaceTime → Cylinder :=
  polarLift a j ∘ commonLift h n d

/-- Each polar lift is smooth. -/
private theorem polarLift_smooth {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) :
    ContDiff ℝ ∞ (polarLift a j) :=
  polarAssoc.toContinuousLinearEquiv.contDiff.comp
    (((PolarCharts.chart_contDiff ha j).comp PhysicalGraphBounds.liftXY.contDiff).prodMk
      PhysicalClassBounds.slowFast.contDiff)

/-- The positive derivatives of all polar lifts, up to order `m`, are bounded uniformly in
the chart index over a closed ball of the plane. -/
private theorem polarLift_positiveJets {a b : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j : PolarCharts.Index, ∀ x : LiftPoint,
      PhysicalGraphBounds.liftXY x ∈ Metric.closedBall 0 b → ∀ k, 1 ≤ k → k ≤ m →
      ‖iteratedFDeriv ℝ k (polarLift a j) x‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := PolarCharts.chart_finiteJets_uniform ha b m
  refine ⟨B, hB, fun j x hx k hk hkm ↦ ?_⟩
  have hc := PhysicalGraphBounds.jet_comp_linear_bound (PolarCharts.chart_contDiff ha j)
    PhysicalGraphBounds.liftXY PhysicalGraphBounds.norm_liftXY_le x (zero_le_one.trans hB) m
    (fun i hi ↦ hb j i hi _ hx) k hkm
  have hpair : ‖iteratedFDeriv ℝ k
      (fun y : LiftPoint ↦ (PolarCharts.chart a j (PhysicalGraphBounds.liftXY y),
        PhysicalClassBounds.slowFast y)) x‖ ≤ B := by
    change ‖iteratedFDeriv ℝ k (fun y ↦
      ((PolarCharts.chart a j ∘ PhysicalGraphBounds.liftXY) y,
        PhysicalClassBounds.slowFast y)) x‖ ≤ B
    rw [iteratedFDeriv_prodMk (hi := le_rfl)
      (((PolarCharts.chart_contDiff ha j).comp PhysicalGraphBounds.liftXY.contDiff).contDiffAt.of_le
       
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))
            (PhysicalClassBounds.slowFast.contDiff.contDiffAt.of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)),
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le hc ((ParametricKernelBounds.norm_iteratedFDeriv_linear_le
      PhysicalClassBounds.slowFast _ hk x).trans (PhysicalClassBounds.norm_slowFast_le.trans hB))
  change ‖iteratedFDeriv ℝ k (polarAssoc ∘ fun y : LiftPoint ↦
    (PolarCharts.chart a j (PhysicalGraphBounds.liftXY y), PhysicalClassBounds.slowFast y)) x‖ ≤ B
  rwa [polarAssoc.norm_iteratedFDeriv_comp_left]

/-- The rotating Cartesian basis of chart `j`: component vectors are placed in the
cylindrical frame at the chart angle. -/
noncomputable def rotationBase (a : ℝ) (j : PolarCharts.Index) (x : Plane) :
    Components →L[ℝ] ℝ^3 :=
  (CylindricalResidual.frame (PolarCharts.chart a j x).2).comp vectorMap

/-- The rotating basis depends smoothly on the plane point. -/
private theorem rotationBase_smooth {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) :
    ContDiff ℝ ∞ (rotationBase a j) :=
  (CylindricalResidual.contDiff_frame.comp
    (PolarCharts.chart_contDiff ha j).snd).clm_comp contDiff_const

/-- A finite family of smooth functions has jets of order `≤ m` bounded on a compact set
by one common constant `C ≥ 1`. -/
private theorem finite_compact_jet_bound {ι E F : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {U K : Set E} (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i k, k ≤ m → ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C := by
  classical
  have := Fintype.ofFinite ι
  choose C _ hb using fun i ↦ JetBounds.compact_jet_bound hU (hf i) hK hKU m
  refine ⟨1 + ∑ i, |C i|, le_add_of_nonneg_right (by positivity),
    fun i k hk x hx ↦ (hb i k hk x hx).trans ((le_abs_self (C i)).trans ?_)⟩
  exact (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- The jets of the rotating basis along the lifted plane coordinates are bounded,
uniformly in the chart index, over a closed ball. -/
private theorem rotationLift_jet_bound {a : ℝ} (ha : 0 < a) (b : ℝ) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j : PolarCharts.Index, ∀ x : LiftPoint,
      PhysicalGraphBounds.liftXY x ∈ Metric.closedBall 0 b → ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (rotationBase a j ∘ PhysicalGraphBounds.liftXY) x‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := finite_compact_jet_bound isOpen_univ
    (fun j ↦ (rotationBase_smooth ha j).contDiffOn) (isCompact_closedBall 0 b)
    (subset_univ _) m
  exact ⟨B, hB, fun j x hx k hk ↦ PhysicalGraphBounds.jet_comp_linear_bound
    (rotationBase_smooth ha j) PhysicalGraphBounds.liftXY PhysicalGraphBounds.norm_liftXY_le x
    (zero_le_one.trans hB) m (fun i hi ↦ hb j i hi _ hx) k hk⟩

/-- The Cartesian field of band `n` built from a chart field `F`: evaluate `F` on the polar
graph, place the components in the rotating basis and undo the scaling by
`Q_n^degree`. -/
noncomputable def cartesianPull (a h : ℝ) (j : PolarCharts.Index) (n d : ℕ)
    (degree : ℝ) (F : Cylinder → Components) : SpaceTime → ℝ^3 := fun w ↦
  ChartScales.Q n ^ (-degree) •
    rotationBase a j (PhysicalGraphBounds.scaledRadial n w) (F (polarGraph a h j n d w))

/-- Jet bound for `cartesianPull`. If `F` has jets `≤ A Q_n^gain S_n^e` at the graph point,
then at every point of the annulus with `q ≍ Q_n` the `m`-th physical derivative is at
most `C q^(gain - loss(degree, m))`. The polar graph and the rotating basis only change
the constant. -/
theorem cartesianPull_jet_bound {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (Δ m : ℕ) (gain degree e A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ d : ℕ, d ≤ Δ →
      ∀ w : SpaceTime, PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b →
      |w.1| ≤ 1 → ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ j : PolarCharts.Index, ∀ F : Cylinder → Components, SmoothNear F (polarGraph a h j n d w) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i F (polarGraph a h j n d w)‖ ≤
        A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) →
      ‖iteratedFDeriv ℝ m (cartesianPull a h j n d degree F) w‖ ≤
        C * q ^ (gain - PhysicalMeanJetBounds.loss degree m) := by
  obtain ⟨B, hB, hBj⟩ := polarLift_positiveJets (b := b) ha m
  obtain ⟨V, hV, hVj⟩ := rotationLift_jet_bound ha b m
  let A' : ℝ := (2 : ℝ) ^ m * V * ((m.factorial : ℝ) * A * B ^ m)
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  obtain ⟨C, hC, hb⟩ := PhysicalMeanJetBounds.common_stripped_physical_bound_local
    (E := ℝ^3) (b := b) hh hh1 ha Δ m (gain - degree) e A' hA'
  refine ⟨C, hC, ?_⟩
  intro n hn d hd w hann ht q hq hlo hhi j F hF hjet
  obtain ⟨F', hF', he⟩ := hF.exists_global_germ
  have hx : PhysicalGraphBounds.liftXY (commonLift h n d w) ∈ Metric.closedBall 0 b := by
    rw [PhysicalClassBounds.liftXY_commonLift]
    exact hann.1
  let r := rotationBase a j ∘ PhysicalGraphBounds.liftXY
  let f := F' ∘ polarLift a j
  have hr : ContDiff ℝ ∞ r := (rotationBase_smooth ha j).comp PhysicalGraphBounds.liftXY.contDiff
  have hf : ContDiff ℝ ∞ f := hF'.comp (polarLift_smooth ha j)
  let u : LiftPoint → ℝ^3 := fun y ↦ ChartScales.Q n ^ (-degree) • r y (f y)
  have hu : ContDiff ℝ ∞ u := (hr.clm_apply hf).const_smul _
  have haxis := PhysicalGraphBounds.scaledRadial_ne_zero
    (PhysicalGraphBounds.annulus_axisFree ha hann)
  have hgraph : ContinuousAt (polarGraph a h j n d) w :=
    (polarLift_smooth ha j).continuous.continuousAt.comp
      (commonLift_smoothAt h n d haxis).continuousAt
  have he' : cartesianPull a h j n d degree F =ᶠ[𝓝 w] u ∘ commonLift h n d := by
    filter_upwards [he.comp_tendsto hgraph] with z hz
    change ChartScales.Q n ^ (-degree) •
        rotationBase a j (PhysicalGraphBounds.scaledRadial n z) (F (polarGraph a h j n d z)) =
      ChartScales.Q n ^ (-degree) •
        rotationBase a j (PhysicalGraphBounds.liftXY (commonLift h n d z))
          (F' (polarGraph a h j n d z))
    rw [PhysicalClassBounds.liftXY_commonLift]
    exact congrArg (fun v ↦ ChartScales.Q n ^ (-degree) •
      rotationBase a j (PhysicalGraphBounds.scaledRadial n z) v) hz
  rw [(he'.iteratedFDeriv ℝ m).eq_of_nhds]
  have hQ := ChartScales.Q_pos n
  have hS := ChartScales.S_pos (show 1 ≤ n by omega)
  have hab : 0 ≤ A * ChartScales.Q n ^ gain * ChartScales.S n ^ e := by positivity
  have hFjet : ∀ i ≤ m, ‖iteratedFDeriv ℝ i F' (polarGraph a h j n d w)‖ ≤
      A * ChartScales.Q n ^ gain * ChartScales.S n ^ e := by
    intro i hi
    rw [← (he.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hjet i hi
  have hcomp := PhysicalClassBounds.composition_jet_bound hF' isOpen_univ
    (polarLift_smooth ha j).contDiffOn (mem_univ (commonLift h n d w)) m hab hB hFjet
    (hBj j _ hx)
  have huc : ∀ i ≤ m, ‖iteratedFDeriv ℝ i u (commonLift h n d w)‖ ≤
      A' * ChartScales.Q n ^ (gain - degree) * ChartScales.S n ^ e := by
    intro i hi
    change ‖iteratedFDeriv ℝ i (fun y ↦ ChartScales.Q n ^ (-degree) • r y (f y))
      (commonLift h n d w)‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hr.clm_apply hf).contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)),
      norm_smul (ChartScales.Q n ^ (-degree))
        (iteratedFDeriv ℝ i (fun x ↦ r x (f x)) (commonLift h n d w)),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hQ _).le]
    have hp := WaveEnvelopeTransport.clm_apply_jet_bound_on isOpen_univ hr.contDiffOn
      hf.contDiffOn (mem_univ (commonLift h n d w)) m (hVj j _ hx) hcomp i hi
    calc
      _ ≤ ChartScales.Q n ^ (-degree) * ((2 : ℝ) ^ m * V * ((m.factorial : ℝ) *
          (A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) * B ^ m)) :=
        mul_le_mul_of_nonneg_left hp (Real.rpow_pos_of_pos hQ _).le
      _ = _ := by dsimp [A']; rw [Real.rpow_sub hQ, Real.rpow_neg hQ.le]; ring
  have hout := hb n hn d hd w hann ht q hq hlo hhi u (SmoothNear.of_open isOpen_univ hu.contDiffOn
    (mem_univ _)) huc
  convert! hout using 1
  congr 2
  unfold PhysicalMeanJetBounds.loss
  ring

/-! ## Uniform native jets and support-local harmonic synthesis -/

/-- A jet of a function with values in a finite product is bounded by any common bound for
the jets of its coordinates. -/
private theorem finite_pi_iteratedFDeriv_norm_le
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {f : E → ι → ℝ} {x : E} {m : ℕ} {C : ℝ}
    (hf : ContDiffAt ℝ m f x) (hC : 0 ≤ C)
    (hb : ∀ i, ‖iteratedFDeriv ℝ m (fun y ↦ f y i) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg hC (Finset.prod_nonneg (fun i _ ↦ norm_nonneg (v i))))).2
  intro i
  have he := (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).iteratedFDeriv_comp_left hf le_rfl
  have hev := congrArg (fun T ↦ T v) he
  change (iteratedFDeriv ℝ m (fun y ↦ f y i) x) v =
    (iteratedFDeriv ℝ m f x v) i at hev
  rw [← hev]
  exact ContinuousMultilinearMap.le_of_opNorm_le (hb i) v

/-- Uniform chart bounds for a family `f l n` of fields indexed by a label `l` and a band
`n ≥ N`: each field is smooth on `U`, and for every order `m` there are `A ≥ 0` and
`p` with `‖D^j f l n x‖ ≤ A Q_n^(gain - loss m) S_n^p` for all `j ≤ m`, `x ∈ U`.
The constants are chosen before the label and band; `loss` may depend on the
derivative order but not on the correction stage. -/
structure NativeBounds {D E ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (U : Set D) (gain : ℝ) (loss : ℕ → ℝ) (f : ι → ℕ → D → E) : Prop where
  /-- Every label and sufficiently late band is smooth on the native region. -/
  smooth : ∀ l n, N ≤ n → ContDiffOn ℝ ∞ (f l n) U
  /-- Finite derivative jets have uniform band-gain bounds with the prescribed derivative loss. -/
  bounds : ∀ m, ∃ A : ℝ, 0 ≤ A ∧ ∃ p : ℕ, ∀ l n, N ≤ n → ∀ x ∈ U, ∀ j ≤ m,
    ‖iteratedFDeriv ℝ j (f l n) x‖ ≤ A * ChartScales.Q n ^ (gain - loss m) * ChartScales.S n ^ p

namespace NativeBounds

variable {D : Type} {E F ι κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : ℕ} {U : Set D} {gain : ℝ} {loss : ℕ → ℝ} {f g : ι → ℕ → D → E}

/-- The zero family satisfies every native bound. -/
theorem zero : NativeBounds N U gain loss (fun (_ : ι) _ _ ↦ (0 : E)) := by
  refine ⟨fun _ _ _ ↦ contDiffOn_const, fun m ↦ ⟨0, le_rfl, 0, ?_⟩⟩
  intros
  simp [iteratedFDeriv_fun_zero]

/-- Native bounds survive composition with a fixed continuous linear map (the constant is
multiplied by its norm). -/
theorem map (hf : NativeBounds N U gain loss f) (hU : IsOpen U) (L : E →L[ℝ] F) :
    NativeBounds N U gain loss (fun l n x ↦ L (f l n x)) := by
  refine ⟨fun l n hn ↦ (hf.smooth l n hn).continuousLinearMap_comp L, ?_⟩
  intro m
  obtain ⟨A, hA, p, hb⟩ := hf.bounds m
  refine ⟨‖L‖ * A, mul_nonneg (norm_nonneg _) hA, p, ?_⟩
  intro l n hn x hx j hj
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (f l n) x‖ :=
      L.norm_iteratedFDeriv_comp_left (((hf.smooth l n hn).contDiffAt (hU.mem_nhds hx)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) le_rfl
    _ ≤ ‖L‖ * (A * ChartScales.Q n ^ (gain - loss m) * ChartScales.S n ^ p) :=
      mul_le_mul_of_nonneg_left (hb l n hn x hx j hj) (norm_nonneg _)
    _ = _ := by ring

/-- The sum of two families with native bounds has native bounds with the same gain and
loss. -/
theorem add (hN : 1 ≤ N) (hU : IsOpen U) (hf : NativeBounds N U gain loss f)
    (hg : NativeBounds N U gain loss g) :
    NativeBounds N U gain loss (fun l n x ↦ f l n x + g l n x) := by
  refine ⟨fun l n hn ↦ (hf.smooth l n hn).add (hg.smooth l n hn), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, q, hb⟩ := hg.bounds m
  refine ⟨A + B, add_nonneg hA hB, p + q, ?_⟩
  intro l n hn x hx j hj
  have hS := PhysicalGraphBounds.S_ge_one (hN.trans hn)
  have hQ : 0 ≤ ChartScales.Q n ^ (gain - loss m) := Real.rpow_pos_of_pos
    (ChartScales.Q_pos n) _ |>.le
  rw [fun_iteratedFDeriv_add_apply
    (((hf.smooth l n hn).contDiffAt (hU.mem_nhds hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))
    (((hg.smooth l n hn).contDiffAt (hU.mem_nhds hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (f l n) x‖ + ‖iteratedFDeriv ℝ j (g l n) x‖ := norm_add_le _ _
    _ ≤ A * ChartScales.Q n ^ (gain - loss m) * ChartScales.S n ^ p +
        B * ChartScales.Q n ^ (gain - loss m) * ChartScales.S n ^ q :=
      add_le_add (ha l n hn x hx j hj) (hb l n hn x hx j hj)
    _ ≤ A * ChartScales.Q n ^ (gain - loss m) * ChartScales.S n ^ (p + q) +
        B * ChartScales.Q n ^ (gain - loss m) * ChartScales.S n ^ (p + q) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (Nat.le_add_right p q)) (mul_nonneg hA hQ))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (Nat.le_add_left q p)) (mul_nonneg hB hQ))
    _ = _ := by ring

/-- A finite sum, over a fixed index set, of families with native bounds has native
bounds. -/
theorem sum (hN : 1 ≤ N) (hU : IsOpen U) (K : Finset κ) (a : κ → ι → ℕ → D → E)
    (ha : ∀ k ∈ K, NativeBounds N U gain loss (a k)) :
    NativeBounds N U gain loss (fun l n x ↦ ∑ k ∈ K, a k l n x) := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
    (zero : NativeBounds N U gain loss (fun (_ : ι) _ _ ↦ (0 : E)))
  | @insert k K hk ih =>
    simpa only [Finset.sum_insert hk] using
      (ha k (Finset.mem_insert_self _ _)).add hN hU
        (ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)))

/-- Native bounds pass to a family that agrees with the given one on the open set `U`. -/
theorem congr (hU : IsOpen U) (hf : NativeBounds N U gain loss f)
    (hfg : ∀ l n, N ≤ n → EqOn (f l n) (g l n) U) : NativeBounds N U gain loss g := by
  refine ⟨fun l n hn ↦ (hf.smooth l n hn).congr (fun x hx ↦ (hfg l n hn hx).symm), ?_⟩
  intro m
  obtain ⟨A, hA, p, hb⟩ := hf.bounds m
  refine ⟨A, hA, p, ?_⟩
  intro l n hn x hx j hj
  rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ
    (eventually_of_mem (hU.mem_nhds hx) (hfg l n hn)) j).eq_of_nhds]
  exact hb l n hn x hx j hj

/-- Native bounds hold for any smaller net exponent: if
`gain' - loss' m ≤ gain - loss m` for every `m`, the bound transfers. -/
theorem weaken (hN : 1 ≤ N) (hf : NativeBounds N U gain loss f)
    {gain' : ℝ} {loss' : ℕ → ℝ} (he : ∀ m, gain' - loss' m ≤ gain - loss m) :
    NativeBounds N U gain' loss' f := by
  refine ⟨hf.smooth, ?_⟩
  intro m
  obtain ⟨A, hA, p, hb⟩ := hf.bounds m
  refine ⟨A, hA, p, ?_⟩
  intro l n hn x hx j hj
  exact (hb l n hn x hx j hj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (ChartScales.Q_pos n)
        (ChartScales.Q_le_one n) (he m)) hA)
    (pow_nonneg (le_trans zero_le_one (PhysicalGraphBounds.S_ge_one (hN.trans hn))) p))

/-- A coefficient with local weighted source bounds (`LocalSourceBounds`) has native
bounds on `V` with gain `h α` and no loss, provided each point of `V` lies in the
closure of the strip domain or off the support of the coefficient. -/
theorem of_localSource {D' E' : Type} [NormedAddCommGroup D'] [NormedSpace ℝ D']
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {s : StripData D'} {h α : ℝ} {w : ι → ℕ → D' → ℝ} {a : ι → ℕ → D' → E'}
    {V : Set D'} (hN : 4 ≤ N) (hV : IsOpen V)
    (ha : LocalSourceBounds (E := E') s h α w a)
    (hsm : ∀ l n, N ≤ n → ContDiffOn ℝ ∞ (a l n) V)
    (hcover : ∀ l n, N ≤ n → ∀ x ∈ V, x ∈ closure s.domain ∨ x ∉ tsupport (a l n)) :
    NativeBounds N V (h * α) (fun _ ↦ 0) a := by
  refine ⟨hsm, ?_⟩
  intro m
  obtain ⟨A, hA, p, hb⟩ := ha.chart_bound m
  refine ⟨A, hA, p, ?_⟩
  intro l n hn x hx j hj
  simp only [sub_zero]
  rcases hcover l n hn x hx with hc | hz
  · exact jet_bound_at_closure ((hsm l n hn).contDiffAt (hV.mem_nhds hx)) hc j
      (fun y hy ↦ hb l n (hN.trans hn) y hy j hj)
  · rw [jet_zero_off_tsupport _ _ hz, norm_zero]
    have hQ := ChartScales.Q_pos n
    have hS := ChartScales.S_pos (show 1 ≤ n by omega)
    positivity

/-- Summing a family with native bounds over the labels active in band `n` keeps native
bounds. The supports lie in closed label windows, and at most
`PhysicalWaveSum.paletteSize` windows meet at a point, so the constant grows by that
factor and does not depend on the number of labels. -/
theorem window_sum (hU : IsOpen U) (hf : NativeBounds N U gain loss f)
    (labels : ℕ → Finset ι) (label : ℕ → ι → SlotColoring.Label)
    (hinj : ∀ n, N ≤ n → Set.InjOn (label n) (labels n : Set ι))
    (hlevel : ∀ n, N ≤ n → ∀ l ∈ labels n, 1 ≤ (label n l).1)
    (d : ℝ) (χ : ℕ → D → WindowPoint) (hχ : ∀ n, N ≤ n → ContinuousOn (χ n) U)
    (hs : ∀ n, N ≤ n → ∀ l ∈ labels n, ∀ x ∈ U,
      f l n x ≠ 0 → χ n x ∈ closedWindow d (label n l)) :
    NativeBounds N U gain loss (fun (_ : Unit) n x ↦ ∑ l ∈ labels n, f l n x) := by
  refine ⟨fun _ n hn ↦ ContDiffOn.sum (fun l _ ↦ hf.smooth l n hn), ?_⟩
  intro m
  obtain ⟨A, hA, p, hb⟩ := hf.bounds m
  refine ⟨paletteSize * A, by positivity, p, ?_⟩
  intro _ n hn x hx j hj
  have hQ := ChartScales.Q_pos n
  have hS : 0 ≤ ChartScales.S n := by unfold ChartScales.S; positivity
  have h := LabelSumBounds.finite_sum_jet_bound hU hx (labels n) (label n) (hinj n hn)
    (hlevel n hn) d (χ n) ((hχ n hn).continuousAt (hU.mem_nhds hx)) (fun l ↦ f l n) j
    (fun l _ ↦ ((hf.smooth l n hn).contDiffAt (hU.mem_nhds hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))
    (hs n hn) (by positivity : 0 ≤ A * ChartScales.Q n ^ (gain - loss m) * ChartScales.S n ^ p)
    (fun l _ _ ↦ hb l n hn x hx j hj)
  exact h.trans_eq (by ring)

end NativeBounds

/-- Bounds on the positive derivatives of the phases `Φ l n`, required only on the
support of the matching amplitude `a l n`: there `Φ l n` is smooth near the point and
`‖D^j Φ l n x‖ ≤ B S_n^p Q_n^(-β)` for `1 ≤ j ≤ m`. -/
structure SupportedPhaseBounds {D ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (N : ℕ) (U : Set D) (β : ℝ) (a : ι → ℕ → D → ℂ) (Φ : ι → ℕ → D → ℝ) : Prop where
  /-- The phase is smooth near each point of the closed amplitude support in the region. -/
  smooth : ∀ l n, N ≤ n → ∀ x ∈ U, x ∈ tsupport (a l n) → SmoothNear (Φ l n) x
  /-- Positive-order phase jets on amplitude supports have the stated band decay bound. -/
  bounds : ∀ m, ∃ B : ℝ, 1 ≤ B ∧ ∃ p : ℕ, ∀ l n, N ≤ n → ∀ x ∈ U,
    x ∈ tsupport (a l n) → ∀ j, 1 ≤ j → j ≤ m →
      ‖iteratedFDeriv ℝ j (Φ l n) x‖ ≤ B * ChartScales.S n ^ p * ChartScales.Q n ^ (-β)

/-- Off the support of the amplitude, the mode `a e^{i c Φ}` has the zero germ, whatever
the phase does there. -/
private theorem mode_zero_germ {D : Type*} [TopologicalSpace D] {a : D → ℂ} (Φ : D → ℝ) (c : ℝ)
    {x : D} (hx : x ∉ tsupport a) :
    (fun y ↦ a y * PhysicalGraphBounds.character c (Φ y)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y (hy : a y = 0)
  simp only [hy, zero_mul]

/-- A mode `a e^{i c Φ}` is smooth on `U` if `a` is and the phase is smooth near every
point of the support of `a`. -/
private theorem mode_contDiffOn {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Set D} (hU : IsOpen U) {a : D → ℂ} {Φ : D → ℝ} (c : ℝ)
    (ha : ContDiffOn ℝ ∞ a U)
    (hΦ : ∀ x ∈ U, x ∈ tsupport a → SmoothNear Φ x) :
    ContDiffOn ℝ ∞ (fun y ↦ a y * PhysicalGraphBounds.character c (Φ y)) U := by
  intro x hx
  by_cases hs : x ∈ tsupport a
  · exact ((ha.contDiffAt (hU.mem_nhds hx)).mul
      ((PhysicalGraphBounds.character_smooth c).contDiffAt.comp x
        (hΦ x hx hs).contDiffAt)).contDiffWithinAt
  · exact (contDiffAt_const.congr_of_eventuallyEq (mode_zero_germ Φ c hs)).contDiffWithinAt

/-- Modes built from amplitudes with native bounds and phases with `SupportedPhaseBounds`
have native bounds with the extra loss `β m`. -/
theorem NativeBounds.mode {D : Type} {ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {N : ℕ} {U : Set D} {gain β : ℝ} {loss : ℕ → ℝ}
    {a : ι → ℕ → D → ℂ} {Φ : ι → ℕ → D → ℝ}
    (hN : 1 ≤ N) (hU : IsOpen U) (hβ : 0 ≤ β)
    (ha : NativeBounds N U gain loss a) (hΦ : SupportedPhaseBounds N U β a Φ) :
    NativeBounds N U gain (fun m ↦ loss m + β * m)
      (fun l n x ↦ a l n x * PhysicalGraphBounds.character 1 (Φ l n x)) := by
  refine ⟨fun l n hn ↦ mode_contDiffOn hU 1 (ha.smooth l n hn) (hΦ.smooth l n hn), ?_⟩
  intro m
  obtain ⟨A, hA, p, haB⟩ := ha.bounds m
  obtain ⟨B, hB, q, hΦB⟩ := hΦ.bounds m
  refine ⟨(2 : ℝ) ^ m * A * ((m.factorial : ℝ) * B ^ m), by positivity, p + q * m, ?_⟩
  intro l n hn x hx j hj
  have hQ := ChartScales.Q_pos n
  have hS := PhysicalGraphBounds.S_ge_one (hN.trans hn)
  have hphase : 1 ≤ B * ChartScales.S n ^ q * ChartScales.Q n ^ (-β) := by
    have hQb : 1 ≤ ChartScales.Q n ^ (-β) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hQ
        (ChartScales.Q_le_one n) (neg_nonpos.mpr hβ)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hS)) hQb
  by_cases hs : x ∈ tsupport (a l n)
  · have hchar : SmoothNear (PhysicalGraphBounds.character 1 ∘ Φ l n) x := by
      obtain ⟨V, hV, hxV, hΦV⟩ := hΦ.smooth l n hn x hx hs
      exact .of_open hV ((PhysicalGraphBounds.character_smooth 1).comp_contDiffOn hΦV) hxV
    have hb := Core.norm_iteratedFDeriv_mul_le_of_bounds
      ((ha.smooth l n hn).contDiffAt (hU.mem_nhds hx)) hchar.contDiffAt
      (Core.natCast_le_infty j) hj (haB l n hn x hx)
      (character_positive_jet_bound (hΦ.smooth l n hn x hx hs) m hphase le_rfl
        (by norm_num : |(1 : ℝ)| ≤ 1) (hΦB l n hn x hx hs))
    apply hb.trans_eq
    simp only [one_pow, mul_one, mul_pow, ← pow_mul]
    rw [← Real.rpow_mul_natCast hQ.le (-β) m]
    have he : gain - (loss m + β * m) = (gain - loss m) + (-β) * m := by ring
    rw [he, Real.rpow_add hQ, pow_add]
    ring
  · rw [((mode_zero_germ (Φ l n) 1 hs).iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- A family of component vectors has native bounds when each component does. -/
theorem NativeBounds.pi {D ι κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fintype κ] {N : ℕ} {U : Set D} {gain : ℝ} {loss : ℕ → ℝ}
    {f : ι → ℕ → D → κ → ℝ} (hN : 1 ≤ N) (hU : IsOpen U)
    (hf : ∀ i, NativeBounds N U gain loss (fun l n x ↦ f l n x i)) :
    NativeBounds N U gain loss f := by
  classical
  refine ⟨fun l n hn ↦ contDiffOn_pi.mpr (fun i ↦ (hf i).smooth l n hn), ?_⟩
  intro m
  choose A hA p hb using fun i ↦ (hf i).bounds m
  refine ⟨∑ i, A i, Finset.sum_nonneg (fun i _ ↦ hA i), ∑ i, p i, ?_⟩
  intro l n hn x hx j hj
  have hS := PhysicalGraphBounds.S_ge_one (hN.trans hn)
  have hQ : 0 ≤ ChartScales.Q n ^ (gain - loss m) :=
    (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _).le
  have hSA : 0 ≤ ∑ i, A i := Finset.sum_nonneg (fun i _ ↦ hA i)
  apply finite_pi_iteratedFDeriv_norm_le
    ((contDiffOn_pi.mpr (fun i ↦ (hf i).smooth l n hn)).contDiffAt
      (hU.mem_nhds hx) |>.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) (by positivity)
  intro i
  exact (hb i l n hn x hx j hj).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ ↦ hA k) (Finset.mem_univ i)) hQ)
    (pow_le_pow_right₀ hS (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (p k)) (Finset.mem_univ i)))
    (pow_nonneg (zero_le_one.trans hS) _) (by positivity))

/-- Native bounds pull back along a continuous linear map of norm at most one (for
example the projection forgetting the angle), with the domain replaced by its
preimage. -/
theorem NativeBounds.pull_linear {D E F ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] {N : ℕ} {U : Set E} {gain : ℝ} {loss : ℕ → ℝ}
    {f : ι → ℕ → E → F} (hU : IsOpen U) (hf : NativeBounds N U gain loss f)
    (L : D →L[ℝ] E) (hL : ‖L‖ ≤ 1) :
    NativeBounds N (L ⁻¹' U) gain loss (fun l n ↦ f l n ∘ L) := by
  refine ⟨fun l n hn ↦ (hf.smooth l n hn).comp L.contDiff.contDiffOn (fun _ hx ↦ hx), ?_⟩
  intro m
  obtain ⟨A, hA, p, hb⟩ := hf.bounds m
  refine ⟨A, hA, p, ?_⟩
  intro l n hn x hx j hj
  have hQ := ChartScales.Q_pos n
  have hS : 0 ≤ ChartScales.S n := by unfold ChartScales.S; positivity
  obtain ⟨g, hg, he⟩ := (SmoothNear.of_open hU (hf.smooth l n hn) hx).exists_global_germ
  rw [((he.comp_tendsto L.continuous.continuousAt).iteratedFDeriv ℝ j).eq_of_nhds]
  apply PhysicalGraphBounds.jet_comp_linear_bound hg L hL x (by positivity) m _ j hj
  intro i hi
  rw [← (he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hb l n hn (L x) hx i hi

/-- The phase of harmonic `j` of a block at band `n`:
`j (ω_n φ_n(r, z) + k_n θ)` with slow frequency `ω_n` and angular frequency `k_n`. -/
noncomputable def fullPhase (b : CorrectionState.HarmonicBlock Point) (j : ℤ)
    (n : ℕ) (x : Cylinder) : ℝ :=
  (j : ℝ) * (b.frequency n * b.phase n x.1 + (b.angularFrequency n : ℝ) * x.2)

/-- The unit-frequency character of `j t` is the harmonic character `e^{i j t}`. -/
private theorem character_fullPhase (j : ℤ) (t : ℝ) :
    PhysicalGraphBounds.character 1 ((j : ℝ) * t) = HarmonicFields.character j t := by
  unfold PhysicalGraphBounds.character PhysicalGraphBounds.phaseFactor HarmonicFields.character
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_one, one_mul, Complex.ofReal_intCast]
  ring

/-- A harmonic block whose velocity harmonics are supported in `J` is the real part of the
finite sum of its modes `a_j e^{i fullPhase_j}` over `j ∈ J`. -/
private theorem block_expansion (b : CorrectionState.HarmonicBlock Point) (J : Finset ℤ)
    (n : ℕ) (i : Fin 3) (hs : (b.velocity n i).support ⊆ J) (x : Cylinder) :
    b.oscillation n x i = ∑ j ∈ J,
      ((b.velocity n i j x.1) * PhysicalGraphBounds.character 1 (fullPhase b j n x)).re := by
  unfold CorrectionState.HarmonicBlock.oscillation HarmonicFields.field
  rw [HarmonicFields.evaluate_over _ J hs, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [fullPhase, character_fullPhase]

/-- A harmonic block has native bounds with loss `β m` once its velocity coefficients have
native bounds and their phases satisfy `SupportedPhaseBounds`. The finite harmonic set
`J` only affects the constants. -/
theorem block_nativeBounds {ι : Type} {N : ℕ} {U : Set Cylinder} {gain β : ℝ}
    (hN : 1 ≤ N) (hU : IsOpen U) (hβ : 0 ≤ β)
    (b : ι → CorrectionState.HarmonicBlock Point) (J : Finset ℤ)
    (hs : ∀ l n, N ≤ n → ∀ i, ((b l).velocity n i).support ⊆ J)
    (ha : ∀ i j, j ∈ J → NativeBounds N U gain (fun _ ↦ 0)
      (fun l n (x : Cylinder) ↦ (b l).velocity n i j x.1))
    (hΦ : ∀ i j, j ∈ J → SupportedPhaseBounds N U β
      (fun l n (x : Cylinder) ↦ (b l).velocity n i j x.1) (fun l ↦ fullPhase (b l) j)) :
    NativeBounds N U gain (fun m ↦ β * m) (fun l ↦ (b l).oscillation) := by
  apply NativeBounds.pi hN hU
  intro i
  have hj : ∀ j ∈ J, NativeBounds N U gain (fun m ↦ β * m)
      (fun l n (x : Cylinder) ↦
        ((b l).velocity n i j x.1 * PhysicalGraphBounds.character 1
          (fullPhase (b l) j n x)).re) := by
    intro j hj
    simpa only [zero_add, Complex.reCLM_apply] using
      ((ha i j hj).mode hN hU hβ (hΦ i j hj)).map hU Complex.reCLM
  apply (NativeBounds.sum hN hU J _ hj).congr hU
  intro l n hn x _
  exact (block_expansion (b l) J n i (hs l n hn i) x).symm

/-! ## One physical residual, selected comparable bands, and the base patch -/

/-- The Navier–Stokes residual of `(u, p)` as a function of the space-time point. -/
noncomputable def residual (u : VelocityField) (p : PressureField) : SpaceTime → ℝ^3 :=
  fun w ↦ navierStokesResidual u p w.1 w.2

/-- The derivative loss of the physical residual at order `m`: the graph loss of the
residual degree plus the phase loss `β m`. -/
noncomputable def physicalLoss (h β : ℝ) (m : ℕ) : ℝ :=
  PhysicalMeanJetBounds.loss (residualDegree h) m + β * m

/-- Value identity on the polar charts: for every band `n ≥ N`, chart `j` and preterminal
point whose polar graph point lies in `U`, the physical field `R` equals the Cartesian
pull-back of the chart field `F n`. -/
def ChartIdentity (a h : ℝ) (N : ℕ) (gap : ℕ → ℕ) (U : Set Cylinder)
    (F : ℕ → Cylinder → Components) (R : SpaceTime → ℝ^3) : Prop :=
  ∀ n, N ≤ n → ∀ j w, w ∈ preterminal →
    PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a j →
    polarGraph a h j n (gap n) w ∈ U →
    R w = cartesianPull a h j n (gap n) (residualDegree h) (F n) w

/-- A chart identity holds as an identity of germs at each point of the annulus, so it
can be differentiated. -/
theorem ChartIdentity.germ {a b h : ℝ} {N : ℕ} {gap : ℕ → ℕ} {U : Set Cylinder}
    {F : ℕ → Cylinder → Components} {R : SpaceTime → ℝ^3}
    (ha : 0 < a) (hU : IsOpen U) (hreal : ChartIdentity a h N gap U F R)
    {n : ℕ} (hn : N ≤ n) (j : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ preterminal)
    (hann : PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b)
    (hj : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a j)
    (hx : polarGraph a h j n (gap n) w ∈ U) :
    R =ᶠ[𝓝 w] cartesianPull a h j n (gap n) (residualDegree h) (F n) := by
  have haxis := PhysicalGraphBounds.scaledRadial_ne_zero
    (PhysicalGraphBounds.annulus_axisFree ha hann)
  have hg : ContinuousAt (polarGraph a h j n (gap n)) w :=
    (polarLift_smooth ha j).continuous.continuousAt.comp
      (commonLift_smoothAt h n (gap n) haxis).continuousAt
  filter_upwards [preterminal_open.mem_nhds hw,
    (PhysicalGraphBounds.scaledRadial n).continuous.continuousAt
      ((PolarCharts.chartDomain_open a j).mem_nhds hj), hg (hU.mem_nhds hx)] with y hy hyj hyU
  exact hreal n hn j y hy hyj hyU

/-- Near the endpoint `(1, x)` from the past, the time variable satisfies `|t| ≤ 1`. -/
theorem eventually_time_small (x : ℝ^3) :
    ∀ᶠ w : SpaceTime in 𝓝[SpacetimeEndpoint.openPast 1] (1, x), |w.1| ≤ 1 := by
  filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds
    (by norm_num : (0 : ℝ) < (1, x).1)), self_mem_nhdsWithin] with w (hpos : 0 < w.1) hpast
  exact abs_le.2 ⟨by linarith, hpast.1.le⟩

/-! ## Primitive physical-state realization -/

/-- The scaled graph of band `n` with cover gap `d`, at native index
`nativeIndex h n - d`. -/
noncomputable def bandGraph (h : ℝ) (n d : ℕ) : PhysicalResidualBridge.ScaledGraph :=
  PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - d)

/-- On the chart domain, the polar graph splits as the mean graph in the meridian variables
and the chart angle. -/
theorem polarGraph_eq_meanGraph {a : ℝ} (ha : 0 < a) (h : ℝ) (j : PolarCharts.Index)
    (n d : ℕ) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a j) :
    polarGraph a h j n d w =
      (PhysicalMeanJetBounds.graph h n d w, ResidualPolarGraph.angle a j n w) := by
  apply Prod.ext
  · apply Prod.ext
    · change (PolarCharts.chart a j (PhysicalGraphBounds.liftXY (commonLift h n d w))).1 = _
      rw [PhysicalClassBounds.liftXY_commonLift]
      exact ResidualPolarGraph.chart_radius_eq_graph ha h j n d hw
    · rfl
  · change (PolarCharts.chart a j (PhysicalGraphBounds.liftXY (commonLift h n d w))).2 = _
    rw [PhysicalClassBounds.liftXY_commonLift]
    rfl

/-- Primitive properties of a correction state `(c, s)` and physical fields `(u, P)` on the
bands `n ≥ N`: smoothness of the base and increment components and pressures on `U`,
the base-pressure equation, the matching of the graph operators, smoothness of `u` and
`P` near each graph source point, and the germ identities expressing `u` and `P` through
the chart fields in the cylindrical frame. -/
structure StateRealization (h : ℝ) (N : ℕ) (gap : ℕ → ℕ) (U : Set Cylinder)
    (c : CorrectionState.Context Point) (s : CorrectionState.State Point)
    (p₀ : ℕ → Cylinder → ℝ) (u : VelocityField) (P : PressureField) : Prop where
  /-- The native cylindrical region is open. -/
  domain_open : IsOpen U
  /-- The cylindrical radius is nonzero on the native region. -/
  radius_ne : ∀ x ∈ U, x.1.1 ≠ 0
  /-- The chosen chart gap is at most the native chart index on every late band. -/
  gap_native : ∀ n, N ≤ n → gap n ≤ ChartScales.nativeIndex h n
  /-- The mean operators match the physical graph operators on every late band. -/
  matching : ∀ n, N ≤ n → PhysicalResidualTZ.MatchesAtTZ c.operators (bandGraph h n (gap n)) n
  /-- Every component of the base velocity is smooth on the native region. -/
  base_smooth : ∀ n, N ≤ n → ∀ i,
    ContDiffOn ℝ ∞ (fun x ↦ PhysicalResidualBridge.baseComponents c n x i) U
  /-- Every component of the velocity increment is smooth on the native region. -/
  increment_smooth : ∀ n, N ≤ n → ∀ i,
    ContDiffOn ℝ ∞ (fun x ↦ PhysicalResidualBridge.incrementComponents s n x i) U
  /-- The base pressure is smooth on the native region at every late band. -/
  base_pressure_smooth : ∀ n, N ≤ n → ContDiffOn ℝ ∞ (p₀ n) U
  /-- The total pressure increment is smooth on the native region at every late band. -/
  pressure_smooth : ∀ n, N ≤ n → ContDiffOn ℝ ∞ (s.totalPressureIncrement n) U
  /-- The graph residual of the base is the virtual divergence plus the base error. -/
  base_equation : ∀ n, N ≤ n → ∀ x ∈ U, ∀ i,
    PhysicalResidualBridge.graphResidual (ChartScales.Q n ^ h)
      PhysicalResidualBridge.ScaledGraph.radius
      (PhysicalResidualTZ.graphRadialTZ (bandGraph h n (gap n))) PhysicalResidualTZ.graphAngularTZ
      (PhysicalResidualTZ.graphAxialTZ (bandGraph h n (gap n)))
      (PhysicalResidualTZ.graphTemporalTZ (bandGraph h n (gap n)))
      (PhysicalResidualBridge.baseComponents c n) (p₀ n) x i =
        LiftedMeanResidual.virtualDivergence c n x i + s.errors.base n x i
  /-- The physical velocity is twice continuously differentiable at graph-source points. -/
  physical_velocity_smooth : ∀ n, N ≤ n → ∀ z ∈ preterminal,
    z ∈ PhysicalResidualTZ.graphSourceTZ (bandGraph h n (gap n)) U →
    ContDiffAt ℝ 2 u (z.1, CylindricalResidual.chart z.2)
  /-- The physical pressure is differentiable at graph-source points. -/
  physical_pressure_differentiable : ∀ n, N ≤ n → ∀ z ∈ preterminal,
    z ∈ PhysicalResidualTZ.graphSourceTZ (bandGraph h n (gap n)) U →
    DifferentiableAt ℝ P (z.1, CylindricalResidual.chart z.2)
  /-- Near graph-source points, the physical velocity equals the framed graph velocity. -/
  velocity_germ : ∀ n, N ≤ n → ∀ z ∈ preterminal,
    z ∈ PhysicalResidualTZ.graphSourceTZ (bandGraph h n (gap n)) U →
    (fun y : SpaceTime ↦ u (y.1, CylindricalResidual.chart y.2)) =ᶠ[𝓝 z]
      (fun y ↦ CylindricalResidual.frame (y.2 1)
        (PhysicalResidualTZ.velocityTZ (bandGraph h n (gap n))
          (fun x i ↦ PhysicalResidualBridge.baseComponents c n x i +
            PhysicalResidualBridge.incrementComponents s n x i) y))
  /-- Near graph-source points, the physical pressure pulls back to the graph pressure. -/
  pressure_germ : ∀ n, N ≤ n → ∀ z ∈ preterminal,
    z ∈ PhysicalResidualTZ.graphSourceTZ (bandGraph h n (gap n)) U →
    CylindricalResidual.pressurePullback P =ᶠ[𝓝 z]
      PhysicalResidualTZ.pressureTZ (bandGraph h n (gap n))
        (fun x ↦ p₀ n x + s.totalPressureIncrement n x)

/-- From a state realization, the physical residual `R(u, P)` equals the Cartesian pull-back
of the chart residual of the state on every polar chart. -/
theorem StateRealization.chartIdentity {a h : ℝ} {N : ℕ} {gap : ℕ → ℕ} {U : Set Cylinder}
    {c : CorrectionState.Context Point} {s : CorrectionState.State Point}
    {p₀ : ℕ → Cylinder → ℝ} {u : VelocityField} {P : PressureField}
    (ha : 0 < a) (r : StateRealization h N gap U c s p₀ u P) :
    ChartIdentity a h N gap U (LiftedMeanResidual.fullResidual c s) (residual u P) := by
  intro n hn j w hw hj hU
  let z := ResidualPolarGraph.cylindricalPoint a j n w
  have hztime : z ∈ preterminal := hw
  have hzcart : (z.1, CylindricalResidual.chart z.2) = w :=
    ResidualPolarGraph.spacetimeChart_cylindricalPoint ha j n hj
  have hzangle : z.2 1 = ResidualPolarGraph.angle a j n w :=
    ResidualPolarGraph.cylindricalPoint_angle a j n w
  have hzgraph : PhysicalResidualTZ.graphMapTZ (bandGraph h n (gap n)) z =
      polarGraph a h j n (gap n) w := by
    rw [polarGraph_eq_meanGraph ha h j n (gap n) hj]
    exact ResidualPolarGraph.graphMapTZ_cylindricalPoint ha h j n (gap n) (r.gap_native n hn) hj
  have hzU : z ∈ PhysicalResidualTZ.graphSourceTZ (bandGraph h n (gap n)) U :=
    ⟨ResidualPolarGraph.cylindricalPoint_radius_pos ha j n hj, hzgraph.symm ▸ hU⟩
  have he : ∀ i, LiftedMeanResidual.fullResidual c s n (polarGraph a h j n (gap n) w) i =
      ChartScales.Q n ^ residualDegree h *
        CylindricalResidual.frame (-ResidualPolarGraph.angle a j n w) (residual u P w) i := by
    intro i
    have hi := PhysicalResidualTZ.context_fullResidual_physicalTZ (ChartScales.Q_pos n) h
      (ChartScales.nativeIndex h n - gap n) n c s (r.matching n hn) r.domain_open r.radius_ne
      (r.base_smooth n hn) (r.increment_smooth n hn) (r.base_pressure_smooth n hn)
      (r.pressure_smooth n hn) hzU (r.base_equation n hn _ hzU.2)
        (r.physical_velocity_smooth n hn z hztime hzU)
      (r.physical_pressure_differentiable n hn z hztime hzU)
      (r.velocity_germ n hn z hztime hzU) (r.pressure_germ n hn z hztime hzU) i
    change LiftedMeanResidual.fullResidual c s n
      (PhysicalResidualTZ.graphMapTZ (bandGraph h n (gap n)) z) i =
      ChartScales.Q n ^ residualDegree h *
        CylindricalResidual.frame (-(z.2 1))
          (residual u P (z.1, CylindricalResidual.chart z.2)) i at hi
    rw [hzgraph, hzangle, hzcart] at hi
    exact hi
  exact physical_vector_of_components (ChartScales.Q_pos n) h _ _ _ he

/-! ## Weighted invariant and finite-stage consumers -/

/-- The uniform harmonic velocity invariant, together with the flat geometry, the weight
bound, the band parameters and polynomial growth of the slow scale, gives the local
source bounds of each velocity harmonic `j ≠ 0`. -/
theorem coefficient_source_of_uniformVelocity {ι : Type} {s : StripData Point}
    {h α : ℝ} {P : ι → ℕ → Point → ℝ}
    {b : ι → CorrectionState.HarmonicBlock Point}
    (hb : UniformHarmonicInteraction.UniformVelocity s P α b)
    (hflat : ∃ cL cR L : ℝ, ∃ ρ : Point → ℝ, PhysicalClassBounds.FlatGeometry s cL cR L ρ)
    (hw : ∃ c : ℝ, 0 < c ∧ ∀ l n x, x ∈ s.domain → Real.sqrt (s.zeta x) * P l n x ≤ s.zeta x ^ c)
    (he : ∀ n, s.epsilon n = ChartScales.epsilon h n)
    (hslow : ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ, ∀ n, 4 ≤ n → s.slow n ≤ C * ChartScales.S n ^ p)
    (i : Fin 3) (j : ℤ) (hj : j ≠ 0) :
    LocalSourceBounds s h α (fun l n x ↦ Real.sqrt (s.zeta x) * P l n x)
      (fun l n x ↦ (b l).velocity n i j x) :=
  ⟨hb i j hj, hflat, hw, he, hslow⟩

/-- The total excluded error (base, Gaussian and alias errors) has native bounds when each
of the three parts does. -/
theorem excluded_nativeBounds {N : ℕ} {U : Set Cylinder} {gain : ℝ} {loss : ℕ → ℝ}
    (hN : 1 ≤ N) (hU : IsOpen U) (e : CorrectionState.ExcludedErrors Point)
    (hb : NativeBounds N U gain loss (fun (_ : Unit) ↦ e.base))
    (hg : NativeBounds N U gain loss (fun (_ : Unit) ↦ e.gaussian))
    (ha : NativeBounds N U gain loss (fun (_ : Unit) ↦ e.aliasError)) :
    NativeBounds N U gain loss (fun (_ : Unit) ↦ e.total) :=
  (hb.add hN hU hg).add hN hU ha

end NavierStokes.PhysicalResidualJetBounds

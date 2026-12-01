/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Moments.Repair

/-!
# Section 8: compactly supported mean corrections

Section 8 of the paper corrects the angular mean of the residual left by the waves of Section 7.
That mean contains quadratic wave products and may depend on the auxiliary torus, though not on
the angle (Proposition 8.1). §8.2 and §8.3 build a compact radial primitive and from it the
pressure and a divergence-free axial increment (Lemma 8.2, Proposition 8.3); §8.4 finds the three
integral defects `P`, `J_θ`, `J_z` and the covariance targets (Proposition 8.4, Corollary 8.5);
§8.5 inverts the fast time derivative on the part of zero torus average (Lemma 8.6); §8.6 cancels
the defects with a five-row linear map and recomputes them (Lemmas 8.7 and 8.8); and §8.7 fixes
the order of recomputation and checks agreement between charts. Proposition 9.5 builds stage zero
with the temporal update (8.20) and the five-row correction (8.25), and each cycle of
Proposition 9.6 corrects the averaged tangential residual through the targets of Corollary 8.5
and the signed amplitudes (7.31), then applies the same two updates, reconstructing the pressure
by (8.12) after each correction.

## How it works

We split the mean into its average over the auxiliary torus and a part of zero average, and
invert each with its own operator. The radial inverse integrates the source in the radius
from the axis, following on the torus the path of the radial phase, and subtracts a fixed cutoff
times the full integral; the primitive then has compact support and leaves a remainder where the
cutoff varies. When the source has zero weighted radial moment, the torus average of that
remainder vanishes and the rest is smaller than any power of `ε`, because the path winds along an
irrational direction of the torus and the fast phase can be integrated by parts as often as we
like. A fixed bump times the radial integral of the source absorbs the one obstruction of the
pressure, and the same primitive gives an azimuthal vector potential whose curl is an exactly
divergence-free increment with the prescribed axial average. Integrating the tangential equations
against `R²` and `R` removes the radial divergences, and the two velocity moments, kept at zero,
remove the time derivative and the axial viscous term; what survives is `ε ∂_Z` of the two flux
defects and of the pressure defect, and up to bumps carrying these the averaged tangential
residuals are radial divergences of supported stresses. The part of zero torus average we remove
by Fourier inversion of the fast time derivative, at the cost of a fixed number of derivatives.
The hard part is the three defects. On the mean patch the background is an exact power law, so
the three defect rows and the two velocity moments become moments of bumps against distinct
powers of the radius; three angular and two axial bumps solve these five equations, and
recomputing the defects leaves only terms that gain a fixed power of `ε`.

## Main definitions

* `Debt`: the three defects in the order `(P, J_θ, J_z)`.
* `cellLower`, `cellUpper`: the ends of the separated cells in `(a, b)` that carry the bumps.
* `angularPowers`, `axialPowers`: the powers `2, -2 - 2λ, -2λ` of the angular rows and
  `1, 1 - 2λ` of the axial rows.
* `deltaV`, `gamma`: the increments `Δv` and `γ_d`, smooth and supported in `(a, b)`.
* `background`: the angular background `V = C R^{-1-2λ}` of (8.24).
* `FiveRows`: the five equations (8.25) for a general background `(V, G)`.
* `deltaVLinearMap`, `gammaLinearMap`: the increments as linear maps of the debt.

## Main results

§8.1, the mean equations:

* `LiftedMeanResidual.MeanHypotheses.avg_nonlinearField`: Proposition 8.1, the angular mean of
  the nonlinear residual is the conservative mean expression of (8.3), with the averaged flux
  `LiftedMeanResidual.stateFlux`.
* `LocalResidualGrouping.stateGoodResidual_angularAverage`: on a valid chart, the angular mean of
  the good residual is the mean coefficient minus the axisymmetric alias.

§8.2 and §8.3, the compact primitive, the pressure and the axial increment:

* `TransportPrimitive.transport_compactIntegral`: the transport derivative of `I_c g = I g - χ J g`
  of (8.4) is `g - χ' J g`, which is (8.7) for `g = R^e f`; it is proved in
  `NavierStokes.Profiles.Radial.Primitives.Transport`.
* `GaugeAliasDecay.meanClass_compactAlias_superflat`: for a source of zero pressure mass, the
  cutoff remainder of the moving gauge lies in every mean class, the flatness (8.8).
* `PressureStream.meanPressure_radial_residual_global`,
  `PressureStream.meanPressure_bar_hasDerivAt`: (8.13), `D_r p_m - g_r` is `-ρ P` minus the
  cutoff remainder, and `∂_R ⟨p_m⟩_Y = ⟨g_r⟩_Y - ρ P`.
* `PressureStream.stream_divergence_zero`, `PressureStream.streamGamma_bar_eq_desired`: (8.14),
  the increment of the potential is divergence-free, and the torus average of its axial component
  is `⟨γ_d⟩_Y` when `∫ R ⟨γ_d⟩_Y dR = 0`.

§8.4, the integrated equations and the covariance targets:

* `GaugeMomentBalances.state_angular_moment`,
  `GaugeMomentBalances.reconstructed_state_axial_moment`: Proposition 8.4, the identities (8.16)
  for a state, the axial one with the pressure reconstructed in the moving gauge.
* `StateMomentBalances.integrated_angular_along`, `StateMomentBalances.integrated_axial_along`:
  the swirl row integrated against `R²` and the axial row against `R`.
* `LocalSignedRequest.requestedStress` (in `NavierStokes.Waves.Signed.Request`): the covariance
  targets `H_θ`, `H_z` of (8.18), the compact primitives with weights 2 and 1 of the averaged
  angular and axial residuals (`SignedStressPrimitive.physicalBarSigma`).

§8.5, the fast time inverse:

* `TemporalMeanUpdate.temporalInverse_solves`: Lemma 8.6, the Fourier inverse `N⁻¹` of the fast
  time derivative solves `N u = f` for smooth periodic `f` of zero torus average.
* `TemporalMeanUpdate.desiredIncrement_zeroMean`: the increments of (8.20) have zero torus
  average.
* `TemporalMeanUpdate.absoluteInverse_coverMap`: the second relation of (8.23), pulling a
  zero-mean source back by `coverMap n` divides its inverse by `T_g^n`.

§8.6, the five-row correction:

* `five_rows`: Lemma 8.7 on the normalized patch: for `λ > 0`, `C ≠ 0` and `0 < a < b`, the
  increments `deltaV` and `gamma` solve the five equations (8.25) on the background (8.24).
* `angular_moments`, `axial_moments`: the increments have the prescribed normalized moments.
* `deltaV_joint_contDiffOn`, `gamma_joint_contDiffOn`: for a smooth nonvanishing amplitude `C`
  and a smooth debt, the increments are jointly smooth in the parameters and the radius.
* `MeanRankUpdate.physical_five_rows`: the five equations in physical units, for a length scale
  `ℓ` and a velocity scale `U`.
* `MeanRankUpdate.meanClass_chartAngular_chartAxial`: the bound of Lemma 8.7, targets in `S_α`
  give increments in `M_α` in every finite jet, uniformly in the band.
* `LocalRankDefect.defects_after_solved_rows_on`,
  `LocalRankDefect.RankGeometry.debt_eq_remainders`: Lemma 8.8, once the rows cancel the old
  defects, the new defects are the remainders of (8.27).

§8.7, recomputation and charts:

* `MeanChartCompatibility.stateDebt_eq_sourceDebt`: the debt of a state is the debt of its radial
  source and axial fluxes, as in steps (2) and (4) of the recomputation order.
* `MeanChartCompatibility.meanPressure_coverPull`, `MeanChartCompatibility.streamPotential_pull`,
  `MeanChartCompatibility.temporalInverse_centered_coverPull`: the pressure, the stream potential
  and the temporal inverse commute with chart changes up to explicit factors (`1/l` in the
  amplitude for the first two, `T_g^{-k}` for the third), which gives agreement on overlaps.
* `GaugeStateCoherence.reconstructState_on`, `GaugeStateCoherence.similarityGaugeOn`: the same for
  the moving-gauge pressure between two bands.

## Layout

* `NavierStokes.Mean.Local`: Proposition 8.1 on the lifted strip and on a valid chart, coefficient
  bounds on small sets, and Lemma 8.8 on the open slow domain.
* `NavierStokes.Mean.Pressure`: Proposition 8.3, (8.12) to (8.14).
* `NavierStokes.Mean.Gauge`: the moving gauge and a radial gauge for the base potential
  (`Potential`); the balances (8.16), the debt changes of the wave and temporal stages, the mass
  preservation of the temporal stage, the mean gain of the signed wave update and chart
  naturality (`Balance`); bounds for its cutoff remainders (`Bounds`).
* `NavierStokes.Mean.Moments`: the compactly supported stress primitives of Lemma 8.2 for the
  tangential stresses of Corollary 8.5, the integrated swirl and axial rows behind
  Proposition 8.4, and moments on the moving profile strip.
* `NavierStokes.Mean.Updates`: the balances integrated against `R²` and `R`, the temporal update
  (8.20) with the covering relation (8.23), and the five-row map scaled to the physical charts.
* `NavierStokes.Mean.Bounds`: the change of the integrated mean equations under an increment, and
  slow moments of the classes of §6.4.
* `NavierStokes.Mean.Physical`: the mean operators fiberwise on an open slow domain, and their
  Cartesian jet bounds.
* `NavierStokes.Mean.Stage`: the chart compatibility of §8.7, the regularity of the stages and of
  the covariances, weighted bounds for the signed cross defect, and the signed request on a
  common torus.

## Implementation notes

Step 1 of the proof of Lemma 8.7 makes the invertibility explicit with geometrically scaled
copies of one bump, whose moment matrices reduce to Vandermonde matrices. We use the general
Lemma A.1 instead. `deltaV` and `gamma` are `LocalizedMomentRepair.repair` on the separated cells
`(cellLower j, cellUpper j)` of `(a, b)`, and both blocks are invertible by
`PowerMomentMatrix.bumpMomentMatrix_det_ne_zero`, which holds for any distinct real exponents and
continuous nonnegative nonzero bumps on separated positive intervals.

`PressureStream` proves Proposition 8.3 on a fixed radial window. The stages use the moving gauge of
`NavierStokes.Mean.Gauge` instead, whose window and bump scale with `√q` on each slow fiber, as
`ρ_phys` of §8.3 does. The covariance targets subtract bumps weighted by the measured moments of the
averaged residuals, which (8.16) identifies with `ε ∂_Z J_θ` and `ε ∂_Z (J_z + c_ρ P)`. The flatness
(8.8) is proved by integration by parts on the torus with a factor `|M|⁻¹` for every six
derivatives, where the bound (8.10) of the paper spends `p + 3` derivatives on `L^{-p}`; either
count gives every order. The moving-strip bounds of the rank increment in the correction cycle are
in `NavierStokes.Iteration.Cycle.Rank.StateBounds`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections 8.1 to 8.7: Propositions 8.1, 8.3 and 8.4, Lemmas 8.2 and 8.6 to 8.8 and Corollary 8.5,
  with Steps 1 and 2 of the proof of Lemma 8.7 for the five equations (8.25) on the patch (8.24);
  Lemma A.1.
-/

public section

noncomputable section

open scoped BigOperators ContDiff
open Set Function MeasureTheory

namespace NavierStokes.FiveRowRank

/-- The three debts, in the order `(P, Jθ, Jz)`. -/
abbrev Debt := Fin 3 → ℝ

/-- A positive mesh with unused gaps between the correction intervals. -/
@[expose] def cellStep (a b : ℝ) (n : ℕ) : ℝ := (b - a) / (2 * (n : ℝ) + 1)

/-- The left end `a + (2j + 1) h` of the `j`-th correction interval, with `h` the cell step. -/
@[expose] def cellLower {n : ℕ} (a b : ℝ) (j : Fin n) : ℝ :=
  a + (2 * (j.val : ℝ) + 1) * cellStep a b n

/-- The right end `a + (2j + 2) h` of the `j`-th correction interval. -/
@[expose] def cellUpper {n : ℕ} (a b : ℝ) (j : Fin n) : ℝ :=
  a + (2 * (j.val : ℝ) + 2) * cellStep a b n

/-- The cell step is positive when `a < b`. -/
private theorem cellStep_pos (a b : ℝ) (hab : a < b) (n : ℕ) : 0 < cellStep a b n := by cas

/-- Every correction interval starts to the right of `a`. -/
theorem cellLower_gt {n : ℕ} (a b : ℝ) (hab : a < b) (j : Fin n) :
    a < cellLower a b j := by
  have hd := cellStep_pos a b hab n
  unfold cellLower
  nlinarith

/-- Every correction interval is nonempty. -/
theorem cell_lower_lt_upper {n : ℕ} (a b : ℝ) (hab : a < b) (j : Fin n) :
    cellLower a b j < cellUpper a b j := by
  have hd := cellStep_pos a b hab n
  unfold cellLower cellUpper
  nlinarith

/-- Every correction interval ends to the left of `b`. -/
theorem cellUpper_lt {n : ℕ} (a b : ℝ) (hab : a < b) (j : Fin n) :
    cellUpper a b j < b := by
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hd := cellStep_pos a b hab n
  have hm : (2 * (n : ℝ) + 1) * cellStep a b n = b - a := by cas
  unfold cellUpper
  nlinarith

/-- Correction intervals with increasing index are separated. -/
theorem cell_separated {n : ℕ} (a b : ℝ) (hab : a < b)
    (i j : Fin n) (hij : i < j) : cellUpper a b i ≤ cellLower a b j := by
  have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  have hd := cellStep_pos a b hab n
  unfold cellUpper cellLower
  nlinarith

/-- For `0 < a`, every correction interval lies in the positive half-line. -/
theorem cell_positive {n : ℕ} (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (j : Fin n) : 0 < cellLower a b j :=
  ha.trans (cellLower_gt a b hab j)

/-- All correction intervals lie in `(a, b)`. -/
theorem cell_union_subset {n : ℕ} (a b : ℝ) (hab : a < b) :
    (⋃ j : Fin n, Ioo (cellLower a b j) (cellUpper a b j)) ⊆ Ioo a b := by
  intro R hR
  obtain ⟨j, hj⟩ := mem_iUnion.mp hR
  exact ⟨(cellLower_gt a b hab j).trans hj.1, hj.2.trans (cellUpper_lt a b hab j)⟩

/-- The three radial powers `2`, `-2 - 2λ`, `-2λ` of the angular rows. -/
@[expose] def angularPowers (lam : ℝ) : Fin 3 → ℝ := ![2, -2 - 2 * lam, -2 * lam]
/-- The two radial powers `1`, `1 - 2λ` of the axial rows. -/
@[expose] def axialPowers (lam : ℝ) : Fin 2 → ℝ := ![1, 1 - 2 * lam]

/-- For `λ > 0`, the three angular powers are distinct. -/
theorem angularPowers_injective (lam : ℝ) (hlam : 0 < lam) : Injective (angularPowers lam) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [angularPowers] <;> linarith

/-- For `λ > 0`, the two axial powers are distinct. -/
theorem axialPowers_injective (lam : ℝ) (hlam : 0 < lam) : Injective (axialPowers lam) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [axialPowers]
  linarith

/-- Normalized angular moments, including the signs of the pressure and axial rows. -/
def angularDebt (C : ℝ) (d : Debt) : Fin 3 → ℝ := ![0, -(d 0) / (2 * C), d 2 / C]

/-- Normalized axial moments. -/
def axialDebt (C : ℝ) (d : Debt) : Fin 2 → ℝ := ![0, -(d 1) / C]

/-- The angular increment `∆v_m`, constructed from three separated smooth bumps. -/
@[expose] def deltaV (lam C a b : ℝ) (d : Debt) : ℝ → ℝ :=
  LocalizedMomentRepair.repair (angularPowers lam) (cellLower a b) (cellUpper a b)
    (angularDebt C d)

/-- The desired axial increment `γ_d`, constructed from two separated smooth bumps. -/
@[expose] def gamma (lam C a b : ℝ) (d : Debt) : ℝ → ℝ :=
  LocalizedMomentRepair.repair (axialPowers lam) (cellLower a b) (cellUpper a b)
    (axialDebt C d)

/-- The unaltered power-law angular mean on the repair patch. -/
def background (lam C R : ℝ) : ℝ := C * R ^ (-1 - 2 * lam)

/-- The axial increment is smooth. -/
theorem gamma_contDiff (lam C a b : ℝ) (d : Debt) : ContDiff ℝ ∞ (gamma lam C a b d) :=
  LocalizedMomentRepair.repair_contDiff _ _ _ _

/-- The angular increment is supported in `(a, b)`. -/
theorem deltaV_tsupport_subset (lam C a b : ℝ) (d : Debt) (hab : a < b) :
    tsupport (deltaV lam C a b d) ⊆ Ioo a b :=
  (LocalizedMomentRepair.repair_tsupport_subset_open _ _ _ _
    (cell_lower_lt_upper a b hab)).trans (cell_union_subset a b hab)

/-- The axial increment is supported in `(a, b)`. -/
theorem gamma_tsupport_subset (lam C a b : ℝ) (d : Debt) (hab : a < b) :
    tsupport (gamma lam C a b d) ⊆ Ioo a b :=
  (LocalizedMomentRepair.repair_tsupport_subset_open _ _ _ _
    (cell_lower_lt_upper a b hab)).trans (cell_union_subset a b hab)

/-- The angular increment vanishes outside `(a, b)`. -/
private theorem deltaV_eq_zero_of_notMem (lam C a b : ℝ) (d : Debt) (hab : a < b)
    {R : ℝ} (hR : R ∉ Ioo a b) : deltaV lam C a b d R = 0 := by
  by_contra hn
  exact hR (deltaV_tsupport_subset lam C a b d hab (subset_closure hn))

/-- The axial increment vanishes outside `(a, b)`. -/
private theorem gamma_eq_zero_of_notMem (lam C a b : ℝ) (d : Debt) (hab : a < b)
    {R : ℝ} (hR : R ∉ Ioo a b) : gamma lam C a b d R = 0 := by
  by_contra hn
  exact hR (gamma_tsupport_subset lam C a b d hab (subset_closure hn))

/-- The angular increment has the prescribed normalized angular moments. -/
private theorem angular_moments (lam C a b : ℝ) (d : Debt) (hlam : 0 < lam)
    (ha : 0 < a) (hab : a < b) (i : Fin 3) :
    (∫ R, R ^ angularPowers lam i * deltaV lam C a b d R) = angularDebt C d i :=
  LocalizedMomentRepair.repair_exact _ _ _ _ (angularPowers_injective lam hlam)
    (cell_positive a b ha hab) (cell_lower_lt_upper a b hab) (cell_separated a b hab) i

/-- The axial increment has the prescribed normalized axial moments. -/
private theorem axial_moments (lam C a b : ℝ) (d : Debt) (hlam : 0 < lam)
    (ha : 0 < a) (hab : a < b) (i : Fin 2) :
    (∫ R, R ^ axialPowers lam i * gamma lam C a b d R) = axialDebt C d i :=
  LocalizedMomentRepair.repair_exact _ _ _ _ (axialPowers_injective lam hlam)
    (cell_positive a b ha hab) (cell_lower_lt_upper a b hab) (cell_separated a b hab) i

/-- On the power-law patch, the pressure weight `2V/R` is `2C R^{-2-2λ}`. -/
theorem pressure_weight (lam C R : ℝ) (hR : 0 < R) :
    2 * background lam C R / R = (2 * C) * R ^ (-2 - 2 * lam) := by
  have hp : R ^ (-2 - 2 * lam) = R ^ (-1 - 2 * lam) / R := by cas
  rw [hp, background]
  ring

/-- On the power-law patch, the angular weight `R² V` is `C R^{1-2λ}`. -/
theorem angular_weight (lam C R : ℝ) (hR : 0 < R) :
    R ^ (2 : ℕ) * background lam C R = C * R ^ (1 - 2 * lam) := by
  have hp : R ^ (1 - 2 * lam) = R ^ (2 : ℕ) * R ^ (-1 - 2 * lam) := by cas
  rw [hp, background]
  ring

/-- On the power-law patch, the axial weight `-R V` is `-C R^{-2λ}`. -/
theorem axial_weight (lam C R : ℝ) (hR : 0 < R) :
    -(R * background lam C R) = (-C) * R ^ (-2 * lam) := by
  have hp : R ^ (-2 * lam) = R * R ^ (-1 - 2 * lam) := by cas
  rw [hp, background]
  ring

/-- A weight equal to `k R^p` for `R > 0` factors out of the integral against a field that
vanishes outside `(a, b)`, `0 < a`. -/
private theorem integral_weight_mul {a b k p : ℝ} (ha : 0 < a) {w f : ℝ → ℝ}
    (hw : ∀ R, 0 < R → w R = k * R ^ p) (hf : ∀ R, R ∉ Ioo a b → f R = 0) :
    ∫ R, w R * f R = k * ∫ R, R ^ p * f R := by
  rw [← integral_const_mul]
  congr 1
  funext R
  by_cases hR : 0 < R
  · rw [hw R hR, mul_assoc]
  · simp only [hf R fun h ↦ hR (ha.trans h.1), mul_zero]

/-- The five equations (8.25) of Lemma 8.7 for increments `dv = Δv`, `ga = γ_d` on a background
`(V, G)`, with targets `d = (P, J_θ, J_z)`. -/
@[expose] def FiveRows (V G : ℝ → ℝ) (d : Debt) (dv ga : ℝ → ℝ) : Prop :=
  (∫ R, R ^ (2 : ℕ) * dv R) = 0 ∧
  (∫ R, R * ga R) = 0 ∧
  (∫ R, (2 * V R / R) * dv R) = -(d 0) ∧
  (∫ R, R ^ (2 : ℕ) * (G R * dv R + V R * ga R)) = -(d 1) ∧
  (∫ R, 2 * R * G R * ga R - R * V R * dv R) = -(d 2)

/-- Lemma 8.7 on the normalized patch: for `λ > 0`, `C ≠ 0` and `0 < a < b`, the increments
`deltaV` and `gamma` solve the five equations (8.25) on the background `V = C R^{-1-2λ}`, `G = 0`
of (8.24). The angular increment carries `P` and `J_z`, the axial increment carries `J_θ`. -/
theorem five_rows (lam C a b : ℝ) (d : Debt) (hlam : 0 < lam) (hC : C ≠ 0)
    (ha : 0 < a) (hab : a < b) :
    FiveRows (background lam C) (fun _ ↦ 0) d
      (deltaV lam C a b d) (gamma lam C a b d) := by
  have hv : ∀ R, R ∉ Ioo a b → deltaV lam C a b d R = 0 := fun _ ↦
    deltaV_eq_zero_of_notMem lam C a b d hab
  have hg : ∀ R, R ∉ Ioo a b → gamma lam C a b d R = 0 := fun _ ↦
    gamma_eq_zero_of_notMem lam C a b d hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [angularPowers, angularDebt, Real.rpow_natCast] using
      angular_moments lam C a b d hlam ha hab 0
  · simpa [axialPowers, axialDebt] using axial_moments lam C a b d hlam ha hab 0
  · have hm : (∫ R, R ^ (-2 - 2 * lam) * deltaV lam C a b d R) = -(d 0) / (2 * C) := by
      simpa [angularPowers, angularDebt] using angular_moments lam C a b d hlam ha hab 1
    rw [integral_weight_mul ha (pressure_weight lam C) hv, hm]
    field_simp
  · have hm : (∫ R, R ^ (1 - 2 * lam) * gamma lam C a b d R) = -(d 1) / C := by
      simpa [axialPowers, axialDebt] using axial_moments lam C a b d hlam ha hab 1
    simp only [zero_mul, zero_add, ← mul_assoc]
    rw [integral_weight_mul ha (angular_weight lam C) hg, hm]
    field_simp
  · have hm : (∫ R, R ^ (-2 * lam) * deltaV lam C a b d R) = d 2 / C :=
      angular_moments lam C a b d hlam ha hab 2
    simp only [mul_zero, zero_mul, zero_sub, ← neg_mul]
    rw [integral_weight_mul ha (w := fun R ↦ -R * background lam C R)
      (fun R hR ↦ by rw [neg_mul]; exact axial_weight lam C R hR) hv, hm]
    field_simp

/-- A continuous function supported in `(a, b)` with `0 < a` stays integrable after
multiplication by any real power `R^p`. -/
theorem integrable_power_mul_of_patch (p a b : ℝ) (f : ℝ → ℝ) (ha : 0 < a)
    (hf : Continuous f) (hs : support f ⊆ Ioo a b) :
    Integrable (fun R ↦ R ^ p * f R) := by
  have hprod : support (fun R ↦ R ^ p * f R) ⊆ Icc a b := by
    intro R hR
    have hne : f R ≠ 0 := by intro hz; exact hR (by simp [hz])
    exact Ioo_subset_Icc_self (hs hne)
  apply (integrableOn_iff_integrable_of_support_subset hprod).mp
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.mul _ hf.continuousOn
  apply continuousOn_id.rpow_const
  intro R hR
  exact Or.inl (ne_of_gt (lt_of_lt_of_le ha hR.1))

section Linearity

/-- The normalized angular moments as a linear map in the debt. -/
@[expose] def angularDebtLinearMap (C : ℝ) : Debt →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := angularDebt C
  map_add' d e := by ext i; fin_cases i <;> simp [angularDebt, Pi.add_apply] <;> ring
  map_smul' r d := by ext i; fin_cases i <;> simp [angularDebt, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The normalized axial moments as a linear map in the debt. -/
@[expose] def axialDebtLinearMap (C : ℝ) : Debt →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := axialDebt C
  map_add' d e := by ext i; fin_cases i <;> simp [axialDebt, Pi.add_apply]; ring
  map_smul' r d := by ext i; fin_cases i <;> simp [axialDebt, Pi.smul_apply, smul_eq_mul]; ring

/-- The concrete angular correction as a linear map in `(P,Jθ,Jz)`. -/
@[expose] def deltaVLinearMap (lam C a b : ℝ) : Debt →ₗ[ℝ] (ℝ → ℝ) :=
  (LocalizedMomentRepair.repairLinearMap (angularPowers lam) (cellLower a b) (cellUpper a b)).comp
    (angularDebtLinearMap C)

/-- The concrete axial correction as a linear map in `(P,Jθ,Jz)`. -/
@[expose] def gammaLinearMap (lam C a b : ℝ) : Debt →ₗ[ℝ] (ℝ → ℝ) :=
  (LocalizedMomentRepair.repairLinearMap (axialPowers lam) (cellLower a b) (cellUpper a b)).comp
    (axialDebtLinearMap C)

/-- The linear angular correction evaluates to the angular increment. -/
@[simp] theorem deltaVLinearMap_apply (lam C a b : ℝ) (d : Debt) :
    deltaVLinearMap lam C a b d = deltaV lam C a b d := by rfl

/-- The linear axial correction evaluates to the axial increment. -/
@[simp] theorem gammaLinearMap_apply (lam C a b : ℝ) (d : Debt) :
    gammaLinearMap lam C a b d = gamma lam C a b d := by rfl

end Linearity

section SmoothParameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth debts give joint smoothness of a fixed localized repair in the
parameter and spatial variables. This uses the finite coordinate family. -/
theorem repair_joint_contDiffOn {n : ℕ} (a l u : Fin n → ℝ) {S : Set E}
    {d : E → Fin n → ℝ} (hd : ContDiffOn ℝ ∞ d S) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ LocalizedMomentRepair.repair a l u (d z.1) z.2)
      (S ×ˢ univ) := by
  have hfun : (fun z : E × ℝ ↦ LocalizedMomentRepair.repair a l u (d z.1) z.2) =
      (fun z : E × ℝ ↦ ∑ j, d z.1 j *
        LocalizedMomentRepair.repair a l u (Pi.single j 1) z.2) := by
    funext z
    exact congrFun (LocalizedMomentRepair.repair_eq_sum_coordinate a l u (d z.1)) z.2
  rw [hfun]
  apply ContDiffOn.sum
  intro j _
  exact ((contDiffOn_pi.mp hd j).comp contDiffOn_fst (fun _ ↦ And.left)).mul
    ((LocalizedMomentRepair.repair_contDiff a l u (Pi.single j 1)).comp contDiff_snd).contDiffOn

/-- Joint smoothness in every auxiliary parameter and the radial coordinate,
for any smooth nonvanishing amplitude and smooth debt vector. -/
theorem deltaV_joint_contDiffOn (lam a b : ℝ) {S : Set E} {C : E → ℝ} {d : E → Debt}
    (hC : ContDiffOn ℝ ∞ C S) (hd : ContDiffOn ℝ ∞ d S)
    (hCn : ∀ p ∈ S, C p ≠ 0) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ deltaV lam (C z.1) a b (d z.1) z.2)
      (S ×ˢ univ) := by
  refine repair_joint_contDiffOn (n := 3) (angularPowers lam) (cellLower a b) (cellUpper a b)
    (d := fun p ↦ angularDebt (C p) (d p)) ?_
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (fun p ↦ -(d p 0) / (2 * C p)) S
    exact (contDiffOn_pi.mp hd 0).neg.div (contDiffOn_const.mul hC)
      (fun p hp ↦ mul_ne_zero (by norm_num) (hCn p hp))
  · change ContDiffOn ℝ ∞ (fun p ↦ d p 2 / C p) S
    exact (contDiffOn_pi.mp hd 2).div hC hCn

/-- The axial increment is jointly smooth in the parameters and the radius. -/
theorem gamma_joint_contDiffOn (lam a b : ℝ) {S : Set E} {C : E → ℝ} {d : E → Debt}
    (hC : ContDiffOn ℝ ∞ C S) (hd : ContDiffOn ℝ ∞ d S)
    (hCn : ∀ p ∈ S, C p ≠ 0) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ gamma lam (C z.1) a b (d z.1) z.2)
      (S ×ˢ univ) := by
  refine repair_joint_contDiffOn (n := 2) (axialPowers lam) (cellLower a b) (cellUpper a b)
    (d := fun p ↦ axialDebt (C p) (d p)) ?_
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (fun p ↦ -(d p 1) / C p) S
    exact (contDiffOn_pi.mp hd 1).neg.div hC hCn

end SmoothParameters

end NavierStokes.FiveRowRank

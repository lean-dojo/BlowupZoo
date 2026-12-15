/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Observed
public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.Nominal
public import EulerBlowup.Boundary.Stability.ResidualJets
public import EulerBlowup.Boundary.Stability.OnePointBounds
public import BoussinesqBlowup.Boundary.Stability.SplitNonlinearBounds
public import BoussinesqBlowup.Boundary.Stability.ModeErrors

/-!
# The Boussinesq forcing tables at the Euler state

## Motivation

The Boussinesq inequalities bound the forcing of a Boussinesq solution by tables. The Euler
split is not a Boussinesq solution: its finite-rank part has other coefficients. Do the
Boussinesq tables, enlarged by a factor `1 + O(δ)`, still bound the Boussinesq forcing
evaluated at the state of the Euler split? (step 4 of the Euler outline, Part I,
Sections 6.4.4-6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The Boussinesq forcing of the Euler split (the forcing of the modified system (5.104) with the
planar velocity `U^B = u_2D(ω + ε̄)` of a half-plane stream `ψ` of `ω`, the finite-rank part `Ŵ₂`
with the Euler coefficients and its residual operator) is bounded in Part I, Sections 6.4.4-6.4.9,
by the Boussinesq budgets up to `O(δ + ν^{-γ})`. The tables of the nonlinear pieces depend on the
state through two inputs:

* the vorticity `ω₁` of `W₁`, through its velocity, its functionals `aᵢ(ω₁)` and the velocity
  remainder `u_A(ω₁)`, and the strain `c_ω(ω)`: these are controlled by `E_{4,m}` exactly as by
  `E₄` (`energy₄_vorticity_le_modifiedEnergy₄`: `E₄(ω₁, 0, 0; W) ≤ E_{4,m}(W₁, W)`);
* the coefficients `b_m` of the modes in `Ŵ₂` and in the stream of `Ŵ₂`: those of the Euler split
  exceed the group bounds (5.89) by `O(δ)` relative to them, `|b_m| ≤ (1 + K δ) c_m E_*`
  (`exists_abs_coefficient_le_mul`, from `exists_abs_coefficient_le_of_bootstrap` and the
  nonlinear-mode premise of the bootstrap).

With the relaxed tables of `BoussinesqBlowup/Boundary/Stability/RelaxedTables.lean` this gives
the domination of the nonlinear pieces by the Boussinesq tables relaxed by `q = 1 + K δ` (`q²`
for `N_{Ŵ₂}`): `SplitHistory.IsBootstrapTime.nonlinearTableState` (the facts of the nonlinear
tables at the Euler state) and `SplitHistory.IsBootstrapTime.dominates_relax`. The profile is a
numerical approximation: its residual stays in the forcing and its tables are not changed.

## Main results

* `exists_planarTables`: the field `planarTables` of `OnePointComparisons`, at every point of the
  quadrant. There are `K ≥ 0` and `ν₁ ≥ 1` such that the forcing tables scaled by
  `1 + K (δ + ν^{-γ})` dominate the nonlinear pieces of the forcing at the Euler state (all
  profiles with `P.Spec`, all data and budgets with the bundle, all `χ`, `ν₂`, `γ`, all split
  histories and times with the bootstrap premise for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`).
* `exists_twoPointPlanar`: the field `planar` of `TwoPointComparisons`. The Boussinesq two-point
  forcing at the Euler state is within the Boussinesq Hölder budget up to `K (δ + ν^{-γ})`, on
  the pairs that the modified energy controls (the same scope).
* `exists_abs_coefficient_le_mul`: the relative bound `|b_m(s)| ≤ (1 + K δ) c_m E_*` of the
  Euler coefficients on `[0, t]` (the same scope).
* `SplitHistory.IsBootstrapTime.nonlinearTableState`,
  `SplitHistory.IsBootstrapTime.dominates_relax`,
  `SplitHistory.IsBootstrapTime.holderDominates_relax`,
  `SplitHistory.IsBootstrapTime.holderScale_mul_abs_planarForcing_le_relax`: the facts of the
  nonlinear tables and the dominations for a given factor `q ≥ 1` with `|b_m| ≤ q c_m E_*`; the
  domination of the local residual operator uses its envelope at each point and its two-point
  bound on the segment (Part I (5.90) and Section 5.8).
* `SplitHistory.IsBootstrapTime.abs_localResidualOperator_mul_decayWeight_le`:
  `|R_loc,i| φ_{d,i} ≤ q F_{R,i}` on the quadrant for `|b_m| ≤ q c_m E_*`, `q ≥ 0`.
* `SplitHistory.IsBootstrapTime.streamStrain_eq`: `u_x(ψ)(0) = c_ω(ω)` for every half-plane
  stream of the perturbation vorticity; `SplitHistory.IsBootstrapTime.energy_le`: the energy is
  at most `E_*` on `[0, t]`.
* `energy₄_vorticity_le_modifiedEnergy₄`: `E₄(ω₁, 0, 0; W) ≤ E_{4,m}(W₁, W)` (all states).
* `SplitHistory.duhamelStream` (definition): the stream of the finite-rank part with the
  coefficients of the split.

## Relations

The coefficients are bounded by `exists_abs_coefficient_le_of_bootstrap`
(`FiniteRankBounds.lean`). The Boussinesq side is `NonlinearTableState` with its bounds
(`BoussinesqBlowup/Boundary/Stability/NonlinearTables.lean`), the relaxed tables
(`Certificates.nonlinearTables_relax` and its companions in the module `RelaxedTables` of the
same folder) and the cost of a relaxation,
`Certificates.componentBudget_scaleNonlinear_le_add`
(`BoussinesqBlowup/Boundary/Stability/Margins.lean`).

`InnerInputs.lean` uses `exists_planarTables` for `OnePointComparisons` and
`exists_twoPointPlanar` for `TwoPointComparisons`. `StrainForcingEstimate.lean` and
`FarXiForcing.lean` use the dominations and `exists_abs_coefficient_le_mul`, and
`PlanarTail.lean` uses `exists_abs_coefficient_le_mul` and
`SplitHistory.IsBootstrapTime.abs_localResidualOperator_mul_decayWeight_le`;
`FarXiVelocity.lean` and `StrainForcingComparison.lean` use
`SplitHistory.IsBootstrapTime.energy_le`.

## What stays open

`P.Spec` and the bundle are hypotheses; the tables themselves are fields of `Budgets` and are
not computed. The constants `K` and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.89), (5.93)-(5.115), (6.89),
  Sections 6.4.4-6.4.9.
-/

@[expose] public noncomputable section

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup
open scoped ENNReal

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The vorticity part of the modified energy controls `E₄`**: `E₄(ω₁, 0, 0; W) ≤ E_{4,m}(W₁, W)`.
The components of `E₃` of the vorticity part are components of `E_{4,m}`, and the scalars of
`(ω₁, 0, 0)` are those of `(W₁, W)` or zero. -/
theorem energy₄_vorticity_le_modifiedEnergy₄ (ν : ℝ) (W₁ W : PerturbationState) :
    energy₄ ⟨W₁.omega, 0, 0⟩ W ≤ modifiedEnergy₄ ν W₁ W := by
  refine max_le (energy₃_vorticity_le_modifiedEnergy₄ ν W₁ W)
    (le_trans ?_ (scalarEnergy_le_modifiedEnergy₄ ν W₁ W))
  refine iSup_le fun k ↦ ?_
  have hk := le_iSup (fun k ↦ ENNReal.ofReal (|scalarFunctional W₁ W k| / scalarScale k)) k
  fin_cases k
  · exact hk
  · simp [scalarFunctional, strainAtOrigin]
  · exact hk
  · simp [scalarFunctional, strainAtOrigin]
  · exact hk
  · exact hk

namespace SplitHistory

variable {S : SplitHistory} {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}

/-- The energy at a time of `[0, t]` is at most `E_*` at a bootstrap time `t`. -/
theorem IsBootstrapTime.energy_le (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) {s : ℝ}
    (hs : s ∈ Icc 0 t) : S.energy P χ ν s ≤ ENNReal.ofReal energyThreshold :=
  (le_iSup₂ (f := fun r (_ : r ∈ Icc 0 t) ↦ S.energy P χ ν r) s hs).trans ht.energy_lt.le

end SplitHistory

/-- **The coefficients of the Euler split relative to their group bounds**: from `P.Spec` and the
bundle there are `K ≥ 0` and `ν₁ ≥ 1` such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, every bootstrap
history and every bootstrap time `t`, the coefficients obey `|b_m(s)| ≤ (1 + K δ) c_m E_*` on
`[0, t]`. The factor `1 + K δ` is the one by which the Boussinesq tables are relaxed at the
Euler state. Proof: the strain mode and the modes of the velocity approximation are within
`K₀ δ` of the group bounds
(`exists_abs_coefficient_le_of_bootstrap`), `K₀ δ ≤ K δ μ₅ E_*` and `K₀ δ ≤ K δ E_*`, and the
nonlinear modes are within their bounds by the premise of the bootstrap. -/
theorem exists_abs_coefficient_le_mul (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ}
    {ν₂ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ m, ∀ s ∈ Icc 0 t,
        |S.coefficient P D χ ν m s| ≤
          (1 + K * δ) * (B.spaceTime.coefficient m * energyThreshold) := by
  obtain ⟨K₀, ν₁, hK₀, hν₁, hK⟩ := exists_abs_coefficient_le_of_bootstrap hP C (χ := χ)
    (ν₂ := ν₂) le_rfl
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE : 0 < E := by rw [hEdef]; norm_num [energyThreshold]
  have hμ : (0 : ℝ) < vorticityStrainScale := by norm_num [vorticityStrainScale]
  set K := K₀ / E + K₀ / (vorticityStrainScale * E) with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, ν₁, hK0, hν₁, fun ν hν δ hδ S t ht m s hs ↦ ?_⟩
  have hS := ht.history.toIsSupportedHistory
  have hδ0 := hS.delta_pos
  have hsH : s ∈ Icc 0 S.horizon := ⟨hs.1, hs.2.trans ht.mem.2⟩
  obtain ⟨hstr, hlin⟩ := hK ν hν δ hδ S hS s hsH (ht.energy_le hs)
  obtain ⟨hv, hst, hnl⟩ := C.coefficient_ge
  have hq : 0 ≤ 1 + K * δ := by positivity
  rcases m with (_ | i) | k
  · -- the strain mode
    have h1 : (vorticityStrainScale : ℝ) * E + K₀ * δ ≤
        (1 + K * δ) * ((vorticityStrainScale : ℝ) * E) := by
      have e : K₀ / (vorticityStrainScale * E) * δ * (vorticityStrainScale * E) = K₀ * δ := by
        field_simp
      have h2 : 0 ≤ K₀ / E * δ * (vorticityStrainScale * E) := by positivity
      nlinarith
    calc |S.coefficient P D χ ν (.inl none) s| ≤ (vorticityStrainScale : ℝ) * E + K₀ * δ := hstr
      _ ≤ (1 + K * δ) * ((vorticityStrainScale : ℝ) * E) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hst hE.le) hq
  · -- the modes of the velocity approximation
    obtain ⟨hv0, hvc⟩ := hv i
    have h1 : B.velocity.functional i * (E + K₀ * δ) ≤
        (1 + K * δ) * (B.velocity.functional i * E) := by
      have e : K₀ / E * δ * E = K₀ * δ := by field_simp
      have h2 : 0 ≤ K₀ / (vorticityStrainScale * E) * δ * E := by positivity
      have h3 : E + K₀ * δ ≤ (1 + K * δ) * E := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hv0]
    calc |S.coefficient P D χ ν (.inl (some i)) s| ≤ B.velocity.functional i * (E + K₀ * δ) :=
          hlin i
      _ ≤ (1 + K * δ) * (B.velocity.functional i * E) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvc hE.le) hq
  · -- the nonlinear modes
    have h1 := (ht.nonlinear_lt s hs k).le
    have h2 : B.scalar.nonlinearMode k * E ≤ B.spaceTime.coefficient (.inr k) * E :=
      mul_le_mul_of_nonneg_right (hnl k) hE.le
    have h3 : 0 ≤ B.spaceTime.coefficient (.inr k) * E :=
      mul_nonneg (C.coefficient_nonneg _) hE.le
    calc |S.coefficient P D χ ν (.inr k) s| ≤ B.spaceTime.coefficient (.inr k) * E := h1.trans h2
      _ ≤ _ := le_mul_of_one_le_left h3 (le_add_of_nonneg_right (by positivity))

/-! ### The nonlinear tables at the Euler state -/

namespace SplitHistory

variable {S : SplitHistory} {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}

/-- The Duhamel stream `ψ₂(t) = ∑_m ∫₀ᵗ b_m(s) Ψ̂_m(t - s) ds` of the finite-rank part of the Euler
split, with the coefficients of the split. -/
def duhamelStream (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ)
    (ν t : ℝ) : ℝ^2 → ℝ :=
  ∑ m, streamDuhamel (S.coefficient P D χ ν m) (D.solutionStream m) t

/-- **The facts of the nonlinear tables at the Euler state**: at a bootstrap time `t` at which the
coefficients obey `|b_m| ≤ q c_m E_*` on `[0, t]`, `q ≥ 1`, for a half-plane stream `ψ` of the
perturbation vorticity with the strain identity `u_x(ψ)(0) = c_ω(ω)`, the auxiliary state
`(ω₁, 0, 0)`, the perturbation `W`, the finite-rank part `Ŵ₂`, the streams `ψ - ψ₂`, the Duhamel
stream `ψ₂` and `ψ` satisfy the facts of the nonlinear tables with the tables of `Ŵ₂` and of the
velocity of `ψ₂` multiplied by `q`. The auxiliary state carries the vorticity of `W₁`, which is
all that the velocity tables read; `E₄(ω₁, 0, 0; W) ≤ E_{4,m}(W₁, W) ≤ E_*`. -/
theorem IsBootstrapTime.nonlinearTableState (hP : P.Spec) (C : Certificates P D B)
    (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 0 < ν) {q : ℝ} (hq : 1 ≤ q)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ q * (B.spaceTime.coefficient m * energyThreshold))
    {ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ)
    (hstrain : streamStrain ψ = strainAtOrigin (S.perturbation P χ ν t).omega) :
    NonlinearTableState (B.finiteRankNonlinear.scale q) (B.nonlinearTables.scale q)
      ⟨(S.remainder t).omega, 0, 0⟩ (S.perturbation P χ ν t) (S.finiteRankPart P D χ ν t)
      (ψ - S.duhamelStream P D χ ν t) (S.duhamelStream P D χ ν t) ψ := by
  obtain ⟨R, -, -, -, hstream⟩ := C.separated.exists_separated
  have hS := ht.history.toIsSupportedHistory
  have hc : ∀ m, ContinuousOn (S.coefficient P D χ ν m) (Icc 0 t) := fun m ↦
    (hS.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.mem.2)
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  obtain ⟨hodd, -, -⟩ := hS.exists_isHalfPlaneStream hP C hν ht.mem hE
  have hψ₂ : IsHalfPlaneStream (S.finiteRankPart P D χ ν t).omega (S.duhamelStream P D χ ν t) :=
    R.isHalfPlaneStream_duhamelSum hstream ht.mem.1 hc
  have hψ₁ : IsHalfPlaneStream (S.remainder t).omega (ψ - S.duhamelStream P D χ ν t) :=
    (hψ.sub hψ₂).congr_vorticity fun y _ ↦ by
      rw [hS.split.eq_sub t ht.mem]
      simp
  exact C.nonlinearTableState_of_coefficients C.nonlinearTables C.boundsStrainPair
    C.boundsModePrices hq ht.mem.1 hc hb
    ((energy₄_vorticity_le_modifiedEnergy₄ ν _ _).trans hE) hodd hψ₁ (fun y ↦ by simp
      [duhamelStream]) hstrain

/-- **The local residual operator at the Euler state within its relaxed table**: at a bootstrap
time `t` at which the coefficients obey `|b_m| ≤ q c_m E_*` on `[0, t]`, `q ≥ 0`, at every point
of the quadrant `|R_loc,i(x)| φ_{d,i}(x)` is at most `q` times the forcing table of the local
residual operator. The late signed bracket test bounds the stopped prefix of this history,
with both atoms and the assembled Poisson velocity at the same site. -/
theorem IsBootstrapTime.abs_localResidualOperator_mul_decayWeight_le (hP : P.Spec)
    (C : Certificates P D B) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) {q : ℝ} (hq0 : 0 ≤ q)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ q * (B.spaceTime.coefficient m * energyThreshold))
    (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    |(P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
        (S.finiteRankPart P D χ ν t)).component i x| * decayWeight i x ≤
      q * B.forcing.residualOperator i x := by
  obtain ⟨R, hfield, -, -, -, -, -⟩ := C.separated.exists_numericalSeparated
  have hS := ht.history.toIsSupportedHistory
  have hc : ∀ m, ContinuousOn (S.coefficient P D χ ν m) (Icc 0 t) := fun m ↦
    (hS.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.mem.2)
  exact R.residualPoint_le_of_late_bracket hP C (fun m k j ↦ (hfield m k j).contDiffOn)
    ht.mem.1 hq0 hc hb i hx _ (C.residualOperator_ge i x hx)

/-- At a cylinder bootstrap time a physical nominal receipt pays `q²` for the actual nonlinear
forcing. Slice regularity is recovered from the admissible history, not assumed as a new input. -/
theorem IsBootstrapTime.finiteRankNonlinear_of_nominalPrice {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {S : Euler.BoundaryBlowup.SplitHistory} {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}
    (hP : P.Spec) (C : Certificates P D B) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t)
    (hν : 0 < ν) {q : ℝ} (hq : 1 ≤ q) (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ q * (B.spaceTime.coefficient m * energyThreshold))
    {ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ)
    (hstrain : streamStrain ψ = strainAtOrigin (S.perturbation P χ ν t).omega)
    {price : Fin 3 → ℝ^2 → ℝ} (nominal : P.HasNominalFiniteRankPrice D
      (fun m ↦ B.spaceTime.coefficient m * energyThreshold) price) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    |(P.modifiedNonlinearTerm (S.finiteRankPart P D χ ν t) ψ).component i x| * decayWeight i x ≤
      q ^ 2 * price i x := by
  have supported := ht.history.toIsSupportedHistory
  obtain ⟨_, k, _, _, _, _, adm, horizon⟩ := supported.admissible
  have slice := adm.slices t (Icc_subset_lifeSpan horizon ht.mem)
  have order := adm.order
  have reg := S.isSmoothToBoundary_perturbation (ν := ν) hP adm.cutoff
    (slice.1.1.of_le (by exact_mod_cast (show 2 ≤ k by omega)))
    (slice.2.1.of_le (by exact_mod_cast (show 3 ≤ k + 1 by omega)))
  have state := ht.nonlinearTableState hP C hν hq hb hψ hstrain
  have weight := (decayWeight_pos i hx).le
  have result := P.abs_modifiedNonlinearTerm_le_of_nominal_tests D _
    (fun m ↦ mul_nonneg (C.coefficient_nonneg m) energyThreshold_pos.le) _
    (supported.split.continuousOn_coefficient_Icc ht.mem) hq hb _ _ _ _ state.energy_le
    (reg 1) (reg 0) state.odd state.stream₁ state.stream_eq state.strain
    hψ.contDiffOn (fun j ↦ ((state.contDiff₂ j).of_le (by norm_num)).contDiffOn)
    i x (decayWeight i x) (price i x) (fun a rem whole first both hc bound energy odd stream
      split strain ↦ by
        simpa only [abs_mul, abs_of_nonneg weight, mul_comm (decayWeight i x)] using
          nominal t ht.mem.1 a rem whole first both hc bound energy odd stream split strain i x hx)
  simpa only [finiteRankPart, abs_mul, abs_of_nonneg weight, mul_comm (decayWeight i x)] using
    result

/-- **The Boussinesq forcing tables at the Euler state, relaxed by the coefficients**: under the
hypotheses of `IsBootstrapTime.nonlinearTableState`, the pieces of the forcing that are not linear
in `W₁` are within the forcing budget relaxed by `q` (`ForcingBudget.relax`: `q²` for `N_{Ŵ₂}`) at
every point of the quadrant. -/
theorem IsBootstrapTime.dominates_relax (hP : P.Spec) (C : Certificates P D B)
    (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 0 < ν) {q : ℝ} (hq : 1 ≤ q)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ q * (B.spaceTime.coefficient m * energyThreshold))
    {ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ)
    (hstrain : streamStrain ψ = strainAtOrigin (S.perturbation P χ ν t).omega)
    {x : ℝ^2} (hx : x ∈ quadrant) :
    (B.forcing.relax q).Dominates P D.approx (S.finiteRankPart P D χ ν t)
      (residualOperator P D (S.coefficient P D χ ν) t) ψ x := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  -- the facts of the nonlinear tables at the Euler state, with the inputs and tables relaxed by `q`
  have St := ht.nonlinearTableState hP C hν hq hb hψ hstrain
  have I := C.nonlinearTableInputs.relax q
  have L := C.nonlinearTables_relax hq
  -- the six families of the forcing budget: the Poisson error, the transport ratio, the
  -- strain-free ratio, the strain-free gradient, the nonlinearity of `Ŵ₂` and the local residual
  -- operator
  refine ⟨fun f ↦ ?_, St.abs_transportRatio_le hP I L hx, St.abs_strainFreeRatio_le hP I L hx,
    ⟨St.abs_strainFreeGradient_le hP I L 0 hx, St.abs_strainFreeGradient_le hP I L 1 hx,
      St.abs_strainFreeGradient_le hP I L 2 hx⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  -- the velocity remainder of the Poisson error: a table of the profile, not of the split
  · exact C.poissonVelocity_ge f x hx
  · exact ht.finiteRankNonlinear_of_nominalPrice hP C hν hq hb hψ hstrain
      (C.hasNominalFiniteRankPrice hP) i hx
  -- the local residual operator: its envelope times `q`, from the bounds of the coefficients
  · exact ht.abs_localResidualOperator_mul_decayWeight_le hP C hq0 hb i hx

/-- **The nonlinear Hölder pieces at the Euler state within the relaxed tables**: under the
hypotheses of `IsBootstrapTime.nonlinearTableState`, at an ordered pair of distinct points of the
quadrant, for a state `G` with the bounds that the energy gives at the pair (`B_k |δ(Gₖ ψₖ)| ≤ E_*`
and `|Gₖ ψₖ| ≤ R_k` at both points, every component), the pieces of the nonlinear Hölder forcing of
the `j`-th component with the velocity of `ψ` are within the nonlinear Hölder budget relaxed by `q`
(`NonlinearHolderBudget.relax`). -/
theorem IsBootstrapTime.holderDominates_relax (hP : P.Spec) (C : Certificates P D B)
    (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 0 < ν) {q : ℝ} (hq : 1 ≤ q)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ q * (B.spaceTime.coefficient m * energyThreshold))
    {ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ)
    (hstrain : streamStrain ψ = strainAtOrigin (S.perturbation P χ ν t).omega)
    {G : PerturbationState} (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hxz : x 0 ≤ z 0) (hne : x ≠ z)
    (hH : ∀ k, holderFactor k x z * |G.component k x * holderWeight k x -
      G.component k z * holderWeight k z| ≤ energyThreshold)
    (hVx : ∀ k, |G.component k x * holderWeight k x| ≤ holderValue k x)
    (hVz : ∀ k, |G.component k z * holderWeight k z| ≤ holderValue k z) :
    ((B.nonlinearHolder P).relax q).Dominates (P.modifiedVelocity ψ) (P.modifiedStrain ψ) G
      (S.finiteRankPart P D χ ν t) ((P.localResidual D.approx).component j)
      ((P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
        (S.finiteRankPart P D χ ν t)).component j) j x z := by
  obtain ⟨R, hfield, -, -, -, -, -⟩ := C.separated.exists_numericalSeparated
  have hS := ht.history.toIsSupportedHistory
  have hc : ∀ m, ContinuousOn (S.coefficient P D χ ν m) (Icc 0 t) := fun m ↦
    (hS.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.mem.2)
  have St := ht.nonlinearTableState hP C hν hq hb hψ hstrain
  have I := C.nonlinearTableInputs.relax q
  have L := C.nonlinearTables_relax hq
  refine ⟨(St.holderTransport_le_of_bounds hP I L j hx hz hxz hne (hH j) (hVx j) (hVz j)).trans
      (L.holderTransport_ge j x hx z hz hxz hne),
    (St.holderStretch_le_of_bounds hP I L j hx hz hxz hne hH hVz).trans
      (L.holderStretch_ge j x hx z hz hxz hne),
    (St.holderFiniteRank_le hP I L j hx hz hxz hne).trans
      (L.holderFiniteRank_ge j x hx z hz hxz hne), ?_, ?_⟩
  · exact R.residualPair_le_of_certificates hP C (fun m k j ↦ (hfield m k j).contDiffOn)
      ht.mem.1 hq hc hb j hx hz hxz hne
  · -- the increments of the combined velocity
    obtain ⟨h₀, h₁⟩ := St.abs_modifiedVelocity_sub_le hP I L hx hz hxz hne
    exact ⟨h₀.trans (L.velocityIncrement_ge x hx z hz hxz hne 0),
      h₁.trans (L.velocityIncrement_ge x hx z hz hxz hne 1)⟩

/-- **The strain identity at a bootstrap time**: `u_x(ψ)(0) = c_ω(ω)` for every half-plane stream
`ψ` of the perturbation vorticity, from a comparison point near the wall. -/
theorem IsBootstrapTime.streamStrain_eq (hP : P.Spec) (C : Certificates P D B)
    (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 0 < ν) {ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) :
    streamStrain ψ = strainAtOrigin (S.perturbation P χ ν t).omega := by
  have hS := ht.history.toIsSupportedHistory
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have hc : 0 < S.scale t :=
    hA.solution.scale_pos t (Icc_subset_lifeSpan hT₀ ht.mem)
  set y₀ : ℝ^2 := EuclideanSpace.single 1 (1 / (2 * S.scale t)) with hy₀def
  have hy₀1 : y₀ 1 = 1 / (2 * S.scale t) := by simp [y₀]
  have hy₀ : y₀ ∈ upperHalfPlane := by
    rw [upperHalfPlane_eq_setOf]
    change 0 < y₀ 1
    rw [hy₀1]
    positivity
  have hcy : S.scale t * y₀ 1 < 1 := by
    rw [hy₀1]
    field_simp
    norm_num
  exact (hS.isComparisonPoint hP C hν ht.mem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE) hψ
    hy₀ hcy.ne).perturbationStrain

/-- Relaxed nonlinear rows for the actual Euler state in either table order. Vorticity needs
no restriction on the radii of the endpoints; the other components use their inner values. -/
theorem IsBootstrapTime.holderPairDominates_relax (hP : P.Spec)
    (C : Certificates P D B) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 0 < ν) {r : ℝ}
    (hr : 1 ≤ r)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ r * (B.spaceTime.coefficient m * energyThreshold))
    {ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {j : Fin 3} {q : ℝ^2 × ℝ^2}
    (hq : q ∈ (EnergyComponent.holder j).domain) (hj : j = 0 ∨ ‖q.1‖ < ν / 2 ∧ ‖q.2‖ < ν / 2) :
    ∀ p ∈ ({(q.1, q.2), (q.2, q.1)} : Set (ℝ^2 × ℝ^2)), p.1 0 ≤ p.2 0 →
      ((B.nonlinearHolder P).relax r).Dominates (P.modifiedVelocity ψ) (P.modifiedStrain ψ)
        (S.remainder t) (S.finiteRankPart P D χ ν t) ((P.localResidual D.approx).component j)
        ((P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
          (S.finiteRankPart P D χ ν t)).component j) j p.1 p.2 := by
  obtain ⟨hx, hz, hxz⟩ := hq
  have hE0 := energyThreshold_pos.le
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  have hstrain := ht.streamStrain_eq hP C hν hψ
  -- the pair bounds of `W₁` and of `(ω₁, η₁, 0)` from `E_{4,m}`
  have hH₁ : ∀ {a c : ℝ^2}, a ∈ quadrant → c ∈ quadrant → ∀ k,
      holderFactor k a c * |(S.remainder t).component k a * holderWeight k a -
        (S.remainder t).component k c * holderWeight k c| ≤ energyThreshold := by
    intro a c ha hc' k
    have h := holderScale_mul_abs_sub_le hE0 k
      ((holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν _ _ k).trans hE) ha hc'
    calc holderFactor k a c * |(S.remainder t).component k a * holderWeight k a -
          (S.remainder t).component k c * holderWeight k c| =
        (holderScale k : ℝ) * (|(S.remainder t).component k a * holderWeight k a -
          (S.remainder t).component k c * holderWeight k c| * holderGap k (a - c)) := by
          simp only [holderFactor]; ring
      _ ≤ _ := h
  have hV₁ : ∀ {y : ℝ^2}, y ∈ quadrant → ∀ k, (k = 2 → ‖y‖ < ν / 2) →
      |(S.remainder t).component k y * holderWeight k y| ≤ holderValue k y := fun hy k hk ↦
    have h := abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hy k hk
    abs_mul_holderWeight_le_holderValue k hy h.1 h.2
  have hval0 : ∀ k {y : ℝ^2}, y ∈ quadrant → 0 ≤ holderValue k y := fun k y hy ↦
    mul_nonneg (div_nonneg (holderWeight_pos k (ne_zero_of_mem_quadrant hy)).le
      ((decayWeight_pos k hy).le.trans (le_max_left _ _))) hE0
  intro p hp hord
  have hpq : p.1 ∈ quadrant ∧ p.2 ∈ quadrant ∧ p.1 ≠ p.2 ∧
      (j ≠ 0 → ‖p.1‖ < ν / 2 ∧ ‖p.2‖ < ν / 2) := by
    rcases hp with rfl | rfl
    · exact ⟨hx, hz, hxz, fun h0 ↦ hj.resolve_left h0⟩
    · exact ⟨hz, hx, hxz.symm, fun h0 ↦ (hj.resolve_left h0).symm⟩
  obtain ⟨ha, hc', hne, hin⟩ := hpq
  by_cases hj0 : j = 0
  · subst hj0
    -- the vorticity pieces read only `ω₁`: use `(ω₁, η₁, 0)`
    have hD := ht.holderDominates_relax hP C hν hr hb hψ hstrain (G := (S.remainder t).withoutXi)
      0 ha hc' hord hne (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    all_goals fin_cases k
    · exact hH₁ ha hc' 0
    · exact hH₁ ha hc' 1
    · simp [PerturbationState.withoutXi, PerturbationState.component, hE0]
    · exact hV₁ ha 0 fun h ↦ absurd h (by decide)
    · exact hV₁ ha 1 fun h ↦ absurd h (by decide)
    · simpa [PerturbationState.withoutXi, PerturbationState.component] using hval0 2 ha
    · exact hV₁ hc' 0 fun h ↦ absurd h (by decide)
    · exact hV₁ hc' 1 fun h ↦ absurd h (by decide)
    · simpa [PerturbationState.withoutXi, PerturbationState.component] using hval0 2 hc'
  · obtain ⟨haν, hcν⟩ := hin hj0
    exact ht.holderDominates_relax hP C hν hr hb hψ hstrain j ha hc' hord hne (hH₁ ha hc')
      (fun k ↦ hV₁ ha k fun _ ↦ haν) (fun k ↦ hV₁ hc' k fun _ ↦ hcν)

/-- **The Boussinesq two-point estimate (D.16) at the Euler state with relaxed tables**: under the
hypotheses of `IsBootstrapTime.nonlinearTableState` with the factor `r`, for a half-plane stream
`ψ₁` of `ω₁`, on the pairs controlled by the modified energy (the vorticity component at every
pair, every component inside `|x| < ν/2`), the Boussinesq two-point forcing at the Euler state is
within the budget of the stability tables with the nonlinear tables multiplied by `r²`. The linear
estimate is the Boussinesq one with the controls of the pair; for the vorticity the nonlinear
pieces read only `ω₁`, so the state `(ω₁, η₁, 0)`, whose weighted values are bounded everywhere,
replaces `W₁` there. -/
theorem IsBootstrapTime.holderScale_mul_abs_planarForcing_le_relax (hP : P.Spec)
    (C : Certificates P D B) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) (hν : 0 < ν) {r : ℝ}
    (hr : 1 ≤ r)
    (hb : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient P D χ ν m s| ≤ r * (B.spaceTime.coefficient m * energyThreshold))
    {ψ₁ ψ : ℝ^2 → ℝ} (hψ₁ : IsHalfPlaneStream (S.remainder t).omega ψ₁)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) {j : Fin 3} {q : ℝ^2 × ℝ^2}
    (hq : q ∈ (EnergyComponent.holder j).domain) (hj : j = 0 ∨ ‖q.1‖ < ν / 2 ∧ ‖q.2‖ < ν / 2) :
    (holderScale j : ℝ) * |S.planarForcing P D B χ ν ψ₁ ψ j q t| ≤
      (B.stability.scaleNonlinear (r ^ 2)).holderBudget j q.1 q.2 := by
  obtain ⟨hx, hz, hxz⟩ := hq
  have hS := ht.history.toIsSupportedHistory
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hE := ht.energy_le ⟨ht.mem.1, le_rfl⟩
  obtain ⟨hodd, -, -⟩ := hS.exists_isHalfPlaneStream hP C hν ht.mem hE
  have hc := isHolderPairControlled_of_modifiedEnergy₄ hE0 hE hx hz hj
  have hHol := (holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν _ _ j).trans hE
  have hlin : HolderLinearCertificates P D.approx B.velocity
      (B.stability.scaleNonlinear (r ^ 2)) :=
    ⟨C.holderLinear.gamma_le, C.holderLinear.linear_le⟩
  have hd := ht.holderPairDominates_relax hP C hν hr hb hψ ⟨hx, hz, hxz⟩ hj
  have h := P.holderScale_mul_abs_holderForcing_le (b := B.stability.scaleNonlinear (r ^ 2))
    C.velocity hlin hodd hψ₁ hc (U := P.modifiedVelocityField ψ)
    (R := fun y ↦ S.planarTendency P D χ ν ψ₁ ψ j y t) ?_ hx hz hxz
  · exact h
  intro p hp' hord
  have hpq : p.1 ∈ quadrant ∧ p.2 ∈ quadrant ∧ p.1 ≠ p.2 := by
    rcases hp' with rfl | rfl
    · exact ⟨hx, hz, hxz⟩
    · exact ⟨hz, hx, hxz.symm⟩
  have hd' := hd p (by rcases hp' with rfl | rfl <;> simp) hord
  rw [P.modifiedVelocityField_eq_velocityField]
  refine P.holderNonlinearForcing_le (C.nonlinearHolder_relax hr) hHol hpq.1 hpq.2.1 hord hpq.2.2
    (fun y _ ↦ ?_) hd'
  simp only [planarTendency]
  ring

end SplitHistory

/-- **The field `planarTables` of `OnePointComparisons`**: from `P.Spec` and the bundle there
are `K ≥ 0` and `ν₁ ≥ 1` such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, every bootstrap history, every
bootstrap time `t`, every half-plane stream `ψ` of the perturbation vorticity and every point of
the quadrant, the Boussinesq forcing tables scaled by `1 + K (δ + ν^{-γ})` dominate the
nonlinear pieces of the forcing at the Euler state. With it the Boussinesq estimates apply at
the state of the Euler split. Proof: the coefficients of the split are within
`(1 + K₁ δ) c_m E_*` (`exists_abs_coefficient_le_mul`), the pieces within the forcing budget
relaxed by `q = 1 + K₁ δ` (`SplitHistory.IsBootstrapTime.dominates_relax`), and
`q² ≤ 1 + (2 K₁ + K₁²) δ` for `δ ≤ 1`. The strain identity `u_x(ψ)(0) = c_ω(ω)` comes from a
comparison point near the wall (`SplitHistory.IsBootstrapTime.streamStrain_eq`). -/
theorem exists_planarTables (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ x ∈ quadrant,
          (B.forcing.scaleState (1 + K * (δ + ν ^ (-γ)))).Dominates P D.approx
            (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ x := by
  obtain ⟨K₁, ν₁, hK₁, hν₁, hK⟩ := exists_abs_coefficient_le_mul hP C (χ := χ) (ν₂ := ν₂)
  refine ⟨2 * K₁ + K₁ ^ 2, ν₁, by positivity, hν₁, fun ν hν δ hδ S t ht ψ hψ x hx ↦ ?_⟩
  have hS := ht.history.toIsSupportedHistory
  have hν0 : 0 < ν := zero_lt_one.trans_le (hν₁.trans hν)
  have hδ0 := hS.delta_pos
  have hδ1 : δ ≤ 1 := hδ.trans (inv_le_one_of_one_le₀ hν₁)
  have hq : 1 ≤ 1 + K₁ * δ := le_add_of_nonneg_right (by positivity)
  have hstrain := ht.streamStrain_eq hP C hν0 hψ
  have hD := ht.dominates_relax hP C hν0 hq (hK ν hν δ hδ S t ht) hψ hstrain hx
  refine hD.scaleState_of_relax C.forcing_nonneg hx hq ?_
  have hνγ : 0 ≤ ν ^ (-γ) := (Real.rpow_pos_of_pos hν0 _).le
  have hδδ : δ ^ 2 ≤ δ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hδδ (sq_nonneg K₁)]

/-- **The field `planar` of `TwoPointComparisons`**: from `P.Spec` and the bundle there are
`K ≥ 0` and `ν₁ ≥ 1` such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, every bootstrap history and bootstrap
time `t`, all half-plane streams `ψ₁` of `ω₁` and `ψ` of `ω`, and every pair of the `j`-th
Hölder component controlled by the modified energy (`j = 0`, or both points inside
`|x| < ν/2`), the Boussinesq two-point forcing at the Euler state is within the Boussinesq
budget up to `K (δ + ν^{-γ})`. Proof: the forcing is within the budget with the nonlinear tables
multiplied by `q² = (1 + K₁ δ)²`
(`SplitHistory.IsBootstrapTime.holderScale_mul_abs_planarForcing_le_relax`), and the relaxation
costs `(q² - 1) M ≤ (2 K₁ + K₁²) M δ` with the common bound `M` of the budgets
(`Certificates.componentBudget_scaleNonlinear_le_add`). The field asks it on the pairs with a
point within `2 S(t)`; it holds on all controlled pairs. -/
theorem exists_twoPointPlanar (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ₁ ψ,
        IsHalfPlaneStream (S.remainder t).omega ψ₁ →
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
        ∀ q ∈ (EnergyComponent.holder j).domain,
          (j = 0 ∨ ‖q.1‖ < ν / 2 ∧ ‖q.2‖ < ν / 2) →
          (holderScale j : ℝ) * |S.planarForcing P D B χ ν ψ₁ ψ j q t| ≤
            B.stability.holderBudget j q.1 q.2 + K * (δ + ν ^ (-γ)) := by
  obtain ⟨K₁, ν₁, hK₁, hν₁, hK⟩ := exists_abs_coefficient_le_mul hP C (χ := χ) (ν₂ := ν₂)
  have hM := FrozenProfile.budgetBound_nonneg (P := P) (D := D) (B := B)
  refine ⟨(2 * K₁ + K₁ ^ 2) * P.budgetBound D B, ν₁, by positivity, hν₁,
    fun ν hν δ hδ S t ht ψ₁ ψ hψ₁ hψ j q hq hj ↦ ?_⟩
  have hS := ht.history.toIsSupportedHistory
  have hν0 : 0 < ν := zero_lt_one.trans_le (hν₁.trans hν)
  have hδ0 := hS.delta_pos
  have hδ1 : δ ≤ 1 := hδ.trans (inv_le_one_of_one_le₀ hν₁)
  have hr : 1 ≤ 1 + K₁ * δ := le_add_of_nonneg_right (by positivity)
  have hr2 : 1 ≤ (1 + K₁ * δ) ^ 2 := one_le_pow₀ hr
  have h1 := ht.holderScale_mul_abs_planarForcing_le_relax hP C hν0 hr (hK ν hν δ hδ S t ht) hψ₁
    hψ hq hj
  have h2 := C.componentBudget_scaleNonlinear_le_add hP (.holder j) hq t hr2
  have h3 : ((1 + K₁ * δ) ^ 2 - 1) * P.budgetBound D B ≤
      (2 * K₁ + K₁ ^ 2) * P.budgetBound D B * (δ + ν ^ (-γ)) := by
    have hνγ : 0 ≤ ν ^ (-γ) := (Real.rpow_pos_of_pos hν0 _).le
    have hδδ : δ ^ 2 ≤ δ := by nlinarith
    have e : (1 + K₁ * δ) ^ 2 - 1 ≤ (2 * K₁ + K₁ ^ 2) * (δ + ν ^ (-γ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hδδ (sq_nonneg K₁)]
    nlinarith [mul_le_mul_of_nonneg_right e hM]
  change (B.stability.scaleNonlinear ((1 + K₁ * δ) ^ 2)).holderBudget j q.1 q.2 ≤
    B.stability.holderBudget j q.1 q.2 + ((1 + K₁ * δ) ^ 2 - 1) * P.budgetBound D B at h2
  linarith

end Euler.BoundaryBlowup

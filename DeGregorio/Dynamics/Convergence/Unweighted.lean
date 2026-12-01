/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.OddSupportConvergence
public import DeGregorio.Dynamics.Convergence.Stationary
public import DeGregorio.Dynamics.Convergence.Weighted
public import DeGregorio.Profiles.Perturbations.Energy
import PDE.Analysis.MeasureTheory.Lp.WeightedL2.LimitIdentification
import DeGregorio.Certificates.WeightFloor
import DeGregorio.Dynamics.Normalization

/-!
# From weighted perturbation convergence to a stationary global L² limit

The canonical floor `φ ≥ 1/650` and odd support transfer weighted Cauchy
differences to global L² differences with factor `sqrt 1300`. Completeness
therefore gives a full-time unweighted limit from the proved weighted
convergence. The reference cancels between slices; its singular weighted
norm is never used.

This derived L² limit feeds the existing stationary-limit theorem. For
canonical spatial slices, the paper energy supplies both the uniform H¹
bound and the derivative-energy bound used for nonvanishing. The limiting
graph represents the global L² limit and the weighted perturbation limit.
The certified normalization estimate also makes its limiting rate negative.
The rescaled equation, normalization, weighted convergence, and time
derivative decay remain explicit hypotheses of this composition.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.3, the limit `ω_∞` of (3.39) and the steady state obtained from (3.41) to (3.44);
  Section 4.4.1, the last paragraph, with the limiting rates `c_{l,∞} = c_{ω,∞} < 0`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio

open _root_.DeGregorio.LinearStability Profiles Stability.TimeDerivative
open Stability.TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- Convergence of the weighted perturbations makes the vorticity
classes Cauchy in global L², along any nontrivial sampling filter. -/
private theorem cauchy_vorticity_of_weightedPerturbation_tendsto
    {g : ℝ → ℝ → ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {τ : ι → ℝ}
    {v : ι → Lp ℝ 2 (volume : Measure ℝ)}
    (hrep : ∀ i, (v i : ℝ → ℝ) =ᵐ[volume] (fun x ↦ g x (τ i)))
    (hfinite : ∀ i, MemLp (weightedPerturbation g (τ i)) 2 ν)
    {weightedLimit : Lp ℝ 2 ν}
    (hweighted : Tendsto (fun i ↦ (hfinite i).toLp (weightedPerturbation g (τ i)))
      l (𝓝 weightedLimit))
    (hodd : ∀ᶠ i in l, Function.Odd (fun x ↦ g x (τ i)))
    (hsupport : ∀ᶠ i in l, ∀ x, 10 ≤ x → g x (τ i) = 0) :
    Cauchy (map v l) := by
  exact cauchy_of_odd_supported_weighted_cauchy
    (by norm_num : (0 : ℝ) < 1 / 650) hrep
    (fun i ↦ (hfinite i).coeFn_toLp) hodd hsupport
    ((ae_restrict_mem measurableSet_Ioo).mono
      fun _ hx ↦ Stability.TimeCoercivity.one_div_650_le_weight hx) hweighted.cauchy_map

end DeGregorio

namespace DeGregorio

open LinearStability DeGregorio DeGregorio.Profiles
open DeGregorio.Stability.TimeDerivative
open DeGregorio.Stability.TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- Weighted perturbation convergence supplies the strong global L² convergence
needed to construct the nonzero stationary graph. The same graph is the limit
of the entire sampled family; strong L² convergence is a conclusion. -/
private theorem IsClassicalRescaledSolutionOn.exists_nonzero_stationary_limit_of_weighted_tendsto
    {fields : Fields} {cl cw : ℝ → ℝ} {times : Set ℝ}
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw times)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {τ : ι → ℝ} (hτ : ∀ n, τ n ∈ times)
    {f : ι → W^{1,2}(ℝ^1)}
    (hrep : ∀ n, realLineRepresentative (f n) = fun x ↦ fields.vorticity x (τ n))
    (hnormalized : ∀ n, fields.velocity 0 (τ n) = 0)
    (hcl : ∀ n, cl (τ n) = -fields.velocity 10 (τ n) / 10)
    (hcw : ∀ n, cw (τ n) = cl (τ n))
    {B : ℝ} (hbound : ∀ n, ‖f n‖ ≤ B)
    (ht : ∀ n, MemLp (fun x ↦ deriv (fields.vorticity x) (τ n)) 2 volume)
    (hfinite : ∀ n, MemLp (weightedPerturbation fields.vorticity (τ n)) 2 ν)
    {weightedLimit : Lp ℝ 2 ν}
    (hweighted : Tendsto
      (fun n ↦ (hfinite n).toLp (weightedPerturbation fields.vorticity (τ n)))
      l (𝓝 weightedLimit))
    (hdecay : Tendsto
      (fun n ↦ (ht n).toLp (fun x ↦ deriv (fields.vorticity x) (τ n))) l (𝓝 0))
    (hodd : ∀ᶠ n in l, Function.Odd (fun x ↦ fields.vorticity x (τ n)))
    (hsupport : ∀ᶠ n in l, ∀ x, 10 ≤ x → fields.vorticity x (τ n) = 0)
    (henergy : ∀ᶠ n in l, IntegrableOn
      (fun x ↦ deriv (fun y ↦ fields.vorticity y (τ n) - f₀ y) x ^ 2 * ψ x) (Ioo 0 10))
    (hderivativeBound : ∀ᶠ n in l, (∫ x in Ioo 0 10,
      deriv (fun y ↦ fields.vorticity y (τ n) - f₀ y) x ^ 2 * ψ x) ≤ 97 / 100) :
    ∃ (F : W^{1,2}(ℝ^1)) (c : ℝ) (u : ℝ → ℝ),
      ‖F‖ ≤ B ∧
      Tendsto (fun n ↦ realLineCoordinateCLM (baseIndex 1 1) (f n)) l
        (𝓝 (realLineCoordinateCLM (baseIndex 1 1) F)) ∧
      Tendsto (cl ∘ τ) l (𝓝 c) ∧ Tendsto (cw ∘ τ) l (𝓝 c) ∧
      Continuous u ∧ u 0 = 0 ∧
      Evolution.HasWeakTimeDerivativeOn univ u (deriv u) ∧
      IsHilbertPair (realLineRepresentative F) (deriv u) ∧
      (∀ x, Tendsto (fun n ↦ fields.velocity x (τ n)) l (𝓝 (u x))) ∧
      c = -u 10 / 10 ∧
      (∀ᵐ x ∂volume, stationaryResidual 1 c c (realLineRepresentative F) u x = 0) ∧
      Continuous (realLineRepresentative F) ∧
      (∀ x, Tendsto (fun n ↦ fields.vorticity x (τ n)) l
        (𝓝 (realLineRepresentative F x))) ∧
      Function.Odd (realLineRepresentative F) ∧
      tsupport (realLineRepresentative F) ⊆ Icc (-10) 10 ∧
      HasCompactSupport (realLineRepresentative F) ∧
      (∀ x ∉ Ioo (-10 : ℝ) 10, realLineRepresentative F x = 0) ∧
      realLineRepresentative F (1 / 800) ≤ -(1 / 1000 : ℝ) ∧
      F ≠ 0 ∧ realLineRepresentative F ≠ 0 ∧
      0 < ∫ x, realLineRepresentative F x ^ 2 := by
  have hbaseRep (n : ι) :
      (realLineCoordinateCLM (baseIndex 1 1) (f n) : ℝ → ℝ) =ᵐ[volume]
        (fun x ↦ fields.vorticity x (τ n)) :=
    hrep n ▸ realLineCoordinate_ae_representative (f n)
  obtain ⟨limit, hlimit⟩ := cauchy_map_iff_exists_tendsto.mp
    (cauchy_vorticity_of_weightedPerturbation_tendsto
      hbaseRep hfinite hweighted hodd hsupport)
  have hexterior : ∀ᶠ n in l, ∀ x ∉ Icc (-10 : ℝ) 10,
      fields.vorticity x (τ n) = 0 := by
    filter_upwards [hodd, hsupport] with n ho hs
    intro x hx
    by_cases hleft : x < -10
    · have hz := hs (-x) (by linarith)
      exact neg_eq_zero.mp ((ho x).symm.trans hz)
    · exact hs x (le_of_not_ge fun hright ↦ hx ⟨le_of_not_gt hleft, hright⟩)
  obtain ⟨F, c, u, hF, hbase, hrest⟩ :=
    hsol.exists_nonzero_stationary_limit_of_weighted_bound
      hτ hrep hnormalized hcl hcw hbound ht hlimit hdecay
      hodd hexterior henergy hderivativeBound
  exact ⟨F, c, u, hF, hbase ▸ hlimit, hrest⟩

/-- The paper-energy bound supplies the uniform H¹ estimate and the
nonvanishing margin. The same stationary graph represents both L² limits,
with the weighted-limit identity stated almost everywhere on `(0,10)`.
The limiting normalization rate retains the certified negative margin. -/
theorem IsClassicalRescaledSolutionOn.exists_nonzero_stationary_limit_of_spatialSlice
    {fields : Fields} {cl cw : ℝ → ℝ} {times : Set ℝ}
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw times)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {τ : ι → ℝ} (hτ : ∀ n, τ n ∈ times)
    {f : ι → W^{1,2}(ℝ^1)}
    (hrep : ∀ n, realLineRepresentative (f n) = fun x ↦ fields.vorticity x (τ n))
    (slice : ∀ n, SpatialSlice fields.vorticity (τ n))
    (hnormalized : ∀ n, fields.velocity 0 (τ n) = 0)
    (hcl : ∀ n, cl (τ n) = -fields.velocity 10 (τ n) / 10)
    (hcw : ∀ n, cw (τ n) = cl (τ n))
    (ht : ∀ n, MemLp (fun x ↦ deriv (fields.vorticity x) (τ n)) 2 volume)
    (hfinite : ∀ n, MemLp (weightedPerturbation fields.vorticity (τ n)) 2 ν)
    {weightedLimit : Lp ℝ 2 ν}
    (hweighted : Tendsto
      (fun n ↦ (hfinite n).toLp (weightedPerturbation fields.vorticity (τ n)))
      l (𝓝 weightedLimit))
    (hdecay : Tendsto
      (fun n ↦ (ht n).toLp (fun x ↦ deriv (fields.vorticity x) (τ n))) l (𝓝 0)) :
    ∃ (F : W^{1,2}(ℝ^1)) (c : ℝ) (u : ℝ → ℝ),
      ‖F‖ ≤ ‖interpolatedProfileH1 exactSlopes‖ +
        (√(1300 : ℝ) + √(500000 / 97 : ℝ)) * Certificates.energyThreshold ∧
      Tendsto (fun n ↦ realLineCoordinateCLM (baseIndex 1 1) (f n)) l
        (𝓝 (realLineCoordinateCLM (baseIndex 1 1) F)) ∧
      (weightedLimit : ℝ → ℝ) =ᵐ[ν]
        (fun x ↦ (realLineRepresentative F x - f₀ x) * √(weight x)) ∧
      c ≤ -67 / 100 ∧ c < 0 ∧
      Tendsto (cl ∘ τ) l (𝓝 c) ∧ Tendsto (cw ∘ τ) l (𝓝 c) ∧
      Continuous u ∧ u 0 = 0 ∧
      Evolution.HasWeakTimeDerivativeOn univ u (deriv u) ∧
      IsHilbertPair (realLineRepresentative F) (deriv u) ∧
      (∀ x, Tendsto (fun n ↦ fields.velocity x (τ n)) l (𝓝 (u x))) ∧
      c = -u 10 / 10 ∧
      (∀ᵐ x ∂volume, stationaryResidual 1 c c (realLineRepresentative F) u x = 0) ∧
      Continuous (realLineRepresentative F) ∧
      (∀ x, Tendsto (fun n ↦ fields.vorticity x (τ n)) l
        (𝓝 (realLineRepresentative F x))) ∧
      Function.Odd (realLineRepresentative F) ∧
      tsupport (realLineRepresentative F) ⊆ Icc (-10) 10 ∧
      HasCompactSupport (realLineRepresentative F) ∧
      (∀ x ∉ Ioo (-10 : ℝ) 10, realLineRepresentative F x = 0) ∧
      realLineRepresentative F (1 / 800) ≤ -(1 / 1000 : ℝ) ∧
      F ≠ 0 ∧ realLineRepresentative F ≠ 0 ∧
      0 < ∫ x, realLineRepresentative F x ^ 2 := by
  have hbound (n : ι) :
      ‖f n‖ ≤ ‖interpolatedProfileH1 exactSlopes‖ +
        (√(1300 : ℝ) + √(500000 / 97 : ℝ)) * Certificates.energyThreshold :=
    norm_le_of_weightedEnergySquared (f n) (hrep n)
      ((slice n).regular.of_le (by norm_num)) (slice n).odd (slice n).support
      (by norm_num [Certificates.energyThreshold])
      (slice n).spatial_energy (slice n).energy_bound
  have hderivativeBound (n : ι) :
      (∫ x in Ioo 0 10,
        deriv (fun y ↦ fields.vorticity y (τ n) - f₀ y) x ^ 2 * ψ x) ≤ 97 / 100 := by
    have hsmall := (slice n).energy_bound
    have hnonneg : 0 ≤ ∫ x in Ioo 0 10,
        (fields.vorticity x (τ n) - f₀ x) ^ 2 * weight x :=
      integral_weighted_sq_nonneg (fun _ hx ↦ (weight_pos hx).le)
    change (∫ x in Ioo 0 10, (fields.vorticity x (τ n) - f₀ x) ^ 2 * weight x) +
      (1 / 50) * (∫ x in Ioo 0 10,
        deriv (fun y ↦ fields.vorticity y (τ n) - f₀ y) x ^ 2 * ψ x) ≤
      Certificates.energyThreshold ^ 2 at hsmall
    norm_num [Certificates.energyThreshold] at hsmall
    linarith
  obtain ⟨F, c, u, hF, hbase, hrest⟩ :=
    hsol.exists_nonzero_stationary_limit_of_weighted_tendsto
      hτ hrep hnormalized hcl hcw hbound ht hfinite hweighted hdecay
      (Eventually.of_forall fun n ↦ (slice n).odd)
      (Eventually.of_forall fun n ↦ (slice n).support)
      (Eventually.of_forall fun n ↦ (slice n).spatial_energy.derivative)
      (Eventually.of_forall hderivativeBound)
  have hc : c ≤ -67 / 100 :=
    hsol.limitRate_le_neg (Eventually.of_forall hτ) (Eventually.of_forall hnormalized)
      (Eventually.of_forall hcl) (Eventually.of_forall slice) hrest.1
  refine ⟨F, c, u, hF, hbase, ?_, hc, hc.trans_lt (by norm_num), hrest⟩
  have hidentity :
      (weightedLimit : ℝ → ℝ) =ᵐ[ν]
        (fun x ↦ (realLineCoordinateCLM (baseIndex 1 1) F x - f₀ x) * √(weight x)) := by
    refine Lp.ae_eq_weighted_sub_of_tendsto_L2 Measure.restrict_le_self hbase hweighted
      (Eventually.of_forall fun n ↦ ?_)
    filter_upwards [(hfinite n).coeFn_toLp,
      ae_restrict_of_ae (realLineCoordinate_ae_representative (f n))] with x hx hrepn
    rw [hrep n] at hrepn
    simpa only [weightedPerturbation, hrepn] using hx
  filter_upwards [hidentity,
    ae_restrict_of_ae (realLineCoordinate_ae_representative F)] with x hx hrepF
  simpa only [hrepF] using hx

end DeGregorio

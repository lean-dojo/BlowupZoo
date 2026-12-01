/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.Perturbations.Energy
public import PDE.Fluid.DeGregorio.DynamicRescaling.Limit.Normalization
public import PDE.Spaces.Sobolev.GraphSpace.RealLine.Geometry

/-!
# A nonzero stationary graph from the rescaled trajectory

Strong convergence of the real L² bases and a uniform H¹ bound give one
limiting graph. The rescaled equation, the normalization, and L² decay of
the time derivative make its continuous representative stationary.
The paper's perturbation derivative bound gives the same representative a
negative first knot. Oddness and common support pass to the limit through the
real-line geometry lemmas.

The setting is the real-line case `a = 1` of Chen, Hou and Huang. The trajectory,
convergence, decay, and weighted energy estimates are hypotheses; the canonical
derivative-weight comparison is proved. Neither decay of the spatial derivative
of the time derivative nor strong H¹ convergence is needed.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.3, the identification of the limit as a steady state, which Section 4.4.1
  applies with `a = 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.GraphSpace
open DeGregorio.Profiles
open scoped Topology Sobolev

namespace DeGregorio

open LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- The normalized rescaled solution has a nonzero stationary limit
with the paper's negative first-knot margin and positive square integral.
The graph, stationary vorticity, and geometric conclusions share one witness.
Here `Evolution.HasWeakTimeDerivativeOn univ u (deriv u)` is the one-variable weak
derivative in the spatial variable `x`; the predicate is not specific to time. -/
theorem IsClassicalRescaledSolutionOn.exists_nonzero_stationary_limit_of_weighted_bound
    {fields : Fields} {cl cw : ℝ → ℝ} {times : Set ℝ}
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw times)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {τ : ι → ℝ} (hτ : ∀ n, τ n ∈ times)
    {f : ι → W^{1,2}(ℝ^1)} {fLimit : Lp ℝ 2 (volume : Measure ℝ)}
    (hrep : ∀ n, realLineRepresentative (f n) = fun x ↦ fields.vorticity x (τ n))
    (hnormalized : ∀ n, fields.velocity 0 (τ n) = 0)
    (hcl : ∀ n, cl (τ n) = -fields.velocity 10 (τ n) / 10)
    (hcw : ∀ n, cw (τ n) = cl (τ n))
    {B : ℝ} (hbound : ∀ n, ‖f n‖ ≤ B)
    (ht : ∀ n, MemLp (fun x ↦ deriv (fields.vorticity x) (τ n)) 2 volume)
    (hf : Tendsto (fun n ↦ realLineCoordinateCLM (baseIndex 1 1) (f n)) l (𝓝 fLimit))
    (hdecay : Tendsto
      (fun n ↦ (ht n).toLp (fun x ↦ deriv (fields.vorticity x) (τ n))) l (𝓝 0))
    (hodd : ∀ᶠ n in l, Function.Odd (fun x ↦ fields.vorticity x (τ n)))
    (hsupport : ∀ᶠ n in l, ∀ x ∉ Icc (-10 : ℝ) 10, fields.vorticity x (τ n) = 0)
    (henergy : ∀ᶠ n in l, IntegrableOn
      (fun x ↦ deriv (fun y ↦ fields.vorticity y (τ n) - f₀ y) x ^ 2 * ψ x) (Ioo 0 10))
    (hweighted : ∀ᶠ n in l, (∫ x in Ioo 0 10,
      deriv (fun y ↦ fields.vorticity y (τ n) - f₀ y) x ^ 2 * ψ x) ≤ 97 / 100) :
    ∃ (F : W^{1,2}(ℝ^1)) (c : ℝ) (u : ℝ → ℝ),
      ‖F‖ ≤ B ∧ realLineCoordinateCLM (baseIndex 1 1) F = fLimit ∧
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
  obtain ⟨F, hF, hbase⟩ := exists_h1_of_tendsto_realLineCoordinate f fLimit hbound hf
  have hconv : Tendsto (fun n ↦ realLineCoordinateCLM (baseIndex 1 1) (f n)) l
      (𝓝 (realLineCoordinateCLM (baseIndex 1 1) F)) := hbase ▸ hf
  obtain ⟨c, u, hcllim, hcwlim, hu, hu0, hweak, hpair, hvelocity, hrate, hstationary⟩ :=
    hsol.exists_normalized_stationary_limit_of_bounded_h1
      hτ hrep hnormalized hcl hcw hbound ht hconv hdecay
  have herror (n : ι) :
      (fun x ↦ (realLineCoordinateCLM (singleDerivIndex 1 0) (f n) x -
        deriv f₀ x) ^ 2 * ψ x) =ᵐ[volume.restrict (Ioo 0 10)]
      (fun x ↦ deriv (fun y ↦ fields.vorticity y (τ n) - f₀ y) x ^ 2 * ψ x) := by
    have hloc := locallyIntegrableOn_univ.mp
      (hasWeakTimeDerivativeOn_realLineCoordinates (f n)).locallyIntegrable_g
    have hd : ∀ᵐ x ∂volume, HasDerivAt (realLineRepresentative (f n))
        (realLineCoordinateCLM (singleDerivIndex 1 0) (f n) x) x :=
      SobolevSpace.Slices.ae_hasDerivAt_lineRepresentative_of_locallyIntegrable hloc
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    have hx' : x ∈ Ioo (-10 : ℝ) 10 := ⟨by linarith [hxI.1], hxI.2⟩
    have href : DifferentiableAt ℝ f₀ x :=
      ((contDiffOn_two_interpolatedProfile_exactSlopes.differentiableOn
        (by norm_num)) x hx').differentiableAt (isOpen_Ioo.mem_nhds hx')
    rw [hrep n] at hx
    have hderiv : deriv (fun y ↦ fields.vorticity y (τ n) - f₀ y) x =
        realLineCoordinateCLM (singleDerivIndex 1 0) (f n) x - deriv f₀ x :=
      (hx.sub href.hasDerivAt).deriv
    rw [hderiv]
  have hzero : ∀ᶠ n in l, realLineRepresentative (f n) 0 = 0 := by
    filter_upwards [hodd] with n hn
    rw [hrep n]
    exact hn.map_zero
  have henergy' : ∀ᶠ n in l, IntegrableOn
      (fun x ↦ (realLineCoordinateCLM (singleDerivIndex 1 0) (f n) x -
        deriv f₀ x) ^ 2 * ψ x) (Ioo 0 10) :=
    henergy.mono fun n hn ↦ hn.congr (herror n).symm
  have hweighted' : ∀ᶠ n in l, (∫ x in Ioo 0 10,
      (realLineCoordinateCLM (singleDerivIndex 1 0) (f n) x -
        deriv f₀ x) ^ 2 * ψ x) ≤ 97 / 100 :=
    hweighted.mono fun n hn ↦ (integral_congr_ae (herror n)).trans_le hn
  have hvalue := first_value_le_neg_of_weighted_L2_limit
    hbound hconv hzero
    (fun _ hx ↦ comparisonPsi_le_derivativeEnergyWeight_exactSlopes hx) henergy' hweighted'
  have hnegative : realLineRepresentative F (1 / 800) < 0 :=
    hvalue.trans_lt (by norm_num)
  have hFne : F ≠ 0 := by
    intro hzeroF
    have hz : realLineRepresentative F (1 / 800) = 0 := by
      change realLineRepresentativeEvalCLM (1 / 800) F = 0
      rw [hzeroF, map_zero]
    exact hnegative.ne hz
  have hrepne : realLineRepresentative F ≠ 0 := by
    intro hz
    exact hnegative.ne (congrFun hz (1 / 800))
  have hpositive : 0 < ∫ x, realLineRepresentative F x ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero ((continuous_realLineRepresentative F).pow 2)
      (memLp_realLineRepresentative F).integrable_sq (fun _ ↦ sq_nonneg _)
      (pow_ne_zero 2 hnegative.ne)
  have hodd' : ∀ᶠ n in l, ∀ᵐ x ∂volume,
      realLineCoordinateCLM (baseIndex 1 1) (f n) (-x) =
        -realLineCoordinateCLM (baseIndex 1 1) (f n) x := by
    filter_upwards [hodd] with n hn
    have hrefl := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
      |>.ae_eq_comp (realLineCoordinate_ae_representative (f n))
    filter_upwards [realLineCoordinate_ae_representative (f n), hrefl] with x hx hnx
    simp only [Function.comp_apply] at hnx
    rw [hx, hnx, hrep n]
    exact hn x
  have hsupport' : ∀ᶠ n in l,
      (realLineCoordinateCLM (baseIndex 1 1) (f n) : ℝ → ℝ)
        =ᵐ[volume.restrict (Icc (-10 : ℝ) 10)ᶜ] 0 := by
    filter_upwards [hsupport] with n hn
    filter_upwards [ae_restrict_of_ae (realLineCoordinate_ae_representative (f n)),
      ae_restrict_mem measurableSet_Icc.compl] with x hx hxI
    rw [hx, hrep n]
    exact hn x hxI
  have hs := tsupport_realLineRepresentative_subset_of_L2_tendsto
    hconv isClosed_Icc hsupport'
  have hvorticity (x : ℝ) :
      Tendsto (fun n ↦ fields.vorticity x (τ n)) l (𝓝 (realLineRepresentative F x)) := by
    simpa only [hrep] using tendsto_realLineRepresentative_eval_of_L2_tendsto hbound hconv x
  exact ⟨F, c, u, hF, hbase, hcllim, hcwlim, hu, hu0, hweak, hpair, hvelocity,
    hrate, hstationary, continuous_realLineRepresentative F, hvorticity,
    odd_realLineRepresentative_of_L2_tendsto hconv hodd', hs,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,
    fun x hx ↦ realLineRepresentative_eq_zero_outside_Ioo_of_L2_tendsto hconv hsupport' hx,
    hvalue, hFne, hrepne, hpositive⟩

end DeGregorio

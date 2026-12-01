/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Statement.Slices
public import PDE.Fluid.NavierStokes.LerayHopf

/-!
# The Leray–Hopf clauses without the weak form

For a suitable Leray–Hopf solution `sol` of the unforced problem with horizon one whose velocity
is smooth on the open slab, the velocity `velocity sol` with the classical gradient
`gradient sol` has the initial value, measurability, `L²_σ` slices, weak gradient and energy
inequality of Definition 1 (`LerayHopf.IsSolution`). The energy inequality is the library's,
moved to `ℝ≥0∞` with the stored weak gradient replaced by the classical one on every slice.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Definition 1: the solution spaces and the energy inequality of property 2.
-/

@[expose] public section

open MeasureTheory Set Function Filter IncompressibleFlow PDE.Common
open scoped ContDiff ENNReal Topology

namespace NavierStokes.Nonuniqueness.Statement

variable {u₀ : ℝ^3 → ℝ^3} {hu₀ : DistributionallyDivergenceFree u₀}
  {sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀)}

/-- Every time in `[0, 1]` belongs to the time interval of a solution whose horizon is one. -/
theorem mem_Icc_T (hT : (sol.T : ℝ) = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ Icc 0 (sol.T : ℝ) := by
  rwa [hT]

/-- The velocity at time zero is the datum almost everywhere. -/
theorem velocity_zero_ae_eq (hT : (sol.T : ℝ) = 1) : velocity sol 0 =ᵐ[volume] u₀ := by
  have h0 : (0 : ℝ) ∈ Icc 0 (sol.T : ℝ) := mem_Icc_T hT (left_mem_Icc.mpr zero_le_one)
  have h1 := sol.toLerayHopfSolution.toWeakSolution.velocityL2Slice_apply_ae h0
  have h2 := sol.toLerayHopfSolution.toWeakSolution.initialVelocityL2_apply_ae
  rw [sol.toLerayHopfSolution.velocityL2Slice_zero_eq_initial] at h1
  exact h1.symm.trans h2

/-- Every slice of `[0, 1]` is square integrable. -/
theorem memLp_velocity (hT : (sol.T : ℝ) = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (velocity sol t) 2 volume :=
  sol.velocity_memLp_at (mem_Icc_T hT ht)

/-- The pairing `∫ ⟨v, ∇ψ⟩` of the library is the pairing `∫ ψ'(x) (v x)` of the statement. -/
theorem weakDivergencePairingDensity_eq (v : ℝ^3 → ℝ^3) (ψ : ℝ^3 → ℝ) (x : ℝ^3) :
    weakDivergencePairingDensity v ψ x = fderiv ℝ ψ x (v x) := by
  rw [weakDivergencePairingDensity, real_inner_comm, inner_gradient_left]

/-- A field divergence-free in the sense of the library is divergence-free in the sense of the
statement. -/
theorem isDivergenceFree_of_distributionallyDivergenceFree {v : ℝ^3 → ℝ^3}
    (hv : DistributionallyDivergenceFree v) : LerayHopf.IsDivergenceFree v := fun φ hφ hφc ↦ by
  have h := (hv φ hφ hφc).2
  rw [weakDivergencePairing] at h
  simp only [weakDivergencePairingDensity_eq] at h
  exact h

/-- Every slice of `[0, 1]` is divergence-free in the sense of distributions. -/
theorem isDivergenceFree_velocity (hT : (sol.T : ℝ) = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LerayHopf.IsDivergenceFree (velocity sol t) :=
  isDivergenceFree_of_distributionallyDivergenceFree
    (sol.distributionallyDivergenceFree_at (mem_Icc_T hT ht))

/-- On a smooth slice the classical gradient is the weak gradient. -/
theorem isWeakGradient (hu : SmoothOnSlab sol) :
    LerayHopf.IsWeakGradient 1 (velocity sol) (gradient sol) := by
  refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht φ hφ hφc j ↦ ?_
  have hv := contDiff_velocity hu ht
  have hvc : Continuous (velocity sol t) := hv.continuous
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hvd : Differentiable ℝ (velocity sol t) := hv.differentiable (by simp)
  have hφ' : Continuous fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hv' : Continuous fun x ↦ fderiv ℝ (velocity sol t) x (EuclideanSpace.single j 1) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable ?_ ?_ ?_
    (fun x _ ↦ hφd x) (fun x _ ↦ hvd x)
  · exact (hφ'.smul hvc).integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) _).smul_right
  · exact (hφ.continuous.smul hv').integrable_of_hasCompactSupport hφc.smul_right
  · exact (hφ.continuous.smul hvc).integrable_of_hasCompactSupport hφc.smul_right

/-- On a slice of `(0, 1)` the squared Frobenius norm of the stored weak gradient is
`∑ⱼ ‖∂ⱼu‖²` almost everywhere. -/
theorem norm_du_sq_ae_eq (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ x ∂volume, ‖sol.Du (timeSpaceCons t x)‖ ^ 2 = ∑ j, ‖gradient sol t x j‖ ^ 2 := by
  filter_upwards [du_slice_ae_eq hu hT ht] with x hx
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i j]

/-- `½ ∫ ‖v‖²` in `ℝ≥0∞` for a square-integrable `v`. -/
theorem ofReal_half_integral_norm_sq {v : ℝ^3 → ℝ^3} (hv : MemLp v 2 volume) :
    ENNReal.ofReal (∫ x, (1 / 2 : ℝ) * ‖v x‖ ^ 2) = 2⁻¹ * ∫⁻ x, ‖v x‖ₑ ^ 2 := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hv.integrable_norm_pow (by norm_num)).const_mul _)
    (ae_of_all _ fun x ↦ by positivity)]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr two_ne_zero)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The energy inequality of Definition 1 at every `t ∈ [0, 1)`, from the library's. -/
theorem energyInequality (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    2⁻¹ * (∫⁻ x, ‖velocity sol t x‖ₑ ^ 2) +
        (∫⁻ s in Ioo 0 t, ∫⁻ x, ∑ j, ‖gradient sol s x j‖ₑ ^ 2) ≤
      2⁻¹ * ∫⁻ x, ‖u₀ x‖ₑ ^ 2 := by
  have htT : t ∈ Icc 0 (sol.T : ℝ) := mem_Icc_T hT ⟨ht.1, ht.2.le⟩
  have hE := sol.energy_inequality htT
  have hF : forceWork (unforcedProblem u₀ hu₀) sol.u t = 0 := by
    simp [forceWork, forcePowerDensity]
  rw [hF, add_zero, unforcedProblem_kinematicViscosity, one_mul] at hE
  have hK : ENNReal.ofReal (kineticEnergy sol.u t) = 2⁻¹ * ∫⁻ x, ‖velocity sol t x‖ₑ ^ 2 :=
    ofReal_half_integral_norm_sq (memLp_velocity hT ⟨ht.1, ht.2.le⟩)
  have hK₀ : ENNReal.ofReal (initialKineticEnergy (unforcedProblem u₀ hu₀)) =
      2⁻¹ * ∫⁻ x, ‖u₀ x‖ₑ ^ 2 :=
    ofReal_half_integral_norm_sq sol.initialVelocity_memLp
  have hDi : IntegrableOn (weakGradientDissipation sol.Du) (Icc 0 t) :=
    sol.weakGradientDissipation_integrableOn.mono_set (Icc_subset_Icc_right htT.2)
  have hD0 : ∀ s, 0 ≤ weakGradientDissipation sol.Du s := fun s ↦
    integral_nonneg fun x ↦ by simp only [weakGradientDissipationDensity]; positivity
  have hD : ENNReal.ofReal (∫ s in Icc 0 t, weakGradientDissipation sol.Du s) =
      ∫⁻ s in Ioo 0 t, ∫⁻ x, ∑ j, ‖gradient sol s x j‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ hD0),
      ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have hsT : s ∈ Ioc 0 (sol.T : ℝ) := ⟨hs.1, by rw [hT]; exact hs1.2.le⟩
    have hint : Integrable (weakGradientDissipationDensity sol.Du s) :=
      sol.toLerayHopfSolution.toWeakSolution.weakGradientDissipationDensity_integrable_at hsT
    rw [weakGradientDissipation, ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ by simp only [weakGradientDissipationDensity]; positivity)]
    refine lintegral_congr_ae ?_
    filter_upwards [norm_du_sq_ae_eq hu hT hs1] with x hx
    change ENNReal.ofReal (‖sol.Du (timeSpaceCons s x)‖ ^ 2) = _
    rw [hx, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hKn : 0 ≤ kineticEnergy sol.u t := integral_nonneg fun x ↦ by
    simp only [kineticEnergyDensity, specificKineticEnergy]; positivity
  have hDn : 0 ≤ ∫ s in Icc 0 t, weakGradientDissipation sol.Du s :=
    setIntegral_nonneg measurableSet_Icc fun s _ ↦ hD0 s
  rw [← hK, ← hK₀, ← hD, ← ENNReal.ofReal_add hKn hDn]
  exact ENNReal.ofReal_le_ofReal hE

end NavierStokes.Nonuniqueness.Statement

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Statement.Distinct
public import NavierStokes.Nonuniqueness.Statement.Suitable
public import PDE.Fluid.NavierStokes.Nonuniqueness.UnstableProfile
import NavierStokes.Nonuniqueness.EndpointIntegrability
import NavierStokes.Nonuniqueness.TerminalRegularity
import PDE.Fluid.NavierStokes.ClassicalEnergy.LerayHopf
import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalSolution

/-!
# The nonuniqueness argument from an unstable profile

`Statement.of_unstableProfile` proves `NavierStokes.Nonuniqueness.Statement` from every unstable
profile. The datum and the suitable Leray–Hopf solutions are those of `of_unstableProfile`: the
far field `‖x‖⁻¹ A(x)` localized at the threshold radius, and the physical velocities of the
ancient family with the Riesz pressures of their slices, for the parameters `1 / (n + 2)`. In the
variables `(t, x)`, each solution with its classical gradient satisfies Definition 1
(`isSolution`) and Remark 1 (`isSuitable`); its velocity is smooth on `(0, 1] × ℝ³`
(`contDiffOn_physicalVelocity_Ioc`) and has finite mixed norms `Lˢ(0, 1; Lᵠ)` for every pair
`q ≥ 2`, `s ≥ 1` with `3/q + 2/s > 1`, infinite exponents included
(`eLpNorm_eLpNorm_velocitySlice_lt_top`); and distinct parameters give velocities that
differ on a set of positive measure, as their slices at time one differ
(`velocityL2Slice_one_eq_of_ae_eq`).


## The proof in steps

The numerical construction supplies an `UnstableProfile` in the root module
`NavierStokes.Nonuniqueness`. The argument below applies to every such profile; the numerical
certificates are not assumptions on any of its later steps.

1. Choose the localization radius at the ancient-family threshold.
2. Use the homogeneous far field and its smoothness away from the origin to localize the datum
   without creating divergence (`distributionallyDivergenceFree_localizedDatum`).
3. For each parameter in `[0, 1]`, the ancient family gives a classical physical solution
   (`physical_classical`).
4. Its energy bounds and strong common initial trace give a suitable Leray–Hopf solution
   (`suitableLerayHopf_of_classical`, `physical_classicalEnergyClass`, `physical_trace`).
5. Identify the time-one `L²` slice of this solution with the physical velocity.
6. Transfer the physical velocity and pressure regularity to the chosen library solutions.
7. Assemble the compact datum, its divergence-free property, its smoothness off the origin and
   its `Lᵠ` bounds for `q < 3`.
8. Choose the distinct parameters `1 / (n + 2)` and use `isSolution` and `isSuitable` to recover
   Definition 1 and Remark 1 in the paper's variables.
9. Include the terminal time in the positive-time smoothness assertion
   (`contDiffOn_physicalVelocity_Ioc`).
10. Restrict the endpoint mixed-norm estimate to the open time interval
    (`eLpNorm_eLpNorm_velocitySlice_lt_top`).
11. Equal spacetime velocities would have equal time-one slices and hence equal parameters
    (`velocityL2Slice_one_eq_of_ae_eq`, `eq_of_velocitySlice_physicalVelocity_one_ae_eq`).

The proof of `of_unstableProfile` performs these steps in order. The bridges to the paper's
solution classes are proved in `Statement.Suitable`; endpoint regularity, mixed norms and
distinctness have separate modules.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3). The proof of Theorem 1 in Section 2.2.
* H. Jia and V. Šverák, *Are the incompressible 3d Navier–Stokes equations locally ill-posed in
  the natural energy space?*, J. Funct. Anal. 268 (2015), no. 12, 3734–3766,
  [doi:10.1016/j.jfa.2015.04.006](https://doi.org/10.1016/j.jfa.2015.04.006).
  Sufficient conditions for non-uniqueness in terms of spectral properties of a linear operator
  associated to a scale-invariant solution.
-/

public section

open MeasureTheory Set Function Filter IncompressibleFlow PDE.Common
open scoped ContDiff ENNReal Topology

namespace NavierStokes.Nonuniqueness.Statement

/-- The parameters `1 / (n + 2)` of `[0, 1]`. -/
private noncomputable def parameter (n : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨1 / (n + 2), by positivity, by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

/-- Distinct indices give distinct parameters. -/
private theorem parameter_injective : Injective parameter := fun m n h ↦ by
  have h' : (1 : ℝ) / (m + 2) = 1 / (n + 2) := congrArg Subtype.val h
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, one_mul] at h'
  exact_mod_cast (add_left_inj 2).mp h'.symm

/-- **The statement from an unstable profile.** The datum and the solutions of
`of_unstableProfile` at the parameters `1 / (n + 2)`, in the variables `(t, x)` with their
classical gradients, satisfy `Statement`. -/
theorem of_unstableProfile (D : UnstableProfile) : Statement := by
  -- The threshold gives one radius and one datum for the entire family.
  set R := D.ancientThreshold
  have hR : D.ancientThreshold ≤ R := le_rfl
  have hR0 : 0 < R := lt_of_lt_of_le one_pos D.one_le_ancientThreshold
  have hhom : ∀ x (c : ℝ), 0 < c → ‖c • x‖⁻¹ • D.A (c • x) = c⁻¹ • (‖x‖⁻¹ • D.A x) :=
    fun x _ hc ↦ D.farField_smul x hc
  have hsmooth : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ ‖y‖⁻¹ • D.A y) x :=
    fun _ hx ↦ D.contDiffAt_farField hx
  have hu₀ := distributionallyDivergenceFree_localizedDatum hR0 hhom hsmooth
    D.datum_divergenceFree
  -- Classical energy bounds and the common strong trace supply the Leray–Hopf objects.
  have hsol (s : Icc (0 : ℝ) 1) : ∃ sol : SuitableLerayHopfSolution
      (unforcedProblem (localizedDatum (fun x ↦ ‖x‖⁻¹ • D.A x) R) hu₀),
      sol.u = physicalVelocity D R s ∧ sol.p = physicalPressure D R s ∧ (sol.T : ℝ) = 1 := by
    have h := physical_classical hR s.2 hu₀
    exact suitableLerayHopf_of_classical hu₀ _ _ 1 (fun z hz ↦ ⟨(h z hz).1, (h z hz).2.1⟩)
      (fun z hz ↦ (h z hz).2.2.2) (fun z hz ↦ (h z hz).2.2.1)
      (physical_classicalEnergyClass hR s.2)
      (fun x ↦ physicalVelocity_timeSpaceCons_of_nonpos D R s le_rfl x) (physical_trace hR0)
  choose sol hu hp hT using hsol
  -- Distinctness is detected by the time-one slices, which are well defined in L².
  have hslice (s : Icc (0 : ℝ) 1) :
      ((sol s).toPressureRepresentativeLerayHopfSolution.toLerayHopfSolution.toWeakSolution
        |>.velocityL2Slice 1 : ℝ^3 → ℝ^3) =ᵐ[volume]
        IncompressibleFlow.velocitySlice (physicalVelocity D R s) 1 := by
    rw [← hu s]
    exact WeakSolution.velocityL2Slice_apply_ae _
      (show (1 : ℝ) ∈ Icc 0 ((sol s).T : ℝ) by rw [hT s]; exact right_mem_Icc.mpr zero_le_one)
  have hreg (s : Icc (0 : ℝ) 1) (z) (hz : z ∈ finiteTimeDomain 3 1) :
      ContDiffAt ℝ (⊤ : ℕ∞) (sol s).u z ∧ ContDiffAt ℝ (⊤ : ℕ∞) (sol s).p z := by
    rw [hu s, hp s]
    exact ⟨(physical_classical hR s.2 hu₀ z hz).1, (physical_classical hR s.2 hu₀ z hz).2.1⟩
  -- Translate the family into the paper's solution classes, retaining the endpoint claims.
  unfold Statement
  refine ⟨_, hasCompactSupport_localizedDatum hR0,
    isDivergenceFree_of_distributionallyDivergenceFree hu₀,
    fun x hx ↦ (contDiffAt_localizedDatum (hsmooth x hx)).contDiffWithinAt,
    fun q hq ↦ D.memLp_localizedDatum hR0 hq, fun n ↦ velocity (sol (parameter n)),
    fun n ↦ pressure (sol (parameter n)), fun n ↦ gradient (sol (parameter n)),
    fun n ↦ ⟨isSolution (fun z hz ↦ (hreg _ z hz).1) (hT _),
      isSuitable (fun z hz ↦ (hreg _ z hz).1) (fun z hz ↦ (hreg _ z hz).2) (hT _), ?_,
      fun q s hq2 hs1 hqs ↦ ?_⟩, fun m n hmn hae ↦ hmn (parameter_injective ?_)⟩
  · change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ^3 ↦ (sol (parameter n)).u (timeSpaceCons p.1 p.2)) _
    rw [hu]
    exact contDiffOn_physicalVelocity_Ioc D hR (parameter n).2
  · refine lt_of_le_of_lt (eLpNorm_mono_measure _
      (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)) ?_
    change eLpNorm (fun t ↦ eLpNorm (IncompressibleFlow.velocitySlice
      (sol (parameter n)).u t) q volume) s _ < ⊤
    rw [hu]
    exact eLpNorm_eLpNorm_velocitySlice_lt_top D _ hR0 hq2 hs1 hqs
  · have h1 := velocityL2Slice_one_eq_of_ae_eq (hT _) (hT _) hae
    have h2 := hslice (parameter m)
    rw [h1] at h2
    exact Subtype.ext (eq_of_velocitySlice_physicalVelocity_one_ae_eq hR (parameter m).2
      (parameter n).2 (h2.symm.trans (hslice (parameter n))))

end NavierStokes.Nonuniqueness.Statement

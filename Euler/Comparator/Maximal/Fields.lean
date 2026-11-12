/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Comparator.Maximal.SingularityNorms
import Euler.LocalTheory.Energy.Kinetic

/-!
# The maximal fields in the challenge's convention

The Comparator statement `Euler.exists_compact_smooth_euler_singularity` asks for fields
`v : ℝ³ → ℝ → ℝ³` and `p : ℝ³ → ℝ → ℝ`, position first and defined at every real time.
`maximalVelocityExtension` and `maximalPressureExtension` are the maximal velocity and pressure of
a finite lifespan, set to zero outside `[0, T*)`; the statement only evaluates them on `[0, T*)`.
With the norm identities of `Euler.Comparator.Maximal.SingularityNorms`, the assertions of
Theorem 1.1 transfer to these fields: a bounded energy, a bounded `C¹` norm and an integrable
vorticity supremum on every `[0, T]` with `T < T*`, the infinite limsup of the `C¹` norm and of
`sup ‖∇v‖` at `T*` (from `EulerOrdinarySobolev.FiniteLifespan.maximalC1Norm_limsup` and
`EulerOrdinarySobolev.FiniteLifespan.maximalGradientNorm_limsup`), and the divergent vorticity
integral (from `EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top`).

## Main definitions

* `Euler.ComparatorBridge.maximalVelocityExtension`
* `Euler.ComparatorBridge.maximalPressureExtension`

## Main results

* `Euler.ComparatorBridge.maximalVelocityExtension_bounded_energy`
* `Euler.ComparatorBridge.maximalVelocityExtension_c1_locally_bounded`
* `Euler.ComparatorBridge.maximalVelocityExtension_vorticity_locally_integrable`
* `Euler.ComparatorBridge.maximalVelocityExtension_c1_limsup`
* `Euler.ComparatorBridge.maximalVelocityExtension_gradient_locally_bounded`
* `Euler.ComparatorBridge.maximalVelocityExtension_gradient_limsup`
* `Euler.ComparatorBridge.maximalVelocityExtension_vorticity_integral`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev EulerMeanSobolevBoundedField
open scoped ENNReal Topology ContDiff

namespace Euler.ComparatorBridge

variable {A : SmoothL2Field Space} (L : FiniteLifespan A)

/-- The maximal velocity as a field on all of ℝ³ × ℝ, set to zero outside `[0,T*)`. -/
def maximalVelocityExtension (x : Space) (t : ℝ) : Space :=
  if ht : t ∈ Ico (0 : ℝ) L.duration then L.maximalVelocity ⟨t, ht⟩ x else 0

/-- The maximal pressure as a field on all of ℝ³ × ℝ, set to zero outside `[0,T*)`. -/
def maximalPressureExtension (x : Space) (t : ℝ) : ℝ :=
  if ht : t ∈ Ico (0 : ℝ) L.duration then L.maximalPressure ⟨t, ht⟩ x else 0

/-- On the lifespan the extension is the maximal velocity. -/
theorem maximalVelocityExtension_eq (t : L.Time) :
    (maximalVelocityExtension L · (t : ℝ)) = L.maximalVelocity t := by
  funext x
  simp only [maximalVelocityExtension, dite_eq_left t.property]

/-- On the lifespan the extension is the maximal pressure. -/
theorem maximalPressureExtension_eq (t : L.Time) :
    (maximalPressureExtension L · (t : ℝ)) = L.maximalPressure t := by
  funext x
  simp only [maximalPressureExtension, dite_eq_left t.property]

/-- The extension starts at the initial field. -/
theorem maximalVelocityExtension_initial : (maximalVelocityExtension L · 0) = A.field :=
  (maximalVelocityExtension_eq L L.initialTime).trans L.maximalVelocity_initial

/-- The velocity extension is divergence free at every time, including its zero slices outside
`[0, T*)`. -/
theorem maximalVelocityExtension_divergence (t : ℝ) (x : Space) :
    Euler.divergence (maximalVelocityExtension L · t) x = 0 := by
  by_cases ht : t ∈ Ico 0 L.duration
  · rw [maximalVelocityExtension_eq L ⟨t, ht⟩]
    exact L.maximalVelocity_divergence ⟨t, ht⟩ x
  · have hz : (maximalVelocityExtension L · t) = fun _ ↦ 0 := by
      funext y
      simp only [maximalVelocityExtension, dite_eq_right ht]
    rw [hz]
    simp [Euler.divergence]

/-- The challenge's C¹ norm of a maximal slice is the ordinary C¹ norm. -/
private theorem velocityC1Norm_maximal (t : L.Time) :
    Euler.velocityC1Norm (maximalVelocityExtension L · (t : ℝ)) =
      ENNReal.ofReal (L.maximalC1Norm t) := by
  rw [maximalVelocityExtension_eq]
  exact velocityC1Norm_eq (L.maximalField t)

/-- The challenge's vorticity supremum of a maximal slice is the ordinary vorticity norm. -/
private theorem vorticityNorm_maximal (t : L.Time) :
    Euler.vorticityNorm (maximalVelocityExtension L · (t : ℝ)) =
      ENNReal.ofReal (L.maximalVorticityNorm t) := by
  rw [maximalVelocityExtension_eq]
  exact vorticityNorm_eq (L.maximalField t)

/-- The same identity at a real time in `[0,T*)`, in terms of the vorticity density. -/
private theorem vorticityNorm_maximal_density (t : ℝ) (ht : t ∈ Ico 0 L.duration) :
    Euler.vorticityNorm (maximalVelocityExtension L · t) =
      ENNReal.ofReal (L.maximalVorticityDensity t) := by
  exact (vorticityNorm_maximal L ⟨t, ht⟩).trans
    (congrArg ENNReal.ofReal (L.maximalVorticityDensity_eq ⟨t, ht⟩)).symm

/-- Kinetic energy is conserved along the maximal solution. -/
private theorem maximalField_kineticEnergy (t : L.Time) :
    ‖(L.maximalField t).toLp‖ ^ 2 = ‖A.toLp‖ ^ 2 := by
  change ‖((L.evolution (L.intermediateHorizon t) (L.intermediateHorizon_pos t)
    (L.intermediateHorizon_lt t)).velocity (L.intermediateTime t)).toLp‖ ^ 2 = _
  rw [Evolution.kineticEnergy_conserved, L.evolution_initial]

/-- The energy integral of each slice of the extension equals the initial energy. -/
private theorem maximalVelocityExtension_energy (t : ℝ) (ht : t ∈ Ico 0 L.duration) :
    (∫ x, ‖maximalVelocityExtension L x t‖ ^ 2) = ‖A.toLp‖ ^ 2 := by
  have he := field_inner (L.maximalField ⟨t, ht⟩) (L.maximalField ⟨t, ht⟩)
  have hf : (∫ x, ‖(L.maximalField ⟨t, ht⟩).field x‖ ^ 2) =
      ‖(L.maximalField ⟨t, ht⟩).toLp‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using he.symm
  have hx := congrFun (maximalVelocityExtension_eq L ⟨t, ht⟩)
  calc
    _ = ∫ x, ‖(L.maximalField ⟨t, ht⟩).field x‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall (fun x ↦ congrArg (fun a : Space ↦ ‖a‖ ^ 2) (hx x)))
    _ = ‖A.toLp‖ ^ 2 := hf.trans (maximalField_kineticEnergy L ⟨t, ht⟩)

/-- The energy of the extension is uniformly bounded on the lifespan. -/
theorem maximalVelocityExtension_bounded_energy :
    ∃ E : ℝ, ∀ t ∈ Ico (0 : ℝ) L.duration,
      (∫ x, ‖maximalVelocityExtension L x t‖ ^ 2) < E := by
  refine ⟨‖A.toLp‖ ^ 2 + 1, ?_⟩
  intro t ht
  rw [maximalVelocityExtension_energy L t ht]
  exact lt_add_one _

/-- The C¹ norm of the extension stays bounded on every `[0,S]` with `S < T*`. -/
theorem maximalVelocityExtension_c1_locally_bounded
    (S : ℝ) (_hS : 0 < S) (hSL : S < L.duration) :
    (⨆ t ∈ Icc (0 : ℝ) S, Euler.velocityC1Norm (maximalVelocityExtension L · t)) < ⊤ := by
  have hc : Continuous (fun t : Icc (0 : ℝ) S ↦
      L.maximalC1Norm (L.shorterTime S hSL t)) :=
    L.maximalC1Norm_continuous.comp
      (continuous_subtype_val.subtype_mk (fun t ↦ ⟨t.property.1, t.property.2.trans_lt hSL⟩))
  obtain ⟨M, hM⟩ := (isCompact_range hc).bddAbove
  apply lt_of_le_of_lt (b := ENNReal.ofReal M) _ ENNReal.ofReal_lt_top
  refine iSup_le (fun t ↦ iSup_le (fun ht ↦ ?_))
  exact (velocityC1Norm_maximal L (L.shorterTime S hSL ⟨t, ht⟩)).le.trans
    (ENNReal.ofReal_le_ofReal (hM ⟨⟨t, ht⟩, rfl⟩))

/-- The vorticity supremum of the extension is integrable on every `[0,S)` with `S < T*`. -/
theorem maximalVelocityExtension_vorticity_locally_integrable
    (S : ℝ) (hS : 0 < S) (hSL : S < L.duration) :
    (∫⁻ t in Ico (0 : ℝ) S, Euler.vorticityNorm (maximalVelocityExtension L · t)) < ⊤ := by
  have he : (∫⁻ t in Ico (0 : ℝ) S, Euler.vorticityNorm (maximalVelocityExtension L · t)) =
      ∫⁻ t in Ico (0 : ℝ) S, ENNReal.ofReal (L.maximalVorticityDensity t) := by
    apply setLIntegral_congr_fun measurableSet_Ico
    intro t ht
    exact vorticityNorm_maximal_density L t ⟨ht.1, ht.2.trans hSL⟩
  rw [he, ← ofReal_integral_eq_lintegral_ofReal
    ((L.maximalVorticityDensity_continuousOn S hS hSL).integrableOn_Icc.mono_set
      Ico_subset_Icc_self)
    (Eventually.of_forall L.maximalVorticityDensity_nonneg)]
  exact ENNReal.ofReal_lt_top

/-- The C¹ norm of the extension has infinite limsup as `t` increases to `T*`. -/
theorem maximalVelocityExtension_c1_limsup :
    Filter.limsup (fun t : ℝ ↦ Euler.velocityC1Norm (maximalVelocityExtension L · t))
      (𝓝[<] L.duration) = ⊤ := by
  rw [← L.map_time_atTop, ← Filter.limsup_comp, ← L.endpointFilter_eq_atTop]
  simpa only [Function.comp_def, velocityC1Norm_maximal] using L.maximalC1Norm_limsup

/-- On the maximal lifespan, the spatial supremum of `‖Dv(x,t)‖` is the ordinary
gradient norm of the maximal field at time `t`. -/
private theorem gradientSup_maximal (t : L.Time) :
    (⨆ x, ENNReal.ofReal ‖fderiv ℝ (maximalVelocityExtension L · (t : ℝ)) x‖) =
      ENNReal.ofReal (L.maximalGradientNorm t) := by
  rw [maximalVelocityExtension_eq]
  exact iSup_ofReal_norm_fderiv_eq (L.maximalField t)

/-- The gradient part of the C¹ norm is bounded on every closed interval
`[0,S]` with `S < T*`. -/
theorem maximalVelocityExtension_gradient_locally_bounded
    (S : ℝ) (hS : 0 < S) (hSL : S < L.duration) :
    (⨆ t ∈ Icc (0 : ℝ) S,
      ⨆ x, ENNReal.ofReal ‖fderiv ℝ (maximalVelocityExtension L · t) x‖) < ⊤ := by
  refine lt_of_le_of_lt ?_ (maximalVelocityExtension_c1_locally_bounded L S hS hSL)
  exact iSup₂_mono fun t _ ↦ le_add_self

/-- Gradient-only breakdown: `limsup_{t → T*⁻} sup_x ‖Dv(x,t)‖ = ∞`. -/
theorem maximalVelocityExtension_gradient_limsup :
    Filter.limsup (fun t : ℝ ↦
        ⨆ x, ENNReal.ofReal ‖fderiv ℝ (maximalVelocityExtension L · t) x‖)
      (𝓝[<] L.duration) = ⊤ := by
  rw [← L.map_time_atTop, ← Filter.limsup_comp, ← L.endpointFilter_eq_atTop]
  simpa only [Function.comp_def, gradientSup_maximal] using L.maximalGradientNorm_limsup

/-- The vorticity supremum of the extension has infinite integral over `[0,T*)`. -/
theorem maximalVelocityExtension_vorticity_integral :
    (∫⁻ t in Ico (0 : ℝ) L.duration, Euler.vorticityNorm (maximalVelocityExtension L · t)) = ⊤ := by
  rw [setLIntegral_congr_fun measurableSet_Ico (vorticityNorm_maximal_density L)]
  exact L.vorticity_lintegral_eq_top

end Euler.ComparatorBridge

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Time.Origin
public import PDE.Analysis.Fourier.HilbertTransform.Parametric.Continuity

/-!
# Joint continuity of the differentiated fields

The transport formula and mixed traces give joint continuity of the time
vorticity and its spatial derivative. Uniform compact Lipschitz bounds pass
this continuity through the Hilbert transform and its primitive. The second
time production is consequently jointly continuous at positive times.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open _root_.DeGregorio
open scoped NNReal Topology

namespace DeGregorio.Dynamics

private theorem continuous_slab_inclusion (T : ℝ) :
    Continuous (fun z : ℝ × Ioo (0 : ℝ) T ↦
      (z.1, (⟨z.2, Ioo_subset_Icc_self z.2.property⟩ : Icc (0 : ℝ) T))) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

/-- The time vorticity is jointly continuous on the open local slab. -/
private theorem LocalInitialization.continuous_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) :
    Continuous (fun z : ℝ × Ioo (0 : ℝ) p.duration ↦
      deriv (p.fields.vorticity z.1) z.2) := by
  have hc := (p.trajectory.continuous_transport_rhs
    p.continuous_spatial_deriv p.continuous_velocity_deriv).comp
      (continuous_slab_inclusion p.duration)
  apply hc.congr
  intro z
  symm
  simpa only [Function.comp_apply, one_mul] using
    eq_sub_of_add_eq (p.trajectory.solution.transport (x := z.1) z.2.property)

/-- The two mixed derivatives have jointly continuous spatial traces. -/
theorem LocalInitialization.continuous_spatial_deriv_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) :
    Continuous (fun z : ℝ × Ioo (0 : ℝ) p.duration ↦
      deriv (fun y ↦ deriv (p.fields.vorticity y) z.2) z.1) :=
  (p.continuous_derivative_transport_rhs.comp
    (continuous_slab_inclusion p.duration)).congr fun z ↦
      (p.hasDerivAt_spatial_deriv_time z.1 z.2.property).deriv.symm

/-- The principal value of the time vorticity is jointly continuous.
All uniform bounds used in dominated convergence come from the initializer. -/
private theorem LocalInitialization.continuous_hilbertPV_time_vorticity
    {ε : ℝ} (p : LocalInitialization ε) :
    Continuous (fun z : ℝ × Ioo (0 : ℝ) p.duration ↦
      hilbertPV (fun y ↦ deriv (p.fields.vorticity y) z.2) z.1) := by
  obtain ⟨K, hK⟩ := p.exists_lipschitzWith_time_vorticity
  obtain ⟨B, _, hB⟩ := p.exists_time_vorticity_bound
  apply continuous_hilbertPV_of_uniform_bounds
    (q := fun t : Ioo (0 : ℝ) p.duration ↦ fun x ↦ deriv (p.fields.vorticity x) t)
    (K := K) (B := B) (L := 11)
    (by norm_num) (fun t ↦ hK t t.property)
    (fun t ↦ hB t t.property) _ p.continuous_time_vorticity
  intro t y hy
  apply p.time_vorticity_eq_zero_of_not_mem_Icc t.property
  intro hn
  have hb := abs_le.mpr hn
  linarith

/-- The time velocity has a jointly continuous spatial derivative. -/
theorem LocalInitialization.continuous_spatial_deriv_time_velocity
    {ε : ℝ} (p : LocalInitialization ε) :
    Continuous (fun z : ℝ × Ioo (0 : ℝ) p.duration ↦
      deriv (fun y ↦ deriv (p.fields.velocity y) z.2) z.1) :=
  p.continuous_hilbertPV_time_vorticity.congr fun z ↦
    (p.deriv_time_velocity_eq_hilbertPV z.2.property z.1).symm

/-- The time velocity is jointly continuous at positive times. -/
private theorem LocalInitialization.continuous_time_velocity
    {ε : ℝ} (p : LocalInitialization ε) :
    Continuous (fun z : ℝ × Ioo (0 : ℝ) p.duration ↦
      deriv (p.fields.velocity z.1) z.2) :=
  (continuous_hilbertPVVelocity_of_continuous_hilbertPV
    (q := fun t : Ioo (0 : ℝ) p.duration ↦ fun x ↦ deriv (p.fields.vorticity x) t)
    p.continuous_hilbertPV_time_vorticity).congr fun z ↦
      (p.hasDerivAt_time_velocity z.2.property z.1).deriv.symm

/-- Differentiating endpoint normalization gives a continuous rate derivative
on the open local interval. -/
theorem LocalInitialization.continuous_deriv_rate
    {ε : ℝ} (p : LocalInitialization ε) :
    Continuous (fun t : Ioo (0 : ℝ) p.duration ↦ deriv p.rate t) := by
  have hc := ((p.continuous_time_velocity.comp
    ((continuous_const (y := (10 : ℝ))).prodMk continuous_id)).neg).div_const 10
  exact hc.congr fun t ↦ (p.hasDerivAt_rate t.property).deriv.symm

/-- The second time production of the same fields is jointly continuous. -/
theorem LocalInitialization.continuous_time_production
    {ε : ℝ} (p : LocalInitialization ε) :
    Continuous (fun z : ℝ × Ioo (0 : ℝ) p.duration ↦
      timeTransportProduction 1 p.fields p.rate p.rate z.1 z.2) := by
  have hc := continuous_slab_inclusion p.duration
  have hg := p.trajectory.continuous_vorticity.comp hc
  have hu := p.trajectory.continuous_velocity.comp hc
  have hgx := p.continuous_spatial_deriv.comp hc
  have hux := p.continuous_velocity_deriv.comp hc
  have hr : Continuous (fun z : ℝ × Ioo (0 : ℝ) p.duration ↦ p.rate z.2) :=
    (continuousOn_iff_continuous_domRestrict.mp p.trajectory.continuous_rate).comp
      hc.snd
  have hrd : Continuous (fun z : ℝ × Ioo (0 : ℝ) p.duration ↦ deriv p.rate z.2) :=
    p.continuous_deriv_rate.comp continuous_snd
  have hprod := (((((hr.mul continuous_fst).add hu).neg.mul
      p.continuous_spatial_deriv_time_vorticity).add
        ((hr.add hux).mul p.continuous_time_vorticity)).add
          ((hrd.add p.continuous_spatial_deriv_time_velocity).mul hg)).sub
            (((hrd.mul continuous_fst).add p.continuous_time_velocity).mul hgx)
  apply hprod.congr
  intro z
  simp only [timeTransportProduction, linearizedTransport, timeDifferentiatedFields,
    Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, one_mul]

end DeGregorio.Dynamics

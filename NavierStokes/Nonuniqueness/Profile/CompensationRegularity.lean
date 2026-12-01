/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Compensation
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Piecewise

/-!
# Continuity and spatial support of the compensation entries

The spectral endpoint is exactly zero, so cutting off at radius `32`
preserves continuity in radius and polar angle. Spatial compact support
requires no continuity assumption on the choice of angular coordinates.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped Topology

/-- Zero spectral endpoint values make the cutoff entry continuous in its two variables. -/
theorem CompensationCoefficients.continuous_sphericalEntry {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) :
    Continuous (fun p : ℝ × ℝ ↦ Q.sphericalEntry slot p.1 p.2) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Real.pi * p.1 / 64, p.2)
  have hg : Continuous g :=
    (continuous_const.mul continuous_fst |>.div_const 64).prodMk continuous_snd
  have hf := (Q.contDiff_normalizedEntry slot).continuous.comp hg
  have hp : ∀ p ∈ frontier {p : ℝ × ℝ | p.1 ≤ 32},
      Q.normalizedEntry slot (Real.pi * p.1 / 64) p.2 = (0 : ℝ) := by
    intro p hp
    have hfront : p.1 ∈ frontier (Set.Iic (32 : ℝ)) :=
      continuous_fst.frontier_preimage_subset (Set.Iic 32) hp
    have hp32 : p.1 = 32 := Set.mem_singleton_iff.mp (frontier_Iic_subset 32 hfront)
    rw [hp32, show Real.pi * 32 / 64 = Real.pi / 2 by ring]
    exact Q.normalizedEntry_pi_div_two slot p.2
  have hc : Continuous (fun p : ℝ × ℝ ↦ if p.1 ≤ 32 then
      Q.normalizedEntry slot (Real.pi * p.1 / 64) p.2 else (0 : ℝ)) :=
    continuous_if hp hf.continuousOn continuous_const.continuousOn
  exact hc

/-- The matrix is continuous in physical radius and polar angle. -/
theorem CompensationCoefficients.continuous_sphericalMatrix {M L : ℕ}
    (Q : CompensationCoefficients M L) :
    Continuous (fun p : ℝ × ℝ ↦ Q.sphericalMatrix p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · exact Q.continuous_sphericalEntry 0
  · exact Q.continuous_sphericalEntry 1
  · exact Q.continuous_sphericalEntry 2
  · exact Q.continuous_sphericalEntry 1
  · exact Q.continuous_sphericalEntry 3
  · exact Q.continuous_sphericalEntry 4
  · exact Q.continuous_sphericalEntry 2
  · exact Q.continuous_sphericalEntry 4
  · exact Q.continuous_sphericalEntry 5

end NavierStokes.SpectralProfile

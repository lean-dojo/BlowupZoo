/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Core.Calculus.Spatial
import NavierStokes.R3.Energy.Compact

/-!
# Compact whole-space energy balance at arbitrary viscosity

The dissipation is retained explicitly, so integrating the identity also
controls the total dissipation up to a possible singular time.

## Main results

* `energy_balance_viscosity`: the compact-support energy identity at viscosity `ν`.
* `dissipation_continuousOn`: the dissipation is continuous in time on a closed slab.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.4: equation (10.14), here at viscosity `ν`.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff InnerProductSpace

namespace NavierStokesR3.CompactEnergy

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness

/-- The exact compact-support energy identity with the viscosity retained. -/
theorem energy_balance_viscosity {ν : ℝ} {u f : VelocityField} {p : PressureField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hp : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ p (t, x)))
    (hf : Continuous (fun x : ℝ^3 ↦ f (t, x)))
    (hcu : HasCompactSupport (fun x : ℝ^3 ↦ u (t, x)))
    (hdiv : ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ x, ProblemStatement.navierStokesResidual ν u p t x = f (t, x)) :
    energyRate u t = -2 * ν * dissipation u t +
      2 * ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ := by
  let g : VelocityField := fun z ↦ f z + (ν - 1) • spatialLaplacian u z.1 z.2
  have hg : Continuous (fun x : ℝ^3 ↦ g (t, x)) :=
    hf.add ((spatialLaplacian_contDiff hu).continuous.const_smul (ν - 1))
  have hNSg : ∀ x, navierStokesResidual u p t x = g (t, x) := by
    intro x
    dsimp only [g]
    rw [← hNS x]
    unfold ProblemStatement.navierStokesResidual navierStokesResidual
    rw [sub_smul, one_smul]
    abel
  have hbalance := energy_balance hu hp hg hcu hdiv hNSg
  have hiF := integrable_inner_left hu.continuous hf hcu
  have hiL := integrable_inner_left hu.continuous (spatialLaplacian_contDiff hu).continuous hcu
  have hwork : (∫ x, ⟪u (t, x), g (t, x)⟫_ℝ) =
      (∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) - (ν - 1) * dissipation u t := by
    simp only [g, inner_add_right, inner_smul_right]
    rw [integral_add hiF (hiL.const_mul (ν - 1)), integral_const_mul,
      integral_laplacian_energy hu hcu]
    simp only [dissipation]
    ring
  rw [hwork] at hbalance
  rw [hbalance]
  ring

/-- Differentiation of the energy and integration by parts at viscosity `ν`. -/
theorem hasDerivAt_energy_balance_viscosity {ν a b t : ℝ} {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3}
    (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hp : ContDiffOn ℝ ∞ p (slab a b))
    (hf : Continuous (fun x : ℝ^3 ↦ f (t, x)))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K)
    (ht : t ∈ Ioo a b)
    (hdiv : ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ x, ProblemStatement.navierStokesResidual ν u p t x = f (t, x)) :
    HasDerivAt (l2Sq u)
      (-2 * ν * dissipation u t + 2 * ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) t := by
  have h := energy_hasDerivAt hK hu hsupp ht
  rw [energy_balance_viscosity (hu.contDiff_prodMk_right ⟨ht.1.le, ht.2.le⟩)
    (hp.contDiff_prodMk_right ⟨ht.1.le, ht.2.le⟩) hf
    (slice_compact hK (hsupp t ⟨ht.1.le, ht.2.le⟩)) hdiv hNS] at h
  exact h

/-- Force work varies continuously on a closed smooth time slab. -/
theorem forceWork_continuousOn {a b : ℝ} {u f : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K) (hu : ContinuousOn u (slab a b))
    (hf : ContinuousOn f (slab a b))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K) :
    ContinuousOn (fun t ↦ ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) (Icc a b) := by
  apply CompactTimeIntegral.continuousOn_integral (F := fun z ↦ ⟪u z, f z⟫_ℝ) hK (hu.inner hf)
  intro t ht x hx
  rw [zero_outside (hsupp t ht) hx, inner_zero_left]

/-- The spatially integrated dissipation is continuous on every closed time slab with smooth
velocity and a fixed compact spatial support. -/
theorem dissipation_continuousOn {a b : ℝ} {u : VelocityField}
    {K : Set ℝ^3} (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K) :
    ContinuousOn (dissipation u) (Icc a b) := by
  apply continuousOn_finsetSum
  intro i _
  apply CompactTimeIntegral.continuousOn_integral hK
    ((hu.partialDeriv_snd i isOpen_univ (k := 0) (by simp)).continuousOn.norm.pow 2)
  intro t ht x hx
  have hnot : x ∉ tsupport (fun y ↦ u (t, y)) := fun h ↦ hx (hsupp t ht h)
  simp [partialDeriv_eq_fderiv_coordinateVector, fderiv_of_notMem_tsupport ℝ hnot]

end NavierStokesR3.CompactEnergy

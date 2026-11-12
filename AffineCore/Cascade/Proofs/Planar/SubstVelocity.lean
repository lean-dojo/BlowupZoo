/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.CurlInversion.Basic
import BoussinesqBlowup.Lit.PolarLaplace
import Mathlib.Geometry.Manifold.IsManifold.Basic

public import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Framework.Planar.SlabCalculus
import BoussinesqBlowup.Lit.Newtonian
import AffineCore.Cascade.Proofs.Planar.SubstPressure

/-!
# Proposition 3.3 (a): the velocity and vorticity of a stream function

The substitution step turns a temperature `Θ` and a stream function `Ψ` into a solution of the
forced Boussinesq system. Under `SubstData` (both smooth on a time slab, `Θ` odd, `Ψ` even, both
vanishing outside radius `R ≥ 1/2`), part (a) says that `u = ∇^⊥ Ψ` is smooth, odd, divergence free
and vanishes outside radius `R`, with `u(0) = 0` and a traceless gradient at `0`. The vorticity `ΔΨ`
is even with mean zero, its Newtonian potential is `Ψ`, and `u` is its Biot–Savart velocity
(`SubstVelocityStatement.proof`).
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Planar

open BoussinesqBlowup TwoScale Slab

namespace SubstVelocityStatement

/-- For smooth compactly supported `ψ`, the Newtonian potential of `Δψ` is `ψ`. -/
private theorem a33_newtonPotential_laplacian {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (x : R2) : newtonPotential (fun y ↦ Δ ψ y) x = ψ x := by
  rw [Lit.newtonPotential_eq_shift]
  exact Lit.newton_pairing ψ (hψ.of_le (by norm_cast)) hc x

end SubstVelocityStatement

/-- Proposition 3.3 (a). Under `SubstData`, the velocity `substU Ψ` is smooth on the slab, odd,
divergence free, zero outside radius `R`, zero at the origin with traceless gradient there, and the
vorticity `substOmega Ψ` is even, of mean zero, has Newtonian potential `Ψ` and Biot–Savart velocity
`u`. -/
theorem SubstVelocityStatement.proof : SubstVelocityStatement := by
  intro S φ₀ Θ Ψ R hD
  obtain ⟨hS, -, -, hΨ, -, hΨev, hR, hsupp⟩ := hD
  have hR0 : 0 < R := lt_of_lt_of_le one_half_pos hR
  have hΨt : ∀ t ∈ S, ContDiff ℝ ∞ (Ψ t) := fun t ht ↦ slice_contDiff hΨ ht
  have hΨ0 : ∀ t ∈ S, ∀ y : R2, R ≤ ‖y‖ → Ψ t y = 0 := fun t ht y hy ↦ (hsupp t ht y hy).2
  have hΨc : ∀ t ∈ S, HasCompactSupport (Ψ t) :=
    fun t ht ↦ hasCompactSupport_of_vanish (hΨ0 t ht)
  have hpdodd : ∀ t ∈ S, ∀ (j : Fin 2) (x : R2), pd j (Ψ t) (-x) = -pd j (Ψ t) x :=
    fun t ht j x ↦ CurlInversion.pd_neg_of_even (hΨev t ht) j x
  have hdiv : ∀ t ∈ S, ∀ x : R2, div2 (substU Ψ t) x = 0 :=
    fun t ht x ↦ div2_perpGrad (hΨt t ht) ENat.LEInfty.out x
  have hN : ∀ t ∈ S, ∀ x : R2, newtonPotential (substOmega Ψ t) x = Ψ t x :=
    fun t ht x ↦ Planar.SubstVelocityStatement.a33_newtonPotential_laplacian (hΨt t ht) (hΨc t ht) x
  refine ⟨?_, ?_, hdiv, ?_, ?_, ?_, ?_, ?_⟩
  · have hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ substU Ψ z.1 z.2) (S ×ˢ univ) := by
      change ContDiffOn ℝ ∞
        (fun z : ℝ × R2 ↦ -(pd 1 (Ψ z.1) z.2) • e 0 + (pd 0 (Ψ z.1) z.2) • e 1) (S ×ˢ univ)
      exact ((Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 1).neg.smul contDiffOn_const).add
        ((Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 0).smul contDiffOn_const)
    intro i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hU
  · intro t ht x
    simp only [substU, perpGrad, hpdodd t ht]
    module
  · intro t ht x hx
    have h0 := pd_vanish (hΨt t ht) (by simp) hR0 (hΨ0 t ht) 0 x hx
    have h1 := pd_vanish (hΨt t ht) (by simp) hR0 (hΨ0 t ht) 1 x hx
    simp only [substU, perpGrad, h0, h1]
    simp
  · intro t ht
    have h0 : pd 0 (Ψ t) 0 = 0 := zero_of_odd (hpdodd t ht 0)
    have h1 : pd 1 (Ψ t) 0 = 0 := zero_of_odd (hpdodd t ht 1)
    refine ⟨?_, ?_⟩
    · simp only [substU, perpGrad, h0, h1]
      simp
    · have hd : DifferentiableAt ℝ (substU Ψ t) 0 :=
        ((contDiff_perpGrad (hΨt t ht)).differentiable (by simp)).differentiableAt
      rw [tr_fderiv_eq_div2 hd]
      exact hdiv t ht 0
  · intro t ht x
    exact laplacian_even (hΨt t ht) ENat.LEInfty.out (hΨev t ht) x
  · intro t ht
    exact integral_laplacian_eq_zero (hΨt t ht) ENat.LEInfty.out (hΨc t ht)
  · intro t ht
    refine ⟨hN t ht, fun x ↦ ?_⟩
    have hfun : newtonPotential (substOmega Ψ t) = Ψ t := funext (hN t ht)
    simp only [biotSavart, substU, hfun]

end AffineCore.Planar

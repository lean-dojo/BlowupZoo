/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Proofs.Planar.SubstVelocity

/-!
# Proposition 3.3 (d): the substituted fields solve the forced system

Under `SubstData`, the temperature `Θ`, the velocity `u = ∇^⊥ Ψ` and the pressure `substP` of part
(c) solve the forced Boussinesq system with temperature force `Rtheta Θ Ψ` and velocity force
`substFu`, and the vorticity equation holds with force `curl substFu`
(`SubstSolvesStatement.proof`). It assembles part (a) (`SubstVelocityStatement.proof`) with
parts (b) and (c).
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Planar

open BoussinesqBlowup TwoScale

namespace SubstSolvesStatement

/-- Coordinate `i` of `substZ` is the material derivative of `u_i` minus the buoyancy `Θ δ_{i1}`
minus the velocity force `(substFu)_i`. -/
private theorem d33_substZ_apply (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) (i : Fin 2) :
    (substZ φ₀ Θ Ψ t x) i
      = pdt (fun τ y ↦ (substU Ψ τ y) i) t x
          + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) i) x
        - Θ t x * (if i = 1 then 1 else 0) - (substFu φ₀ Θ Ψ t x) i := by
  simp only [substZ, Fin.sum_univ_two]
  fin_cases i <;> simp [Mat2.e_apply]

end SubstSolvesStatement

/-- Proposition 3.3 (d), from parts (b) and (c), with part (a) (`SubstVelocityStatement.proof`).
Under `SubstData`, at every time of the slab and every point, `∂_t Θ + u · ∇Θ = Rtheta`,
`∂_t u_i + u · ∇u_i + ∂_i p = Θ δ_{i1} + (substFu)_i`, `div u = 0`, and
`∂_t ω + u · ∇ω = ∂₀ Θ + curl substFu`. -/
theorem SubstSolvesStatement.proof (hb : SubstForcesStatement) (hc : SubstPressureStatement) :
    SubstSolvesStatement := by
  intro S φ₀ Θ Ψ R hD t ht x
  refine ⟨rfl, fun i ↦ ?_, (SubstVelocityStatement.proof S φ₀ Θ Ψ R hD).2.2.1 t ht x, ?_⟩
  · have hp : pd i (substP φ₀ Θ Ψ t) x = -(substZ φ₀ Θ Ψ t x) i :=
      (hc S φ₀ Θ Ψ R hD).2.2.2.2.2.2.2.1 t ht x i
    rw [hp, Planar.SubstSolvesStatement.d33_substZ_apply]
    ring
  · have hcurl : curl2 (substFu φ₀ Θ Ψ t) x = Romega Θ Ψ t x :=
      (hb S φ₀ Θ Ψ R hD).2.2.2.2.2.2.2.2.2.2.1 t ht x
    rw [hcurl]
    change pdt (fun τ y ↦ Δ (Ψ τ) y) t x + advect (perpGrad (Ψ t)) (fun y ↦ Δ (Ψ t) y) x
        = pd 0 (Θ t) x + (pdt (fun τ y ↦ Δ (Ψ τ) y) t x
            + advect (perpGrad (Ψ t)) (fun y ↦ Δ (Ψ t) y) x - pd 0 (Θ t) x)
    ring

end AffineCore.Planar

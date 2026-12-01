/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.GramRules
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2WeightedRules

/-!
# The residual tables of odd fields split by parity about `β = π/2`

The weighted residual table of an odd field with pressure multiplier `μ` is `r = r_v + μ r_p`
(`eval_residualTrig_split`), the velocity part `r_v` (drift, transports, Laplacian;
`velocityResidualTrig`) and the pressure gradient `r_p` (`pressureGradientTrig`). The velocity part
is even about `β = π/2` (`velocityResidualTrig_parityAtβ_pi_div_two`) and the pressure gradient odd,
with `r_p = cos β · r̃_p` (`eval_pressureGradientTrig`) for the reduced table
`reducedPressureGradientTrig`, built from the pressure table and its quotient by `cos β`, which is
even about `π/2` (`reducedPressureGradientTrig_parity`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2

/-- Every profile velocity component is even about `β = π/2`. -/
theorem velocityTrig_parityAtβ_pi_div_two {N K : ℕ} (A : CandidateCoefficients N K) (k : Fin 3) :
    ParityAtβ (Real.pi / 2) true (A.velocityTrig k) := by
  fin_cases k
  · exact parityAtβ_true_iff.mpr A.radialTrig_isEvenAtβ_pi_div_two
  · exact parityAtβ_true_iff.mpr A.polarTrig_isEvenAtβ_pi_div_two
  · exact parityAtβ_true_iff.mpr A.swirlTrig_isEvenAtβ_pi_div_two

end NavierStokes.SpectralProfile.CandidateCoefficients

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical Set Finset
open NavierStokes.SpectralProfile.CompactifiedTrig (pressureGradient drift convection
  radialLaplacian originAngularLaplacian angularLaplacianNumerator radialDθDivSinθ polarDivSinθ
  swirlDivSinθ)
open scoped RealInnerProductSpace

namespace OddCoefficients

variable {M L N K Nβ Nθ : ℕ} (B : OddCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- The pressure table is odd about `β = π/2`, so it is divisible by `cos β`. -/
theorem pressureTrig_coeff_of_even (i j : Fin 2) (k : Fin (2 * M + 3 + 1))
    (l : Fin (2 * L + 1)) (h : Even (i.val + k.val)) : B.pressureTrig.coeff i j k l = 0 := by
  simp only [pressureTrig, OddTrig.pressureTable, coeff_sum, monomial]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun hc ↦ ?_
  refine absurd h ?_
  rw [hc.1, hc.2.2.1]
  simp only [Fin.isValue, Fin.val_one, Nat.not_even_iff_odd]
  exact ⟨m + 1, by omega⟩

/-- The velocity part of the weighted residual table: drift, transports and Laplacian. -/
def velocityResidualTrig (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  drift B.velocityTrig k + convection B.scale A.velocityTrig B.velocityTrig k +
    convection B.scale B.velocityTrig A.velocityTrig k -
    (radialLaplacian B.scale B.velocityTrig k + originAngularLaplacian B.scale B.velocityTrig k)

/-- The velocity part is the residual table at pressure multiplier `0`. -/
theorem eval_velocityResidualTrig (β θ : ℝ) (k : Fin 3) :
    (B.velocityResidualTrig A k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      (B.residualTrig A 0 0 k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  simp only [velocityResidualTrig, residualTrig, eval_add, eval_sub, eval_smul,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The weighted pressure gradient table. -/
def pressureGradientTrig (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  pressureGradient B.scale B.pressureTrig k

/-- The reduced pressure gradient: `pressureGradientTrig = cos β · reducedPressureGradientTrig`. -/
def reducedPressureGradientTrig (k : Fin 3) : TrigPoly2 (2 * M + 4) (2 * L) ℝ :=
  ![(1 / B.scale) • (((sinβ : TrigPoly2 1 0 ℝ).mul B.pressureTrig.dβ).resize -
      ((sinβ : TrigPoly2 1 0 ℝ).mul ((sinβ : TrigPoly2 1 0 ℝ).mul
        (divCosβ B.pressureTrig))).resize),
    (1 / B.scale) • (divCosβ B.pressureTrig).dθ.resize, 0] k

/-- At eigenvalue zero, the residual splits into its velocity part and `μ` times the pressure
gradient. -/
theorem eval_residualTrig_split (μ β θ : ℝ) (k : Fin 3) :
    (B.residualTrig A 0 μ k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      (B.velocityResidualTrig A k : TrigPoly2 Nβ Nθ ℝ).eval β θ +
        μ * (B.pressureGradientTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  simp only [velocityResidualTrig, pressureGradientTrig, residualTrig, eval_add, eval_sub,
    eval_smul, Algebra.algebraMap_self, RingHom.id_apply]
  ring

private theorem eval_pressureGradientTrig_aux (h₁ : 2 * M + 3 + 2 ≤ Nβ) (h₂ : 2 * L ≤ Nθ)
    (β θ : ℝ) :
    (B.pressureGradientTrig 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
        Real.cos β * (B.reducedPressureGradientTrig 0).eval β θ ∧
      (B.pressureGradientTrig 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
        Real.cos β * (B.reducedPressureGradientTrig 1).eval β θ ∧
      (B.pressureGradientTrig 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
        Real.cos β * (B.reducedPressureGradientTrig 2).eval β θ := by
  have hq := eval_divCosβ_mul_cos _ B.pressureTrig_coeff_of_even
  have hqθ := TrigPoly2.eval_dθ_mul_cos_β hq β θ
  refine ⟨?_, ?_, ?_⟩
  · rw [pressureGradientTrig,
      NavierStokes.SpectralProfile.CompactifiedTrig.eval_pressureGradient_zero _ _ _ _ h₁ h₂]
    simp (disch := omega) only [reducedPressureGradientTrig, Matrix.cons_val_zero, eval_smul,
      eval_sub, eval_resize, eval_mul, eval_sinβ, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← hq β θ]
    ring
  · rw [pressureGradientTrig,
      NavierStokes.SpectralProfile.CompactifiedTrig.eval_pressureGradient_one _ _ _ _ h₂
        (by omega)]
    simp (disch := omega) only [reducedPressureGradientTrig, Matrix.cons_val_one,
      Matrix.cons_val_zero, eval_smul, eval_resize, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← hqθ]
    ring
  · rw [pressureGradientTrig,
      NavierStokes.SpectralProfile.CompactifiedTrig.eval_pressureGradient_two]
    simp [reducedPressureGradientTrig]

/-- The pressure gradient table is `cos β` times the reduced table. -/
theorem eval_pressureGradientTrig (h₁ : 2 * M + 3 + 2 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) (β θ : ℝ)
    (k : Fin 3) :
    (B.pressureGradientTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      Real.cos β * (B.reducedPressureGradientTrig k).eval β θ := by
  obtain ⟨h0, h1, h2⟩ := B.eval_pressureGradientTrig_aux h₁ h₂ β θ
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-! ### Parities -/

variable (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ)
include h₁ h₂

/-- The velocity residual is odd about `β = 0`. -/
theorem velocityResidualTrig_parityAtβ_zero (k : Fin 3) :
    ParityAtβ 0 false (B.velocityResidualTrig A k : TrigPoly2 Nβ Nθ ℝ) := fun θ x ↦ by
  simp only [eval_velocityResidualTrig]
  exact B.residualTrig_parityAtβ_zero A 0 0 h₁ h₂ k θ x

/-- The velocity residual has the componentwise velocity reflection parity about `θ = 0`. -/
theorem velocityResidualTrig_parityAtθ_zero (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.velocityResidualTrig A k : TrigPoly2 Nβ Nθ ℝ) :=
  fun β x ↦ by
    simp only [eval_velocityResidualTrig]
    exact B.residualTrig_parityAtθ_zero A 0 0 h₁ h₂ k β x

/-- The velocity residual has the componentwise velocity reflection parity about `θ = π/2`. -/
theorem velocityResidualTrig_parityAtθ_pi_div_two (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k)
      (B.velocityResidualTrig A k : TrigPoly2 Nβ Nθ ℝ) := fun β x ↦ by
  simp only [eval_velocityResidualTrig]
  exact B.residualTrig_parityAtθ_pi_div_two A 0 0 h₁ h₂ k β x

/-- The velocity part of the residual is even about `β = π/2`. -/
theorem velocityResidualTrig_parityAtβ_pi_div_two (k : Fin 3) :
    ParityAtβ (Real.pi / 2) true (B.velocityResidualTrig A k : TrigPoly2 Nβ Nθ ℝ) := by
  have hU := B.velocityTrig_originSupported
  have h0 := B.velocityTrig_parityAtβ_pi_div_two 0
  have h1 := B.velocityTrig_parityAtβ_pi_div_two 1
  have h2 := B.velocityTrig_parityAtβ_pi_div_two 2
  have a0 := A.velocityTrig_parityAtβ_pi_div_two 0
  have a1 := A.velocityTrig_parityAtβ_pi_div_two 1
  have a2 := A.velocityTrig_parityAtβ_pi_div_two 2
  have sA := A.velocityTrig_swirl_coeff_cos_θ
  have sB := hU.swirl_coeff_cos_θ
  have sB0 := coeff_dθ_zero_of_coeff_one hU.radial_coeff_sin_θ
  have sB1 := hU.polar_coeff_cos_θ
  have nL : ParityAtβ (Real.pi / 2) false (angularLaplacianNumerator B.velocityTrig k) := by
    fin_cases k <;>
      simp only [angularLaplacianNumerator, radialDθDivSinθ, polarDivSinθ, swirlDivSinθ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      trig_parity
  have qL := ParityAtβ.of_mul_sin_pi_div_two
    (hU.eval_divSinβOfCos_angularLaplacianNumerator k) nL
  fin_cases k <;>
    simp only [velocityResidualTrig, drift, convection, radialLaplacian,
      originAngularLaplacian, swirlDivSinθ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at qL ⊢ <;>
    trig_parity

omit h₁ in
/-- With enough β modes, the pressure gradient is odd at both β boundaries and has the
velocity-component parities at both θ boundaries. -/
theorem pressureGradientTrig_parity (hβ : 2 * M + 3 + 2 ≤ Nβ) (k : Fin 3) :
    ParityAtβ 0 false (B.pressureGradientTrig k : TrigPoly2 Nβ Nθ ℝ) ∧
      ParityAtβ (Real.pi / 2) false (B.pressureGradientTrig k : TrigPoly2 Nβ Nθ ℝ) ∧
      ParityAtθ 0 (velocityParityθ₀ k) (B.pressureGradientTrig k : TrigPoly2 Nβ Nθ ℝ) ∧
      ParityAtθ (Real.pi / 2) (velocityParityθπ k)
        (B.pressureGradientTrig k : TrigPoly2 Nβ Nθ ℝ) := by
  have p0 := parityAtβ_false_iff.mpr B.pressureTrig_isOddAtβ_zero
  have pπ := parityAtβ_false_iff.mpr B.pressureTrig_isOddAtβ_pi_div_two
  have t0 := parityAtθ_true_iff.mpr B.pressureTrig_isEvenAtθ_zero
  have tπ := parityAtθ_false_iff.mpr B.pressureTrig_isOddAtθ_pi_div_two
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases k <;>
    simp only [pressureGradientTrig, pressureGradient, velocityParityθ₀, velocityParityθπ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    trig_parity

omit h₁ h₂ in
/-- The reduced pressure gradient is odd about β zero, even about `β = π/2`, and has the
velocity-component θ parities. -/
theorem reducedPressureGradientTrig_parity (k : Fin 3) :
    ParityAtβ 0 false (B.reducedPressureGradientTrig k) ∧
      ParityAtβ (Real.pi / 2) true (B.reducedPressureGradientTrig k) ∧
      ParityAtθ 0 (velocityParityθ₀ k) (B.reducedPressureGradientTrig k) ∧
      ParityAtθ (Real.pi / 2) (velocityParityθπ k) (B.reducedPressureGradientTrig k) := by
  have p0 := parityAtβ_false_iff.mpr B.pressureTrig_isOddAtβ_zero
  have pπ := parityAtβ_false_iff.mpr B.pressureTrig_isOddAtβ_pi_div_two
  have t0 := parityAtθ_true_iff.mpr B.pressureTrig_isEvenAtθ_zero
  have tπ := parityAtθ_false_iff.mpr B.pressureTrig_isOddAtθ_pi_div_two
  have q0 : ParityAtβ 0 false (divCosβ B.pressureTrig) :=
    ParityAtβ.divCosβ_zero B.pressureTrig_coeff_of_even p0
  have qπ : ParityAtβ (Real.pi / 2) true (divCosβ B.pressureTrig) :=
    ParityAtβ.divCosβ_pi_div_two B.pressureTrig_coeff_of_even pπ
  have r0 := ParityAtθ.divCosβ B.pressureTrig_coeff_of_even t0
  have rπ := ParityAtθ.divCosβ B.pressureTrig_coeff_of_even tπ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases k <;>
    simp only [reducedPressureGradientTrig, velocityParityθ₀, velocityParityθπ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    trig_parity

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank

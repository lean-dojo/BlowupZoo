/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableNodeSound
public import NavierStokes.Nonuniqueness.Ball.QGram.TableFieldError
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeChain

/-!
# The `ℓ¹` bound of the pairing rows of the table kernel

An integer bound `wc` of the absolute sums of the coefficients `wCoeff` of the pairing rows is a
real bound `wc / 2^56 · 2^56` (`sum_abs_wCoeff_real`), in the form the node bounds of the table
kernel (`NavierStokes.Nonuniqueness.Ball.QGram.TableNodeCS`) read it.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball

/-- The integer cap on all six 799-slot pairing rows becomes a real coefficient-mass bound with
normalized cap `wc/2^56`. The displayed powers retain the scaling expected by the table-node
estimates. -/
theorem sum_abs_wCoeff_real {Qc : Fin 6 → ℕ → ℤ} {pc : Fin 3 → ℕ → ℤ} {tc : Fin 3 → Bool → ℕ → ℤ}
    {wc : ℕ} (h : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |wCoeff Qc pc tc i τ x| ≤ (wc : ℤ)) :
    ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(wCoeff Qc pc tc i τ x : ℝ)| ≤
      (wc : ℝ) / 2 ^ 56 * 2 ^ 56 := by
  have h' := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h'
  rw [div_mul_cancel₀ _ (by positivity)]
  exact h'

end NavierStokes.Nonuniqueness.Ball

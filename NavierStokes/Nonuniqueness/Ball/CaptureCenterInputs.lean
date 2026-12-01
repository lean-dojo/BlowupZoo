/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.Even
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Odd
public import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks
public import NavierStokes.Nonuniqueness.Ball.EvenCaptureCertificate
public import NavierStokes.Nonuniqueness.Ball.OddCaptureCertificate
public import CAS.Numerics.CenterBlockChecks

/-!
# The certified pairing matrices in the form of the capture centers

The entries of `evenQ_mem` / `oddQ_mem` are `2π κ_a κ_b E_ab / 2 ^ 35` with errors carrying the
factor `2π |κ_a κ_b|`. With the frame scales `ρ_a = √(2π) κ_a` (`evenRho`, `oddRho`) both are
products `ρ_a ρ_b (…)` (`abs_evenCompensation_sub_le`, `abs_oddCompensation_sub_le`), the shape
of `bilinearBound_shifted_sub_center`. The entries are the tile reads `tileEntryBiased` of the
center checks (`evenQEntry_eq_tileEntry`); the per-mode checks `rhoCheck` and `massCheck` give the
scales and the diagonal of the mass matrix of the trial families (`abs_evenRho_sub_le`,
`evenMass_mem`, and the odd versions, with `e_z` treated directly: `oddRho_zero`,
`ballMassMatrix_oddTrialFunction_zero`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Metric Real PDE.Fluid.Stokes.Ball CAS.Numerics
open scoped RealInnerProductSpace

/-! ### Even sector -/

/-- The frame scale `√(2π) κ_a` of the even mode `a`. -/
def evenRho (a : Fin 1257) : ℝ := √(2 * π) * evenKappa a

/-- Every one of the 1257 even-sector capture remainder weights is nonnegative. -/
theorem evenRho_nonneg (a : Fin 1257) : 0 ≤ evenRho a :=
  mul_nonneg (Real.sqrt_nonneg _) (evenKappa_nonneg a)

private theorem two_pi_mul_mul (x y : ℝ) : 2 * π * x * y = (√(2 * π) * x) * (√(2 * π) * y) := by
  have h : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  calc 2 * π * x * y = (√(2 * π) * √(2 * π)) * x * y := by rw [h]
    _ = _ := by ring

/-- The certified entries as products of frame scales. -/
theorem abs_evenCompensation_sub_le (a b : Fin 1257) :
    |ballCompensationMatrix evenTrialFunction a b -
        evenRho a * evenRho b * ((evenQEntry a b : ℝ) / 2 ^ 35)| ≤
      evenRho a * evenRho b * ((evenQEpsA : ℝ) * evenQMag a * evenQMag b +
        (evenQEpsR : ℝ) * evenQAmp a * evenQAmp b + (evenQEpsN : ℝ) * (evenQMag a + evenQMag b) +
          (evenQEpsB : ℝ)) := by
  have h := evenQ_mem a b
  have hv : evenQValue a b = evenRho a * evenRho b * ((evenQEntry a b : ℝ) / 2 ^ 35) := by
    unfold evenQValue evenRho
    rw [mul_div_assoc, two_pi_mul_mul]
  have he : evenQError a b = evenRho a * evenRho b * ((evenQEpsA : ℝ) * evenQMag a * evenQMag b +
      (evenQEpsR : ℝ) * evenQAmp a * evenQAmp b + (evenQEpsN : ℝ) * (evenQMag a + evenQMag b) +
        (evenQEpsB : ℝ)) := by
    unfold evenQError evenRho
    rw [abs_of_nonneg (mul_nonneg (evenKappa_nonneg a) (evenKappa_nonneg b)), ← mul_assoc,
      two_pi_mul_mul]
  rw [hv, he] at h
  exact h

/-- The certified entry is the tile read of the center checks. -/
theorem evenQEntry_eq_tileEntry (a b : Fin 1257) :
    evenQEntry a b = (tileEntryBiased evenLocTile evenLocPos evenLocSwap evenTileW evenTileS
      evenTileLit (evenGroupOf a) (evenGroupOf b) (evenMode a).column (evenMode b).column : ℤ) -
        2 ^ 63 := rfl

/-- The root of the even mode `a` is within `2 ^ (-64)` of its stored numerator. -/
theorem abs_evenRoot_sub_numerator_lt (a : Fin 1257) :
    |evenRoot a - ((evenRadialMode a).numerator : ℝ) / 2 ^ 64| < 1 / 2 ^ 64 := by
  have h := (evenRadialMode_spec a).2.2.1
  rw [RadialMode.root] at h
  exact h

/-- A passing `rhoCheck` bounds the frame scale of an even mode. -/
theorem abs_evenRho_sub_le {a : Fin 1257} {r R η : ℕ} (hη : 1 ≤ η)
    (h : rhoCheck (evenRadialMode a).kind (evenRadialMode a).numerator r R η = true) :
    |evenRho a - (r : ℝ) / 2 ^ R| ≤ 1 / 2 ^ η * ((r : ℝ) / 2 ^ R) := by
  have hk := (evenRadialMode_spec a).1
  have h' := abs_frameScale_sub_le_of_rhoCheck hη h (evenRoot_pos a)
    (abs_evenRoot_sub_numerator_lt a)
  rw [hk] at h'
  exact h'

/-- A passing `massCheck` bounds the diagonal of the mass matrix of the even trial family. -/
theorem evenMass_mem {a : Fin 1257} {mlo mhi : ℕ}
    (h : massCheck (evenRadialMode a).kind (evenRadialMode a).degree (evenRadialMode a).numerator
      mlo mhi = true) :
    (mlo : ℝ) / 2 ^ 40 ≤ ballMassMatrix evenTrialFunction a a ∧
      ballMassMatrix evenTrialFunction a a ≤ (mhi : ℝ) / 2 ^ 40 := by
  obtain ⟨hk, hd, -, -⟩ := evenRadialMode_spec a
  rw [hk, hd] at h
  have hl : 1 ≤ (evenMode a).degree := admissible_evenMode a
  exact integral_norm_sq_mem_of_massCheck h hl (abs_evenRoot_sub_numerator_lt a)
    (evenRoot_spec a).2

/-! ### Odd sector -/

/-- The frame scale `√(2π) κ_a` of the odd mode `a`. -/
def oddRho (a : Fin 1260) : ℝ := √(2 * π) * oddKappa a

/-- Every one of the 1260 odd-sector capture remainder weights is nonnegative. -/
theorem oddRho_nonneg (a : Fin 1260) : 0 ≤ oddRho a :=
  mul_nonneg (Real.sqrt_nonneg _) (oddKappa_nonneg a)

/-- The certified entries as products of frame scales. -/
theorem abs_oddCompensation_sub_le (a b : Fin 1260) :
    |ballCompensationMatrix oddTrialFunction a b -
        oddRho a * oddRho b * ((oddQEntry a b : ℝ) / 2 ^ 35)| ≤
      oddRho a * oddRho b * ((oddQEpsA : ℝ) * oddQMag a * oddQMag b +
        (oddQEpsR : ℝ) * oddQAmp a * oddQAmp b + (oddQEpsN : ℝ) * (oddQMag a + oddQMag b) +
          (oddQEpsB : ℝ)) := by
  have h := oddQ_mem a b
  have hv : oddQValue a b = oddRho a * oddRho b * ((oddQEntry a b : ℝ) / 2 ^ 35) := by
    unfold oddQValue oddRho
    rw [mul_div_assoc, two_pi_mul_mul]
  have he : oddQError a b = oddRho a * oddRho b * ((oddQEpsA : ℝ) * oddQMag a * oddQMag b +
      (oddQEpsR : ℝ) * oddQAmp a * oddQAmp b + (oddQEpsN : ℝ) * (oddQMag a + oddQMag b) +
        (oddQEpsB : ℝ)) := by
    unfold oddQError oddRho
    rw [abs_of_nonneg (mul_nonneg (oddKappa_nonneg a) (oddKappa_nonneg b)), ← mul_assoc,
      two_pi_mul_mul]
  rw [hv, he] at h
  exact h

/-- The certified entry is the tile read of the center checks. -/
theorem oddQEntry_eq_tileEntry (a b : Fin 1260) :
    oddQEntry a b = (tileEntryBiased oddLocTile oddLocPos oddLocSwap oddTileW oddTileS
      oddTileLit (oddGroupOf a) (oddGroupOf b) (oddMode a).column (oddMode b).column : ℤ) -
        2 ^ 63 := rfl

/-- The frame scale of `e_z` is `√(2π)`. -/
theorem oddRho_zero : oddRho 0 = √(2 * π) := by
  have hk : (oddMode 0).kind = .meridional := by rw [oddMode_zero]
  simp [oddRho, oddKappa, hk, oddRoot_zero, radialFrameWeight]

/-- The root of an odd mode other than `e_z` is within `2 ^ (-64)` of its stored numerator. -/
theorem abs_oddRoot_sub_numerator_lt {a : Fin 1260} (ha : a ≠ 0) :
    |oddRoot a - ((oddRadialMode a).numerator : ℝ) / 2 ^ 64| < 1 / 2 ^ 64 := by
  have h := ((oddRadialMode_spec a).2.2.1 ha).1
  rw [RadialMode.root] at h
  exact h

/-- A passing `rhoCheck` bounds the frame scale of an odd mode other than `e_z`. -/
theorem abs_oddRho_sub_le {a : Fin 1260} (ha : a ≠ 0) {r R η : ℕ} (hη : 1 ≤ η)
    (h : rhoCheck (oddRadialMode a).kind (oddRadialMode a).numerator r R η = true) :
    |oddRho a - (r : ℝ) / 2 ^ R| ≤ 1 / 2 ^ η * ((r : ℝ) / 2 ^ R) := by
  have hk := (oddRadialMode_spec a).1
  have h' := abs_frameScale_sub_le_of_rhoCheck hη h (oddRoot_pos ha)
    (abs_oddRoot_sub_numerator_lt ha)
  rw [hk] at h'
  exact h'

/-- A passing `massCheck` bounds the diagonal of the mass matrix of the odd trial family away
from `e_z`. -/
theorem oddMass_mem {a : Fin 1260} (ha : a ≠ 0) {mlo mhi : ℕ}
    (h : massCheck (oddRadialMode a).kind (oddRadialMode a).degree (oddRadialMode a).numerator
      mlo mhi = true) :
    (mlo : ℝ) / 2 ^ 40 ≤ ballMassMatrix oddTrialFunction a a ∧
      ballMassMatrix oddTrialFunction a a ≤ (mhi : ℝ) / 2 ^ 40 := by
  obtain ⟨hk, hd, -, -⟩ := oddRadialMode_spec a
  rw [hk, hd] at h
  have hl : 1 ≤ (oddMode a).degree := admissible_oddMode a
  exact integral_norm_sq_mem_of_massCheck h hl (abs_oddRoot_sub_numerator_lt ha)
    (oddRoot_spec ha).2

/-- The squared norm of `e_z` on `B(0, 32)`. -/
theorem ballMassMatrix_oddTrialFunction_zero :
    ballMassMatrix oddTrialFunction 0 0 = 4 * π * 32 ^ 3 / 3 := by
  simp only [ballMassMatrix, Matrix.of_apply, oddTrialFunction, oddRoot_zero]
  exact integral_ball_norm_sq_oddBasisFunction_zero

end NavierStokes.Nonuniqueness.Ball

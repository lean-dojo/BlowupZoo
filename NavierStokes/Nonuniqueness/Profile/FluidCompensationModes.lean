/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationAngles
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationBeta
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationTables
public import NavierStokes.Nonuniqueness.Profile.GradientThetaModes
public import NavierStokes.Nonuniqueness.Profile.PublishedTrig

/-!
# The replaced modes of a node of the gradient certificate

At a node with doubled angle `2β` (`fluidBetaBase`) and an angular node `θ = (κ - 1) π / 4096`, the
gradient certificate evaluates the gradient tables with replaced modes:
`fluidBetaModes P N β` holds the stored cosines of the even multiples `2 j β`, `j ≤ 1202`, and the
exact modes otherwise, and `fluidThetaModes κ θ` holds the stored cosines and sines of `k θ`,
`k ≤ 304`. They are within `2 ^ (-35)` and `2 ^ (-33)` of the exact modes up to the degrees of
the gradient tables (`fluidBetaModes_approx`, `fluidThetaModes_approx`), so every entry of the
gradient tables is within `‖G‖₁ (2 ^ (-35) + 2 ^ (-33) + 2 ^ (-68))` of its value with replaced
modes (`abs_fluidGradientTable_sub_approxEval` in `FluidCompensationEntries`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics

/-- The replaced modes in `β` of a node. -/
def fluidBetaModes (P N : ℕ) (β : ℝ) : Fin 2 → ℕ → ℝ := fun i k ↦
  if i = 0 ∧ k % 2 = 0 ∧ k ≤ 2404 then
    (((slot 52 (k / 2) (fluidBetaCos P N) : ℕ) : ℝ) - 2 ^ 50) / 2 ^ 48
  else trigMode i (k * β)

/-- The replaced modes in `θ` at the angular node `κ`. -/
def fluidThetaModes (κ : ℕ) (θ : ℝ) : Fin 2 → ℕ → ℝ := fun j k ↦
  if k ≤ 304 then
    (((slot 52 ((k * (κ + 8191)) % 8192) (if j = 0 then fluidThetaCos else fluidThetaSin) : ℕ) :
      ℝ) - 2 ^ 50) / 2 ^ 48
  else trigMode j (k * θ)

/-- The angular node `θ = (κ - 1) π / 4096`. -/
def fluidAngularNode (κ : ℕ) : ℝ := ((κ : ℝ) - 1) * Real.pi / 4096

/-- Replaced modes of frequency at most `2404` differ from the exact modes by at most
`2 ^ (-35)` when the rational double-angle data specify the node. -/
theorem fluidBetaModes_approx {P N : ℕ} (hD : 0 < P ^ 2 + N ^ 2) {β : ℝ}
    (hc : Real.cos (2 * β) = ((P : ℝ) ^ 2 - (N : ℝ) ^ 2) / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2))
    (hs : Real.sin (2 * β) = 2 * (P : ℝ) * N / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2)) (i : Fin 2)
    (k : Fin (2404 + 1)) :
    |fluidBetaModes P N β i k - trigMode i ((k : ℕ) * β)| ≤ 1 / 2 ^ 35 := by
  unfold fluidBetaModes
  split_ifs with h
  · obtain ⟨hi, hk2, hk⟩ := h
    subst hi
    obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) = 2 * j := ⟨k / 2, by omega⟩
    have hj' : (k : ℕ) / 2 = j := by omega
    have hjle : j ≤ 1202 := by omega
    obtain ⟨happ, -⟩ := fluidBetaCos_approx hD hc hs hjle
    rw [hj', trigMode_zero, hj]
    have e : ((2 * j : ℕ) : ℝ) * β = (j : ℝ) * (2 * β) := by push_cast; ring
    rw [e]
    have h48 : (0 : ℝ) < 2 ^ 48 := by positivity
    rw [show (((slot 52 j (fluidBetaCos P N) : ℕ) : ℝ) - 2 ^ 50) / 2 ^ 48 -
        Real.cos (j * (2 * β)) = ((((slot 52 j (fluidBetaCos P N) : ℕ) : ℝ) - 2 ^ 50 -
          2 ^ 48 * Real.cos (j * (2 * β))) / 2 ^ 48) by field_simp, abs_div,
      abs_of_pos h48, div_le_div_iff₀ h48 (by positivity)]
    have hjr : (j : ℝ) ≤ 1202 := by exact_mod_cast hjle
    nlinarith
  · simp

/-- Every replaced angular mode is within `2 ^ (-33)` of its exact value at any angular
node. -/
theorem fluidThetaModes_approx (hθ : fluidThetaCheck = true) {κ : ℕ} (j : Fin 2)
    (k : Fin (304 + 1)) :
    |fluidThetaModes κ (fluidAngularNode κ) j k -
      trigMode j ((k : ℕ) * fluidAngularNode κ)| ≤ 1 / 2 ^ 33 := by
  have hk : (k : ℕ) ≤ 304 := by omega
  unfold fluidThetaModes
  simp only [hk, ↓reduceIte]
  fin_cases j
  · simpa [fluidAngularNode, mul_div_assoc] using fluidThetaCos_node (κ := κ) (k := (k : ℕ)) hθ
  · simpa [fluidAngularNode, mul_div_assoc] using fluidThetaSin_node (κ := κ) (k := (k : ℕ)) hθ

end NavierStokes.SpectralProfile

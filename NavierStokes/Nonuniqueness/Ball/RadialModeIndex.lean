/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialRows.Even
public import NavierStokes.Nonuniqueness.Ball.RadialRows.Odd
public import NavierStokes.Nonuniqueness.Ball.RootEnclosures
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.Ball.RefinedRootChecks
public meta import NavierStokes.Nonuniqueness.Ball.RadialModeChecks
public meta import NavierStokes.Nonuniqueness.Ball.ModeIndex

/-!
# The radial factors of the basis functions at the quadrature points

The mode tables of the radial evaluation list the coordinates of the eigenvector tables: mode
`i` has the family and degree of `evenMode i` (`oddMode i`), and its refined root lies within
`2 ^ -64` of the exact root `evenRoot i` (`oddRoot i`) (`evenRadialMode_spec`, `oddRadialMode_spec`,
from the refinement checks of `NavierStokes.Nonuniqueness.Ball.RefinedRootChecks`).

`abs_evenRadialNodeRowStored_sub_le` and `abs_oddRadialNodeRowStored_sub_le` bound, at every
point `s = u / v ∈ [0, 1]` and for every coordinate `i`, the packed value from the stored rows
against `2 ^ 312` times component `c` of the reduced radial factor at the exact root: the error
is `radialNodeError` plus `2 ^ 312 δ` times the perturbation constant at the refined root,
`δ = 2 ^ -64`. `basisFrameRadial_evenRoot_eq` and `basisFrameRadial_oddRoot_eq` express the frame
coefficients of the basis functions `evenBasisFunction i (evenRoot i)` through these factors.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball

/-- The distance bound `2 ^ -64` between the exact and the refined roots. -/
noncomputable abbrev radialRootError : ℝ := 1 / 2 ^ 64

private theorem refined_parts {md : RadialMode} {p : ModePosition}
    (h : refinedRootCheck md p = true) : md.kind = p.kind ∧ md.degree = p.degree := by
  unfold refinedRootCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  exact h.1

/-- Every even radial mode has the correct kind and degree, a nonzero root numerator, and root error
below `radialRootError`. -/
theorem evenRadialMode_spec (i : Fin 1257) :
    (evenRadialMode i).kind = (evenMode i).kind ∧ (evenRadialMode i).degree = (evenMode i).degree ∧
      |evenRoot i - (evenRadialMode i).root radialRootExponent| < radialRootError ∧
      (evenRadialMode i).numerator ≠ 0 :=
  have h := evenRefinedRootCheck i
  have h' := abs_exactRoot_sub_lt_of_refinedRootCheck (evenMode_inBlocks i).2
    (evenMode_ne_zeroModePosition i) h
  ⟨(refined_parts h).1, (refined_parts h).2, h'.1, h'.2⟩

/-- Odd radial modes have the correct kind and degree; all except index zero have a nonzero
approximate root with certified error, while index zero has root numerator zero. -/
theorem oddRadialMode_spec (i : Fin 1260) :
    (oddRadialMode i).kind = (oddMode i).kind ∧ (oddRadialMode i).degree = (oddMode i).degree ∧
      (i ≠ 0 → |oddRoot i - (oddRadialMode i).root radialRootExponent| < radialRootError ∧
        (oddRadialMode i).numerator ≠ 0) ∧
      (i = 0 → (oddRadialMode i).numerator = 0) := by
  have h := oddRefinedRootCheck i
  refine ⟨(refined_parts h).1, (refined_parts h).2, fun hi ↦ ?_, fun hi ↦ ?_⟩
  · exact abs_exactRoot_sub_lt_of_refinedRootCheck (oddMode_inBlocks i).2
      (oddMode_ne_zeroModePosition hi) h
  · subst hi
    have hz : oddMode 0 = zeroModePosition := by rw [oddMode_zero]; rfl
    rw [hz] at h
    exact numerator_eq_zero_of_refinedRootCheck h

private theorem one_le_root {md : RadialMode}
    (h : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true)
    (ha : md.numerator ≠ 0) : 1 ≤ md.root radialRootExponent := by
  unfold radialModeCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq, ha, ↓reduceIte] at h
  have hQ : (Nat.pow 2 radialRootExponent : ℝ) ≤ md.numerator := by
    exact_mod_cast h.2.1.1.1.1.1.1.1
  unfold RadialMode.root
  rw [le_div_iff₀ (by positivity), one_mul]
  simpa [Nat.pow_eq] using hQ

private theorem radialFactorReduced_eq_one_of_numerator {md : RadialMode} (h : md.numerator = 0)
    (α : ℝ) (c : ℕ) (hk : md.kind = .meridional) (s : ℝ) : radialFactorReduced md α c s = 1 := by
  obtain ⟨k, l, a, K⟩ := md
  simp only at h hk
  subst hk h
  simp [radialFactorReduced]

private theorem abs_root_sub_le {md : RadialMode}
    (h : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true)
    {c u v : ℕ} (hv : 0 < v) (huv : u ≤ v) {α : ℝ}
    (hα : md.numerator ≠ 0 → |α - md.root radialRootExponent| < radialRootError) :
    |2 ^ (radialPowerBits + radialCoeffBits) * radialFactorReduced md
        (md.root radialRootExponent) c ((u : ℝ) / v) -
      2 ^ (radialPowerBits + radialCoeffBits) * radialFactorReduced md α c ((u : ℝ) / v)| ≤
      2 ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
        radialRootLipschitz md (md.root radialRootExponent) radialRootError c) := by
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  gcongr
  have hs₀ : (0 : ℝ) ≤ (u : ℝ) / v := by positivity
  have hs₁ : (u : ℝ) / v ≤ 1 := (div_le_one (by exact_mod_cast hv)).mpr (by exact_mod_cast huv)
  by_cases ha : md.numerator = 0
  · have hk : md.kind = .meridional := by
      unfold radialModeCheck at h
      simp only [Bool.and_eq_true, ha, ↓reduceIte] at h
      cases hkind : md.kind with
      | meridional => rfl
      | azimuthal => simp [hkind] at h
    rw [radialFactorReduced_eq_one_of_numerator ha, radialFactorReduced_eq_one_of_numerator ha,
      sub_self, abs_zero]
    · obtain ⟨k, l, a, K⟩ := md
      simp only at ha hk
      subst ha hk
      simp [radialRootLipschitz]
    · exact hk
    · exact hk
  · have h1 := one_le_root h ha
    exact abs_radialFactorReduced_sub_le md (one_le_degree_of_radialModeCheck h)
      (by linarith [show radialRootError < 1 by norm_num [radialRootError]])
      (by norm_num [radialRootError]) (hα ha).le hs₀ hs₁ c

/-- The packed radial values of the even coordinates from the stored rows, at the exact
roots. -/
theorem abs_evenRadialNodeRowStored_sub_le {c : ℕ} (hc : c ≤ 1) {u v : ℕ} (hv : 0 < v)
    (huv : u ≤ v) (i : Fin 1257) :
    |(signedSlot radialSlotWidth i (evenRadialNodeRowStored c u v) : ℝ) -
        2 ^ (radialPowerBits + radialCoeffBits) *
          radialFactorReduced (evenRadialMode i) (evenRoot i) c ((u : ℝ) / v)| ≤
      radialNodeError + 2 ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
        radialRootLipschitz (evenRadialMode i) ((evenRadialMode i).root radialRootExponent)
          radialRootError c) := by
  have h₁ := abs_evenRadialNodeRow_sub_le c hv huv i.isLt
  rw [← evenRadialNodeRowStored_eq hc] at h₁
  have h₂ := abs_root_sub_le (evenRadialMode_check i) (c := c) hv huv (α := evenRoot i)
    (fun _ ↦ (evenRadialMode_spec i).2.2.1)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- The packed radial values of the odd coordinates from the stored rows, at the exact roots. -/
theorem abs_oddRadialNodeRowStored_sub_le {c : ℕ} (hc : c ≤ 1) {u v : ℕ} (hv : 0 < v)
    (huv : u ≤ v) (i : Fin 1260) :
    |(signedSlot radialSlotWidth i (oddRadialNodeRowStored c u v) : ℝ) -
        2 ^ (radialPowerBits + radialCoeffBits) *
          radialFactorReduced (oddRadialMode i) (oddRoot i) c ((u : ℝ) / v)| ≤
      radialNodeError + 2 ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
        radialRootLipschitz (oddRadialMode i) ((oddRadialMode i).root radialRootExponent)
          radialRootError c) := by
  have h₁ := abs_oddRadialNodeRow_sub_le c hv huv i.isLt
  rw [← oddRadialNodeRowStored_eq hc] at h₁
  have h₂ := abs_root_sub_le (oddRadialMode_check i) (c := c) hv huv (α := oddRoot i)
    (fun ha ↦ ((oddRadialMode_spec i).2.2.1 fun hi ↦ ha ((oddRadialMode_spec i).2.2.2 hi)).1)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- The frame coefficients of the even basis functions at the exact roots. -/
theorem basisFrameRadial_evenRoot_eq (i : Fin 1257) (r : ℝ) (j : Fin 3) :
    basisFrameRadial 32 (evenMode i).kind (evenMode i).degree (evenRoot i) r j =
      radialFrameWeight (evenMode i).kind (evenRoot i) j *
        radialFactorReduced (evenRadialMode i) (evenRoot i)
          (radialFrameComponent (evenMode i).kind j) (r / 32) := by
  obtain ⟨hk, hl, -, hnum⟩ := evenRadialMode_spec i
  have h := basisFrameRadial_eq_radialFactorReduced (evenRadialMode i)
    (one_le_degree_of_radialModeCheck (evenRadialMode_check i)) (α := evenRoot i)
    ⟨fun ha ↦ absurd ha hnum, fun h0 ↦ absurd h0 (evenRoot_pos i).ne'⟩ r j
  rwa [hk, hl] at h

/-- The frame coefficients of the odd basis functions at the exact roots. -/
theorem basisFrameRadial_oddRoot_eq (i : Fin 1260) (r : ℝ) (j : Fin 3) :
    basisFrameRadial 32 (oddMode i).kind (oddMode i).degree (oddRoot i) r j =
      radialFrameWeight (oddMode i).kind (oddRoot i) j *
        radialFactorReduced (oddRadialMode i) (oddRoot i)
          (radialFrameComponent (oddMode i).kind j) (r / 32) := by
  obtain ⟨hk, hl, hpos, hzero⟩ := oddRadialMode_spec i
  have hnum : (oddRadialMode i).numerator = 0 ↔ oddRoot i = 0 := by
    by_cases hi : i = 0
    · subst hi
      exact ⟨fun _ ↦ oddRoot_zero, fun _ ↦ hzero rfl⟩
    · exact ⟨fun ha ↦ absurd ha (hpos hi).2, fun h0 ↦ absurd h0 (oddRoot_pos hi).ne'⟩
  have h := basisFrameRadial_eq_radialFactorReduced (oddRadialMode i)
    (one_le_degree_of_radialModeCheck (oddRadialMode_check i)) (α := oddRoot i) hnum r j
  rwa [hk, hl] at h

end NavierStokes.Nonuniqueness.Ball

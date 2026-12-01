/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialNodeValues
public import NavierStokes.Nonuniqueness.Profile.Compensation
public import CAS.Numerics.TrigRotation

/-!
# The radial modes of the compensation matrix at the quadrature nodes

The radial modes of the six stored entries of the compensation matrix are `cos((2m + 1) t)` and
`sin((2m + 2) t)` at `t = π r / 64`. At a node `s = r / 32 = u / v` of the radial rule the angle is
`t = u π / (2 v)`, so one table entry `trigPi v P u` approximates `(cos t, sin t)` within one unit
of `2 ^ -P`, and `rotationPower` gives every multiple: `compensationModeApprox P slot m u v` is
within `4 (2m + 2)` units of `2 ^ P` times the mode (`abs_compensationModeApprox_sub_le`) as long
as `8 (2m + 2) ≤ 2 ^ P`. `abs_compensationModeApprox_node_sub_le` states it at the nodes
`radialRule.panelNode 0 32 24 p i`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics NavierStokes.SpectralProfile CAS.Continuum

/-- The radial frequency `2m + 1` (rows `A11, A12, A22`) or `2m + 2` (rows `A13, A23, A33`) of
the radial mode `m` of a stored entry. -/
def compensationModeFrequency (slot : Fin 6) (m : ℕ) : ℕ :=
  if slot = 0 ∨ slot = 1 ∨ slot = 3 then 2 * m + 1 else 2 * m + 2

/-- The fixed-point value of the radial mode `m` of a stored entry at `t = u π / (2 v)`, on the
grid `2 ^ -P`. -/
def compensationModeApprox (P : ℕ) (slot : Fin 6) (m u v : ℕ) : ℤ :=
  if slot = 0 ∨ slot = 1 ∨ slot = 3 then
    (rotationPower P (trigPi v P u) (compensationModeFrequency slot m)).1
  else (rotationPower P (trigPi v P u) (compensationModeFrequency slot m)).2

/-- Compensation radial slots 0, 1 and 3 use cosine modes; the other three slots use sine modes at
their prescribed frequencies. -/
theorem compensationRadialMode_eq (slot : Fin 6) (m : ℕ) (t : ℝ) :
    compensationRadialMode slot m t =
      if slot = 0 ∨ slot = 1 ∨ slot = 3 then
        Real.cos (compensationModeFrequency slot m * t)
      else Real.sin (compensationModeFrequency slot m * t) := by
  unfold compensationModeFrequency
  fin_cases slot <;> simp [compensationRadialMode]

/-- The radial modes of the compensation entries from one table entry and its powers. -/
theorem abs_compensationModeApprox_sub_le {P : ℕ} (hP : 1 ≤ P) (slot : Fin 6) {m u v : ℕ}
    (hv : 0 < v) (hm : 8 * (2 * m + 2) ≤ 2 ^ P) :
    |(compensationModeApprox P slot m u v : ℝ) -
        2 ^ P * compensationRadialMode slot m (u * Real.pi / (2 * v))| ≤ 4 * (2 * m + 2) := by
  have hw := trigPi_sound v P hv u
  have hk : 8 * compensationModeFrequency slot m ≤ 2 ^ P := by
    unfold compensationModeFrequency; split_ifs <;> omega
  have h := rotationPower_sound hP hw hk
  have hf : (compensationModeFrequency slot m : ℝ) ≤ 2 * m + 2 := by
    unfold compensationModeFrequency; split_ifs <;> push_cast <;> linarith
  rw [compensationRadialMode_eq]
  unfold compensationModeApprox
  split_ifs
  · exact h.1.trans (by linarith)
  · exact h.2.trans (by linarith)

/-- The radial modes of the compensation entries at the nodes of the radial rule. -/
theorem abs_compensationModeApprox_node_sub_le {P : ℕ} (hP : 1 ≤ P) (slot : Fin 6) {m p : ℕ}
    (hp : p < 24) (i : Fin 32) (hm : 8 * (2 * m + 2) ≤ 2 ^ P) :
    |(compensationModeApprox P slot m (radialNodeU p i) (radialNodeV i) : ℝ) -
        2 ^ P * compensationRadialMode slot m (Real.pi * radialRule.panelNode 0 32 24 p i / 64)| ≤
      4 * (2 * m + 2) := by
  obtain ⟨hs, hv, _⟩ := radialNode_spec hp i
  have ht : Real.pi * radialRule.panelNode 0 32 24 p i / 64 =
      (radialNodeU p i : ℝ) * Real.pi / (2 * radialNodeV i) := by
    have hvR : (radialNodeV i : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    have h32 : radialRule.panelNode 0 32 24 p i = 32 * ((radialNodeU p i : ℝ) / radialNodeV i) := by
      rw [hs]; ring
    rw [h32]
    field_simp
    ring
  rw [ht]
  exact abs_compensationModeApprox_sub_le hP slot hv hm

end NavierStokes.Nonuniqueness.Ball

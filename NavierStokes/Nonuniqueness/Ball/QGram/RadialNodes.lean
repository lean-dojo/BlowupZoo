/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialNodeValues

/-!
# The radial factors at the nodes of the composite rule with `P` panels

The Gram matrices of the fields `Q ψ̄_j` integrate products of two compensation matrices, whose
radial modes reach twice the rates of the pairing integrands; their radial rule has `40` panels.
`gramNodeU P p i / gramNodeV P i` is node `i` of panel `p` of the rule with `P` panels on
`[0, 32]`, divided by `32` (`gramNode_spec`), and `evenRadialValueAt c u v` rounds the packed
radial values of the even modes at `s = u / v` to `80`-bit slots on the grid `2 ^ (-48)`, within
the bound of `abs_evenRadialValueAt_sub_le` of the reduced radial factors at the exact roots
(the odd modes alike).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics CAS.Continuum

/-- The numerator of `s` at node `i` of panel `p` of the rule with `P` panels. -/
def gramNodeU (p i : ℕ) : ℕ :=
  ((2 * (p : ℤ) + 1) * ((radialRuleNodes.getD i 0).den : ℤ) + (radialRuleNodes.getD i 0).num).toNat

/-- The denominator of `s` at node `i` of every panel of the rule with `P` panels. -/
def gramNodeV (P i : ℕ) : ℕ := 2 * P * (radialRuleNodes.getD i 0).den

/-- `gramNodeU p i / gramNodeV P i` is node `i` of panel `p` of the rule with `P` panels on
`[0, 32]`, divided by `32`, and lies in `[0, 1]`. -/
theorem gramNode_spec {P p : ℕ} (hp : p < P) (i : Fin 32) :
    ((gramNodeU p i : ℝ) / gramNodeV P i = radialRule.panelNode 0 32 P p i / 32) ∧
      0 < gramNodeV P i ∧ gramNodeU p i ≤ gramNodeV P i := by
  set ξ : ℚ := radialRuleNodes.getD i 0 with hξ
  have hnode : radialRule.node i = ξ := rfl
  have hmem := radialRule_valid.mem_Icc i
  rw [hnode] at hmem
  have hden : (0 : ℤ) < ξ.den := by exact_mod_cast ξ.den_pos
  have hξR : (ξ : ℝ) = (ξ.num : ℝ) / ξ.den := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hdenR : (0 : ℝ) < ξ.den := by exact_mod_cast ξ.den_pos
  have hnum_lo : -(ξ.den : ℤ) ≤ ξ.num := by
    have h1 : (-1 : ℝ) ≤ ξ.num / ξ.den := hξR ▸ hmem.1
    rw [le_div_iff₀ hdenR] at h1
    have : (-(ξ.den : ℝ)) ≤ ξ.num := by linarith
    exact_mod_cast this
  have hnum_hi : ξ.num ≤ (ξ.den : ℤ) := by
    have h1 : (ξ.num : ℝ) / ξ.den ≤ 1 := hξR ▸ hmem.2
    rw [div_le_iff₀ hdenR] at h1
    have : (ξ.num : ℝ) ≤ ξ.den := by linarith
    exact_mod_cast this
  have hU : ((gramNodeU p i : ℕ) : ℤ) = (2 * (p : ℤ) + 1) * ξ.den + ξ.num := by
    unfold gramNodeU
    rw [← hξ, Int.toNat_of_nonneg (by nlinarith)]
  have hUR : (gramNodeU p i : ℝ) = (2 * (p : ℝ) + 1) * ξ.den + ξ.num := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) hU
    push_cast at this
    exact this
  have hP : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hVR : (gramNodeV P i : ℝ) = 2 * P * ξ.den := by
    unfold gramNodeV; rw [← hξ]; push_cast; ring
  refine ⟨?_, by unfold gramNodeV; rw [← hξ]; exact Nat.mul_pos (by omega) ξ.den_pos, ?_⟩
  · rw [hUR, hVR, HermiteRule.panelNode, HermiteRule.panelPoint, HermiteRule.panelPoint, hnode,
      hξR]
    field_simp
    push_cast
    ring
  · have : ((gramNodeU p i : ℕ) : ℤ) ≤ ((gramNodeV P i : ℕ) : ℤ) := by
      rw [hU]
      unfold gramNodeV
      rw [← hξ]
      push_cast
      have hp' : (p : ℤ) + 1 ≤ P := by omega
      nlinarith
    exact_mod_cast this

/-- The rounded radial values of the even modes, component `c`, at `s = u / v`. -/
def evenRadialValueAt (c u v : ℕ) : ℕ :=
  roundRowByHalving radialSlotWidth radialNodeWidth radialNodeShift 11
    (Nat.mod (evenRadialNodeRowStored c u v) (Nat.pow 2 (radialSlotWidth * 1257)))

/-- The rounded radial values of the odd modes, component `c`, at `s = u / v`. -/
def oddRadialValueAt (c u v : ℕ) : ℕ :=
  roundRowByHalving radialSlotWidth radialNodeWidth radialNodeShift 11
    (Nat.mod (oddRadialNodeRowStored c u v) (Nat.pow 2 (radialSlotWidth * 1260)))

/-- The rounded radial values of the even modes at `s = u / v ∈ [0, 1]`, against the reduced
radial factors at the exact roots. -/
theorem abs_evenRadialValueAt_sub_le {c : ℕ} (hc : c ≤ 1) {u v : ℕ} (hv : 0 < v) (huv : u ≤ v)
    (k : Fin 1257) :
    |(signedSlot radialNodeWidth k (evenRadialValueAt c u v) : ℝ) - 2 ^ radialNodeBits *
        radialFactorReduced (evenRadialMode k) (evenRoot k) c ((u : ℝ) / v)| ≤
      1 / 2 + (radialNodeError + 2 ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
        radialRootLipschitz (evenRadialMode k) ((evenRadialMode k).root radialRootExponent)
          radialRootError c)) / 2 ^ radialNodeShift := by
  have hs₀ : (0 : ℝ) ≤ (u : ℝ) / v := by positivity
  have hs₁ : (u : ℝ) / v ≤ 1 := (div_le_one (by exact_mod_cast hv)).mpr (by exact_mod_cast huv)
  have hbound : ∀ j < 1257, |(signedSlot radialSlotWidth j (evenRadialNodeRowStored c u v) : ℝ)|
      < 2 ^ 335 := by
    intro j hj
    have h := abs_evenRadialNodeRow_sub_le c hv huv hj
    rw [← evenRadialNodeRowStored_eq hc] at h
    exact abs_radialSlot_lt h
      (abs_radialFactorReduced_root_le (evenRadialMode_check ⟨j, hj⟩) c hs₀ hs₁)
  exact abs_radialRound_sub_le (abs_roundRow_sub_le (n := 1257) (by norm_num) hbound k.isLt)
    (abs_evenRadialNodeRowStored_sub_le hc hv huv k)

/-- The rounded radial values of the odd modes at `s = u / v ∈ [0, 1]`, against the reduced
radial factors at the exact roots. -/
theorem abs_oddRadialValueAt_sub_le {c : ℕ} (hc : c ≤ 1) {u v : ℕ} (hv : 0 < v) (huv : u ≤ v)
    (k : Fin 1260) :
    |(signedSlot radialNodeWidth k (oddRadialValueAt c u v) : ℝ) - 2 ^ radialNodeBits *
        radialFactorReduced (oddRadialMode k) (oddRoot k) c ((u : ℝ) / v)| ≤
      1 / 2 + (radialNodeError + 2 ^ (radialPowerBits + radialCoeffBits) * (radialRootError *
        radialRootLipschitz (oddRadialMode k) ((oddRadialMode k).root radialRootExponent)
          radialRootError c)) / 2 ^ radialNodeShift := by
  have hs₀ : (0 : ℝ) ≤ (u : ℝ) / v := by positivity
  have hs₁ : (u : ℝ) / v ≤ 1 := (div_le_one (by exact_mod_cast hv)).mpr (by exact_mod_cast huv)
  have hbound : ∀ j < 1260, |(signedSlot radialSlotWidth j (oddRadialNodeRowStored c u v) : ℝ)|
      < 2 ^ 335 := by
    intro j hj
    have h := abs_oddRadialNodeRow_sub_le c hv huv hj
    rw [← oddRadialNodeRowStored_eq hc] at h
    exact abs_radialSlot_lt h
      (abs_radialFactorReduced_root_le (oddRadialMode_check ⟨j, hj⟩) c hs₀ hs₁)
  exact abs_radialRound_sub_le (abs_roundRow_sub_le (n := 1260) (by norm_num) hbound k.isLt)
    (abs_oddRadialNodeRowStored_sub_le hc hv huv k)

end NavierStokes.Nonuniqueness.Ball

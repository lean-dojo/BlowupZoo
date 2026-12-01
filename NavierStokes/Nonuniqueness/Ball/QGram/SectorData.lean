/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Kernel
public import NavierStokes.Nonuniqueness.Ball.OddEigenvectorData
public import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData
public import NavierStokes.Nonuniqueness.Ball.RadialModeData
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups

/-!
# The sector data of the Gram kernel

The coefficients `C_{k a} w_k` of the radial combinations: the grid numerators of the
eigenvectors (`2 ^ 96 V_{k a}`) times `wfixOf`, `2 ^ 64` times the factor of the frame weight
of mode `k` relative to `√(2 / π)` (`1` for the meridional modes, `√α` for the azimuthal ones,
`√(π / 2)` for `e_z`), and the group rows of the kernel built from them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- `2 ^ 64` times the frame weight factor of a mode relative to `√(2 / π)`, rounded down: `1`
for the meridional modes, `√α` for the azimuthal ones (`α = numerator / 2 ^ 64`) and `√(π / 2)`
for `e_z` (numerator `0`). -/
def wfixOf (md : RadialMode) : ℕ :=
  if md.kind = .meridional then (if md.numerator = 0 then 23119565135021103461 else 2 ^ 64)
  else Nat.sqrt (md.numerator * 2 ^ 64)

/-- The coefficient `2 ^ 160 C_{k a} w_k` of odd mode `k` in field `a`. -/
def oddCw (k a : ℕ) : ℤ :=
  signedSlot 104 a (oddEigenvectorGrid.getNat k) * wfixOf (oddRadialMode k)

/-- The coefficient `2 ^ 160 C_{k a} w_k` of even mode `k` in field `a`. -/
def evenCw (k a : ℕ) : ℤ :=
  signedSlot 104 a (evenEigenvectorGrid.getNat k) * wfixOf (evenRadialMode k)

/-- The coefficient at slot `x = F (K - 1 - k) + a` of the group row of modes
`start, …, start + K - 1` for `nF` fields at the field stride `F`. -/
def groupCwCoeff (cw : ℕ → ℕ → ℤ) (F nF start K x : ℕ) : ℤ :=
  if x / F < K ∧ x % F < nF then cw (start + (K - 1 - x / F)) (x % F) else 0

/-- The group row of the kernel: `F K` signed slots of width `256`. -/
def groupCwRow (cw : ℕ → ℕ → ℤ) (F nF start K : ℕ) : ℤ :=
  zSum (Nat.mul F K) fun x ↦ zUp 256 x (groupCwCoeff cw F nF start K x)

/-- The primitive group-row construction is the signed width-256 packing of its reversed mode
coefficients and zero field padding, over exactly `F*K` positions. -/
theorem groupCwRow_eq (cw : ℕ → ℕ → ℤ) (F nF start K : ℕ) :
    groupCwRow cw F nF start K = zPack 256 (F * K) (groupCwCoeff cw F nF start K) := by
  unfold groupCwRow
  rw [zSum_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [zUp_eq]

end NavierStokes.Nonuniqueness.Ball

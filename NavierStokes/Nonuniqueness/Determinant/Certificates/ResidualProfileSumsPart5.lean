/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileSumsData
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileSumsData -- shake: keep

/-!
# The weighted absolute columns of the profile data, source 2, slots 150 to 299

The check of the stored literal in this range, with `cega [fast]`. Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- For profile source `2` and `150 ≤ t < 300`, the 256-bit slot `300 * 2 + t` of `resProfLit`
stores the weighted absolute sum of the coefficient integers at scale `2^136` in column `t / 2`; the
weights are `1` for even `t` and `2m + 1` for odd `t`. -/
theorem resProfLit_check_part5 : ∀ t : Fin 300, 150 ≤ t.val → t.val < 300 →
    Nat.beq (slot 256 (300 * 2 + t) resProfLit) (resProfColSum 2 (t / 2) (t % 2)) = true := by
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Determinant

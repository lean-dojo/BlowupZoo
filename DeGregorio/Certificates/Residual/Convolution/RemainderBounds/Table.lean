/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Rows0
public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Rows1
public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Rows2

/-!
# Residual remainder controls over the complete reference mesh

Passing from midpoint sums of the residual to integrals needs numerical bounds on every mesh panel.
`remainder_checked` states that the check `remainderCheck j` holds for all 8000 panels `j`. At the
midpoint it bounds the profile's cubic, the reaction and transport coefficients, the derivative of
the residual (by `13/10000`) and the transport times the profile's third derivative, and on the
panel the cubic's second derivative. `rowCheck_all` joins the nine kernel checks (`cega [fast]`) of
the shards `Rows0` to `Rows2`, and seven modules use `remainder_checked`, such as
`DeGregorio.Certificates.Residual.Convolution.GlobalRemainder`.
-/

@[expose] public section

open CAS.Numerics
open DeGregorio.Stability.Nonlocal.Canonical.Convolution (natAll_blocks_spec)

namespace DeGregorio.Certificates.Residual.Convolution.RemainderBounds

/-- Every panel passes the ball test of its controls. -/
theorem rowCheck_all {i : ℕ} (hi : i < 8000) : rowCheck i = true := by
  have hf : fastRowCheck (i / 128) (i % 128) = true := by
    rcases (by omega : (0 ≤ i ∧ i < 896) ∨
        (896 ≤ i ∧ i < 1792) ∨
        (1792 ≤ i ∧ i < 2688) ∨
        (2688 ≤ i ∧ i < 3584) ∨
        (3584 ≤ i ∧ i < 4480) ∨
        (4480 ≤ i ∧ i < 5376) ∨
        (5376 ≤ i ∧ i < 6272) ∨
        (6272 ≤ i ∧ i < 7168) ∨
        (7168 ≤ i ∧ i < 8064)) with h | h | h | h | h | h | h | h | h
    · exact natAll_blocks_spec blocks_checked_0 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_1 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_2 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_3 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_4 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_5 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_6 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_7 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_8 h.1 h.2
  have h := rowCheck_of_fast (Nat.mod_lt i (by norm_num)) (by omega) hf
  rwa [Nat.div_add_mod] at h

/-- Every physical panel satisfies all numerical controls used by the remainder proof. -/
theorem remainder_checked : ∀ j : Fin 8000, remainderCheck j = true :=
  fun j ↦ remainderCheck_of_balls 192 j (rowCheck_all j.isLt)

end DeGregorio.Certificates.Residual.Convolution.RemainderBounds

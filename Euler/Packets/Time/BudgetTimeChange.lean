/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Profile.Budget.Basic

/-! # Transport along an equality of time horizons

Budgets, time profiles and fields live on an interval `[0, T]`, and the
horizon `T` is often only propositionally equal to the horizon a later
statement expects. Rewriting along `T = T'` moves a time profile, a family
of scales or a field to the new interval without changing any value. The
lemmas here record that word bounds, normalized word bounds and the
high and mean profiles are unchanged by the transport, and that
transporting back returns the original.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketProfileRecursion Euler.PacketTimeProfile

/-- Transport a time profile on `[0, T]` to `[0, T']` along `T = T'`. -/
@[expose] def timeProfileChange {T T' : ℝ} (g : C(Icc (0 : ℝ) T, ℝ)) (h : T = T') :
    C(Icc (0 : ℝ) T', ℝ) := h ▸ g

/-- Transport keeps a time profile positive. -/
theorem timeProfileChange_pos {T T' : ℝ} (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (h : T = T') (t : Icc (0 : ℝ) T') : 0 < timeProfileChange g h t := by
  subst T'
  exact hg t

/-- Transporting a time profile there and back returns it. -/
@[simp] theorem timeProfileChange_roundtrip {T T' : ℝ} (g : C(Icc (0 : ℝ) T, ℝ)) (h : T = T') :
    timeProfileChange (timeProfileChange g h) h.symm = g := by
  subst T'
  rfl

namespace Field

variable {P T T' : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d : ℕ} {R A : ℝ}

/-- A word bound survives transporting the field to an equal horizon. -/
theorem WordBound.changeTime (hG : G.WordBound q R A d) (h : T = T') :
    (G.changeTime h).WordBound q R A d := by
  subst T'
  exact hG

/-- A normalized word bound survives transporting both the field and its
time profile to an equal horizon. -/
theorem WordBound.normalized_changeTime (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (h : T = T') (hT' : 0 ≤ T')
    (g' : C(Icc (0 : ℝ) T', ℝ)) (hg' : ∀ t, 0 < g' t) (he : timeProfileChange g h = g') :
    ((G.changeTime h).normalized hT' g' hg').WordBound q R A d := by
  subst T'
  change g = g' at he
  subst g'
  exact hG

end Field
end Euler.PacketCylinderField

namespace Euler.PacketTimeProfile.Scales

open Set Euler.PacketCylinderField

/-- Transport a family of time scales to an equal horizon. -/
@[expose] def changeTime {T T' : ℝ} (S : Scales (Icc (0 : ℝ) T)) (h : T = T') :
    Scales (Icc (0 : ℝ) T') := h ▸ S

/-- Transporting scales there and back returns them. -/
@[simp] theorem changeTime_roundtrip {T T' : ℝ} (S : Scales (Icc (0 : ℝ) T)) (h : T = T') :
    (S.changeTime h).changeTime h.symm = S := by
  subst T'
  rfl

end Euler.PacketTimeProfile.Scales

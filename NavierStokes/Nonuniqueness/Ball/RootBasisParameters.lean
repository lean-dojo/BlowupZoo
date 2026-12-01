/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.ModeIntegrals
public import NavierStokes.Nonuniqueness.Ball.RootEnclosures

/-!
# The ball modes at their exact roots are basis functions

`BasisParameters k l α` (`NavierStokes.Nonuniqueness.Ball.ModeIntegrals`) says when the frame
coefficients describe the ball basis function of kind `k` and degree `l` at the parameter `α`.
Every odd and every even mode below the cut `100` satisfies it at its exact root of
`NavierStokes.Nonuniqueness.Ball.RootEnclosures` (`basisParameters_oddRoot`,
`basisParameters_evenRoot`): an azimuthal mode for any `α`, a meridional one because its root is
a nonzero root of the boundary function. The first odd coordinate is the zero mode, the
meridional function of degree one at `α = 0`.
-/

public section

namespace NavierStokes.Nonuniqueness.Ball

/-- The parameters of every odd coordinate are those of a basis function at a root; the first
coordinate is the zero mode, the meridional function of degree one at `α = 0`. -/
theorem basisParameters_oddRoot (k : Fin 1260) :
    BasisParameters (oddMode k).kind (oddMode k).degree (oddRoot k) := by
  by_cases hk : k = 0
  · subst hk
    rw [oddRoot_zero, oddMode_zero]
    exact ⟨le_rfl, fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
  have hroot := (oddRoot_spec hk).2
  have hl : 1 ≤ (oddMode k).degree := admissible_oddMode k
  have hα := (oddRoot_pos hk).ne'
  generalize (oddMode k).kind = kk at hroot ⊢
  cases kk with
  | meridional => exact ⟨hl, fun h ↦ absurd h hα, fun _ ↦ hroot⟩
  | azimuthal => trivial

/-- The parameters of every even coordinate are those of a basis function at a root. -/
theorem basisParameters_evenRoot (k : Fin 1257) :
    BasisParameters (evenMode k).kind (evenMode k).degree (evenRoot k) := by
  have hroot := (evenRoot_spec k).2
  have hl : 1 ≤ (evenMode k).degree := admissible_evenMode k
  have hα := (evenRoot_pos k).ne'
  generalize (evenMode k).kind = kk at hroot ⊢
  cases kk with
  | meridional => exact ⟨hl, fun h ↦ absurd h hα, fun _ ↦ hroot⟩
  | azimuthal => trivial

end NavierStokes.Nonuniqueness.Ball

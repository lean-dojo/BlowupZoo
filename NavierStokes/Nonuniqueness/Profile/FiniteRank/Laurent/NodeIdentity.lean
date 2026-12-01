/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionNodes

/-!
# The interaction node value in cosine parts

Write the ten transported values of a field as `s · aₖ` (values `1, 2, 4, 5, 6`, with `s = sin θ`)
or `aₖ`, the swirl `2` sharing the part `a₉` of the swirl over `sin θ`, and take the four
transporting values `a₀, s a₁, s a₉, a₉` of a second field the same way. With `s² = 1 - cos² θ`,
the three squared interaction components are `cos² β` times a sum of 78 terms
`c sin^e₀ β cos^e₁ β cos^e₂ θ (a S₀ a S₁) (b T₀ b T₁)` (`sum_sq_interactionCoeff_eq`). The pairs
`(S₀, S₁)` and `(T₀, T₁)` range over 33 pairs of parts, so after summing over the fields only 33
Gram series of the parts enter.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open Finset

/-- A term `c sin^e₀ β cos^e₁ β cos^e₂ θ (a S₀ a S₁) (b T₀ b T₁)` of the node value. -/
structure GramTerm where
  /-- The integer coefficient. -/
  coef : ℤ
  /-- The power of `sin β`. -/
  e0 : ℕ
  /-- The power of `cos β`. -/
  e1 : ℕ
  /-- The power of `cos θ`. -/
  e2 : ℕ
  /-- The first part of the transporting field. -/
  S0 : ℕ
  /-- The second part of the transporting field. -/
  S1 : ℕ
  /-- The first part of the transported field. -/
  T0 : ℕ
  /-- The second part of the transported field. -/
  T1 : ℕ

/-- The value of a term at `sin β = t0`, `cos β = t1`, `cos θ = t2` and the parts `a`, `b`. -/
def GramTerm.value (τ : GramTerm) (t0 t1 t2 : ℝ) (a b : ℕ → ℝ) : ℝ :=
  τ.coef * t0 ^ τ.e0 * t1 ^ τ.e1 * t2 ^ τ.e2 * (a τ.S0 * a τ.S1) * (b τ.T0 * b τ.T1)

/-- The 78 terms of the node value. -/
def gramTerms : List GramTerm :=
  [⟨1, 4, 0, 0, 0, 0, 0, 0⟩, ⟨-2, 3, 1, 0, 0, 0, 0, 3⟩, ⟨1, 4, 0, 0, 0, 0, 1, 1⟩,
    ⟨-1, 4, 0, 2, 0, 0, 1, 1⟩, ⟨-2, 3, 1, 0, 0, 0, 1, 4⟩, ⟨2, 3, 1, 2, 0, 0, 1, 4⟩,
    ⟨1, 2, 2, 0, 0, 0, 3, 3⟩, ⟨1, 2, 2, 0, 0, 0, 4, 4⟩, ⟨-1, 2, 2, 2, 0, 0, 4, 4⟩,
    ⟨1, 2, 2, 0, 0, 0, 5, 5⟩, ⟨-1, 2, 2, 2, 0, 0, 5, 5⟩, ⟨-2, 3, 1, 0, 0, 0, 5, 9⟩,
    ⟨2, 3, 1, 2, 0, 0, 5, 9⟩, ⟨1, 4, 0, 0, 0, 0, 9, 9⟩, ⟨-1, 4, 0, 2, 0, 0, 9, 9⟩,
    ⟨2, 1, 1, 0, 0, 1, 0, 4⟩, ⟨-2, 1, 1, 2, 0, 1, 0, 4⟩, ⟨-2, 2, 0, 0, 0, 1, 0, 6⟩,
    ⟨2, 2, 0, 2, 0, 1, 0, 6⟩, ⟨-2, 1, 1, 0, 0, 1, 1, 3⟩, ⟨2, 1, 1, 2, 0, 1, 1, 3⟩,
    ⟨-2, 2, 0, 0, 0, 1, 1, 7⟩, ⟨2, 2, 0, 2, 0, 1, 1, 7⟩, ⟨2, 1, 1, 0, 0, 1, 3, 6⟩,
    ⟨-2, 1, 1, 2, 0, 1, 3, 6⟩, ⟨2, 1, 1, 0, 0, 1, 4, 7⟩, ⟨-2, 1, 1, 2, 0, 1, 4, 7⟩,
    ⟨2, 1, 1, 0, 0, 1, 5, 8⟩, ⟨-2, 1, 1, 2, 0, 1, 5, 8⟩, ⟨-2, 2, 0, 0, 0, 1, 8, 9⟩,
    ⟨2, 2, 0, 2, 0, 1, 8, 9⟩, ⟨2, 1, 1, 0, 0, 9, 0, 5⟩, ⟨-2, 1, 1, 2, 0, 9, 0, 5⟩,
    ⟨2, 1, 1, 1, 0, 9, 1, 5⟩, ⟨-2, 1, 1, 3, 0, 9, 1, 5⟩, ⟨-2, 1, 1, 0, 0, 9, 3, 9⟩,
    ⟨2, 1, 1, 2, 0, 9, 3, 9⟩, ⟨-2, 1, 1, 1, 0, 9, 4, 9⟩, ⟨2, 1, 1, 3, 0, 9, 4, 9⟩,
    ⟨1, 0, 0, 0, 1, 1, 0, 0⟩, ⟨-1, 0, 0, 2, 1, 1, 0, 0⟩, ⟨2, 0, 0, 0, 1, 1, 0, 7⟩,
    ⟨-2, 0, 0, 2, 1, 1, 0, 7⟩, ⟨1, 0, 0, 0, 1, 1, 1, 1⟩, ⟨-2, 0, 0, 2, 1, 1, 1, 1⟩,
    ⟨1, 0, 0, 4, 1, 1, 1, 1⟩, ⟨-2, 0, 0, 0, 1, 1, 1, 6⟩, ⟨4, 0, 0, 2, 1, 1, 1, 6⟩,
    ⟨-2, 0, 0, 4, 1, 1, 1, 6⟩, ⟨1, 0, 0, 0, 1, 1, 6, 6⟩, ⟨-2, 0, 0, 2, 1, 1, 6, 6⟩,
    ⟨1, 0, 0, 4, 1, 1, 6, 6⟩, ⟨1, 0, 0, 0, 1, 1, 7, 7⟩, ⟨-1, 0, 0, 2, 1, 1, 7, 7⟩,
    ⟨1, 0, 0, 0, 1, 1, 8, 8⟩, ⟨-1, 0, 0, 2, 1, 1, 8, 8⟩, ⟨2, 0, 0, 0, 1, 9, 0, 8⟩,
    ⟨-2, 0, 0, 2, 1, 9, 0, 8⟩, ⟨-2, 0, 0, 1, 1, 9, 0, 9⟩, ⟨2, 0, 0, 3, 1, 9, 0, 9⟩,
    ⟨2, 0, 0, 1, 1, 9, 1, 8⟩, ⟨-2, 0, 0, 3, 1, 9, 1, 8⟩, ⟨2, 0, 0, 0, 1, 9, 1, 9⟩,
    ⟨-4, 0, 0, 2, 1, 9, 1, 9⟩, ⟨2, 0, 0, 4, 1, 9, 1, 9⟩, ⟨-2, 0, 0, 0, 1, 9, 6, 9⟩,
    ⟨4, 0, 0, 2, 1, 9, 6, 9⟩, ⟨-2, 0, 0, 4, 1, 9, 6, 9⟩, ⟨-2, 0, 0, 1, 1, 9, 7, 9⟩,
    ⟨2, 0, 0, 3, 1, 9, 7, 9⟩, ⟨1, 0, 0, 0, 9, 9, 0, 0⟩, ⟨-1, 0, 0, 2, 9, 9, 0, 0⟩,
    ⟨2, 0, 0, 1, 9, 9, 0, 1⟩, ⟨-2, 0, 0, 3, 9, 9, 0, 1⟩, ⟨1, 0, 0, 2, 9, 9, 1, 1⟩,
    ⟨-1, 0, 0, 4, 9, 9, 1, 1⟩, ⟨1, 0, 0, 0, 9, 9, 9, 9⟩, ⟨-1, 0, 0, 2, 9, 9, 9, 9⟩]

/-- The node value in parts: the sum of the terms. -/
noncomputable def gramTermSum (t0 t1 t2 : ℝ) (a b : ℕ → ℝ) : ℝ :=
  (gramTerms.map (·.value t0 t1 t2 a b)).sum

/-- The ten transported values from the parts `a` and `s = sin θ`. -/
def partVec (s : ℝ) (a : ℕ → ℝ) : Fin 10 → ℝ :=
  ![a 0, s * a 1, s * a 9, a 3, s * a 4, s * a 5, s * a 6, a 7, a 8, a 9]

/-- **The node value in cosine parts.** -/
theorem sum_sq_interactionCoeff_eq (t0 t1 t2 s : ℝ) (hs : s ^ 2 = 1 - t2 ^ 2) (a b : ℕ → ℝ) :
    ∑ c, (∑ v, ![a 0, s * a 1, s * a 9, a 9] v * interactionCoeff ![t0, t1, t2] (partVec s b) c v)
      ^ 2 = t1 ^ 2 * gramTermSum t0 t1 t2 a b := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, gramTermSum, gramTerms, GramTerm.value,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp [interactionCoeff, partVec]
  linear_combination
    ((a 0) ^ 2 * (b 1) ^ 2 * t0 ^ 4 * t1 ^ 2 - 2 * (a 0) ^ 2 * (b 1) * (b 4) * t0 ^ 3 * t1 ^ 3
      + (a 0) ^ 2 * (b 4) ^ 2 * t0 ^ 2 * t1 ^ 4 + (a 0) ^ 2 * (b 5) ^ 2 * t0 ^ 2 * t1 ^ 4
      - 2 * (a 0) ^ 2 * (b 5) * (b 9) * t0 ^ 3 * t1 ^ 3 + (a 0) ^ 2 * (b 9) ^ 2 * t0 ^ 4 * t1 ^ 2
      + 2 * (a 0) * (a 1) * (b 0) * (b 4) * t0 * t1 ^ 3
      - 2 * (a 0) * (a 1) * (b 0) * (b 6) * t0 ^ 2 * t1 ^ 2
      - 2 * (a 0) * (a 1) * (b 1) * (b 3) * t0 * t1 ^ 3
      - 2 * (a 0) * (a 1) * (b 1) * (b 7) * t0 ^ 2 * t1 ^ 2
      + 2 * (a 0) * (a 1) * (b 3) * (b 6) * t0 * t1 ^ 3
      + 2 * (a 0) * (a 1) * (b 4) * (b 7) * t0 * t1 ^ 3
      + 2 * (a 0) * (a 1) * (b 5) * (b 8) * t0 * t1 ^ 3
      - 2 * (a 0) * (a 1) * (b 8) * (b 9) * t0 ^ 2 * t1 ^ 2
      + 2 * (a 0) * (a 9) * (b 0) * (b 5) * t0 * t1 ^ 3
      + 2 * (a 0) * (a 9) * (b 1) * (b 5) * t0 * t1 ^ 3 * t2
      - 2 * (a 0) * (a 9) * (b 3) * (b 9) * t0 * t1 ^ 3
      - 2 * (a 0) * (a 9) * (b 4) * (b 9) * t0 * t1 ^ 3 * t2 + (a 1) ^ 2 * (b 0) ^ 2 * t1 ^ 2
      + 2 * (a 1) ^ 2 * (b 0) * (b 7) * t1 ^ 2 + (a 1) ^ 2 * (b 1) ^ 2 * s ^ 2 * t1 ^ 2
      - (a 1) ^ 2 * (b 1) ^ 2 * t1 ^ 2 * t2 ^ 2 + (a 1) ^ 2 * (b 1) ^ 2 * t1 ^ 2
      - 2 * (a 1) ^ 2 * (b 1) * (b 6) * s ^ 2 * t1 ^ 2
      + 2 * (a 1) ^ 2 * (b 1) * (b 6) * t1 ^ 2 * t2 ^ 2 - 2 * (a 1) ^ 2 * (b 1) * (b 6) * t1 ^ 2
      + (a 1) ^ 2 * (b 6) ^ 2 * s ^ 2 * t1 ^ 2 - (a 1) ^ 2 * (b 6) ^ 2 * t1 ^ 2 * t2 ^ 2
      + (a 1) ^ 2 * (b 6) ^ 2 * t1 ^ 2 + (a 1) ^ 2 * (b 7) ^ 2 * t1 ^ 2
      + (a 1) ^ 2 * (b 8) ^ 2 * t1 ^ 2 + 2 * (a 1) * (a 9) * (b 0) * (b 8) * t1 ^ 2
      - 2 * (a 1) * (a 9) * (b 0) * (b 9) * t1 ^ 2 * t2
      + 2 * (a 1) * (a 9) * (b 1) * (b 8) * t1 ^ 2 * t2
      + 2 * (a 1) * (a 9) * (b 1) * (b 9) * s ^ 2 * t1 ^ 2
      - 2 * (a 1) * (a 9) * (b 1) * (b 9) * t1 ^ 2 * t2 ^ 2
      + 2 * (a 1) * (a 9) * (b 1) * (b 9) * t1 ^ 2
      - 2 * (a 1) * (a 9) * (b 6) * (b 9) * s ^ 2 * t1 ^ 2
      + 2 * (a 1) * (a 9) * (b 6) * (b 9) * t1 ^ 2 * t2 ^ 2
      - 2 * (a 1) * (a 9) * (b 6) * (b 9) * t1 ^ 2
      - 2 * (a 1) * (a 9) * (b 7) * (b 9) * t1 ^ 2 * t2 + (a 9) ^ 2 * (b 0) ^ 2 * t1 ^ 2
      + 2 * (a 9) ^ 2 * (b 0) * (b 1) * t1 ^ 2 * t2 + (a 9) ^ 2 * (b 1) ^ 2 * t1 ^ 2 * t2 ^ 2
      + (a 9) ^ 2 * (b 9) ^ 2 * s ^ 2 * t1 ^ 2 + (a 9) ^ 2 * (b 9) ^ 2 * t1 ^ 2) * hs

end NavierStokes.Nonuniqueness.FiniteRank.Laurent

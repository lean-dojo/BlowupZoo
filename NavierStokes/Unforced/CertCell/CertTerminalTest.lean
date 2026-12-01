/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CertificateStatements

/-!
# The terminal test: a positive subspace of the right dimension makes the function nonnegative

A quadratic form `Ψ` in finitely many variables that lies below a function `Q` and is positive on a
subspace of the right dimension forces `Q ≥ 0`. The main result is
`Breakdown.CertCell.Certificate.stateTerminalTest`: if `Q v₀ ≤ 0`, `IsState Q v₀ z₀ L Ψ`,
`IsIndependentOf Ψ E`, `|A| ≤ dim P + |E|` and `Ψ` is positive on the subspace `P`, then `0 ≤ Q x`
for every `x`. `Breakdown.CertCell.Certificate.signedCertificateTerminal` applies the test to the
root form of a signed tree with `E` empty.

## Motivation

The cell layer must show `Q(x) ≥ 0` for a function `Q` on an infinite dimensional set, the
form value of a perturbation. What is known is a quadratic form `Ψ` in finitely many
variables that lies below `Q` at the data of each `x`, with free variables. This module proves
the test that turns positivity of `Ψ` on a subspace into `Q ≥ 0`. It is a lemma of linear
algebra for the cell layer (question `unforced`).

## The idea

The variables are `A ⊕ B`, slaved and free. The state condition says `z₀(v₀) = 0` and
`Ψ(z₀(x) + L u, u) ≤ Q(x)` for all `x` and all free `u`. With `Q(v₀) ≤ 0` this gives `Ψ ≤ 0` on
the graph `{(L u, u)}`, a space of dimension `|B|`. Let `Ψ` not depend on the slaved variables
in a set `E`, and let `Ψ` be positive on a subspace `P` with `|A| ≤ dim P + |E|`. Modulo the
variables of `E`, the space `P` and the graph meet only in zero, since `Ψ` is positive on one
and not positive on the other. By the dimension count they span everything. So for each `x`
there are `p ∈ P` and `u` with `(z₀(x) + L u, u)` equal to `p` modulo `E`, and
`0 ≤ Ψ(p) = Ψ(z₀(x) + L u, u) ≤ Q(x)`.

## Main results

* **general lemma** `Breakdown.CertCell.Certificate.stateTerminalTest`: the proposition
  `StateTerminalTest`: if `Q v₀ ≤ 0`, `IsState Q v₀ z₀ L Ψ`, `IsIndependentOf Ψ E`,
  `|A| ≤ dim P + |E|` and `Ψ` is positive on the subspace `P`, then `0 ≤ Q x` for every `x`.

The module has no other declaration.

## Relations

`Breakdown.CertCell.Certificate.IsState`, `Breakdown.CertCell.Certificate.IsIndependentOf` and
the proposition are defined in `NavierStokes.Unforced.CertCell.CertificateStatements`;
`Breakdown.CellCert.Finite.IsPositiveOn` comes from the fractional cell folder.
`Breakdown.CertCell.Certificate.signedCertificateTerminal`
(`NavierStokes.Unforced.CertCell.Certificate`) applies the test to the root form of a signed
tree with `E` empty.

## What stays open

Nothing: the test is proved for every set `V`, every function `Q` and all finite index sets.
The state condition is a hypothesis; the assembly of the cell layer proves it for the form
value of a perturbation.
-/

@[expose] public section

open Matrix Breakdown.CellCert.Finite

noncomputable section

namespace Breakdown.CertCell.Certificate

/-- A form `Ψ` below `Q` that is positive on a subspace of the right dimension makes `Q`
nonnegative. If `Q v₀ ≤ 0`, `IsState Q v₀ z₀ L Ψ`, `IsIndependentOf Ψ E`, `|A| ≤ dim P + |E|` and
`Ψ` is positive on `P`, then `0 ≤ Q x` for every `x`. The proof shows that, modulo the variables of
`E`, `P` and the graph `{(L u, u)}` meet only in zero, since `Ψ` is positive on one and at most zero
on the other, so by the dimension count they span everything, and `(z₀ x, 0)` is `p - (L u, u)` with
`0 ≤ Ψ(p) ≤ Q x`. -/
theorem stateTerminalTest : StateTerminalTest := by
  intro V A B _ _ Q v₀ z₀ L Ψ E P hQ hS hE hcard hpos x
  classical
  obtain ⟨hz₀, hbound⟩ := hS
  let N := {i : A // i ∉ E}
  let r : (A ⊕ B → ℝ) →ₗ[ℝ] (N ⊕ B → ℝ) := LinearMap.funLeft ℝ ℝ (Sum.map Subtype.val id)
  let s : (B → ℝ) →ₗ[ℝ] (A ⊕ B → ℝ) :=
    { toFun := fun u => Sum.elim (L *ᵥ u) u
      map_add' := fun u w => by
        funext k
        cases k <;> simp [Matrix.mulVec_add]
      map_smul' := fun c u => by
        funext k
        cases k <;> simp [Matrix.mulVec_smul] }
  let G : (P × (B → ℝ)) →ₗ[ℝ] (N ⊕ B → ℝ) :=
    r ∘ₗ P.subtype ∘ₗ LinearMap.fst ℝ P (B → ℝ) - r ∘ₗ s ∘ₗ LinearMap.snd ℝ P (B → ℝ)
  have hsame : ∀ y w : A ⊕ B → ℝ, r y = r w → quadValue Ψ y = quadValue Ψ w := by
    intro y w h
    refine hE y w (fun i hi => ?_) (fun j => ?_)
    · simpa [r, LinearMap.funLeft_apply] using congrFun h (Sum.inl ⟨i, hi⟩)
    · simpa [r, LinearMap.funLeft_apply] using congrFun h (Sum.inr j)
  have hneg : ∀ u, quadValue Ψ (s u) ≤ 0 := by
    intro u
    have h := hbound v₀ u
    rw [hz₀, zero_add] at h
    exact h.trans hQ
  have hinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨p, hp⟩, u⟩ hG
    have hr : r p = r (s u) := sub_eq_zero.mp hG
    have hp0 : p = 0 := by
      by_contra hne
      have h1 := hpos p hp hne
      have h2 := hsame _ _ hr
      have h3 := hneg u
      linarith
    subst hp0
    have hu : u = 0 := by
      funext j
      simpa [r, s, LinearMap.funLeft_apply] using (congrFun hr (Sum.inr j)).symm
    subst hu
    rfl
  have hsurj : Function.Surjective G := by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hN : Fintype.card N + E.card = Fintype.card A := by
      have h1 : Fintype.card N = Fintype.card A - Fintype.card {i : A // i ∈ E} :=
        Fintype.card_subtype_compl _
      have h2 : Fintype.card {i : A // i ∈ E} = E.card := Fintype.card_coe E
      have h3 : E.card ≤ Fintype.card A := Finset.card_le_univ E
      omega
    have hge : Module.finrank ℝ (N ⊕ B → ℝ) ≤ Module.finrank ℝ (P × (B → ℝ)) := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
      omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hle hge)).mp hinj
  obtain ⟨⟨⟨p, hp⟩, u⟩, hG⟩ := hsurj (r (Sum.elim (z₀ x) 0))
  have hG' : r p - r (s u) = r (Sum.elim (z₀ x) 0) := hG
  have hsplit : (Sum.elim (z₀ x + L *ᵥ u) u : A ⊕ B → ℝ) = Sum.elim (z₀ x) 0 + s u := by
    funext k
    cases k <;> simp [s]
  have hr : r p = r (Sum.elim (z₀ x + L *ᵥ u) u) := by
    rw [hsplit, map_add, ← hG']
    abel
  have hnn : 0 ≤ quadValue Ψ p := by
    by_cases h0 : p = 0
    · simp [h0, quadValue]
    · exact (hpos p hp h0).le
  rw [hsame _ _ hr] at hnn
  exact hnn.trans (hbound x u)

end Breakdown.CertCell.Certificate

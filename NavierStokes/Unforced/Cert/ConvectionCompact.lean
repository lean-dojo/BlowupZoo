/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.ConvectionTail
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.LinearAlgebra.LinearMap
public import PDE.Analysis.Topology.Limits

/-!
# The convection operator composed with the free inverse is compact

## Motivation

The linear operator of a certificate is the identity plus the convection operator applied to
the solution of the free problem, plus terms of finite rank. To invert it by the Fredholm
alternative one needs that the convection part is compact. This module proves it. It serves
the fixed point argument that leads from a certificate to a weak profile (question
`unforced`), in the chains certificate and cell.

## The idea

Take right sides `fₙ` of norm at most one and the free solutions `uₙ`. By local compactness
of the free solutions, a subsequence has velocities and gradients that converge in `L²` over
a period on every ball. The convection operator satisfies a bound with a tail, because the
profile decays: for every `ε` there are a radius `R` and a constant `A` such that
`‖conv u - conv u'‖` is at most `A` times the norms of the differences on the ball of radius
`R`, plus `ε (‖∇u‖ + ‖∇u'‖)`. The free inverse gives `‖∇uₙ‖ ≤ 2 ‖fₙ‖`. So the images of the
subsequence form a Cauchy sequence. An operator that maps every sequence of the unit ball to
a sequence with a Cauchy subsequence is compact.

## Main results

* **all** `Breakdown.Cert.convectionCompactHolds_of`: from `LocalCompactnessHolds`,
  `ConvectionHolds` and `FreeInvHolds`, the proposition `ConvectionCompactHolds`: for every
  certificate and every parameter `p` of its box, the operator
  `convection d p ∘ freeInv (d.period p)` is compact.
* **all** `Breakdown.Cert.Internal.ConvectionCompact.fundamental_image`: the Cauchy
  subsequence for the images of a sequence in the unit ball.

And 3 further arithmetic lemmas.

## Relations

The module uses the tail bound `Breakdown.Cert.Internal.ConvectionCompact.local_tail_bound`
of `NavierStokes.Unforced.Cert.ConvectionTail`. The hypotheses are stated in
`NavierStokes.Unforced.Cert.Nodes`; `Breakdown.Cert.LocalCompactnessHolds` is proved in
`NavierStokes.Unforced.Cert.LocalCompactness`. The theorem is a node of
`Breakdown.certificate_orbit_proved` and feeds
`NavierStokes.Unforced.Cert.BorderedInvertible`. The two abstract lemmas are used again by
`NavierStokes.Unforced.Cert.ExtendedConvectionCompact`.

The module uses the shared lemma `Breakdown.Cert.grad_le_of_freeInv` of
`NavierStokes.Unforced.Cert.Nodes`.

The module uses the shared lemmas `PDE.Analysis.isCompactOperator_of_cauchy_subseq` of
`PDE.Analysis.LinearAlgebra.LinearMap`, and `PDE.Analysis.cauchy_of_local_small_of_split_bound` of
`PDE.Analysis.Topology.Limits`.

## What stays open

Nothing beyond the three propositions in the hypotheses, which other modules prove. The
operator is the one of a certificate, so the statement is conditional on
`Breakdown.IsCertificate`.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.ConvectionCompact

theorem fundamental_image (h1 : LocalCompactnessHolds) (h2 : ConvectionHolds) (h3 : FreeInvHolds)
    {k : ℕ} (d : CertificateData k) (hd : IsCertificate d) (p : Fin k → ℝ) (hp : p ∈ d.box)
    (f : ℕ → HH) (hf : ∀ n, ‖f n‖ ≤ 1) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖convection d p (freeInv (d.period p) (f (φ m)))
        - convection d p (freeInv (d.period p) (f (φ n)))‖ < ε := by
  have hP := hd.period_pos p hp
  have hx := h1 (d.period p) (d.period p) hP (fun _ => d.period p) f
    (fun _ => Set.left_mem_Icc.2 le_rfl) ⟨1, hf⟩
  obtain ⟨φ, hφ, hloc⟩ := hx
  refine ⟨φ, hφ, ?_⟩
  exact cauchy_of_local_small_of_split_bound (convection d p) (fun u => ‖gradCLM u‖)
    (fun R u u' => periodBallNorm R (fun σ y => (readingOf u).1 σ y - (readingOf u').1 σ y))
    (fun R j u u' => periodBallNorm R (fun σ y => gradColumn (readingOf u).2.1 j σ y
      - gradColumn (readingOf u').2.1 j σ y))
    (fun n => freeInv (d.period p) (f (φ n)))
    (fun n => le_trans (grad_le_of_freeInv h3 hP _) (by linarith [hf (φ n)]))
    hloc (local_tail_bound h2 d hd p hp)

end Internal.ConvectionCompact

open Internal.ConvectionCompact

theorem convectionCompactHolds_of (h1 : LocalCompactnessHolds) (h2 : ConvectionHolds)
    (h3 : FreeInvHolds) : ConvectionCompactHolds := fun d hd p hp =>
  isCompactOperator_of_cauchy_subseq ((convection d p).comp (freeInv (d.period p)))
    (fundamental_image h1 h2 h3 d hd p hp)

end Breakdown.Cert

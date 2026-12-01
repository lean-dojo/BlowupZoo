/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# The space of fields with two derivatives is the graph of the half-order multiplier

Every element of `XBar`, the closure of the span of the pairs `(g, h)` with `h(ξ) = 2π|ξ| g(ξ)` for
almost every `ξ`, is itself such a pair, because these pairs form a closed subspace. The main result
is `Breakdown.Cert.halfSsp_of_xbar`: for every `q` in `XBar`, `secondPart q` is the half-order
multiplier of `gradPart q`, that is, `Freq.IsHalfSspOf (gradPart q) (secondPart q)`. Ten modules use
it, and `Breakdown.certificate_orbit_proved` takes it as the proof of `GraphClosedHolds`.

## Motivation

The perturbations of the fixed point argument live in `XBar`, defined as the closure of the
span of the pairs `(g, h)` in `Freq.X × Freq.X` with `h = 2π|ξ| g` on the Fourier side. For the
arguments one needs to know that every element of the closure is still such a pair. This
module proves it. It serves the fixed point argument that leads from a certificate, in either
form, to a weak profile (question `unforced`); the chains certificate and cell reach it.

## The idea

The condition `h(ξ) = 2π|ξ| g(ξ)` for almost every `ξ` is linear in `(g, h)`, so the pairs
that satisfy it form a subspace. It is closed: if `(gₙ, hₙ) → (g, h)` in `L²`, a subsequence
converges almost everywhere, and the pointwise relation passes to the limit. So the closure of
the span is the set of these pairs itself. For an element `q` of `XBar` the first component is
the gradient part, of norm `‖∇u‖`, and the second is the second part, which stands for `-Δu`;
the norm of `q` is `(‖gradPart q‖² + ‖secondPart q‖²)^(1/2)`, and the second part is
determined by the gradient part.

## Main results

* **general lemma** `Breakdown.Cert.halfSsp_of_xbar`: for every `q` in `XBar`, `secondPart q` is the
  half-order multiplier of `gradPart q` (`Freq.IsHalfSspOf`). This is the proposition
  `GraphClosedHolds`.
* **general lemma** `Breakdown.Cert.mem_halfOrderGraph_iff`: a pair `q` is in `halfOrderGraph` if
  and only if its second component is the half-order multiplier of its first.
* **general lemma** `Breakdown.Cert.norm_xbar_sq`: `‖q‖² = ‖gradPart q‖² + ‖secondPart q‖²`.
* **definition** `Breakdown.Cert.HalfOrderGraph.Internal.halfSspSubmodule`: the subspace of
  the pairs that satisfy the relation.
* **general lemma** `Breakdown.Cert.HalfOrderGraph.Internal.isClosed_halfSspSubmodule`,
  `Breakdown.Cert.HalfOrderGraph.Internal.halfOrderGraph_eq_halfSspSubmodule`: this subspace is
  closed, and it equals `halfOrderGraph`.

The other three reachable public declarations are the membership rule of the subspace and the
convergence of the two components.

## Relations

`Breakdown.Cert.halfOrderGraph`, `Breakdown.Cert.gradPart` and `Breakdown.Cert.secondPart` are
defined in `NavierStokes.Unforced.Cert.Basic`. Ten modules use `halfSsp_of_xbar`, among them
`NavierStokes.Unforced.Cert.FreeEnergyLocal`, `NavierStokes.Unforced.Cert.FrozenBridge`,
`NavierStokes.Unforced.Cert.BorderedInvertible` and the two assemblies
`Breakdown.certificate_orbit_proved` and `Breakdown.extended_certificate_orbit_proved`, which
take it as the proof of `Breakdown.Cert.GraphClosedHolds`.

## What stays open

Nothing: the lemmas are proved as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown.Cert

open Freq

namespace HalfOrderGraph.Internal

/-- The subspace of the pairs `(g, h)` in `Freq.X × Freq.X` with `h(ξ) = 2π|ξ| g(ξ)` for almost
every `ξ` (`Freq.IsHalfSspOf g h`). -/
def halfSspSubmodule : Submodule ℝ (WithLp 2 (Freq.X × Freq.X)) where
  carrier := {q | IsHalfSspOf (WithLp.fst q) (WithLp.snd q)}
  zero_mem' := by
    show ∀ᵐ ξ ∂volume, ((0 : L2C) : Space → Coef) ξ =
      (2 * Real.pi * ‖ξ‖) • ((0 : L2C) : Space → Coef) ξ
    filter_upwards [Lp.coeFn_zero (E := Coef) (p := 2) (μ := (volume : Measure Space))] with ξ h
    rw [h, Pi.zero_apply, smul_zero]
  add_mem' := by
    intro a b ha hb
    show ∀ᵐ ξ ∂volume, ((WithLp.snd (a + b) : Freq.X) : L2C) ξ =
      (2 * Real.pi * ‖ξ‖) • ((WithLp.fst (a + b) : Freq.X) : L2C) ξ
    have ha' : IsHalfSspOf (WithLp.fst a) (WithLp.snd a) := ha
    have hb' : IsHalfSspOf (WithLp.fst b) (WithLp.snd b) := hb
    simp only [WithLp.add_fst, WithLp.add_snd, Submodule.coe_add]
    filter_upwards [ha', hb', Lp.coeFn_add ((WithLp.snd a : Freq.X) : L2C) (WithLp.snd b : Freq.X),
      Lp.coeFn_add ((WithLp.fst a : Freq.X) : L2C) (WithLp.fst b : Freq.X)] with ξ h1 h2 h3 h4
    rw [h3, h4, Pi.add_apply, Pi.add_apply, h1, h2, smul_add]
  smul_mem' := by
    intro c a ha
    show ∀ᵐ ξ ∂volume, ((WithLp.snd (c • a) : Freq.X) : L2C) ξ =
      (2 * Real.pi * ‖ξ‖) • ((WithLp.fst (c • a) : Freq.X) : L2C) ξ
    have ha' : IsHalfSspOf (WithLp.fst a) (WithLp.snd a) := ha
    simp only [WithLp.smul_fst, WithLp.smul_snd, Submodule.coe_smul]
    filter_upwards [ha', Lp.coeFn_smul c ((WithLp.snd a : Freq.X) : L2C),
      Lp.coeFn_smul c ((WithLp.fst a : Freq.X) : L2C)] with ξ h1 h2 h3
    rw [h2, h3, Pi.smul_apply, Pi.smul_apply, h1, smul_comm]

theorem mem_halfSspSubmodule (q : WithLp 2 (Freq.X × Freq.X)) :
    q ∈ halfSspSubmodule ↔ IsHalfSspOf (WithLp.fst q) (WithLp.snd q) := Iff.rfl

theorem tendsto_fst_coe {q : ℕ → WithLp 2 (Freq.X × Freq.X)} {q₀ : WithLp 2 (Freq.X × Freq.X)}
    (h : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n => ((WithLp.fst (q n) : Freq.X) : L2C)) atTop (𝓝 ((WithLp.fst q₀ : Freq.X) : L2C)) :=
  ((Sig.subtypeL.comp (WithLp.fstL 2 ℝ Freq.X Freq.X)).continuous.tendsto q₀).comp h

theorem tendsto_snd_coe {q : ℕ → WithLp 2 (Freq.X × Freq.X)} {q₀ : WithLp 2 (Freq.X × Freq.X)}
    (h : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n => ((WithLp.snd (q n) : Freq.X) : L2C)) atTop (𝓝 ((WithLp.snd q₀ : Freq.X) : L2C)) :=
  ((Sig.subtypeL.comp (WithLp.sndL 2 ℝ Freq.X Freq.X)).continuous.tendsto q₀).comp h

theorem isClosed_halfSspSubmodule :
    IsClosed (halfSspSubmodule : Set (WithLp 2 (Freq.X × Freq.X))) := by
  refine IsSeqClosed.isClosed fun q q₀ hq hlim => ?_
  have hq' : ∀ n, ∀ᵐ ξ ∂volume, ((WithLp.snd (q n) : Freq.X) : L2C) ξ =
      (2 * Real.pi * ‖ξ‖) • ((WithLp.fst (q n) : Freq.X) : L2C) ξ := fun n => hq n
  obtain ⟨φ, hφm, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp (tendsto_fst_coe hlim)).exists_seq_tendsto_ae
  obtain ⟨ψ, hψm, hψ⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_snd_coe (hlim.comp hφm.tendsto_atTop))).exists_seq_tendsto_ae
  show ∀ᵐ ξ ∂volume, ((WithLp.snd q₀ : Freq.X) : L2C) ξ =
    (2 * Real.pi * ‖ξ‖) • ((WithLp.fst q₀ : Freq.X) : L2C) ξ
  filter_upwards [ae_all_iff.mpr hq', hφ, hψ] with ξ hall hx hk
  have hx' : Tendsto (fun i => ((WithLp.fst (q (φ (ψ i))) : Freq.X) : L2C) ξ) atTop
      (𝓝 (((WithLp.fst q₀ : Freq.X) : L2C) ξ)) := hx.comp hψm.tendsto_atTop
  refine tendsto_nhds_unique hk ?_
  have heq : (fun i => ((WithLp.snd ((q ∘ φ) (ψ i)) : Freq.X) : L2C) ξ) =
      fun i => (2 * Real.pi * ‖ξ‖) • ((WithLp.fst (q (φ (ψ i))) : Freq.X) : L2C) ξ :=
    funext fun i => hall (φ (ψ i))
  rw [heq]
  exact hx'.const_smul _

theorem halfOrderGraph_eq_halfSspSubmodule : halfOrderGraph = halfSspSubmodule := by
  unfold halfOrderGraph
  rw [show {q : WithLp 2 (Freq.X × Freq.X) | IsHalfSspOf (WithLp.fst q) (WithLp.snd q)} =
      (halfSspSubmodule : Set (WithLp 2 (Freq.X × Freq.X))) from rfl, Submodule.span_eq,
    isClosed_halfSspSubmodule.submodule_topologicalClosure_eq]

end HalfOrderGraph.Internal

open HalfOrderGraph.Internal

/-- A pair `q` is in `halfOrderGraph` if and only if its second component is `2π|ξ|` times its first
almost everywhere (`Freq.IsHalfSspOf`). -/
theorem mem_halfOrderGraph_iff (q : WithLp 2 (Freq.X × Freq.X)) :
    q ∈ halfOrderGraph ↔ Freq.IsHalfSspOf (WithLp.fst q) (WithLp.snd q) := by
  rw [halfOrderGraph_eq_halfSspSubmodule]
  exact mem_halfSspSubmodule q

/-- For every `q` in `XBar`, `secondPart q` is the half-order multiplier of `gradPart q`
(`Freq.IsHalfSspOf`). This is the proposition `GraphClosedHolds`. -/
theorem halfSsp_of_xbar (q : XBar) : Freq.IsHalfSspOf (gradPart q) (secondPart q) :=
  (mem_halfOrderGraph_iff (q : WithLp 2 (Freq.X × Freq.X))).1 q.2

/-- For `q` in `XBar`, `‖q‖² = ‖gradPart q‖² + ‖secondPart q‖²`. -/
theorem norm_xbar_sq (q : XBar) : ‖q‖ ^ 2 = ‖gradPart q‖ ^ 2 + ‖secondPart q‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (q : WithLp 2 (Freq.X × Freq.X))

end Breakdown.Cert

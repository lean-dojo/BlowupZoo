/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalBoundaryLocalization.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# The time derivatives on the final slice, cut off in space

A field smooth on a slab `[t₀, T] × O`, with `O` open, has time derivatives of every order on the
slice `t = T`, and we cut them off near a point of `O`.
`TorusEuler.exists_terminalBoundaryLocalizedJets` gives, in finite dimension, an open neighborhood
`V ⊆ O` of any `x ∈ O` and smooth functions `g n` with compact support that equal the time
derivative of order `n` on `V`. The time derivative is `TorusEuler.terminalBoundaryTimeJet`.
`Euler.Torus.Terminal.SeeleyExtension` uses the `g n` as the data of Borel's lemma.

## Motivation

Borel's lemma asks for coefficients that are smooth on the whole space and have compact
support. The time derivatives of the solution on the final time slice are smooth only on an open
set, the complement of the lattice. How are they made into admissible coefficients? This module
cuts them off near a given point. It is a step of the extension through the final time in the
proof of the auxiliary theorem on terminal smoothness (Section 3 of the auxiliary note).

## The idea

A field that is smooth on a closed slab `[t₀, T] × O`, with `O` open, has time derivatives of
every order on the slice `t = T`, taken from inside the slab, and each of them is a smooth
function of the point of `O`. Fix a point `x` of `O` and a bump function that equals `1` on a
ball about `x` and whose support is a larger closed ball inside `O`. The product of the bump with
a time derivative, extended by zero, is smooth on the whole space with compact support, and on
the small ball it is the time derivative. One bump serves all orders at once.

## Main results

* **definition** `TorusEuler.terminalBoundaryTimeJet`: the derivative of order `n` of `f` within a
  set `s` at the point `(T, y)`, applied to `n` copies of the time direction.
* **lemma** `TorusEuler.contDiffOn_terminalBoundaryTimeJet`: if `f` is smooth on `[t₀, T] × O`
  with `t₀ < T` and `O` open, this time derivative on the slice is a smooth function on `O`, for
  every `n`.
* **lemma** `TorusEuler.exists_terminalBoundaryLocalizedJets`: under the same hypotheses, with the
  space of finite dimension, every `x ∈ O` has an open neighborhood `V ⊆ O` and functions `gₙ`,
  smooth on the whole space with compact support, such that `gₙ` equals the time derivative of
  order `n` on the slice at every point of `V`, for all `n`.

## Relations

The module uses only Mathlib (bump functions on spaces of finite dimension). The last lemma is
used in `Euler.Torus.Terminal.SeeleyExtension`, where the functions `gₙ` are the data of
`TorusEuler.exists_terminalBorelExtension`; `TorusEuler.iteratedDerivWithin_timeSlice` relates
the definition to ordinary time derivatives.

## What stays open

The statement is local: the neighborhood `V` depends on the point, and the local extensions
that it leads to are patched by `TorusEuler.exists_contDiffOn_extension_of_local`. No bound for
the functions `gₙ` is stated.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pure time component of the ambient Taylor jet at the terminal slice: the derivative of
order `n` of `f` within the set `s` at the point `(T, y)`, applied to `n` copies of the time
direction `(1, 0)`. For a field that is smooth on a closed slab ending at the time `T` it is the
time derivative of order `n` on the final slice, taken from inside the slab. These are the
coefficients that the extension through the slice has to match. -/
def terminalBoundaryTimeJet (f : ℝ × E → F) (s : Set (ℝ × E)) (T : ℝ) (n : ℕ)
    (y : E) : F :=
  iteratedFDerivWithin ℝ n f s (T, y) (fun _ => (1, 0))

/-- Smoothness on a right-closed slab makes each time jet smooth as a
function of the spatial variable in the open spatial set: if `t₀ < T`, `O` is open and `f` is
smooth on `Icc t₀ T ×ˢ O`, then `terminalBoundaryTimeJet f (Icc t₀ T ×ˢ O) T n` is smooth on `O`,
for every `n`. It is the smoothness of the coefficients before the cutoff in space. The proof
composes the smooth map of the derivatives of order `n` within the slab with the embedding of
the slice `y ↦ (T, y)`. -/
theorem contDiffOn_terminalBoundaryTimeJet {t₀ T : ℝ} (hT : t₀ < T) {O : Set E}
    (hO : IsOpen O) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (Icc t₀ T ×ˢ O)) (n : ℕ) :
    ContDiffOn ℝ ∞ (terminalBoundaryTimeJet f (Icc t₀ T ×ˢ O) T n) O := by
  let s := Icc t₀ T ×ˢ O
  have hUnique : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc hT).prod hO.uniqueDiffOn
  have hJoint : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ n f s) s :=
    fun z hz => (hf z hz).iteratedFDerivWithin_right hUnique (by simp) hz
  have hSlice : ContDiff ℝ ∞ (fun y : E => (T, y)) := contDiff_const.prodMk contDiff_id
  have hInto : MapsTo (fun y : E => (T, y)) O s := fun _ hy => ⟨⟨hT.le, le_rfl⟩, hy⟩
  let eval : ((ℝ × E) [×n]→L[ℝ] F) →L[ℝ] F :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × E) F (fun _ => (1, 0))
  exact eval.contDiff.comp_contDiffOn (hJoint.comp hSlice.contDiffOn hInto)

/-- One spatial cutoff localizes every coefficient at once. Each
localized coefficient is globally smooth and compactly supported. Precisely: let `E` have finite
dimension, `t₀ < T`, `O` open and `f` smooth on `Icc t₀ T ×ˢ O`. Then every `x ∈ O` has an open
neighborhood `V ⊆ O` and a sequence `g n : E → F` of smooth functions with compact support such
that `g n y = terminalBoundaryTimeJet f (Icc t₀ T ×ˢ O) T n y` for all `n` and all `y ∈ V`. The
sequence `g` is the input of Borel's lemma in the extension through the final time. The proof
multiplies the time jets by a bump function that equals `1` on a ball about `x` and has its
support in a closed ball inside `O`, and extends the products by zero. -/
theorem exists_terminalBoundaryLocalizedJets [FiniteDimensional ℝ E] {t₀ T : ℝ} (hT : t₀ < T)
    {O : Set E} (hO : IsOpen O) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (Icc t₀ T ×ˢ O)) {x : E} (hx : x ∈ O) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ ∃ g : ℕ → E → F,
      (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      ∀ n y, y ∈ V → g n y = terminalBoundaryTimeJet f (Icc t₀ T ×ˢ O) T n y := by
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let V := Metric.ball x b.rIn
  let jet (n : ℕ) := terminalBoundaryTimeJet f (Icc t₀ T ×ˢ O) T n
  let g (n : ℕ) (y : E) := b y • jet n y
  have hs : tsupport (b : E → ℝ) ⊆ O := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrO
  refine ⟨V, Metric.isOpen_ball, Metric.mem_ball_self b.rIn_pos,
    (Metric.ball_subset_ball (show r / 4 ≤ r by linarith)).trans hrO, g, ?_, ?_, ?_⟩
  · intro n
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ O
    · exact (b.contDiff.contDiffOn.smul (contDiffOn_terminalBoundaryTimeJet hT hO hf n)).contDiffAt
        (hO.mem_nhds hy)
    · have hny : y ∈ (tsupport (b : E → ℝ))ᶜ := fun hy' => hy (hs hy')
      have hz : g n =ᶠ[𝓝 y] fun _ => (0 : F) := by
        filter_upwards [((isClosed_tsupport (b : E → ℝ)).isOpen_compl.mem_nhds hny)] with u hu
        have hbu := Function.notMem_support.mp (fun h => hu (subset_tsupport _ h))
        simp only [g, hbu, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · intro n
    exact b.hasCompactSupport.smul_right
  · intro n y hy
    change b y • jet n y = jet n y
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]

end

end TorusEuler

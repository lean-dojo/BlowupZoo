/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Base.Framework

/-!
# Frames, pieces and step operators: the definitions of the transfer argument

A frame is the part of a framework that needs no dilation: a contraction semigroup `G` and a
symmetric bilinear kernel `K` on a normed space, with `‖K τ‖ ≤ CK τ^(-3/4)` for `0 < τ ≤ 1` and
`G s (K τ u v) = K (s + τ) u v`. It is `Breakdown.HeatBilinear`, and with it we define mild
solutions, pieces (`Breakdown.Piece`, continuous curves on `[0, T]`) and the step operators along an
orbit. `NavierStokes.Unforced.Transfer.StatementsLocal` and
`NavierStokes.Unforced.Transfer.StatementsFrame` state the transfer argument in these terms.

## Motivation

The transfer theorem is proved for an abstract framework, and parts of its proof are used
again on the torus, where no dilation exists. Which objects does the proof work with?
(question `unforced`) This module defines them, for the transfer theorem and the chain
`torus`.

## The idea

A frame is the part of a framework that does not need a dilation or an inner product: a
contraction semigroup `G` and a symmetric bilinear kernel `K` on a normed space, with
`‖K τ‖ ≤ CK τ^(-3/4)` for `0 < τ ≤ 1` and `G s (K τ (u, v)) = K (s + τ) (u, v)`. A mild
solution is a continuous curve with the Duhamel formula
`u t = G (t - a) (u a) + ∫ K (t - s) (u s, u s) ds`. A piece is a continuous curve on
`[0, T]`. On pieces the Duhamel term and the free evolution are bounded operators. For a
framework and an orbit `w` of period `P`, the self-similar time is cut into steps of length
`P/k`; each step is the interval `[0, 1 - e^(-P/k)]` in rescaled original variables. The step
operator is twice the bilinear term with the piece of the orbit, and the step map sends the
start value of the linearized problem to its dilated end value.

## Main results

The module has definitions and one lemma.

* **definition** `Breakdown.HeatBilinear`: a frame; `Breakdown.MildFramework.toHeatBilinear`
  forgets the dilation of a framework.
* **definition** `Breakdown.HeatBilinear.VarConst`, `Breakdown.HeatBilinear.IsMildOn`,
  `Breakdown.HeatBilinear.IsMildOnIcc`: the Duhamel formula from `a` to `t`, and mild solutions
  on `[a, b)` and on `[a, b]`.
* **definition** `Breakdown.Piece`, `Breakdown.extendPiece`, `Breakdown.toPiece`,
  `Breakdown.pieceEnd`: continuous curves on `[0, T]`, their extension to the real line, the
  piece of a function (zero if the function is not continuous on `[0, T]`), and the end value.
* **definition** `Breakdown.HeatBilinear.pieceBil`, `Breakdown.HeatBilinear.pieceFree`: the
  Duhamel term `∫₀ᵗ K (t - s) (f s, g s) ds` and the free evolution `G t x` as bounded
  operators on pieces; each is zero if no bounded operator with these values exists.
* **definition** `Breakdown.MildFramework.selfSimilar`, `Breakdown.MildFramework.profilePiece`:
  the curve `D (1 - t)⁻¹ (w (s₀ - log (1 - t)))` and its piece on the step `n`.
* **definition** `Breakdown.MildFramework.stepOp`, `Breakdown.MildFramework.stepFree`,
  `Breakdown.MildFramework.stepEnd`, `Breakdown.stepMap`: the step operator, the free
  evolution on a step, the dilated end value, and the map `Ev ∘ (1 - A n)⁻¹ ∘ Γ`.
* **definition** `Breakdown.iterProd`, `Breakdown.orbitSeq`: the ordered product of the first
  `n` operators of a sequence, and the recursion `x (n+1) = θ⁻¹ (M (x n) + c n)`.
* **definition** `Breakdown.MildFramework.gluePieces`: the curve on `[0, 1)` glued from
  rescaled pieces, with `Breakdown.MildFramework.stepIndex` the index of the step of a time.

And three further declarations: the property `HasCompactKernel` of a frame, the lemma that
the frame of a framework has it, and the step length.

* **general lemma** `Breakdown.norm_extendPiece_le`, `Breakdown.pieceEnd_eq`,
  `Breakdown.norm_pieceFree_le`, `Breakdown.pieceEnd_norm_le`, `Breakdown.ck_nonneg` and 6 more, in
  the last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module uses `Breakdown.MildFramework` of `NavierStokes.Unforced.Base.Framework`. All
statement modules of this folder import it, and so do `NavierStokes.Unforced.Torus.SeqDefs`,
`NavierStokes.Unforced.Torus.StatementsSteps` and `NavierStokes.Unforced.Frac.ScaledDefs`.
`Breakdown.pieceOperator_of` shows that the two operators on pieces have the stated values.

## What stays open

Nothing is assumed. The operators on pieces are defined by a choice that is justified only
in `NavierStokes.Unforced.Transfer.PieceOperator`.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- A frame on a normed space `X`: a contraction semigroup `G` and a symmetric bilinear kernel `K`.
The kernel satisfies `‖K τ‖ ≤ CK * τ^(-3/4)` for `0 < τ ≤ 1` and `G s (K τ u v) = K (s + τ) u v`. It
is the part of a framework that needs no dilation, and `Breakdown.MildFramework.toHeatBilinear`
forgets the dilation of a framework. -/
structure HeatBilinear (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  G : ℝ → X →L[ℝ] X
  G_zero : G 0 = ContinuousLinearMap.id ℝ X
  G_add : ∀ s t, 0 ≤ s → 0 ≤ t → G (s + t) = (G s).comp (G t)
  G_norm : ∀ t, 0 ≤ t → ‖G t‖ ≤ 1
  G_cont : ∀ x, ContinuousOn (fun t => G t x) (Ici 0)
  K : ℝ → X →L[ℝ] X →L[ℝ] X
  K_symm : ∀ τ u v, K τ u v = K τ v u
  CK : ℝ
  K_bound : ∀ τ, 0 < τ → τ ≤ 1 → ‖K τ‖ ≤ CK * τ ^ (-(3 / 4 : ℝ))
  K_cont : ∀ u v, ContinuousOn (fun τ => K τ u v) (Ioi 0)
  K_shift : ∀ s τ, 0 ≤ s → 0 < τ → ∀ u v, G s (K τ u v) = K (s + τ) u v

def MildFramework.toHeatBilinear {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (F : MildFramework X) : HeatBilinear X where
  G := F.G
  G_zero := F.G_zero
  G_add := F.G_add
  G_norm := F.G_norm
  G_cont := F.G_cont
  K := F.K
  K_symm := F.K_symm
  CK := F.CK
  K_bound := F.K_bound
  K_cont := F.K_cont
  K_shift := F.K_shift

abbrev Piece (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ) :=
  C(Icc (0 : ℝ) T, X)

namespace HeatBilinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable (H : HeatBilinear X)

def VarConst (u : ℝ → X) (a t : ℝ) : Prop :=
  IntervalIntegrable (fun s => H.K (t - s) (u s) (u s)) volume a t ∧
    u t = H.G (t - a) (u a) + ∫ s in a..t, H.K (t - s) (u s) (u s)

def IsMildOn (u : ℝ → X) (a b : ℝ) : Prop :=
  ContinuousOn u (Ico a b) ∧
    ∀ t ∈ Ico a b, IntervalIntegrable (fun s => H.K (t - s) (u s) (u s)) volume a t ∧
      u t = H.G (t - a) (u a) + ∫ s in a..t, H.K (t - s) (u s) (u s)

def IsMildOnIcc (u : ℝ → X) (a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ∀ t ∈ Icc a b, IntervalIntegrable (fun s => H.K (t - s) (u s) (u s)) volume a t ∧
      u t = H.G (t - a) (u a) + ∫ s in a..t, H.K (t - s) (u s) (u s)

def HasCompactKernel : Prop :=
  ∃ S : Set X, Dense S ∧ ∀ f ∈ S, ∀ τ, 0 < τ → IsCompactOperator (H.K τ f)

end HeatBilinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def extendPiece {T : ℝ} (f : Piece X T) (t : ℝ) : X :=
  if h : 0 ≤ T then Set.IccExtend h f t else 0

open Classical in
def toPiece (T : ℝ) (f : ℝ → X) : Piece X T :=
  if h : Continuous (fun t : Icc (0 : ℝ) T => f t) then ⟨fun t => f t, h⟩ else 0

def pieceEnd (T : ℝ) : Piece X T →L[ℝ] X :=
  if h : 0 ≤ T then ContinuousMap.evalCLM ℝ (⟨T, h, le_rfl⟩ : Icc (0 : ℝ) T) else 0

namespace HeatBilinear

variable [CompleteSpace X] (H : HeatBilinear X)

open Classical in
def pieceBil (T : ℝ) : Piece X T →L[ℝ] Piece X T →L[ℝ] Piece X T :=
  if h : ∃ B : Piece X T →L[ℝ] Piece X T →L[ℝ] Piece X T, ∀ f g (t : Icc (0 : ℝ) T),
      B f g t = ∫ s in (0 : ℝ)..t, H.K (t - s) (extendPiece f s) (extendPiece g s)
  then h.choose else 0

open Classical in
def pieceFree (T : ℝ) : X →L[ℝ] Piece X T :=
  if h : ∃ L : X →L[ℝ] Piece X T, ∀ x (t : Icc (0 : ℝ) T), L x t = H.G t x
  then h.choose else 0

end HeatBilinear

def iterProd {E : Type*} [Monoid E] (M : ℕ → E) : ℕ → E
  | 0 => 1
  | n + 1 => M n * iterProd M n

def stepMap {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : ℕ → Y →L[ℝ] Y) (Γ : E →L[ℝ] Y) (Ev : Y →L[ℝ] E) (n : ℕ) : E →L[ℝ] E :=
  Ev.comp ((Ring.inverse (1 - A n)).comp Γ)

def orbitSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : E →L[ℝ] E) (θ : ℝ)
    (c : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => θ⁻¹ • (M (orbitSeq M θ c x₀ n) + c n)

namespace MildFramework

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable (F : MildFramework X)

abbrev stepLength (P : ℝ) (k : ℕ) : ℝ := 1 - Real.exp (-(P / k))

def selfSimilar (w : ℝ → X) (s₀ t : ℝ) : X := F.D (1 - t)⁻¹ (w (s₀ - Real.log (1 - t)))

def profilePiece (w : ℝ → X) (P : ℝ) (k n : ℕ) : Piece X (stepLength P k) :=
  toPiece (stepLength P k) (F.selfSimilar w (n * (P / k)))

def stepOp (w : ℝ → X) (P : ℝ) (k n : ℕ) : Piece X (stepLength P k) →L[ℝ] Piece X (stepLength P k) :=
  (2 : ℝ) • F.toHeatBilinear.pieceBil (stepLength P k) (F.profilePiece w P k n)

def stepFree (P : ℝ) (k : ℕ) : X →L[ℝ] Piece X (stepLength P k) :=
  F.toHeatBilinear.pieceFree (stepLength P k)

def stepEnd (P : ℝ) (k : ℕ) : Piece X (stepLength P k) →L[ℝ] X :=
  (F.D (Real.exp (-(P / k)))).comp (pieceEnd (stepLength P k))

theorem hasCompactKernel : F.toHeatBilinear.HasCompactKernel := F.compact

def stepIndex (μ t : ℝ) : ℕ := ⌊Real.log (1 - t) / Real.log μ⌋₊

/-- The curve on `[0, 1)` glued from the rescaled pieces `u n`, each a continuous curve on
`[0, 1 - μ]`. Its value at `t` is `F.D (μ ^ n)⁻¹` applied to `u n` at the time
`(t - (1 - μ ^ n)) / μ ^ n`, where `n = ⌊log (1 - t) / log μ⌋` is the index of the step of `t`,
given by `Breakdown.MildFramework.stepIndex`. -/
def gluePieces (μ : ℝ) (u : ℕ → Piece X (1 - μ)) (t : ℝ) : X :=
  F.D (μ ^ stepIndex μ t)⁻¹
    (extendPiece (u (stepIndex μ t)) ((t - (1 - μ ^ stepIndex μ t)) / μ ^ stepIndex μ t))

end MildFramework

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

section

open MeasureTheory Set Real

/-- For `0 ≤ T` and a piece `f` on `[0, T]` with values in a normed space `X : Type`,
`pieceEnd T f = f ⟨T, hT, le_rfl⟩`: the value of `f` at the end point `T`. -/
theorem pieceEnd_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ} (hT : 0 ≤ T)
    (f : Piece X T) : pieceEnd T f = f ⟨T, hT, le_rfl⟩ := by
  simp only [pieceEnd, dite_eq_left hT, ContinuousMap.evalCLM_apply]

/-- For every real `T` and every piece `f`, a continuous curve on `[0, T]` in a normed space,
the function `extendPiece f` on the real line is continuous. For `0 ≤ T` it is the extension
of `f` by its end values, and otherwise it is zero. -/
theorem continuous_extendPiece {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ} (f : Piece X T) : Continuous (Breakdown.extendPiece f) := by
  by_cases hT : 0 ≤ T
  · have h : Breakdown.extendPiece f = Set.IccExtend hT f := by
      funext t
      unfold Breakdown.extendPiece
      rw [dite_eq_left hT]
    rw [h]
    exact f.continuous.Icc_extend'
  · have h : Breakdown.extendPiece f = fun _ => (0 : X) := by
      funext t
      unfold Breakdown.extendPiece
      rw [dite_eq_right hT]
    rw [h]
    exact continuous_const

/-- Let `S n` and `T₀` be bounded operators on a real normed space such that every `S n - T₀`
is a compact operator. Then `iterProd S m - T₀ ^ m` is a compact operator for every `m`. By
induction: the difference at `m + 1` is
`(S m - T₀) * iterProd S m + T₀ * (iterProd S m - T₀ ^ m)`. -/
theorem iterProd_sub_pow_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℕ → E →L[ℝ] E) (T₀ : E →L[ℝ] E) (hS : ∀ n, IsCompactOperator ⇑(S n - T₀)) :
    ∀ m, IsCompactOperator ⇑(Breakdown.iterProd S m - T₀ ^ m)
  | 0 => by
    simp only [Breakdown.iterProd, pow_zero, sub_self]
    exact isCompactOperator_zero
  | m + 1 => by
    have hm := iterProd_sub_pow_compact S T₀ hS m
    have heq : Breakdown.iterProd S (m + 1) - T₀ ^ (m + 1) =
        (S m - T₀) * Breakdown.iterProd S m + T₀ * (Breakdown.iterProd S m - T₀ ^ m) := by
      rw [Breakdown.iterProd, pow_succ', sub_mul, mul_sub]
      abel
    rw [heq, FunLike.coe_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact ((hS m).comp_clm _).add (hm.clm_comp _)

/-- For `0 ≤ T` and a piece `f` on `[0, T]`, `pieceEnd T f = f ⟨T, hT, le_rfl⟩`: the value of
`f` at the end point `T`. -/
theorem pieceEnd_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ} (hT : 0 ≤ T) (f : Piece X T) :
    pieceEnd T f = f ⟨T, hT, le_rfl⟩ := by
  unfold pieceEnd
  rw [dite_eq_left hT]
  rfl

end

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- For a frame `H : HeatBilinear Y` on a Banach space and every real `L`,
`‖H.pieceFree L‖ ≤ 1`. If a bounded operator with the values `H.G t x` exists, the bound
follows from `‖H.G t‖ ≤ 1` for `0 ≤ t`; otherwise `H.pieceFree L` is zero. -/
theorem norm_pieceFree_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (H : HeatBilinear Y) (L : ℝ) : ‖H.pieceFree L‖ ≤ 1 := by
  unfold HeatBilinear.pieceFree
  split_ifs with h
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    rw [h.choose_spec x t, one_mul]
    exact ((H.G t).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (H.G_norm t t.2.1))
  · simp

/-- For a finite set `u` of indices, bounded operators `T l : Piece Z L →L[ℝ] Piece X L`, a
piece `ζ` and a point `s` of `[0, L]`, `(∑ l ∈ u, T l) ζ s = ∑ l ∈ u, T l ζ s`. -/
theorem sum_pieceConv_apply {Z X : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {L : ℝ} {ι : Type} (u : Finset ι)
    (T : ι → Piece Z L →L[ℝ] Piece X L) (ζ : Piece Z L) (s : Icc (0 : ℝ) L) :
    (∑ l ∈ u, T l) ζ s = ∑ l ∈ u, T l ζ s := by
  rw [_root_.sum_apply]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply]

/-- For every real `L` and every real normed space `Y`, the operator `pieceEnd L` from pieces on
`[0, L]` in `Y` to `Y` has norm at most one. For `0 ≤ L` it is the evaluation at `L`;
otherwise it is zero. -/
theorem pieceEnd_norm_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℝ) :
    ‖(pieceEnd L : Piece Y L →L[ℝ] Y)‖ ≤ 1 := by
  unfold pieceEnd
  split_ifs with h
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [one_mul]
    exact ContinuousMap.norm_coe_le_norm f _
  · simp

/-- For a frame `H : HeatBilinear Y` on a Banach space `Y`, the constant `H.CK` is nonnegative.
At `τ = 1` the bound of the kernel reads `‖H.K 1‖ ≤ H.CK`. -/
theorem ck_nonneg {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (H : HeatBilinear Y) : 0 ≤ H.CK := by
  have h := H.K_bound 1 one_pos le_rfl
  rw [Real.one_rpow, mul_one] at h
  exact (norm_nonneg _).trans h

end

end Breakdown

namespace Breakdown.Periodic

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- For `0 ≤ L`, a piece `f` on `[0, L]` and a real `σ`,
`extendPiece f σ = f (projIcc 0 L hL σ)`: the value of `f` at the point of `[0, L]` nearest
to `σ`. -/
theorem extendPiece_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {L : ℝ} (hL : 0 ≤ L)
    (f : Piece X L) (σ : ℝ) : extendPiece f σ = f (projIcc 0 L hL σ) := by
  rw [extendPiece, dite_eq_left hL]
  rfl

/-- For `0 ≤ L` and a piece `f` on `[0, L]`, the function `extendPiece f` on the real line is
continuous. It is the extension `Set.IccExtend hL f` of a continuous map. -/
theorem continuous_extendPiece {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {L : ℝ} (hL : 0 ≤ L)
    (f : Piece X L) : Continuous (Breakdown.extendPiece f) := by
  have h : Breakdown.extendPiece f = IccExtend hL f := funext fun σ => by rw [Breakdown.extendPiece, dite_eq_left hL]
  rw [h]
  exact continuous_IccExtend_iff.2 f.continuous

end

end Breakdown.Periodic

namespace Breakdown

/-- The extension of a piece to the real line is bounded by the norm of the piece: for every `T`, every piece
`f` on `[0, T]` with values in a real normed space and every real `s`, `‖extendPiece f s‖ ≤ ‖f‖`. For `0 ≤ T`
the extension takes a value of `f`, and for `T < 0` it is zero, so no sign of `T` is asked. -/
theorem norm_extendPiece_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ} (f : Piece X T)
    (s : ℝ) : ‖extendPiece f s‖ ≤ ‖f‖ := by
  unfold extendPiece
  split_ifs with h
  · exact ContinuousMap.norm_coe_le_norm f _
  · simp

end Breakdown

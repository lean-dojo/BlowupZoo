/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.StatementsSteps
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.LinearAlgebra.LinearMap
public import PDE.Analysis.Scalar.Inequalities.Basic
public import PDE.Analysis.Topology.Continuity

/-!
# Approximate mild pieces with a right inverse of the linearization are corrected to mild pieces

Let pieces `bₙ` on steps of length `L` solve the mild equation up to residuals of size `θⁿ ρ`, and
let `R` be a bounded right inverse of the linearization. `Breakdown.Periodic.seqPerturbation` shows:
if `64 ‖R‖² C_K L^(1/4) (ρ + ‖ξ‖) ≤ 1`, then some `zₙ` with `‖zₙ‖ ≤ 2 ‖R‖ (ρ + ‖ξ‖)` make each
`bₙ + θⁿ zₙ` a mild piece, with the same links. Here `C_K` bounds the kernel constants, `ξ` shifts
the first datum, and `PieceOperatorStatement` and `VarConstIntegralStatement` are assumed.
`NavierStokes.Unforced.Torus.Main` uses it.

## Motivation

The torus chain (question `unforced`) has pieces that solve the mild equation up to a small
residual, and a bounded right inverse of the linearized operator around them. Are there exact
mild pieces nearby, still linked from step to step? This module proves it by a contraction
argument in an abstract setting, the proposition `Breakdown.Periodic.SeqPerturbation`. It is
the nonlinear step of the construction.

## The idea

Let `bₙ` be pieces on steps of length `L ≤ 1`, with frames `Hₙ` whose kernel constants are at
most `C_K`, such that `bₙ = Gₙ bₙ(0) + Bₙ(bₙ, bₙ) + rₙ` with `‖rₙ‖ ≤ θⁿ ρ`, and
`bₙ₊₁(0) = c bₙ(L)`. Look for mild pieces `bₙ + θⁿ zₙ`. Dividing the equation by `θⁿ` gives
`zₙ - 2 Bₙ(bₙ, zₙ) - Sₙ = θⁿ Bₙ(zₙ, zₙ) - θ^(-n) rₙ + [n = 0] G₀ ξ`, where `Sₙ` is the seed
term for `n = 0` and the shifted term for `n > 0`, and `ξ` is a prescribed change of the
initial datum. A right inverse `R` of the left side turns this into the fixed point problem
`z = R(N(z))` on bounded sequences, with `‖N(z)‖ ≤ 4 C_K L^(1/4) ‖z‖² + ρ + ‖ξ‖` and a
matching Lipschitz bound. If `64 ‖R‖² C_K L^(1/4) (ρ + ‖ξ‖) ≤ 1`, the map is a contraction of
the ball of radius `2 ‖R‖ (ρ + ‖ξ‖)`. The fixed point gives the corrections `zₙ` and the
seed `e`, and an algebraic identity shows that the corrected pieces solve the mild equation
and keep the links.

## Main results

* **all** `Breakdown.Periodic.seqPerturbation`: for Banach spaces `X` and `E`, frames `Hₙ` on
  `X` with kernel constants at most `C_K`, `0 < L ≤ 1`, `0 < θ < 1`, pieces `bₙ` bounded by
  `M` with the links `bₙ₊₁(0) = c bₙ(L)` and the residuals `‖rₙ‖ ≤ θⁿ ρ`, a bounded map `J`
  from `E` to `X`, a right inverse `R` of the linearized equations with the shift factor
  `c/θ`, and `ξ` in `X` with `64 ‖R‖² C_K L^(1/4) (ρ + ‖ξ‖) ≤ 1`: there are `e` in `E` and
  pieces `zₙ`, all of norm at most `2 ‖R‖ (ρ + ‖ξ‖)`, such that each `bₙ + θⁿ zₙ` is a mild
  solution of `Hₙ` on `[0, L]`, `z₀(0) = ξ + J e`, and the corrected pieces satisfy the same
  links. Hypotheses: `PieceOperatorStatement`, `VarConstIntegralStatement`.
* **all** `Breakdown.Periodic.SeqPerturbation.Internal.mild_of_eq`: a piece `u` with
  `u = G x + B(u, u)` starts at `x` and is a mild solution on its step.
* **definition** `Breakdown.Periodic.SeqPerturbation.Internal.seqNonlin`: the right side
  `N(z)ₙ = θⁿ Bₙ(zₙ, zₙ) - θ^(-n) rₙ + [n = 0] G₀ ξ`.
* and 5 further lemmas.

## Relations

The proposition is defined in `NavierStokes.Unforced.Torus.StatementsSteps`; the hypotheses
are `Breakdown.pieceOperator` and `Breakdown.varConstIntegral` of the transfer folder.
`Breakdown.Periodic.torusBlowup_of_parts` applies the result to the pieces of the approximate
solution, with the residual bound of `Breakdown.Periodic.approxResidualSmall` and the right
inverse obtained through `Breakdown.Periodic.shellInverseTransfer`. The fractional analogue
`NavierStokes.Unforced.Frac.TorusBlowupExports` uses it too.

The module uses the shared lemmas `PDE.Analysis.exists_fixedPoint_norm_le_two_mul` of
`PDE.Analysis.Topology.Continuity`, `PDE.Analysis.add_smul_eq_apply_add_bilin_self` of
`PDE.Analysis.LinearAlgebra.LinearMap`, and `PDE.Analysis.le_two_mul_of_le_add_sq` of
`PDE.Analysis.Topology.Continuity`, `PDE.Analysis.LinearAlgebra.LinearMap` and `PDE.Analysis.Scalar.Inequalities.Basic`.

## What stays open

Nothing inside the module: the statement holds in the abstract setting as stated. That
approximate pieces with a small residual and a bounded right inverse exist is the content of
the other modules of the folder, for a given profile.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace SeqPerturbation.Internal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem extend_eq {T : ℝ} (hT : 0 ≤ T) (f : Piece X T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    extendPiece f t = f ⟨t, ht⟩ := by
  unfold extendPiece
  rw [dite_eq_left hT, Set.IccExtend_of_mem hT f ht]

theorem extend_continuous {T : ℝ} (hT : 0 ≤ T) (f : Piece X T) : Continuous (extendPiece f) := by
  have h : extendPiece f = Set.IccExtend hT f := by
    funext t
    unfold extendPiece
    rw [dite_eq_left hT]
  rw [h]
  exact f.continuous.Icc_extend'

theorem extend_add_smul {T : ℝ} (hT : 0 ≤ T) (f g : Piece X T) (a s : ℝ) :
    extendPiece (f + a • g) s = extendPiece f s + a • extendPiece g s := by
  unfold extendPiece
  rw [dite_eq_left hT, dite_eq_left hT, dite_eq_left hT]
  simp only [Set.IccExtend_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply]

/-- If `PieceOperatorStatement` and `VarConstIntegralStatement` hold, a piece `u` with
`u = H.pieceFree T x + H.pieceBil T u u` is a mild solution from `x`. Precisely, for a frame
`H : HeatBilinear X` and `T > 0`, `extendPiece u 0 = x` and `H.IsMildOnIcc (extendPiece u) 0 T`. By
`PieceOperatorStatement`, `H.pieceFree T x` is the free evolution `t ↦ H.G t x` and
`H.pieceBil T f g` is `t ↦ ∫₀ᵗ H.K (t - s) (f s) (g s) ds`, on `[0, T]`. -/
theorem mild_of_eq (hP : PieceOperatorStatement) (hD : VarConstIntegralStatement)
    (H : HeatBilinear X) {T : ℝ} (hT : 0 < T) (u : Piece X T) (x : X)
    (hu : u = H.pieceFree T x + H.pieceBil T u u) :
    extendPiece u 0 = x ∧ H.IsMildOnIcc (extendPiece u) 0 T := by
  obtain ⟨hB, -, hF, -⟩ := hP X H T hT
  have hT0 : 0 ≤ T := hT.le
  have hval : ∀ t (ht : t ∈ Icc (0 : ℝ) T), extendPiece u t = H.G t x +
      ∫ s in (0 : ℝ)..t, H.K (t - s) (extendPiece u s) (extendPiece u s) := by
    intro t ht
    rw [extend_eq hT0 u ht]
    conv_lhs => rw [hu]
    rw [ContinuousMap.add_apply, hF, hB]
  have h0 : extendPiece u 0 = x := by
    rw [hval 0 ⟨le_rfl, hT0⟩]
    simp [H.G_zero]
  have cu : ContinuousOn (extendPiece u) (Icc 0 T) := (extend_continuous hT0 u).continuousOn
  have bu : ∀ s ∈ Icc (0 : ℝ) T, ‖extendPiece u s‖ ≤ ‖u‖ := fun s hs => by
    rw [extend_eq hT0 u hs]
    exact u.norm_coe_le_norm _
  have hi := (hD X H _ _ 0 T _ _ hT0 cu cu bu bu).1
  refine ⟨h0, cu, fun t ht => ⟨hi t ht, ?_⟩⟩
  rw [sub_zero, h0]
  exact hval t ht

theorem bil_symm (hP : PieceOperatorStatement) (H : HeatBilinear X) {T : ℝ} (hT : 0 < T)
    (f g : Piece X T) : H.pieceBil T f g = H.pieceBil T g f := by
  obtain ⟨hB, -, -, -⟩ := hP X H T hT
  ext t
  rw [hB, hB]
  exact intervalIntegral.integral_congr fun s _ => H.K_symm _ _ _

/-- The piece `θⁿ • (H n).pieceBil L (z n) (z n) - (θⁿ)⁻¹ • res n`, plus `(H 0).pieceFree L ξ` when
`n = 0`. It is the right side `N(z)ₙ` of the fixed point problem for the corrections `zₙ` of
approximate mild pieces, with the residuals `res n` and a shift `ξ` of the first datum. -/
def seqNonlin (H : ℕ → HeatBilinear X) (L θ : ℝ) (res : ℕ → Piece X L) (ξ : X)
    (z : ℕ → Piece X L) (n : ℕ) : Piece X L :=
  θ ^ n • (H n).pieceBil L (z n) (z n) - (θ ^ n)⁻¹ • res n +
    if n = 0 then (H 0).pieceFree L ξ else 0

theorem seqNonlin_sub (H : ℕ → HeatBilinear X) (L θ : ℝ) (res : ℕ → Piece X L) (ξ : X)
    (z z' : ℕ → Piece X L) (n : ℕ) :
    seqNonlin H L θ res ξ z n - seqNonlin H L θ res ξ z' n =
      θ ^ n • (H n).pieceBil L (z n) (z n) - θ ^ n • (H n).pieceBil L (z' n) (z' n) := by
  unfold seqNonlin
  abel

end SeqPerturbation.Internal

open SeqPerturbation.Internal in
/-- Approximate mild pieces with a right inverse of the linearization have exact mild pieces nearby.
If `PieceOperatorStatement` and `VarConstIntegralStatement` hold, for pieces `bₙ` of length `L`
linked by `bₙ₊₁(0) = c bₙ(L)`, with residuals `‖rₙ‖ ≤ θⁿ ρ`, kernel constants at most `C_K`, such a
right inverse `R` and `ξ` with `64 ‖R‖² C_K L^(1/4) (ρ + ‖ξ‖) ≤ 1`, some `e` and `zₙ` of norm at
most `2 ‖R‖ (ρ + ‖ξ‖)` make the `bₙ + θⁿ zₙ` mild pieces with the same links, and `z₀(0) = ξ + J e`.
The proof finds a fixed point of `z ↦ (R (N z)).2` with
`PDE.Analysis.exists_fixedPoint_norm_le_two_mul`, where `N` is
`Breakdown.Periodic.SeqPerturbation.Internal.seqNonlin`. -/
theorem seqPerturbation (hP : PieceOperatorStatement) (hD : VarConstIntegralStatement) :
    SeqPerturbation := by
  intro X E _ _ _ _ _ _ H L θ c CK M ρ ub res J R ξ hL hL1 hθ hθ1 hCK hHCK hub hlink heq hres hR
    hsmall
  have hL0 : 0 ≤ L := hL.le
  have hLq : 0 ≤ L ^ (1 / 4 : ℝ) := rpow_nonneg hL0 _
  have hη0 : 0 ≤ 4 * CK * L ^ (1 / 4 : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hCK) hLq
  -- By the hypothesis `hP`, `‖(H n).pieceBil L‖ ≤ 4 * CK * L ^ (1 / 4 : ℝ)` and
  -- `‖(H n).pieceFree L‖ ≤ 1`. Also `‖z n‖ ≤ ‖z‖` for a bounded sequence `z`.
  have hBn : ∀ n, ‖(H n).pieceBil L‖ ≤ 4 * CK * L ^ (1 / 4 : ℝ) := fun n =>
    ((hP X (H n) L hL).2.1 hL1).trans
      (mul_le_mul_of_nonneg_right (by linarith [hHCK n]) hLq)
  have hF1 : ∀ n, ‖(H n).pieceFree L‖ ≤ 1 := fun n => (hP X (H n) L hL).2.2.2
  have hρ : 0 ≤ ρ := by
    have h := hres 0
    rw [pow_zero, one_mul] at h
    exact (norm_nonneg _).trans h
  have hθn : ∀ n : ℕ, 0 < θ ^ n := fun n => pow_pos hθ n
  have hθn1 : ∀ n : ℕ, θ ^ n ≤ 1 := fun n => pow_le_one₀ hθ.le hθ1.le
  have hzn : ∀ (z : lp (fun _ : ℕ => Piece X L) ∞) n, ‖z n‖ ≤ ‖z‖ := fun z n =>
    lp.norm_apply_le_norm ENNReal.top_ne_zero z n
  -- Entry `n` of `seqNonlin H L θ res ξ z` has norm at most
  -- `4 * CK * L ^ (1 / 4 : ℝ) * ‖z‖ ^ 2 + (ρ + ‖ξ‖)`, one bound for each of its three terms.
  have hgb : ∀ (z : lp (fun _ : ℕ => Piece X L) ∞) n,
      ‖seqNonlin H L θ res ξ z n‖ ≤ 4 * CK * L ^ (1 / 4 : ℝ) * ‖z‖ ^ 2 + (ρ + ‖ξ‖) := by
    intro z n
    have q1 : ‖θ ^ n • (H n).pieceBil L (z n) (z n)‖ ≤ 4 * CK * L ^ (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (hθn n).le]
      have h1 := ((H n).pieceBil L).le_opNorm₂ (z n) (z n)
      have h2 := hzn z n
      have h3 : ‖(H n).pieceBil L‖ * ‖z n‖ * ‖z n‖ ≤ 4 * CK * L ^ (1 / 4 : ℝ) * ‖z‖ * ‖z‖ :=
        mul_le_mul (mul_le_mul (hBn n) h2 (norm_nonneg _) hη0) h2 (norm_nonneg _)
          (mul_nonneg hη0 (norm_nonneg _))
      have h4 := mul_le_of_le_one_left (norm_nonneg ((H n).pieceBil L (z n) (z n))) (hθn1 n)
      nlinarith
    have q2 : ‖(θ ^ n)⁻¹ • res n‖ ≤ ρ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hθn n).le]
      calc (θ ^ n)⁻¹ * ‖res n‖ ≤ (θ ^ n)⁻¹ * (θ ^ n * ρ) :=
            mul_le_mul_of_nonneg_left (hres n) (inv_nonneg.2 (hθn n).le)
        _ = ρ := inv_mul_cancel_left₀ (hθn n).ne' ρ
    have q3 : ‖(if n = 0 then (H 0).pieceFree L ξ else 0 : Piece X L)‖ ≤ ‖ξ‖ := by
      split_ifs
      · exact (((H 0).pieceFree L).le_opNorm ξ).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hF1 0))
      · rw [norm_zero]
        exact norm_nonneg _
    unfold seqNonlin
    have q4 := norm_add_le (θ ^ n • (H n).pieceBil L (z n) (z n) - (θ ^ n)⁻¹ • res n)
      (if n = 0 then (H 0).pieceFree L ξ else 0 : Piece X L)
    have q5 := norm_sub_le (θ ^ n • (H n).pieceBil L (z n) (z n)) ((θ ^ n)⁻¹ • res n)
    linarith
  -- The difference of entry `n` at `z` and `z'` is at most
  -- `4 * CK * L ^ (1 / 4 : ℝ) * (‖z‖ + ‖z'‖) * ‖z - z'‖`, by bilinearity (`key`).
  have hgd : ∀ (z z' : lp (fun _ : ℕ => Piece X L) ∞) n,
      ‖seqNonlin H L θ res ξ z n - seqNonlin H L θ res ξ z' n‖ ≤
        4 * CK * L ^ (1 / 4 : ℝ) * (‖z‖ + ‖z'‖) * ‖z - z'‖ := by
    intro z z' n
    rw [seqNonlin_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (hθn n).le]
    have hd : ‖z n - z' n‖ ≤ ‖z - z'‖ := by
      have h := hzn (z - z') n
      rwa [lp.coeFn_sub, Pi.sub_apply] at h
    have key : (H n).pieceBil L (z n) (z n) - (H n).pieceBil L (z' n) (z' n) =
        (H n).pieceBil L (z n) (z n - z' n) + (H n).pieceBil L (z n - z' n) (z' n) := by
      rw [map_sub, map_sub, sub_apply]
      abel
    rw [key]
    have h1 := ((H n).pieceBil L).le_opNorm₂ (z n) (z n - z' n)
    have h2 := ((H n).pieceBil L).le_opNorm₂ (z n - z' n) (z' n)
    have t1 : ‖(H n).pieceBil L‖ * ‖z n‖ * ‖z n - z' n‖ ≤
        4 * CK * L ^ (1 / 4 : ℝ) * ‖z‖ * ‖z - z'‖ :=
      mul_le_mul (mul_le_mul (hBn n) (hzn z n) (norm_nonneg _) hη0) hd (norm_nonneg _)
        (mul_nonneg hη0 (norm_nonneg _))
    have t2 : ‖(H n).pieceBil L‖ * ‖z n - z' n‖ * ‖z' n‖ ≤
        4 * CK * L ^ (1 / 4 : ℝ) * ‖z - z'‖ * ‖z'‖ :=
      mul_le_mul (mul_le_mul (hBn n) hd (norm_nonneg _) hη0) (hzn z' n) (norm_nonneg _)
        (mul_nonneg hη0 (norm_nonneg _))
    have h3 := norm_add_le ((H n).pieceBil L (z n) (z n - z' n))
      ((H n).pieceBil L (z n - z' n) (z' n))
    have h4 := mul_le_of_le_one_left (norm_nonneg ((H n).pieceBil L (z n) (z n - z' n) +
      (H n).pieceBil L (z n - z' n) (z' n))) (hθn1 n)
    nlinarith
  -- The map `g` sends a bounded sequence `z` to `seqNonlin H L θ res ξ z`, with the same two bounds
  -- (`hgn`, `hgl`). The hypothesis `hsmall` gives `hqA`.
  have hmem : ∀ z : lp (fun _ : ℕ => Piece X L) ∞, Memℓp (seqNonlin H L θ res ξ z) ∞ :=
    fun z => memℓp_infty ⟨4 * CK * L ^ (1 / 4 : ℝ) * ‖z‖ ^ 2 + (ρ + ‖ξ‖), by
      rintro _ ⟨n, rfl⟩
      exact hgb z n⟩
  let g : lp (fun _ : ℕ => Piece X L) ∞ → lp (fun _ : ℕ => Piece X L) ∞ :=
    fun z => ⟨seqNonlin H L θ res ξ z, hmem z⟩
  have ha0 : 0 ≤ ρ + ‖ξ‖ := add_nonneg hρ (norm_nonneg _)
  have hgn : ∀ z, ‖g z‖ ≤ 4 * CK * L ^ (1 / 4 : ℝ) * ‖z‖ ^ 2 + (ρ + ‖ξ‖) := fun z =>
    lp.norm_le_of_forall_le (add_nonneg (mul_nonneg hη0 (sq_nonneg _)) ha0) (fun n => hgb z n)
  have hgl : ∀ z z', ‖g z - g z'‖ ≤ 4 * CK * L ^ (1 / 4 : ℝ) * (‖z‖ + ‖z'‖) * ‖z - z'‖ :=
    fun z z' => lp.norm_le_of_forall_le
      (mul_nonneg (mul_nonneg hη0 (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _))
      (fun n => by
        rw [lp.coeFn_sub, Pi.sub_apply]
        exact hgd z z' n)
  have hRn0 : 0 ≤ ‖R‖ := norm_nonneg _
  have hRg : ∀ z, ‖R (g z)‖ ≤ ‖R‖ * (ρ + ‖ξ‖) + ‖R‖ * (4 * CK * L ^ (1 / 4 : ℝ)) * ‖z‖ ^ 2 :=
    fun z => by
      have h := mul_le_mul_of_nonneg_left (hgn z) hRn0
      nlinarith [R.le_opNorm (g z)]
  have hA : 0 ≤ ‖R‖ * (ρ + ‖ξ‖) := mul_nonneg hRn0 ha0
  have hq : 0 ≤ ‖R‖ * (4 * CK * L ^ (1 / 4 : ℝ)) := mul_nonneg hRn0 hη0
  have hX : 0 ≤ ‖R‖ ^ 2 * CK * L ^ (1 / 4 : ℝ) * (ρ + ‖ξ‖) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hCK) hLq) ha0
  have hqA : 8 * (‖R‖ * (4 * CK * L ^ (1 / 4 : ℝ))) * (‖R‖ * (ρ + ‖ξ‖)) ≤ 1 := by
    nlinarith
  -- Fixed point `z` of `fun z => (R (g z)).2`, with `‖z‖ ≤ 2 * (‖R‖ * (ρ + ‖ξ‖))`. By the
  -- hypothesis `hR` it solves the linearized equations (`hzeq`).
  obtain ⟨z, hz, hzb⟩ := exists_fixedPoint_norm_le_two_mul (fun z => (R (g z)).2) _ _ hA hq hqA
    (fun z => (norm_snd_le _).trans (hRg z))
    (fun z z' => by
      show ‖(R (g z)).2 - (R (g z')).2‖ ≤ _
      rw [← Prod.snd_sub, ← map_sub]
      have h := mul_le_mul_of_nonneg_left (hgl z z') hRn0
      nlinarith [norm_snd_le (R (g z - g z')), R.le_opNorm (g z - g z')])
  have hz2 : (R (g z)).2 = z := hz
  have hzeq : ∀ n, z n - (2 : ℝ) • (H n).pieceBil L (ub n) (z n) -
      (if n = 0 then (H 0).pieceFree L (J (R (g z)).1)
        else (c / θ) • (H n).pieceFree L (pieceEnd L (z (n - 1)))) =
        seqNonlin H L θ res ξ z n := by
    intro n
    have h := hR (g z) n
    rw [hz2] at h
    exact h
  -- Each piece `ub n + θ ^ n • z n` is `pieceFree` of a datum plus `pieceBil` of the piece with
  -- itself: `h0` for `n = 0`, `hs` for `n = k + 1`.
  have h0 : ub 0 + θ ^ 0 • z 0 = (H 0).pieceFree L (extendPiece (ub 0) 0 + (J (R (g z)).1 + ξ)) +
      (H 0).pieceBil L (ub 0 + θ ^ 0 • z 0) (ub 0 + θ ^ 0 • z 0) := by
    refine add_smul_eq_apply_add_bilin_self _ _ (bil_symm hP (H 0) hL) _ (hθn 0).ne' (ub 0) (z 0) (res 0)
      ((H 0).pieceFree L (J (R (g z)).1)) ((H 0).pieceFree L ξ) _ _ (heq 0) ?_ ?_
    · have h := hzeq 0
      rw [ite_eq_left rfl] at h
      rw [h]
      unfold seqNonlin
      rw [ite_eq_left rfl]
    · rw [pow_zero, one_smul, one_smul, map_add]
  have hs : ∀ k : ℕ, ub (k + 1) + θ ^ (k + 1) • z (k + 1) =
      (H (k + 1)).pieceFree L (extendPiece (ub (k + 1)) 0 + c • pieceEnd L (θ ^ k • z k)) +
      (H (k + 1)).pieceBil L (ub (k + 1) + θ ^ (k + 1) • z (k + 1))
        (ub (k + 1) + θ ^ (k + 1) • z (k + 1)) := by
    intro k
    refine add_smul_eq_apply_add_bilin_self _ _ (bil_symm hP (H (k + 1)) hL) _ (hθn (k + 1)).ne' (ub (k + 1))
      (z (k + 1)) (res (k + 1)) ((c / θ) • (H (k + 1)).pieceFree L (pieceEnd L (z k))) 0 _ _
      (heq (k + 1)) ?_ ?_
    · have h := hzeq (k + 1)
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel] at h
      rw [h]
      unfold seqNonlin
      rw [ite_eq_right (Nat.succ_ne_zero k), add_zero]
    · rw [smul_zero, add_zero, map_smul, map_smul, map_smul, smul_smul, smul_smul]
      congr 1
      rw [pow_succ]
      field_simp
  -- By `mild_of_eq`, each corrected piece is then mild and starts at its datum (`hm0`, `hms`).
  have hm0 := mild_of_eq hP hD (H 0) hL _ _ h0
  have hms : ∀ k, _ := fun k => mild_of_eq hP hD (H (k + 1)) hL _ _ (hs k)
  -- Witnesses `(R (g z)).1` and `z`, of norm at most `2 * ‖R‖ * (ρ + ‖ξ‖)`. Three parts remain:
  -- mildness, the value of `extendPiece (z 0) 0`, the links.
  refine ⟨(R (g z)).1, fun n => z n, fun n => (hzn z n).trans (by linarith),
    (norm_fst_le _).trans (by
      have := le_two_mul_of_le_add_sq hA hq hqA (norm_nonneg _) hzb (hRg z)
      linarith), ?_, ?_, ?_⟩
  · intro n
    rcases n with _ | k
    · exact hm0.2
    · exact (hms k).2
  · have h := hm0.1
    rw [extend_add_smul hL0, pow_zero, one_smul] at h
    have h' := add_left_cancel h
    rw [h', add_comm]
  · intro n
    rw [(hms n).1, hlink n, ← smul_add, ← map_add]

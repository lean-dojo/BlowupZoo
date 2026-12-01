/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.StatementsLocal

/-!
# The Duhamel term and the free evolution as bounded operators on pieces

The bilinear Duhamel term `∫₀ᵗ K (t - s) (f(s), g(s)) ds` and the free evolution `G t x` are bounded
operators on the continuous curves on a step `[0, T]`. `Breakdown.pieceOperator_of` shows: if
`VarConstIntegralStatement` holds, then `pieceBil T` and `pieceFree T`, defined by choice, have
these values, with `‖pieceBil T‖ ≤ 4 CK T^(1/4)` for `T ≤ 1` and `‖pieceFree T‖ ≤ 1`.
`NavierStokes.Unforced.Transfer.Exports` closes it as `Breakdown.pieceOperator`, which the transfer
folder and `NavierStokes.Unforced.Torus.Main` use.

## Motivation

The transfer argument works in the space of continuous curves on a step. Are the bilinear
Duhamel term and the free evolution bounded operators on that space, with norms that are
small for a short step? (question `unforced`) The module proves it, for the transfer theorem.

## The idea

The two operators are defined by choice: `pieceBil T` is some bounded bilinear map with the
values `∫₀ᵗ K (t - s) (f(s), g(s)) ds`, if one exists, and zero otherwise; the same for
`pieceFree T` with the values `G t x`. This module shows that they exist. The integral is
continuous in `t` and bounded by `4 CK t^(1/4) ‖f‖ ‖g‖` for `t ≤ 1` by the estimate of the
Duhamel integral; it is additive and homogeneous in each argument. The free evolution is a
contraction and is continuous in time.

## Main results

* **all** `Breakdown.pieceOperator_of`: if `VarConstIntegralStatement` holds, then
  `PieceOperatorStatement` holds: for every frame and every `T > 0`,
  `pieceBil T f g t = ∫₀ᵗ K (t - s) (f(s), g(s)) ds`, `‖pieceBil T‖ ≤ 4 CK T^(1/4)` if `T ≤ 1`,
  `pieceFree T x t = G t x`, and `‖pieceFree T‖ ≤ 1`.
* **definition** `Breakdown.PieceOperatorInternal.integralBil`,
  `Breakdown.PieceOperatorInternal.freeCLM`: the two operators constructed explicitly.
* **general lemma** `Breakdown.PieceOperatorInternal.norm_integral_le`: the bound
  `(4 + T) CK ‖f‖ ‖g‖` of the Duhamel term on `[0, T]`, for every `T ≥ 0`.
* **general lemma** `Breakdown.PieceOperatorInternal.norm_K_far`: `‖K τ (u, v)‖ ≤ CK ‖u‖ ‖v‖` for
  `τ ≥ 1`.

And fifteen further lemmas and definitions.

## Relations

The operators `Breakdown.HeatBilinear.pieceBil` and `Breakdown.HeatBilinear.pieceFree` are
defined in `NavierStokes.Unforced.Transfer.StatementsDefs`, the statements in
`NavierStokes.Unforced.Transfer.StatementsLocal`. The closed form `Breakdown.pieceOperator` of
`NavierStokes.Unforced.Transfer.Exports` is used by most proof modules of this folder and by
the folder `Torus`.

## What stays open

Nothing beyond the hypothesis, which `NavierStokes.Unforced.Transfer.VarConstIntegral` proves.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace PieceOperatorInternal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem extendPiece_add {T : ℝ} (f g : Piece X T) (s : ℝ) :
    extendPiece (f + g) s = extendPiece f s + extendPiece g s := by
  unfold extendPiece
  split_ifs with h
  · rfl
  · simp

theorem extendPiece_smul {T : ℝ} (c : ℝ) (f : Piece X T) (s : ℝ) :
    extendPiece (c • f) s = c • extendPiece f s := by
  unfold extendPiece
  split_ifs with h
  · rfl
  · simp

theorem extendPiece_continuous {T : ℝ} (f : Piece X T) : Continuous (extendPiece f) := by
  unfold extendPiece
  split_ifs with h
  · exact f.continuous.comp continuous_projIcc
  · exact continuous_const

/-- For a frame `H` and `τ ≥ 1`, `‖H.K τ u v‖ ≤ H.CK * ‖u‖ * ‖v‖`. -/
theorem norm_K_far (H : HeatBilinear X) (τ : ℝ) (hτ : 1 ≤ τ) (u v : X) :
    ‖H.K τ u v‖ ≤ H.CK * ‖u‖ * ‖v‖ := by
  have hs := H.K_shift (τ - 1) 1 (by linarith) one_pos u v
  rw [sub_add_cancel] at hs
  rw [← hs]
  have h1 := H.K_bound 1 one_pos le_rfl
  rw [Real.one_rpow, mul_one] at h1
  calc ‖H.G (τ - 1) (H.K 1 u v)‖ ≤ 1 * ‖H.K 1 u v‖ :=
        (H.G (τ - 1)).le_of_opNorm_le (H.G_norm _ (by linarith)) _
    _ ≤ 1 * (‖H.K 1‖ * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((H.K 1).le_opNorm₂ u v) zero_le_one
    _ ≤ H.CK * ‖u‖ * ‖v‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          (norm_nonneg _)

theorem varConst_piece (h1 : VarConstIntegralStatement) (H : HeatBilinear X) {T : ℝ} (f g : Piece X T)
    (a b : ℝ) (hab : a ≤ b) :
    (∀ t ∈ Icc a b, IntervalIntegrable
      (fun s => H.K (t - s) (extendPiece f s) (extendPiece g s)) volume a t) ∧
    (∀ t ∈ Icc a b, t - a ≤ 1 →
      ‖∫ s in a..t, H.K (t - s) (extendPiece f s) (extendPiece g s)‖ ≤
        4 * H.CK * (t - a) ^ (1 / 4 : ℝ) * ‖f‖ * ‖g‖) ∧
    ContinuousOn (fun t => ∫ s in a..t, H.K (t - s) (extendPiece f s) (extendPiece g s))
      (Icc a b) :=
  h1 X H (extendPiece f) (extendPiece g) a b ‖f‖ ‖g‖ hab
    (extendPiece_continuous f).continuousOn (extendPiece_continuous g).continuousOn
    (fun s _ => norm_extendPiece_le f s) (fun s _ => norm_extendPiece_le g s)

/-- If `VarConstIntegralStatement` holds, the Duhamel term of two pieces `f`, `g` on `[0, T]`,
`T ≥ 0`, is bounded by `(4 + T) * H.CK * ‖f‖ * ‖g‖`. Precisely, `‖∫ s in 0..t, H.K (t - s)
(extendPiece f s) (extendPiece g s)‖` is at most this bound for every `t` in `[0, T]`. -/
theorem norm_integral_le (h1 : VarConstIntegralStatement) (H : HeatBilinear X) {T : ℝ}
    (hT : 0 ≤ T) (f g : Piece X T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖∫ s in (0 : ℝ)..t, H.K (t - s) (extendPiece f s) (extendPiece g s)‖ ≤
      (4 + T) * H.CK * ‖f‖ * ‖g‖ := by
  have hc := ck_nonneg H
  have hCfg : 0 ≤ H.CK * ‖f‖ * ‖g‖ :=
    mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)
  have hD := varConst_piece h1 H f g 0 T hT
  rcases le_or_gt t 1 with h | h
  · have hb := hD.2.1 t ht (by simpa using h)
    rw [sub_zero] at hb
    have hr : t ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one ht.1 h (by norm_num)
    have e1 : 4 * H.CK * t ^ (1 / 4 : ℝ) * ‖f‖ * ‖g‖ =
        (4 * t ^ (1 / 4 : ℝ)) * (H.CK * ‖f‖ * ‖g‖) := by ring
    have e2 : (4 + T) * H.CK * ‖f‖ * ‖g‖ = (4 + T) * (H.CK * ‖f‖ * ‖g‖) := by ring
    rw [e2]
    rw [e1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) hCfg)
  · have ht0 : 0 ≤ t := ht.1
    have hint := hD.1 t ht
    have hint1 : IntervalIntegrable
        (fun s => H.K (t - s) (extendPiece f s) (extendPiece g s)) volume 0 (t - 1) :=
      hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le ht0]; constructor <;> linarith))
    have hD2 := varConst_piece h1 H f g (t - 1) t (by linarith)
    have htm : t ∈ Icc (t - 1) t := ⟨by linarith, le_rfl⟩
    have hint2 := hD2.1 t htm
    have hb2 := hD2.2.1 t htm (by linarith)
    rw [show t - (t - 1) = 1 by ring, Real.one_rpow, mul_one] at hb2
    have hb1 : ‖∫ s in (0 : ℝ)..(t - 1), H.K (t - s) (extendPiece f s) (extendPiece g s)‖ ≤
        H.CK * ‖f‖ * ‖g‖ * |t - 1 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le (by linarith)] at hs
      calc _ ≤ H.CK * ‖extendPiece f s‖ * ‖extendPiece g s‖ :=
            norm_K_far H _ (by linarith [hs.2]) _ _
        _ ≤ H.CK * ‖f‖ * ‖g‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (norm_extendPiece_le f s) hc)
              (norm_extendPiece_le g s) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))
    rw [sub_zero, abs_of_nonneg (by linarith)] at hb1
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    calc _ ≤ ‖∫ s in (0 : ℝ)..(t - 1), H.K (t - s) (extendPiece f s) (extendPiece g s)‖ +
          ‖∫ s in (t - 1)..t, H.K (t - s) (extendPiece f s) (extendPiece g s)‖ := norm_add_le _ _
      _ ≤ H.CK * ‖f‖ * ‖g‖ * (t - 1) + 4 * H.CK * ‖f‖ * ‖g‖ := add_le_add hb1 hb2
      _ ≤ (4 + T) * H.CK * ‖f‖ * ‖g‖ := by
          nlinarith [mul_nonneg hCfg (sub_nonneg.2 ht.2)]

def integralPiece (h1 : VarConstIntegralStatement) (H : HeatBilinear X) {T : ℝ} (hT : 0 ≤ T)
    (f g : Piece X T) : Piece X T :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), H.K (t - s) (extendPiece f s) (extendPiece g s),
    (varConst_piece h1 H f g 0 T hT).2.2.domRestrict⟩

theorem integrable_piece (h1 : VarConstIntegralStatement) (H : HeatBilinear X) {T : ℝ}
    (hT : 0 ≤ T) (f g : Piece X T) (t : Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => H.K (t - s) (extendPiece f s) (extendPiece g s)) volume 0 t :=
  (varConst_piece h1 H f g 0 T hT).1 t t.2

theorem integralPiece_add_left (h1 : VarConstIntegralStatement) (H : HeatBilinear X) {T : ℝ}
    (hT : 0 ≤ T) (f f' g : Piece X T) :
    integralPiece h1 H hT (f + f') g = integralPiece h1 H hT f g + integralPiece h1 H hT f' g := by
  ext t
  simp only [integralPiece, ContinuousMap.coe_mk, ContinuousMap.add_apply, extendPiece_add,
    map_add, add_apply]
  exact intervalIntegral.integral_add (integrable_piece h1 H hT f g t)
    (integrable_piece h1 H hT f' g t)

theorem integralPiece_add_right (h1 : VarConstIntegralStatement) (H : HeatBilinear X) {T : ℝ}
    (hT : 0 ≤ T) (f g g' : Piece X T) :
    integralPiece h1 H hT f (g + g') = integralPiece h1 H hT f g + integralPiece h1 H hT f g' := by
  ext t
  simp only [integralPiece, ContinuousMap.coe_mk, ContinuousMap.add_apply, extendPiece_add,
    map_add]
  exact intervalIntegral.integral_add (integrable_piece h1 H hT f g t)
    (integrable_piece h1 H hT f g' t)

theorem integralPiece_smul_left (h1 : VarConstIntegralStatement) (H : HeatBilinear X) {T : ℝ}
    (hT : 0 ≤ T) (c : ℝ) (f g : Piece X T) :
    integralPiece h1 H hT (c • f) g = c • integralPiece h1 H hT f g := by
  ext t
  simp only [integralPiece, ContinuousMap.coe_mk, ContinuousMap.smul_apply, extendPiece_smul,
    map_smul, smul_apply]
  exact intervalIntegral.integral_smul _ _

theorem integralPiece_smul_right (h1 : VarConstIntegralStatement) (H : HeatBilinear X) {T : ℝ}
    (hT : 0 ≤ T) (c : ℝ) (f g : Piece X T) :
    integralPiece h1 H hT f (c • g) = c • integralPiece h1 H hT f g := by
  ext t
  simp only [integralPiece, ContinuousMap.coe_mk, ContinuousMap.smul_apply, extendPiece_smul,
    map_smul]
  exact intervalIntegral.integral_smul _ _

/-- The Duhamel term `∫₀ᵗ K (t - s) (f(s), g(s)) ds` as a bounded bilinear map on pieces. It is
built from `VarConstIntegralStatement`, with norm at most `(4 + T) CK` by
`Breakdown.PieceOperatorInternal.norm_integral_le`. `Breakdown.pieceOperator_of` uses it as the
witness that `pieceBil T` takes these values. -/
def integralBil (h1 : VarConstIntegralStatement) (H : HeatBilinear X) {T : ℝ} (hT : 0 ≤ T) :
    Piece X T →L[ℝ] Piece X T →L[ℝ] Piece X T :=
  (LinearMap.mk₂ ℝ (integralPiece h1 H hT) (integralPiece_add_left h1 H hT)
    (integralPiece_smul_left h1 H hT) (integralPiece_add_right h1 H hT)
    (integralPiece_smul_right h1 H hT)).mkContinuous₂ ((4 + T) * H.CK) (fun f g => by
      show ‖integralPiece h1 H hT f g‖ ≤ _
      rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
        (ck_nonneg H)) (norm_nonneg _)) (norm_nonneg _))]
      intro t
      exact norm_integral_le h1 H hT f g t t.2)

def freePiece (H : HeatBilinear X) (T : ℝ) (x : X) : Piece X T :=
  ⟨fun t => H.G t x, ((H.G_cont x).mono (fun _ (ht : _ ∈ Icc 0 T) => ht.1)).domRestrict⟩

def freeLin (H : HeatBilinear X) (T : ℝ) : X →ₗ[ℝ] Piece X T where
  toFun := freePiece H T
  map_add' x y := by
    ext t
    exact map_add (H.G t) x y
  map_smul' c x := by
    ext t
    exact map_smul (H.G t) c x

theorem norm_G_apply_le (H : HeatBilinear X) (t : ℝ) (ht : 0 ≤ t) (x : X) : ‖H.G t x‖ ≤ ‖x‖ := by
  have h := (H.G t).le_of_opNorm_le (H.G_norm t ht) x
  rwa [one_mul] at h

def freeCLM (H : HeatBilinear X) (T : ℝ) : X →L[ℝ] Piece X T :=
  (freeLin H T).mkContinuous 1 (fun x => by
    rw [one_mul]
    show ‖freePiece H T x‖ ≤ ‖x‖
    rw [ContinuousMap.norm_le _ (norm_nonneg x)]
    intro t
    exact norm_G_apply_le H t t.2.1 x)

end PieceOperatorInternal

/-- The piece operators `pieceBil T` and `pieceFree T` have their intended values and bounds. If
`VarConstIntegralStatement` holds, then for every frame and every `T > 0`,
`pieceBil T f g t = ∫₀ᵗ K (t - s) (f(s), g(s)) ds`, `‖pieceBil T‖ ≤ 4 CK T^(1/4)` if `T ≤ 1`,
`pieceFree T x t = G t x` and `‖pieceFree T‖ ≤ 1`. The proof shows that the choices in the two
definitions are not empty, with the witnesses `Breakdown.PieceOperatorInternal.integralBil` and
`Breakdown.PieceOperatorInternal.freeCLM`, and takes the bounds from `VarConstIntegralStatement` and
from `‖G t‖ ≤ 1`. -/
theorem pieceOperator_of (h1 : VarConstIntegralStatement) : PieceOperatorStatement := by
  intro X _ _ _ H T hT
  have hT0 : 0 ≤ T := hT.le
  have hex : ∃ B : Piece X T →L[ℝ] Piece X T →L[ℝ] Piece X T, ∀ f g (t : Icc (0 : ℝ) T),
      B f g t = ∫ s in (0 : ℝ)..t, H.K (t - s) (extendPiece f s) (extendPiece g s) :=
    ⟨PieceOperatorInternal.integralBil h1 H hT0, fun _ _ _ => rfl⟩
  have hB : ∀ (f g : Piece X T) (t : Icc (0 : ℝ) T),
      H.pieceBil T f g t = ∫ s in (0 : ℝ)..t, H.K (t - s) (extendPiece f s) (extendPiece g s) := by
    intro f g t
    unfold HeatBilinear.pieceBil
    rw [dite_eq_left hex]
    exact hex.choose_spec f g t
  have hexF : ∃ L : X →L[ℝ] Piece X T, ∀ x (t : Icc (0 : ℝ) T), L x t = H.G t x :=
    ⟨PieceOperatorInternal.freeCLM H T, fun _ _ => rfl⟩
  have hF : ∀ (x : X) (t : Icc (0 : ℝ) T), H.pieceFree T x t = H.G t x := by
    intro x t
    unfold HeatBilinear.pieceFree
    rw [dite_eq_left hexF]
    exact hexF.choose_spec x t
  refine ⟨hB, fun hT1 => ?_, hF, ?_⟩
  · have hc := ck_nonneg H
    have h4c : 0 ≤ 4 * H.CK := mul_nonneg (by norm_num) hc
    have h0 : 0 ≤ 4 * H.CK * T ^ (1 / 4 : ℝ) := mul_nonneg h4c (Real.rpow_nonneg hT0 _)
    refine ContinuousLinearMap.opNorm_le_bound₂ _ h0 (fun f g => ?_)
    rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg h0 (norm_nonneg _)) (norm_nonneg _))]
    intro t
    rw [hB]
    have hb := (PieceOperatorInternal.varConst_piece h1 H f g 0 T hT0).2.1 t t.2
      (by simpa using t.2.2.trans hT1)
    rw [sub_zero] at hb
    have hr := Real.rpow_le_rpow t.2.1 t.2.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr h4c) (norm_nonneg f)) (norm_nonneg g))
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg x)]
    intro t
    rw [hF]
    exact PieceOperatorInternal.norm_G_apply_le H t t.2.1 x

end Breakdown

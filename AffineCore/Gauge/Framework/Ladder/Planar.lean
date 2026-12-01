/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.Basic
public import AffineCore.Framework.ODE.Mat2Bridge
import BoussinesqBlowup.Layer.Propagator

/-!
# Ladders for plane-valued functions

Ladder membership for real functions times a fixed vector of length at most one, the matrix units
`E01`, `E10` and the norms of outer products and of the rotation generator, and the amplitude matrix
`ampGen u v` of two members as a member with the concatenated ladder (`LadderMem.ampGen`).
-/

public section

open Set
open scoped ContDiff

noncomputable section

namespace AffineCore

open LadderAux BoussinesqBlowup

namespace LadderMem

/-- A real member times a vector of length at most one is a member with the same constants and
ladder. -/
theorem smul_const {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {S : ℝ} {Lam : Ladder} (hf : LadderMem C n a b f S Lam) (v : E) (hv : ‖v‖ ≤ 1) :
    LadderMem C n a b (fun t ↦ f t • v) S Lam where
  lt := hf.lt
  smooth := hf.smooth.smul contDiffOn_const
  wf := hf.wf
  size := fun t ht ↦ by
    rw [norm_smul]
    calc ‖f t‖ * ‖v‖ ≤ S * 1 := mul_le_mul (hf.size t ht) hv (norm_nonneg _) hf.size_nonneg
      _ = S := mul_one _
  deriv_le := by
    intro k hk hkn t ht
    rw [iteratedDerivWithin_smul_const ht hf.uniqueDiffOn
        (hf.contDiffWithinAt_nat k ht) v, norm_smul]
    calc ‖iteratedDerivWithin k f (Icc a b) t‖ * ‖v‖ ≤ C k * Lam.L k * 1 :=
          mul_le_mul (hf.deriv_le k hk hkn t ht) hv (norm_nonneg _)
            (mul_nonneg (C.nonneg k) (hf.wf.L_nonneg k))
      _ = C k * Lam.L k := mul_one _

end LadderMem

namespace Planar

/-- The matrix unit with a one in the top right corner. -/
def E01 : R2 →L[ℝ] R2 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0)

/-- The matrix unit with a one in the bottom left corner. -/
def E10 : R2 →L[ℝ] R2 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1)

/-- `ampGen u v = u E01 + v E10`. -/
private theorem ampGen_eq (u v : ℝ) : Layer.ampGen u v = u • E01 + v • E10 := by
  unfold Layer.ampGen E01 E10
  congr 1 <;> (ext x i; simp [ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm])

/-- `‖E01‖ ≤ 1`. -/
private theorem norm_E01_le : ‖E01‖ ≤ 1 := by
  have : E01 = Layer.ampGen 1 0 := by rw [ampGen_eq]; ext x; simp
  rw [this, Layer.ampGen_opNorm]; simp

/-- `‖E10‖ ≤ 1`. -/
private theorem norm_E10_le : ‖E10‖ ≤ 1 := by
  have : E10 = Layer.ampGen 0 1 := by rw [ampGen_eq]; ext x; simp
  rw [this, Layer.ampGen_opNorm]; simp

/-- `‖u ⊗ v‖ = ‖u‖ ‖v‖`. -/
theorem norm_outer (u v : R2) : ‖Mat2.outer u v‖ = ‖u‖ * ‖v‖ :=
  InnerProductSpace.norm_rankOne (𝕜 := ℝ) u v

/-- `‖rotGen‖ = 1`. -/
theorem norm_rotGen : ‖Mat2.rotGen‖ = 1 := by
  rw [Mat2.rotGen, Mat2.ofEntries_antidiag, Layer.ampGen_opNorm]
  simp

end Planar

namespace LadderMem

/-- The amplitude matrix of two members is a member, with the maxed constants, the larger size and
the concatenated ladder. -/
theorem ampGen {C C' : CSeq} {n : ℕ} {a b : ℝ} {u v : ℝ → ℝ} {Su Sv : ℝ} {Lu Lv : Ladder}
    (hu : LadderMem C n a b u Su Lu) (hv : LadderMem C' n a b v Sv Lv) :
    LadderMem (C.max C') n a b (fun t ↦ Layer.ampGen (u t) (v t)) (Max.max Su Sv) (Lu ++ Lv) := by
  have h := (hu.smul_const Planar.E01 Planar.norm_E01_le).add
      (hv.smul_const Planar.E10 Planar.norm_E10_le)
  have h' : LadderMem (C.max C') n a b (fun t ↦ Layer.ampGen (u t) (v t)) (Su + Sv) (Lu ++ Lv) :=
    h.congr fun t _ ↦ Planar.ampGen_eq (u t) (v t)
  refine h'.resize fun t ht ↦ ?_
  rw [Layer.ampGen_opNorm]
  exact max_le_max (hu.size_abs ht) (hv.size_abs ht)

end LadderMem

end AffineCore

end

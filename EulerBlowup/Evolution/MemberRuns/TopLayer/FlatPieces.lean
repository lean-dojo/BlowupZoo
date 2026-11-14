/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.LinearComp
import BoussinesqBlowup.Layer.Regularity.RecipeRegDuhamel
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import EulerBlowup.Layer.Recipe.NodeColumn.Skeleton

public import EulerBlowup.Evolution.HistoryDict
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Flatness of the pieces of the top layer

We define `topVec`, the contribution of the top layer `k + 1` to the tower field: its weighted
velocity at the centre, entering the centre and base phase rows. Vanishing presentations stay
vanishing under sums, products, gradients, `omToTrig`, `trigToOm`, the ring velocities and the
passed-on error `Ft` (the `top_layer_flat_ring_s_pot_6_aux_v_*` lemmas). Since the ramp profile is
flat at the entry time (`top_layer_flat_ring_s_pot_6_aux_ramp_flat`), every piece of a raw ring
layer and the raw layer swirl and vorticity are `O((t - tIn)^N)` for every `N`
(`top_layer_flat_ring_s_pot_6_aux_pieceFam_flat`, `top_layer_flat_ring_s_pot_6_aux_layerR_flat`).
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer
open BoussinesqBlowup.Evolution.Tower (PhaseData PhaseBox slowOf svOf)

/-- The contribution of the top layer `k + 1` to the tower field: its weighted velocity at the
centre, entering the centre and base phase rows, with every other row zero. -/
@[expose]
def topVec {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc)
    (cw : ℕ → ℝ → ℝ) (Y : ℝ → E F) (υ : ℝ → ℝ) (t : ℝ) : E F :=
  let τ : R2 := cw (F.k + 1) t • (fieldOf F Kop Pr κc ops Y υ (F.k + 1)).v t
    (xcOf F Y t - nodeN F Y (F.k + 1) t)
  ((0 : ℝ), (0 : ℝ), inner ℝ (frameE2 (ψOf F Y t)) τ, τ, (0 : Fin (F.k + 2) → R2),
    fun i ↦ ((0 : Analysis.Poly (F.P (i.val + 1)).M), (0 : R2 →L[ℝ] R2), (0 : R2 →L[ℝ] R2)))

/-- Multiplying a vanishing presentation by a function gives a vanishing presentation. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_smulFun (a : ℝ → R2 → ℝ) {P : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0) :
    ∀ l s t x, (Analysis.Pres.smulFun a P).g l s t x = 0 := by
  intro l s t x; simp [Analysis.Pres.smulFun, hP]

/-- The sum of two vanishing presentations vanishes. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_add {P Q : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0)
    (hQ : ∀ l s t x, Q.g l s t x = 0) :
    ∀ l s t x, (Analysis.Pres.add P Q).g l s t x = 0 := by
  intro l s t x; simp [Analysis.Pres.add, Analysis.Pres.coef, hP, hQ]

/-- The negative of a vanishing presentation vanishes. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_neg {P : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0) :
    ∀ l s t x, (Analysis.Pres.neg P).g l s t x = 0 := by
  intro l s t x; simp [Analysis.Pres.neg, hP]

/-- The oscillating part of a vanishing presentation vanishes. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_Ppos {P : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0) :
    ∀ l s t x, (Analysis.Pres.Ppos P).g l s t x = 0 := by
  intro l s t x; simp [Analysis.Pres.Ppos, hP]

/-- A product with a vanishing left factor vanishes. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_mulL {P : Analysis.Pres} (Q : Analysis.Pres)
    (hP : ∀ l s t x, P.g l s t x = 0) :
    ∀ l s t x, (Analysis.Pres.mul P Q).g l s t x = 0 := by
  intro l s t x; simp [Analysis.Pres.mul, hP]

/-- The coefficients of a vanishing presentation are the zero function. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_fun {P : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0)
    (l : ℕ) (s : Fin 2) (t : ℝ) :
    P.g l s t = fun _ ↦ 0 := funext (hP l s t)

/-- Differentiating the coefficients of a vanishing presentation gives a vanishing presentation. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_presGradCoeff (i : Fin 2) {P : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0) :
    ∀ l s t x, (Layer.presGradCoeff i P).g l s t x = 0 := by
  intro l s t x
  simp [Layer.presGradCoeff, top_layer_flat_ring_s_pot_6_aux_v_fun hP,
      Layer.srcBound_of_rows_ring_s_unq_1_aux_pdZero]

/-- The gradient presentation of a vanishing presentation vanishes. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_presGrad (X : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2)
    {P : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0) : ∀ l s t x, (Layer.presGrad X N i P).g l s t x = 0 := by
  intro l s t x
  simp [Layer.presGrad, top_layer_flat_ring_s_pot_6_aux_v_fun hP,
      Layer.srcBound_of_rows_ring_s_unq_1_aux_pdZero, hP]

/-- `omToTrig` keeps vanishing presentations vanishing. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_omToTrig {P : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0) :
    ∀ l s t x, (Layer.omToTrig P).g l s t x = 0 := by
  intro l s t x; simp [Layer.omToTrig, hP]

/-- `trigToOm` keeps vanishing presentations vanishing. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_trigToOm {P : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0) :
    ∀ l s t x, (Layer.trigToOm P).g l s t x = 0 := by
  intro l s t x; simp [Layer.trigToOm, hP]

/-- The frozen velocity of a vanishing vorticity presentation vanishes. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_uFrPres (ξ : ℝ → R2) {P : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0) (m : Fin 2) :
    ∀ l s t x, (Layer.uFrPres ξ P m).g l s t x = 0 := by
  intro l s t x; simp [Layer.uFrPres, hP,
      BoussinesqBlowup.Evolution.reg_uFrPres_pkg_aux_requad_zero]

/-- The ring packet velocities of a zero coefficient vanish. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_vS (rg : RingGeom) (xc : R2) (N : ℝ)
    (l : ℕ) (X : R2 → ℝ)
    (K : ℕ) (x : R2) :
    Layer.vSRing rg xc N l X (fun _ ↦ 0) K x = 0 ∧
    Layer.vCRing rg xc N l X (fun _ ↦ 0) K x = 0 := by
  have hA := Layer.node_column_ring_s_cyl_1_aux_ARing_zero rg xc N (Layer.phiL l X) K
  have hre : (fun y ↦ (Layer.ARing rg xc N (Layer.phiL l X) (fun _ ↦ 0) K y).re) = fun _ ↦ 0 := by
    funext y; rw [hA]; simp
  have him : (fun y ↦ (Layer.ARing rg xc N (Layer.phiL l X) (fun _ ↦ 0) K y).im) = fun _ ↦ 0 := by
    funext y; rw [hA]; simp
  constructor
  · simp only [Layer.vSRing, Layer.vParSRing, Layer.vPerpSRing, him, perpGrad_zero, smul_zero,
      add_zero]
    rw [hA]; simp
  · simp only [Layer.vCRing, Layer.vParCRing, Layer.vPerpCRing, hre, perpGrad_zero, smul_zero,
      neg_zero, add_zero]
    rw [hA]; simp

/-- The ring approximate velocity of a vanishing vorticity presentation vanishes. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_vMpres (rg : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ) (N : ℝ)
    {P : Analysis.Pres} (hP : ∀ l s t x, P.g l s t x = 0) (m : Fin 2) :
    ∀ l s t x, (Layer.vMpres rg xc M X N P m).g l s t x = 0 := by
  intro l s t x
  simp only [Layer.vMpres, top_layer_flat_ring_s_pot_6_aux_v_fun hP]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  obtain ⟨hS, hC⟩ := top_layer_flat_ring_s_pot_6_aux_v_vS rg (xc t) N l (X t) M x
  rw [hS, hC]; simp [BoussinesqBlowup.Evolution.reg_uFrPres_pkg_aux_requad_zero]

/-- The ring approximate velocity minus its frozen part vanishes for a vanishing presentation. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_wMpres (rg : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ) (N : ℝ) (ξ : ℝ → R2)
    {P : Analysis.Pres} (hP : ∀ l s t x, P.g l s t x = 0) (m : Fin 2) :
    ∀ l s t x, (Layer.wMpres rg xc M X N ξ P m).g l s t x = 0 :=
  top_layer_flat_ring_s_pot_6_aux_v_add (top_layer_flat_ring_s_pot_6_aux_v_vMpres rg xc M X N hP m)
    (top_layer_flat_ring_s_pot_6_aux_v_neg (top_layer_flat_ring_s_pot_6_aux_v_uFrPres ξ hP m))

/-- Finite sums of vanishing presentation pairs vanish. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_sum2 (P : ℕ → Layer.Pres2)
    (hP : ∀ i l s t x, (P i).th.g l s t x = 0 ∧ (P i).om.g l s t x = 0) :
    ∀ n, (∀ l s t x, (Layer.Pres2.sum P n).th.g l s t x = 0) ∧
    (∀ l s t x, (Layer.Pres2.sum P n).om.g l s t x = 0) := by
  intro n
  induction n with
  | zero => constructor <;> intro _ _ _ _ <;> simp [Layer.Pres2.sum,
      Layer.Pres2.zero, Analysis.Pres.zero]
  | succ n ih =>
    exact ⟨top_layer_flat_ring_s_pot_6_aux_v_add ih.1 (fun l s t x ↦ (hP n l s t x).1),
      top_layer_flat_ring_s_pot_6_aux_v_add ih.2 (fun l s t x ↦ (hP n l s t x).2)⟩

/-- The partial sums `sumTo` of vanishing pieces vanish. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_sumTo (Z : ℕ → Layer.Pres2)
    (hZ : ∀ i l s t x, (Z i).th.g l s t x = 0 ∧ (Z i).om.g l s t x = 0)
    (n : ℕ) : (∀ l s t x, (sumTo Z n).th.g l s t x = 0) ∧
    (∀ l s t x, (sumTo Z n).om.g l s t x = 0) :=
  top_layer_flat_ring_s_pot_6_aux_v_sum2 (fun i ↦ Z (i + 1)) (fun i ↦ hZ (i + 1)) n

/-- A dot product with a vanishing left factor vanishes. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_dot {U V : Fin 2 → Analysis.Pres}
    (hU : ∀ m l s t x, (U m).g l s t x = 0) :
    ∀ l s t x, (Analysis.Pres.dot U V).g l s t x = 0 :=
  top_layer_flat_ring_s_pot_6_aux_v_add (top_layer_flat_ring_s_pot_6_aux_v_mulL _ (hU 0))
    (top_layer_flat_ring_s_pot_6_aux_v_mulL _ (hU 1))

/-- The passed-on error `Ft` of vanishing pieces vanishes. -/
private theorem top_layer_flat_ring_s_pot_6_aux_v_Ft {g : RingGeom} (B : BgR g) {M : ℕ} (κc : ℝ)
    (D : Evolution.KinData M) (N : ℝ)
    (Z : ℕ → Layer.Pres2) (hZ : ∀ i l s t x, (Z i).th.g l s t x = 0 ∧ (Z i).om.g l s t x = 0)
    (j : ℕ) :
    (∀ l s t x, (Raw.Def46r.Ft B κc D N Z j).th.g l s t x = 0) ∧
    (∀ l s t x, (Raw.Def46r.Ft B κc D N Z j).om.g l s t x = 0) := by
  have hth : ∀ i, ∀ l s t x, (Z i).th.g l s t x = 0 := fun i l s t x ↦ (hZ i l s t x).1
  have hom : ∀ i, ∀ l s t x, (Z i).om.g l s t x = 0 := fun i l s t x ↦ (hZ i l s t x).2
  have hS := fun n ↦ top_layer_flat_ring_s_pot_6_aux_v_sumTo Z hZ n
  have hvM : ∀ (P : Analysis.Pres), (∀ l s t x, P.g l s t x = 0) →
      ∀ m l s t x, (Layer.vMpres g B.xc M D.X N P m).g l s t x = 0 :=
    fun P hP m ↦ top_layer_flat_ring_s_pot_6_aux_v_vMpres g B.xc M D.X N hP m
  have hwM : ∀ (P : Analysis.Pres), (∀ l s t x, P.g l s t x = 0) →
      ∀ m l s t x, (Layer.wMpres g B.xc M D.X N (D.xi N) P m).g l s t x = 0 :=
    fun P hP m ↦ top_layer_flat_ring_s_pot_6_aux_v_wMpres g B.xc M D.X N (D.xi N) hP m
  have huF : ∀ m l s t x, (Layer.uFrPres (D.xi N) (Z j).om m).g l s t x = 0 := fun m ↦
    top_layer_flat_ring_s_pot_6_aux_v_uFrPres (D.xi N) (hom j) m
  have hqG : ∀ l s t x, (Raw.Def46r.quadG B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add (top_layer_flat_ring_s_pot_6_aux_v_dot (hvM _ (hom j)))
      (top_layer_flat_ring_s_pot_6_aux_v_dot (hvM _ (hS (j - 1)).2))
  have hG5 : ∀ l s t x, (Raw.Def46r.FtG_quad B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_Ppos hqG
  have hG3 : ∀ l s t x, (Raw.Def46r.FtG_taylor B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (hvM _ (hom j) 0))
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (hvM _ (hom j) 1))
  have hG4 : ∀ l s t x, (Raw.Def46r.FtG_frozen B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (hwM _ (hom j) 0))
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (hwM _ (hom j) 1))
  have hG1 : ∀ l s t x, (Raw.Def46r.FtG_transport B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _
        (top_layer_flat_ring_s_pot_6_aux_v_presGradCoeff 0 (hth j)))
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _
        (top_layer_flat_ring_s_pot_6_aux_v_presGradCoeff 1 (hth j)))
  have hG : ∀ l s t x, (Raw.Def46r.FtG B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add
        (top_layer_flat_ring_s_pot_6_aux_v_add
          (top_layer_flat_ring_s_pot_6_aux_v_add (hG5) (hG3)) (hG4)) (hG1)
  have hqO : ∀ l s t x, (Raw.Def46r.quadO B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add (top_layer_flat_ring_s_pot_6_aux_v_dot (hvM _ (hom j)))
      (top_layer_flat_ring_s_pot_6_aux_v_dot (hvM _ (hS (j - 1)).2))
  have hO12 : ∀ l s t x, (Raw.Def46r.FtO_quad B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_Ppos hqO
  have hsqO : ∀ l s t x, (Raw.Def46r.stretchQuadO B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_smulFun _
      (top_layer_flat_ring_s_pot_6_aux_v_add
        (top_layer_flat_ring_s_pot_6_aux_v_mulL _ (hvM _ (hom j) 1))
        (top_layer_flat_ring_s_pot_6_aux_v_mulL _ (hvM _ (hS (j - 1)).2 1)))
  have hO13 : ∀ l s t x, (Raw.Def46r.FtO_stretchQuad B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_Ppos hsqO
  have hO3 : ∀ l s t x, (Raw.Def46r.FtO_Hline B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add
      (top_layer_flat_ring_s_pot_6_aux_v_add (top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (huF 0))
        (top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (huF 1)))
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (huF 1))
  have hOab : ∀ l s t x, (Raw.Def46r.FtO_advectBg B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add
      (top_layer_flat_ring_s_pot_6_aux_v_add
        (top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (hvM _ (hom j) 0))
        (top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (hvM _ (hom j) 1)))
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (hvM _ (hom j) 1))
  have hO4 : ∀ l s t x, (Raw.Def46r.FtO_advTaylor B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add hOab (top_layer_flat_ring_s_pot_6_aux_v_neg hO3)
  have hO1 : ∀ l s t x, (Raw.Def46r.FtO_transport B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _
        (top_layer_flat_ring_s_pot_6_aux_v_presGradCoeff 0
          (top_layer_flat_ring_s_pot_6_aux_v_omToTrig (hom j))))
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _
        (top_layer_flat_ring_s_pot_6_aux_v_presGradCoeff 1
          (top_layer_flat_ring_s_pot_6_aux_v_omToTrig (hom j))))
  have hO5 : ∀ l s t x, (Raw.Def46r.FtO_stretchV B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (top_layer_flat_ring_s_pot_6_aux_v_omToTrig (hom j))
  have hO7 : ∀ l s t x, (Raw.Def46r.FtO_torqueJet B κc D N Z j).g l s t x = 0 := by
    intro l s t x; simp [Raw.Def46r.FtO_torqueJet, hth j,
        BoussinesqBlowup.Evolution.reg_uFrPres_pkg_aux_requad_zero]
  have hO8 : ∀ l s t x, (Raw.Def46r.FtO_torqueCurv B κc D N Z j).g l s t x = 0 := by
    intro l s t x; simp [Raw.Def46r.FtO_torqueCurv, hth j,
        BoussinesqBlowup.Evolution.reg_uFrPres_pkg_aux_requad_zero]
  have hO9 : ∀ l s t x, (Raw.Def46r.FtO_torqueEnv B κc D N Z j).g l s t x = 0 := by
    intro l s t x
    simp [Raw.Def46r.FtO_torqueEnv, top_layer_flat_ring_s_pot_6_aux_v_fun (hth j),
        Layer.srcBound_of_rows_ring_s_unq_1_aux_pdZero,
      BoussinesqBlowup.Evolution.reg_uFrPres_pkg_aux_requad_zero]
  have hO10 : ∀ l s t x, (Raw.Def46r.FtO_gzNodal B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (hth j)
  have hO11 : ∀ l s t x, (Raw.Def46r.FtO_gzTaylor B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_smulFun _ (hth j)
  have hO14 : ∀ l s t x, (Raw.Def46r.FtO_bilinear B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_Ppos
      (top_layer_flat_ring_s_pot_6_aux_v_smulFun _
        (top_layer_flat_ring_s_pot_6_aux_v_presGrad D.X N 0
          (top_layer_flat_ring_s_pot_6_aux_v_mulL _ (hth j))))
  have hO : ∀ l s t x, (Raw.Def46r.FtOTrig B κc D N Z j).g l s t x = 0 :=
    top_layer_flat_ring_s_pot_6_aux_v_add
      (top_layer_flat_ring_s_pot_6_aux_v_add
        (top_layer_flat_ring_s_pot_6_aux_v_add
          (top_layer_flat_ring_s_pot_6_aux_v_add
            (top_layer_flat_ring_s_pot_6_aux_v_add
              (top_layer_flat_ring_s_pot_6_aux_v_add
                (top_layer_flat_ring_s_pot_6_aux_v_add
                  (top_layer_flat_ring_s_pot_6_aux_v_add
                    (top_layer_flat_ring_s_pot_6_aux_v_add
                      (top_layer_flat_ring_s_pot_6_aux_v_add
                        (top_layer_flat_ring_s_pot_6_aux_v_add (hO12) (hO13)) (hO3)) (hO4)) (hO1))
                  (hO5)) (hO7)) (hO8)) (hO9)) (hO10)) (hO11)) (hO14)
  exact ⟨hG, top_layer_flat_ring_s_pot_6_aux_v_trigToOm hO⟩

/-- The ramp profile `w_b` is flat at 0: `|w_b(u)| ≤ C u^N` for `u ≥ 0`, for every `N`. -/
private theorem top_layer_flat_ring_s_pot_6_aux_ramp_flat (Pr : Layer.Profiles) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → |Pr.wb u| ≤ C * u ^ N := by
  have hw := Pr.hw
  set w := Pr.wb
  have hD0 : ∀ k : ℕ, iteratedDeriv k w 0 = 0 := by
    intro k
    have hcont : Continuous (iteratedDeriv k w) :=
      hw.smooth.continuous_iteratedDeriv k (by exact_mod_cast le_top)
    have hneg : ∀ x : ℝ, x < 0 → iteratedDeriv k w x = 0 := by
      intro x hx
      have hev : w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun y hy ↦ hw.zero y (le_of_lt hy)
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
      simp
    have hlim : Filter.Tendsto (iteratedDeriv k w) (𝓝[<] 0) (𝓝 (iteratedDeriv k w 0)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim0 : Filter.Tendsto (iteratedDeriv k w) (𝓝[<] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hneg x hx).symm)
    exact tendsto_nhds_unique hlim hlim0
  have hcd : ContDiffOn ℝ (N + 1) w (Icc 0 1) :=
    (hw.smooth.of_le (by exact_mod_cast le_top)).contDiffOn
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (hcd.continuousOn_iteratedDerivWithin le_rfl hU)
  have hC₁0 : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0 ⟨le_rfl, zero_le_one⟩)
  have htay : ∀ x ∈ Icc (0 : ℝ) 1, taylorWithinEval w N (Icc 0 1) 0 x = 0 := by
    intro x _
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : iteratedDerivWithin k w (Icc 0 1) 0 = iteratedDeriv k w 0 :=
      iteratedDerivWithin_eq_iteratedDeriv hU
        (hw.smooth.contDiffAt.of_le (by exact_mod_cast le_top)) ⟨le_rfl, zero_le_one⟩
    rw [hk, hD0 k, smul_zero]
  have hbd : ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ C₁ * x ^ (N + 1) / N.factorial := by
    intro x hx
    have h := taylor_mean_remainder_bound (zero_le_one : (0 : ℝ) ≤ 1) hcd hx (fun y hy ↦ hC₁ y hy)
    rw [htay x hx, sub_zero] at h
    simpa [Real.norm_eq_abs] using h
  refine ⟨max 1 (C₁ / N.factorial), le_max_of_le_left zero_le_one, fun u hu ↦ ?_⟩
  have hN : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  rcases le_or_gt u 1 with h1 | h1
  · have h := hbd u ⟨hu, h1⟩
    have hp : u ^ (N + 1) ≤ u ^ N := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hu _) h1
    calc |w u| ≤ C₁ * u ^ (N + 1) / N.factorial := h
      _ ≤ C₁ / N.factorial * u ^ N := by
          rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hp (div_nonneg hC₁0 hN.le)
      _ ≤ max 1 (C₁ / N.factorial) * u ^ N :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hu _)
  · rw [hw.one u h1.le, abs_one]
    have hp : (1 : ℝ) ≤ u ^ N := one_le_pow₀ h1.le
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ max 1 (C₁ / N.factorial) * u ^ N :=
        mul_le_mul (le_max_left _ _) hp zero_le_one (le_trans zero_le_one (le_max_left _ _))

/-- The ramp of a layer is at most `C |Nprev|^N (t - tIn)^N` after its entry time. -/
private theorem top_layer_flat_ring_s_pot_6_aux_ramp_le (Pr : Layer.Profiles) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B : Layer.Background) (Nprev : ℝ) (t : ℝ), ∀ s ∈ Icc B.tIn t,
      |BoussinesqBlowup.Layer.ramp Pr B Nprev s| ≤ C * |Nprev| ^ N * (t - B.tIn) ^ N := by
  obtain ⟨C, hC, h⟩ := top_layer_flat_ring_s_pot_6_aux_ramp_flat Pr N
  refine ⟨C, hC, fun B Nprev t s hs ↦ ?_⟩
  have hst : 0 ≤ s - B.tIn := by linarith [hs.1]
  have hrhs : 0 ≤ C * |Nprev| ^ N * (t - B.tIn) ^ N :=
    mul_nonneg (mul_nonneg hC (pow_nonneg (abs_nonneg _) _))
      (pow_nonneg (by linarith [hs.1, hs.2]) _)
  unfold BoussinesqBlowup.Layer.ramp
  rcases le_or_gt 0 Nprev with hN | hN
  · have hu : 0 ≤ Nprev * (s - B.tIn) := mul_nonneg hN hst
    refine (h _ hu).trans ?_
    rw [mul_pow, abs_of_nonneg hN, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hst (by linarith [hs.2]) N) (pow_nonneg hN _)) hC
  · have hu : Nprev * (s - B.tIn) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hN.le hst
    rw [Pr.hw.zero _ hu, abs_zero]
    exact hrhs

/-- The `C^n` norms of the coefficients of the main piece are `O((t - tIn)^N)` for every `N`. -/
private theorem top_layer_flat_ring_s_pot_6_aux_mainPiece_flat (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κ Nprev T R γ c r₀ : ℝ) (n N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Layer.Background) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      Evolution.RegData Pr p κ B D τ R γ c r₀ → ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn τ,
      Analysis.cnorm n ((BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).th.g l q t) ≤
        ENNReal.ofReal (C * (t - B.tIn) ^ N) ∧
      Analysis.cnorm n ((BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).om.g l q t) ≤
        ENNReal.ofReal (C * (t - B.tIn) ^ N) := by
  obtain ⟨C₁, hC₁, hcomp⟩ := Evolution.cnorm_compLinear_le n
  obtain ⟨Cs, hCs0, hsize⟩ := Evolution.reg_seedMode_size Pr p n
  obtain ⟨Cw, hCw0, hramp⟩ := top_layer_flat_ring_s_pot_6_aux_ramp_le Pr N
  set W : ℝ := |p.N| * Real.sqrt |κ| with hW
  have hW0 : 0 ≤ W := by positivity
  set K : ℝ := C₁ * (1 + |γ|) ^ n * Cs with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨|R| * (1 + W) * K * (Cw * |Nprev| ^ N), by positivity, ?_⟩
  intro B D τ _ h l q t ht
  set I := Icc B.tIn τ
  have htin : B.tIn ∈ I := ⟨le_rfl, h.tIn_le⟩
  obtain ⟨hsθ, -⟩ := Evolution.reg_seedMode_pkg Pr p I
  have hR0 : 0 ≤ R := h.R_nonneg
  have hRabs : |R| = R := abs_of_nonneg hR0
  have hγ0 : (0 : ℝ) ≤ γ := zero_le_one.trans h.γ_one
  have hγabs : |γ| = γ := abs_of_nonneg hγ0
  have hν : |B.nu κ p.N| ≤ W := by
    rw [hW]
    unfold Layer.Background.nu
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((div_le_self h.κ_pos.le h.Aflat).trans (le_abs_self κ))) (abs_nonneg _)
  set ρ : ℝ := Cw * |Nprev| ^ N * (t - B.tIn) ^ N with hρ
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]; exact mul_nonneg (mul_nonneg hCw0 (pow_nonneg (abs_nonneg _) _))
        (pow_nonneg (by linarith [ht.1]) _)
  have hr : |BoussinesqBlowup.Layer.ramp Pr B Nprev t| ≤ ρ := hramp B Nprev t t ⟨ht.1, le_rfl⟩
  have hGΦ : Analysis.cnorm n (fun x ↦
      (BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn (D.Phi B.tIn t x)) ≤
      ENNReal.ofReal K := by
    obtain ⟨hGs, hGb⟩ := BoussinesqBlowup.Evolution.reg_solOp_size_aux_coef hsθ
        (hsize I).1 hCs0 l q htin
    refine (hcomp _ hGs (D.Phi B.tIn t) Cs hCs0 hGb).trans (ENNReal.ofReal_le_ofReal ?_)
    have hA : ‖D.Phi B.tIn t‖ ≤ γ := h.Phi_bd B.tIn htin t ht
    rw [hK, hγabs]
    gcongr
  have hfinal : ∀ (a : ℝ), |a| ≤ R * (1 + W) * ρ →
      Analysis.cnorm n (fun x ↦
        a * (BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn (D.Phi B.tIn t x)) ≤
        ENNReal.ofReal (|R| * (1 + W) * K * (Cw * |Nprev| ^ N) * (t - B.tIn) ^ N) := by
    intro a ha
    refine (BoussinesqBlowup.Layer.cnorm_const_mul_le_of_le hK0 hGΦ a).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hRabs]
    calc |a| * K ≤ (R * (1 + W) * ρ) * K := mul_le_mul_of_nonneg_right ha hK0
      _ = R * (1 + W) * K * (Cw * |Nprev| ^ N) * (t - B.tIn) ^ N := by rw [hρ]; ring
  constructor
  · have e1 : (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).th.g l q t = fun x ↦
        (BoussinesqBlowup.Layer.ramp Pr B Nprev t * D.Rhat t B.tIn (e 0) 0) *
          (BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn
          (D.Phi B.tIn t x) := by
      rw [(Evolution.reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).1]
      funext x
      rw [(Evolution.reg_mainPiece_size_aux_seed Pr p l q B.tIn).1]
      ring
    rw [e1]
    refine hfinal _ ?_
    have h00 : |D.Rhat t B.tIn (e 0) 0| ≤ R :=
      (Evolution.cnorm_compLinear_le_aux_entry (D.Rhat t B.tIn) 0 0).trans
        (h.Rhat_bd t ht B.tIn htin)
    rw [abs_mul]
    calc |BoussinesqBlowup.Layer.ramp Pr B Nprev t| * |D.Rhat t B.tIn (e 0) 0| ≤
          ρ * R := mul_le_mul hr h00 (abs_nonneg _) hρ0
      _ ≤ R * (1 + W) * ρ := by nlinarith [mul_nonneg (mul_nonneg hR0 hW0) hρ0]
  · have e2 : (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).om.g l q t = fun x ↦
        (BoussinesqBlowup.Layer.ramp Pr B Nprev t * (B.nu κ p.N * l) * D.Rhat t B.tIn (e 0) 1) *
          (BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn (D.Phi B.tIn t x) := by
      rw [(Evolution.reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).2]
      funext x
      rw [(Evolution.reg_mainPiece_size_aux_seed Pr p l q B.tIn).1]
      ring
    rw [e2]
    by_cases hl : l = 1
    · subst hl
      refine hfinal _ ?_
      have h01 : |D.Rhat t B.tIn (e 0) 1| ≤ R :=
        (Evolution.cnorm_compLinear_le_aux_entry (D.Rhat t B.tIn) 0 1).trans
          (h.Rhat_bd t ht B.tIn htin)
      rw [abs_mul, abs_mul, Nat.cast_one, mul_one]
      calc |BoussinesqBlowup.Layer.ramp Pr B Nprev t| * |B.nu κ p.N| * |D.Rhat t B.tIn (e 0) 1| ≤
            ρ * W * R :=
            mul_le_mul (mul_le_mul hr hν (abs_nonneg _) hρ0) h01 (abs_nonneg _) (mul_nonneg hρ0 hW0)
        _ ≤ R * (1 + W) * ρ := by nlinarith [mul_nonneg hR0 hρ0]
    · rw [(Evolution.reg_mainPiece_size_aux_seed Pr p l q B.tIn).2 hl]
      refine Analysis.cnorm_le_of_forall_le (fun w _ x ↦ ?_)
      have e0 : (fun x : R2 ↦ BoussinesqBlowup.Layer.ramp Pr B Nprev t * (B.nu κ p.N * ↑l) *
          D.Rhat t B.tIn (e 0) 1 *
          (fun _ : R2 ↦ (0 : ℝ)) x) = fun _ ↦ 0 := by funext y; simp
      rw [e0, Analysis.iterPartial_zero w]
      simp only [abs_zero]
      exact mul_nonneg (by positivity) (pow_nonneg (by linarith [ht.1]) _)

/-- Multiplying a presentation by the zero time function gives a vanishing presentation. -/
private theorem top_layer_flat_ring_s_pot_6_aux_twin_g (P : Layer.Pres2) :
    (∀ l s t x, (Layer.Pres2.smulTime (fun _ ↦ (0 : ℝ)) P).th.g l s t x = 0) ∧
    (∀ l s t x, (Layer.Pres2.smulTime (fun _ ↦ (0 : ℝ)) P).om.g l s t x = 0) := by
  constructor <;> intro l s t x <;> simp [Layer.Pres2.smulTime, Analysis.Pres.smulFun]

/-- A vanishing presentation has size 0. -/
private theorem top_layer_flat_ring_s_pot_6_aux_size_of_vanish {I : Set ℝ} {n : ℕ}
    {P : Analysis.Pres}
    (hP : ∀ l s t x, P.g l s t x = 0) :
    Evolution.PresSize I n 0 P := by
  intro l q s _
  rw [top_layer_flat_ring_s_pot_6_aux_v_fun hP, Analysis.cnorm_zero]
  simp

/-- The zero twin of a packaged family is packaged on the same set with the same supports. -/
private theorem zeroTwin_levelsPkg {I : Set ℝ} {K : ℝ → Set R2} {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg I K Z j) :
    Evolution.LevelsPkg I K (fun i ↦ Layer.Pres2.smulTime (fun _ ↦ (0 : ℝ)) (Z i)) j :=
  ⟨fun i hi ↦ (Evolution.reg_smulTime_pkg continuousOn_const (hZ.th i hi) (hZ.om i hi)).1,
   fun i hi ↦ (Evolution.reg_smulTime_pkg continuousOn_const (hZ.th i hi) (hZ.om i hi)).2⟩

/-- The zero twin of a family has every size `β ≥ 0`. -/
private theorem zeroTwin_levelsSize {I : Set ℝ} {n : ℕ} {β : ℝ} (Z : ℕ → Layer.Pres2) (j : ℕ)
    (hβ : 0 ≤ β) :
    Evolution.LevelsSize I n β (fun i ↦ Layer.Pres2.smulTime (fun _ ↦ (0 : ℝ)) (Z i)) j :=
  ⟨fun i _ ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le
      (top_layer_flat_ring_s_pot_6_aux_size_of_vanish
        (top_layer_flat_ring_s_pot_6_aux_twin_g (Z i)).1) hβ,
   fun i _ ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le
      (top_layer_flat_ring_s_pot_6_aux_size_of_vanish
        (top_layer_flat_ring_s_pot_6_aux_twin_g (Z i)).2) hβ⟩

/-- A presentation of size `βd` differs from its zero twin by `βd`. -/
private theorem top_layer_flat_ring_s_pot_6_aux_diff_twin {I : Set ℝ} {n : ℕ} {βd : ℝ}
    {P : Analysis.Pres}
    (h : Evolution.PresSize I n βd P) :
    Evolution.PresDiff I n βd P (Analysis.Pres.smulFun (fun _ _ ↦ (0 : ℝ)) P) := by
  refine ⟨rfl, fun l q s hs ↦ ?_⟩
  have e : (fun x ↦ P.g l q s x - (Analysis.Pres.smulFun (fun _ _ ↦ (0 : ℝ)) P).g l q s x) =
      P.g l q s := by
    funext x; simp [Analysis.Pres.smulFun]
  rw [e]; exact h l q s hs

/-- A presentation within `b` of a presentation of size 0 has size `b`. -/
private theorem top_layer_flat_ring_s_pot_6_aux_size_of_diff_zero {I : Set ℝ} {n : ℕ} {b : ℝ}
    {P Q : Analysis.Pres}
    (hd : Evolution.PresDiff I n b P Q) (hQ : Evolution.PresSize I n 0 Q) :
      Evolution.PresSize I n b P := by
  intro l q s hs
  have hz : Q.g l q s = fun _ ↦ (0 : ℝ) :=
    reg_nextPieceR_vlip_s_pot_7_aux_eqOfCnorm (n := n) (by simpa using hQ l q s hs)
  have h2 := hd.2 l q s hs
  rw [hz] at h2
  simpa using h2

/-- Ring data are 0-close to themselves. -/
private theorem top_layer_flat_ring_s_pot_6_aux_closeReflR {M : ℕ} {g : RingGeom} (B : BgR g)
    (D : Evolution.KinData M) (τ : ℝ) :
    DataCloseR B B D D τ 0 :=
  { planar := reg_nextPieceR_vlip_s_pot_7_aux_closeRefl B.toBackground D τ
    xc := fun t _ ↦ by simp
    xcdot := fun t _ ↦ by simp
    jTh_hi := fun s _ a b _ ↦ by simp }

/-- The next Duhamel piece built from zero pieces has size 0. -/
private theorem top_layer_flat_ring_s_pot_6_aux_nextPiece_twin (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) (κc T R γ c r₀ : ℝ) (n : ℕ)
    (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ) (hT : τ - B.tIn ≤ T)
    (h : RegDataR Pr p κc B D τ R γ c r₀)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ)
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresSize (Icc B.tIn τ) n 0 (Raw.Def46r.nextPiece B κc D N (fun i ↦
      Layer.Pres2.smulTime (fun _ ↦ (0 : ℝ)) (Z i)) j).th ∧
    Evolution.PresSize (Icc B.tIn τ) n 0 (Raw.Def46r.nextPiece B κc D N (fun i ↦
      Layer.Pres2.smulTime (fun _ ↦ (0 : ℝ)) (Z i)) j).om := by
  set Zr : ℕ → Layer.Pres2 := fun i ↦ Layer.Pres2.smulTime (fun _ ↦ (0 : ℝ)) (Z i)
  have hZrg : ∀ i l s t x, (Zr i).th.g l s t x = 0 ∧ (Zr i).om.g l s t x = 0 := fun i l s t x ↦
    ⟨(top_layer_flat_ring_s_pot_6_aux_twin_g (Z i)).1 l s t x,
      (top_layer_flat_ring_s_pot_6_aux_twin_g (Z i)).2 l s t x⟩
  have hZrpkg : Evolution.LevelsPkg (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D) Zr j :=
    zeroTwin_levelsPkg hZ
  obtain ⟨hFth, hFom⟩ := top_layer_flat_ring_s_pot_6_aux_v_Ft B κc D N Zr hZrg j
  set H : Layer.Pres2 := Layer.Pres2.neg (Raw.Def46r.Ft B κc D N Zr j)
  have hHpkg := reg_Ft_pkg h N hZrpkg
  have hHs : Evolution.PresSize (Icc B.tIn τ) n 0 H.th ∧
      Evolution.PresSize (Icc B.tIn τ) n 0 H.om :=
    ⟨top_layer_flat_ring_s_pot_6_aux_size_of_vanish (top_layer_flat_ring_s_pot_6_aux_v_neg hFth),
     top_layer_flat_ring_s_pot_6_aux_size_of_vanish (top_layer_flat_ring_s_pot_6_aux_v_neg hFom)⟩
  constructor
  · intro l q s hs
    obtain ⟨Cd, -, hd⟩ := Evolution.reg_duhamel_size Pr p κc N T R γ c r₀ l n
    have :=
      (hd B.toBackground D τ hT h.planar H 0 le_rfl (Evolution.reg_neg_pkg hHpkg.1)
          (Evolution.reg_neg_pkg hHpkg.2) hHs.1 hHs.2 q s hs).1
    change Analysis.cnorm n ((Evolution.Raw.duhamel B.toBackground κc D N H).th.g l q s) ≤
        ENNReal.ofReal 0
    simpa using this
  · intro l q s hs
    obtain ⟨Cd, -, hd⟩ := Evolution.reg_duhamel_size Pr p κc N T R γ c r₀ l n
    have :=
      (hd B.toBackground D τ hT h.planar H 0 le_rfl (Evolution.reg_neg_pkg hHpkg.1)
          (Evolution.reg_neg_pkg hHpkg.2) hHs.1 hHs.2 q s hs).2
    change Analysis.cnorm n ((Evolution.Raw.duhamel B.toBackground κc D N H).om.g l q s) ≤
        ENNReal.ofReal 0
    simpa using this

/-- Every piece of a raw ring layer has size `O((t - tIn)^N)` after the entry time, for every
`N`. -/
private theorem top_layer_flat_ring_s_pot_6_aux_pieceFam_flat (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (N j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ i : ℕ, i ≤ j → ∀ t ∈ Icc B.tIn τ,
      Evolution.PresSize (Icc B.tIn t) n (C * (t - B.tIn) ^ N)
        (Raw.pieceFam Pr p B κc D Nprev j i).th ∧
      Evolution.PresSize (Icc B.tIn t) n (C * (t - B.tIn) ^ N)
        (Raw.pieceFam Pr p B κc D Nprev j i).om := by
  induction j generalizing n with
  | zero =>
    refine ⟨0, le_rfl, fun B D τ _ _ i _ t _ ↦ ?_⟩
    have h0 :=
      (Evolution.reg_zero (Icc B.tIn t) (Evolution.Raw.seedSupp Pr p B.toBackground D) n
        (0 * (t - B.tIn) ^ N)).2.1
    simp only [Raw.pieceFam]
    exact ⟨h0, h0⟩
  | succ j ih =>
    obtain ⟨Lb, hLb⟩ := reg_pieceFamR_band Pr p j
    obtain ⟨C₀, hC₀, hC₀s⟩ := ih n
    obtain ⟨C₁, hC₁, hC₁s⟩ := ih (n + (2 * p.M + 1))
    obtain ⟨β, hβ, hβs⟩ := reg_pieceFamR_size g Pr p κc Nprev T R γ c r₀ j (n + (2 * p.M + 2))
    obtain ⟨Cm, _, hCms⟩ := top_layer_flat_ring_s_pot_6_aux_mainPiece_flat Pr p κc
        Nprev T R γ c r₀ n N
    obtain ⟨Lc, _, hLcs⟩ := reg_nextPiece_lip g Pr p κc p.N T R γ c r₀ Lb j n β
    refine ⟨max C₀ (max Cm (Lc * C₁)), le_max_of_le_left hC₀, fun B D τ hT h i _ t ht ↦ ?_⟩
    have ht' : t - B.tIn ≤ T := by linarith [ht.2]
    have hsub : Icc B.tIn t ⊆ Icc B.tIn τ := Icc_subset_Icc_right ht.2
    have h_t : RegDataR Pr p κc B D t R γ c r₀ := reg_FtR_vlip_s_pot_7_aux_regMono h ht.1 ht.2
    have hpow : 0 ≤ (t - B.tIn) ^ N := pow_nonneg (by linarith [ht.1]) _
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · exact ⟨BoussinesqBlowup.Evolution.reg_aux_presSize_le (hC₀s B D τ hT h i h1 t ht).1
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow),
        BoussinesqBlowup.Evolution.reg_aux_presSize_le (hC₀s B D τ hT h i h1 t ht).2
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)⟩
    · have hmono : ∀ s ∈ Icc B.tIn t, Cm * (s - B.tIn) ^ N ≤
          max C₀ (max Cm (Lc * C₁)) * (t - B.tIn) ^ N := fun s hs ↦
        mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
          (pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) N)
            (pow_nonneg (by linarith [hs.1]) _)
          (le_trans hC₀ (le_max_left _ _))
      exact ⟨fun l q s hs ↦ ((hCms B.toBackground D τ hT h.planar l q s (hsub hs)).1).trans
          (ENNReal.ofReal_le_ofReal (hmono s hs)),
        fun l q s hs ↦ ((hCms B.toBackground D τ hT h.planar l q s (hsub hs)).2).trans
          (ENNReal.ofReal_le_ofReal (hmono s hs))⟩
    · set Z := Raw.pieceFam Pr p B κc D Nprev j
      set Zr : ℕ → Layer.Pres2 := fun i ↦ Layer.Pres2.smulTime (fun _ ↦ (0 : ℝ)) (Z i)
      have hZpkg : Evolution.LevelsPkg (Icc B.tIn t)
          (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j :=
        reg_pieceFamR_size_s_pot_6_aux_levelsPkg h_t Nprev j j
      have hZrpkg : Evolution.LevelsPkg (Icc B.tIn t)
          (Evolution.Raw.seedSupp Pr p B.toBackground D) Zr j :=
        zeroTwin_levelsPkg hZpkg
      have hband : Evolution.LevelsBand Lb Z j :=
        ⟨fun i _ ↦ (hLb g κc B D Nprev i).1, fun i _ ↦ (hLb g κc B D Nprev i).2⟩
      have hsz1 : Evolution.LevelsSize (Icc B.tIn t) (n + (2 * p.M + 2)) β Z j :=
        ⟨fun i hi ↦ (hβs B D t ht' h_t i hi).1, fun i hi ↦ (hβs B D t ht' h_t i hi).2⟩
      have hsz2 : Evolution.LevelsSize (Icc B.tIn t) (n + (2 * p.M + 2)) β Zr j :=
        zeroTwin_levelsSize Z j hβ
      have hβd0 : 0 ≤ C₁ * (t - B.tIn) ^ N := mul_nonneg hC₁ hpow
      have hdiff : Evolution.LevelsDiff (Icc B.tIn t) (n + (2 * p.M + 1))
          (C₁ * (t - B.tIn) ^ N) Z Zr j :=
        ⟨fun i hi ↦ top_layer_flat_ring_s_pot_6_aux_diff_twin (hC₁s B D τ hT h i hi t ht).1,
         fun i hi ↦ top_layer_flat_ring_s_pot_6_aux_diff_twin (hC₁s B D τ hT h i hi t ht).2⟩
      have hL := hLcs B B D D t ht' rfl rfl h_t h_t 0 le_rfl
          (top_layer_flat_ring_s_pot_6_aux_closeReflR B D t) Z Zr
        (C₁ * (t - B.tIn) ^ N) hβd0 hZpkg hZrpkg hband hsz1 hsz2 hdiff
      have hzero := top_layer_flat_ring_s_pot_6_aux_nextPiece_twin g Pr p κc T R γ c r₀ n B D t ht'
          h_t p.N Z j hZpkg
      have hle : Lc * (C₁ * (t - B.tIn) ^ N + 0) ≤ max C₀ (max Cm (Lc * C₁)) * (t - B.tIn) ^ N := by
        rw [add_zero, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hpow
      exact ⟨BoussinesqBlowup.Evolution.reg_aux_presSize_le
          (top_layer_flat_ring_s_pot_6_aux_size_of_diff_zero hL.1 hzero.1) hle,
        BoussinesqBlowup.Evolution.reg_aux_presSize_le
          (top_layer_flat_ring_s_pot_6_aux_size_of_diff_zero hL.2 hzero.2) hle⟩
    · have h0 := (Evolution.reg_zero (Icc B.tIn t) (Evolution.Raw.seedSupp Pr p B.toBackground D) n
          (max C₀ (max Cm (Lc * C₁)) * (t - B.tIn) ^ N)).2.1
      exact ⟨h0, h0⟩

/-- The `C^n` norms of the raw layer swirl and vorticity pieces are `O((t - tIn)^N)` for every
`N`. -/
theorem top_layer_flat_ring_s_pot_6_aux_layerR_flat (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) (κc Nprev T R γ c r₀ : ℝ) (n N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n (Raw.GamLayer Pr p B κc D Nprev t) ≤ ENNReal.ofReal (C * (t - B.tIn) ^ N) ∧
        Analysis.cnorm n (Raw.omPieces Pr p B κc D Nprev t) ≤
          ENNReal.ofReal (C * (t - B.tIn) ^ N) := by
  choose Cp hCp0 hCp using fun j ↦
      top_layer_flat_ring_s_pot_6_aux_pieceFam_flat g Pr p κc Nprev T R γ c r₀ N j n
  choose Lb hLb using fun j ↦ reg_pieceFamR_band Pr p j
  choose Cr hCr0 hCr using fun j ↦ Evolution.reg_realTh_size Pr p κc p.N T R γ c r₀ (Lb j) n
  choose Co hCo0 hCo using fun j ↦ Evolution.reg_realOm_size Pr p κc p.N T R γ c r₀ (Lb j) n
  refine ⟨∑ j ∈ Finset.range (p.M + 1), (Cr j + Co j) * Cp j,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (add_nonneg (hCr0 j) (hCo0 j)) (hCp0 j), ?_⟩
  intro B D τ hT h t ht
  have ht' : t - B.tIn ≤ T := by linarith [ht.2]
  have h_t : RegDataR Pr p κc B D t R γ c r₀ := reg_FtR_vlip_s_pot_7_aux_regMono h ht.1 ht.2
  have htt : t ∈ Icc B.tIn t := ⟨ht.1, le_rfl⟩
  have hpow : 0 ≤ (t - B.tIn) ^ N := pow_nonneg (by linarith [ht.1]) _
  have hpk := fun j ↦ reg_pieceFamR_pkg h_t Nprev j j
  have hfl := fun j ↦ hCp j B D τ hT h j le_rfl t ht
  have hle1 : ∀ j, Cr j * (Cp j * (t - B.tIn) ^ N) ≤ (Cr j + Co j) * Cp j * (t - B.tIn) ^ N :=
    fun j ↦ by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hCo0 j)) (hCp0 j)) hpow
  have hle2 : ∀ j, Co j * (Cp j * (t - B.tIn) ^ N) ≤ (Cr j + Co j) * Cp j * (t - B.tIn) ^ N :=
    fun j ↦ by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hCr0 j)) (hCp0 j)) hpow
  rw [Finset.sum_mul]
  constructor
  · change Analysis.cnorm n
      (fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t x) ≤ _
    rw [← Analysis.cnormOn_univ]
    refine Evolution.cnormOn_sum_le isOpen_univ _ (fun j ↦
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t)
      (fun j _ ↦ (Evolution.reg_realTh_pkg h_t.planar p.N _ (hpk j).1).1.smooth t htt) _
      (fun j _ ↦ mul_nonneg (mul_nonneg (add_nonneg (hCr0 j) (hCo0 j)) (hCp0 j)) hpow) fun j _ ↦ ?_
    rw [Analysis.cnormOn_univ]
    exact (hCr j B.toBackground D t ht' h_t.planar _ (Cp j * (t - B.tIn) ^ N)
        (mul_nonneg (hCp0 j) hpow)
      (hLb j g κc B D Nprev j).1 (hpk j).1 (hfl j).1 t htt).trans
        (ENNReal.ofReal_le_ofReal (hle1 j))
  · change Analysis.cnorm n
      (fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t x) ≤ _
    rw [← Analysis.cnormOn_univ]
    refine Evolution.cnormOn_sum_le isOpen_univ _ (fun j ↦
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t)
      (fun j _ ↦ (Evolution.reg_realOm_pkg h_t.planar p.N _ (hpk j).2).1.smooth t htt) _
      (fun j _ ↦ mul_nonneg (mul_nonneg (add_nonneg (hCr0 j) (hCo0 j)) (hCp0 j)) hpow) fun j _ ↦ ?_
    rw [Analysis.cnormOn_univ]
    exact (hCo j B.toBackground D t ht' h_t.planar _ (Cp j * (t - B.tIn) ^ N)
        (mul_nonneg (hCp0 j) hpow)
      (hLb j g κc B D Nprev j).2 (hpk j).2 (hfl j).2 t htt).trans
        (ENNReal.ofReal_le_ofReal (hle2 j))

end Evolution
end Ring
end EulerBlowup

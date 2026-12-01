/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit

public import BoussinesqBlowup.Layer.Regularity.RawRecipe
import BoussinesqBlowup.Layer.Regularity.RecipeReg
import Mathlib.Algebra.Order.Archimedean.Real.Hom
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
# The raw layer depends only on the past

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `BgAgree`: Two backgrounds agree up to time `t`: same start time, frame and initial phase, and the
  same temperature, velocity and vorticity on `[tIn, t]`.
* `KinAgree`: Two sets of kinematic data agree on `[tIn, t]`: same phase, and the same flow and
  amplitude propagators for all pairs of times there.
* `raw_piece_congr_aux_add`: The sum of presentations that agree at time `t` agrees at time `t`.
* `raw_piece_congr_aux_neg`: The negation of presentations that agree at time `t` agrees at time
  `t`.
* `raw_piece_congr_aux_smulFun`: Multiplying presentations that agree at time `t` by functions that
  agree at `t` gives presentations that agree at `t`.
* `raw_piece_congr_aux_Ppos`: The oscillating part `Ppos` of presentations that agree at time `t`
  agrees at time `t`.
* `raw_piece_congr_aux_mul`: The product of presentations that agree at time `t` agrees at time `t`.
* `raw_piece_congr_aux_dot`: The dot product of vector presentations that agree at time `t` agrees
  at time `t`.
* `raw_piece_congr_aux_omToTrig`: `omToTrig` preserves agreement at time `t`.
* `raw_piece_congr_aux_trigToOm`: `trigToOm` preserves agreement at time `t`.
* `raw_piece_congr_aux_presGradCoeff`: The gradient of the coefficients preserves agreement at time
  `t`.
* `raw_piece_congr_aux_presGrad`: The gradient presentation `presGrad X N i` preserves agreement at
  time `t` when the phases agree at `t`.
* `raw_piece_congr_aux_uFrPres`: The frozen plane-wave velocity presentation preserves agreement at
  time `t` when the wave vectors agree at `t`.
* `raw_piece_congr_aux_sumTo`: Partial sums of pieces that agree at time `t` agree at time `t`.
* `raw_piece_congr_aux_solOp`: The solution operator from time `s` to `t'` gives the same result on
  two backgrounds and kinematic data with the same propagators between `s` and `t'` and the same
  `ν`.
* `raw_piece_congr_aux_duhamel`: The Duhamel integral at time `t'` agrees for two backgrounds and
  kinematic data when the sources and the propagators agree on `[tIn, t']`.
* `raw_piece_congr_aux_mainPiece`: The main piece at time `t'` agrees for two backgrounds and
  kinematic data with the same start, the same propagators between `tIn` and `t'` and the same `ν`.
* `raw_piece_congr_aux_data`: Agreement of backgrounds and kinematic data up to `t` gives agreement
  of `ν` and of every background quantity that the recipe reads on `[tIn, t]`.
* `steering_invisible_aux_jets`: Jets of the stirring flow.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace BoussinesqBlowup
namespace Evolution

open Layer PDE

/-- Two backgrounds agree up to time `t`: same start time, frame and initial phase, and the same
temperature, velocity and vorticity on `[tIn, t]`. -/
@[expose] def BgAgree (B B' : Background) (t : ℝ) : Prop :=
  B.tIn = B'.tIn ∧ B.frame = B'.frame ∧ B.Xin = B'.Xin ∧
    ∀ s ∈ Icc B.tIn t, B.Th s = B'.Th s ∧ B.U s = B'.U s ∧ B.Om s = B'.Om s

/-- Two sets of kinematic data agree on `[tIn, t]`: same phase, and the same flow and amplitude
propagators for all pairs of times there. -/
@[expose] def KinAgree {M : ℕ} (tIn : ℝ) (D D' : KinData M) (t : ℝ) : Prop :=
  (∀ s ∈ Icc tIn t, D.Xt s = D'.Xt s) ∧
    ∀ s ∈ Icc tIn t, ∀ s' ∈ Icc tIn t, D.Phi s s' = D'.Phi s s' ∧ D.Rhat s s' = D'.Rhat s s'

/-- The sum of presentations that agree at time `t` agrees at time `t`. -/
theorem raw_piece_congr_aux_add {P P' Q Q' : Analysis.Pres} {t : ℝ}
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t)
    (hQ : Q.L = Q'.L ∧ ∀ (l : ℕ) (s : Fin 2), Q.g l s t = Q'.g l s t) :
    (Analysis.Pres.add P Q).L = (Analysis.Pres.add P' Q').L ∧
      ∀ (l : ℕ) (s : Fin 2), (Analysis.Pres.add P Q).g l s t =
        (Analysis.Pres.add P' Q').g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  obtain ⟨hQL, hQg⟩ := hQ
  refine ⟨by simp only [Analysis.Pres.add, hPL, hQL], fun l s ↦ ?_⟩
  funext x
  simp only [Analysis.Pres.add, Analysis.Pres.coef, hPL, hQL, hPg, hQg]

/-- The negation of presentations that agree at time `t` agrees at time `t`. -/
theorem raw_piece_congr_aux_neg {P P' : Analysis.Pres} {t : ℝ}
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (Analysis.Pres.neg P).L = (Analysis.Pres.neg P').L ∧
      ∀ (l : ℕ) (s : Fin 2), (Analysis.Pres.neg P).g l s t = (Analysis.Pres.neg P').g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  refine ⟨by simp only [Analysis.Pres.neg, hPL], fun l s ↦ ?_⟩
  funext x
  simp only [Analysis.Pres.neg, hPg]

/-- Multiplying presentations that agree at time `t` by functions that agree at `t` gives
presentations that agree at `t`. -/
theorem raw_piece_congr_aux_smulFun {P P' : Analysis.Pres} {t : ℝ} {a a' : ℝ → R2 → ℝ}
    (ha : a t = a' t)
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (Analysis.Pres.smulFun a P).L = (Analysis.Pres.smulFun a' P').L ∧
      ∀ (l : ℕ) (s : Fin 2), (Analysis.Pres.smulFun a P).g l s t =
        (Analysis.Pres.smulFun a' P').g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  refine ⟨by simp only [Analysis.Pres.smulFun, hPL], fun l s ↦ ?_⟩
  funext x
  simp only [Analysis.Pres.smulFun, ha, hPg]

/-- The oscillating part `Ppos` of presentations that agree at time `t` agrees at time `t`. -/
theorem raw_piece_congr_aux_Ppos {P P' : Analysis.Pres} {t : ℝ}
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (Analysis.Pres.Ppos P).L = (Analysis.Pres.Ppos P').L ∧
      ∀ (l : ℕ) (s : Fin 2), (Analysis.Pres.Ppos P).g l s t = (Analysis.Pres.Ppos P').g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  refine ⟨by simp only [Analysis.Pres.Ppos, hPL], fun l s ↦ ?_⟩
  funext x
  simp only [Analysis.Pres.Ppos, hPg]

/-- The product of presentations that agree at time `t` agrees at time `t`. -/
theorem raw_piece_congr_aux_mul {P P' Q Q' : Analysis.Pres} {t : ℝ}
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t)
    (hQ : Q.L = Q'.L ∧ ∀ (l : ℕ) (s : Fin 2), Q.g l s t = Q'.g l s t) :
    (Analysis.Pres.mul P Q).L = (Analysis.Pres.mul P' Q').L ∧
      ∀ (l : ℕ) (s : Fin 2), (Analysis.Pres.mul P Q).g l s t =
        (Analysis.Pres.mul P' Q').g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  obtain ⟨hQL, hQg⟩ := hQ
  refine ⟨by simp only [Analysis.Pres.mul, hPL, hQL], fun l s ↦ ?_⟩
  funext x
  simp only [Analysis.Pres.mul, hPL, hQL, hPg, hQg]

/-- The dot product of vector presentations that agree at time `t` agrees at time `t`. -/
theorem raw_piece_congr_aux_dot {U U' V V' : Fin 2 → Analysis.Pres} {t : ℝ}
    (hU : ∀ m : Fin 2, (U m).L = (U' m).L ∧ ∀ (l : ℕ) (s : Fin 2), (U m).g l s t = (U' m).g l s t)
    (hV : ∀ m : Fin 2, (V m).L = (V' m).L ∧ ∀ (l : ℕ) (s : Fin 2), (V m).g l s t = (V' m).g l s t) :
    (Analysis.Pres.dot U V).L = (Analysis.Pres.dot U' V').L ∧
      ∀ (l : ℕ) (s : Fin 2), (Analysis.Pres.dot U V).g l s t = (Analysis.Pres.dot U' V').g l s t :=
  raw_piece_congr_aux_add (raw_piece_congr_aux_mul (hU 0) (hV 0))
    (raw_piece_congr_aux_mul (hU 1) (hV 1))

/-- `omToTrig` preserves agreement at time `t`. -/
theorem raw_piece_congr_aux_omToTrig {P P' : Analysis.Pres} {t : ℝ}
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (omToTrig P).L = (omToTrig P').L ∧ ∀ (l : ℕ) (s : Fin 2), (omToTrig P).g l s t =
      (omToTrig P').g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  refine ⟨by simp only [omToTrig, hPL], fun l s ↦ ?_⟩
  funext x
  simp only [omToTrig, hPg]

/-- `trigToOm` preserves agreement at time `t`. -/
theorem raw_piece_congr_aux_trigToOm {P P' : Analysis.Pres} {t : ℝ}
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (trigToOm P).L = (trigToOm P').L ∧ ∀ (l : ℕ) (s : Fin 2), (trigToOm P).g l s t =
      (trigToOm P').g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  refine ⟨by simp only [trigToOm, hPL], fun l s ↦ ?_⟩
  funext x
  simp only [trigToOm, hPg]

/-- The gradient of the coefficients preserves agreement at time `t`. -/
theorem raw_piece_congr_aux_presGradCoeff {P P' : Analysis.Pres} {t : ℝ} (i : Fin 2)
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (presGradCoeff i P).L = (presGradCoeff i P').L ∧
      ∀ (l : ℕ) (s : Fin 2), (presGradCoeff i P).g l s t = (presGradCoeff i P').g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  refine ⟨by simp only [presGradCoeff, hPL], fun l s ↦ ?_⟩
  funext x
  simp only [presGradCoeff, hPg]

/-- The gradient presentation `presGrad X N i` preserves agreement at time `t` when the phases agree
at `t`. -/
theorem raw_piece_congr_aux_presGrad {P P' : Analysis.Pres} {t : ℝ} {X X' : ℝ → R2 → ℝ}
    (hX : X t = X' t) (N : ℝ)
    (i : Fin 2) (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (presGrad X N i P).L = (presGrad X' N i P').L ∧
      ∀ (l : ℕ) (s : Fin 2), (presGrad X N i P).g l s t = (presGrad X' N i P').g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  refine ⟨by simp only [presGrad, hPL], fun l s ↦ ?_⟩
  funext x
  simp only [presGrad, hPg, hX]

/-- The frozen plane-wave velocity presentation preserves agreement at time `t` when the wave
vectors agree at `t`. -/
theorem raw_piece_congr_aux_uFrPres {P P' : Analysis.Pres} {t : ℝ} {ξ ξ' : ℝ → R2}
    (hξ : ξ t = ξ' t) (m : Fin 2)
    (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (uFrPres ξ P m).L = (uFrPres ξ' P' m).L ∧
      ∀ (l : ℕ) (s : Fin 2), (uFrPres ξ P m).g l s t = (uFrPres ξ' P' m).g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  refine ⟨by simp only [uFrPres, hPL], fun l s ↦ ?_⟩
  funext x
  simp only [uFrPres, hPg, hξ]

/-- Partial sums of pieces that agree at time `t` agree at time `t`. -/
theorem raw_piece_congr_aux_sumTo {Z Z' : ℕ → Pres2} {t : ℝ} :
    ∀ n : ℕ, (∀ i, 1 ≤ i → i ≤ n →
      ((Z i).th.L = (Z' i).th.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).om.g l s t = (Z' i).om.g l s t)) →
    ((Def46.sumTo Z n).th.L = (Def46.sumTo Z' n).th.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Def46.sumTo Z n).th.g l s t = (Def46.sumTo Z' n).th.g l s t) ∧
      ((Def46.sumTo Z n).om.L = (Def46.sumTo Z' n).om.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Def46.sumTo Z n).om.g l s t = (Def46.sumTo Z' n).om.g l s t)
  | 0, _ => ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩
  | n + 1, h => by
    have ih := raw_piece_congr_aux_sumTo n (fun i h1 h2 ↦ h i h1 (Nat.le_succ_of_le h2))
    have hn := h (n + 1) (Nat.succ_pos n) le_rfl
    change ((Analysis.Pres.add (Def46.sumTo Z n).th (Z (n + 1)).th).L =
        (Analysis.Pres.add (Def46.sumTo Z' n).th (Z' (n + 1)).th).L ∧ _) ∧
      ((Analysis.Pres.add (Def46.sumTo Z n).om (Z (n + 1)).om).L =
        (Analysis.Pres.add (Def46.sumTo Z' n).om (Z' (n + 1)).om).L ∧ _)
    exact ⟨raw_piece_congr_aux_add ih.1 hn.1, raw_piece_congr_aux_add ih.2 hn.2⟩

/-- The solution operator from time `s` to `t'` gives the same result on two backgrounds and
kinematic data with the same propagators between `s` and `t'` and the same `ν`. -/
theorem raw_piece_congr_aux_solOp {M : ℕ} {B B' : Background} (κ : ℝ) {D D' : KinData M}
    (N : ℝ) {s t' : ℝ}
    {P P' : Pres2}
    (hP : (P.th.L = P'.th.L ∧ ∀ (l : ℕ) (q : Fin 2), P.th.g l q s = P'.th.g l q s) ∧
      (P.om.L = P'.om.L ∧ ∀ (l : ℕ) (q : Fin 2), P.om.g l q s = P'.om.g l q s))
    (hR : D.Rhat t' s = D'.Rhat t' s) (hΦ : D.Phi s t' = D'.Phi s t') (hν : B.nu κ N = B'.nu κ N) :
    ((Raw.solOp B κ D N s P).th.L = (Raw.solOp B' κ D' N s P').th.L ∧
        ∀ (l : ℕ) (q : Fin 2), (Raw.solOp B κ D N s P).th.g l q t' =
          (Raw.solOp B' κ D' N s P').th.g l q t') ∧
      ((Raw.solOp B κ D N s P).om.L = (Raw.solOp B' κ D' N s P').om.L ∧
        ∀ (l : ℕ) (q : Fin 2), (Raw.solOp B κ D N s P).om.g l q t' =
          (Raw.solOp B' κ D' N s P').om.g l q t') := by
  obtain ⟨⟨hL1, hg1⟩, ⟨hL2, hg2⟩⟩ := hP
  refine ⟨⟨by simp only [Raw.solOp, hL1, hL2], fun l q ↦ ?_⟩,
      ⟨by simp only [Raw.solOp, hL1, hL2], fun l q ↦ ?_⟩⟩
  · funext x
    simp only [Raw.solOp, Raw.solOpPair, KinData.backLabel, Analysis.Pres.coef, hL1, hL2,
        hg1, hg2, hR, hΦ, hν]
  · funext x
    simp only [Raw.solOp, Raw.solOpPair, KinData.backLabel, Analysis.Pres.coef, hL1, hL2,
        hg1, hg2, hR, hΦ, hν]

/-- The Duhamel integral at time `t'` agrees for two backgrounds and kinematic data when the sources
and the propagators agree on `[tIn, t']`. -/
theorem raw_piece_congr_aux_duhamel {M : ℕ} {B B' : Background} (κ : ℝ) {D D' : KinData M}
    (N : ℝ) {t' : ℝ}
    {H H' : Pres2} (htIn : B.tIn = B'.tIn) (ht' : B.tIn ≤ t')
    (hH : ∀ s ∈ Icc B.tIn t',
      (H.th.L = H'.th.L ∧ ∀ (l : ℕ) (q : Fin 2), H.th.g l q s = H'.th.g l q s) ∧
      (H.om.L = H'.om.L ∧ ∀ (l : ℕ) (q : Fin 2), H.om.g l q s = H'.om.g l q s))
    (hR : ∀ s ∈ Icc B.tIn t', D.Rhat t' s = D'.Rhat t' s)
    (hΦ : ∀ s ∈ Icc B.tIn t', D.Phi s t' = D'.Phi s t')
    (hν : B.nu κ N = B'.nu κ N) :
    ((Raw.duhamel B κ D N H).th.L = (Raw.duhamel B' κ D' N H').th.L ∧
        ∀ (l : ℕ) (q : Fin 2), (Raw.duhamel B κ D N H).th.g l q t' =
          (Raw.duhamel B' κ D' N H').th.g l q t') ∧
      ((Raw.duhamel B κ D N H).om.L = (Raw.duhamel B' κ D' N H').om.L ∧
        ∀ (l : ℕ) (q : Fin 2), (Raw.duhamel B κ D N H).om.g l q t' =
          (Raw.duhamel B' κ D' N H').om.g l q t') := by
  have htin : B.tIn ∈ Icc B.tIn t' := ⟨le_rfl, ht'⟩
  obtain ⟨⟨hL1, -⟩, ⟨hL2, -⟩⟩ := hH B.tIn htin
  have key := fun s (hs : s ∈ Icc B.tIn t') ↦
      raw_piece_congr_aux_solOp κ N (hH s hs) (hR s hs) (hΦ s hs) hν
  refine ⟨⟨by simp only [Raw.duhamel, hL1, hL2], fun l q ↦ ?_⟩,
      ⟨by simp only [Raw.duhamel, hL1, hL2], fun l q ↦ ?_⟩⟩
  · funext x
    change ∫ s in B.tIn..t', (Raw.solOp B κ D N s H).th.g l q t' x = ∫ s in B'.tIn..t',
        (Raw.solOp B' κ D' N s H').th.g l q t' x
    rw [← htIn]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht'] at hs
    exact congrFun ((key s hs).1.2 l q) x
  · funext x
    change ∫ s in B.tIn..t', (Raw.solOp B κ D N s H).om.g l q t' x = ∫ s in B'.tIn..t',
        (Raw.solOp B' κ D' N s H').om.g l q t' x
    rw [← htIn]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht'] at hs
    exact congrFun ((key s hs).2.2 l q) x

/-- The main piece at time `t'` agrees for two backgrounds and kinematic data with the same start,
the same propagators between `tIn` and `t'` and the same `ν`. -/
theorem raw_piece_congr_aux_mainPiece (Pr : Profiles) (p : LayerParams) {M : ℕ}
    {B B' : Background} (κ : ℝ)
    {D D' : KinData M} (Nprev : ℝ) {t' : ℝ} (htIn : B.tIn = B'.tIn)
    (hR : D.Rhat t' B.tIn = D'.Rhat t' B.tIn) (hΦ : D.Phi B.tIn t' = D'.Phi B.tIn t')
    (hν : B.nu κ p.N = B'.nu κ p.N) :
    ((Raw.mainPiece Pr p B κ D Nprev).th.L = (Raw.mainPiece Pr p B' κ D' Nprev).th.L ∧
        ∀ (l : ℕ) (q : Fin 2), (Raw.mainPiece Pr p B κ D Nprev).th.g l q t' =
          (Raw.mainPiece Pr p B' κ D' Nprev).th.g l q t') ∧
      ((Raw.mainPiece Pr p B κ D Nprev).om.L = (Raw.mainPiece Pr p B' κ D' Nprev).om.L ∧
        ∀ (l : ℕ) (q : Fin 2), (Raw.mainPiece Pr p B κ D Nprev).om.g l q t' =
          (Raw.mainPiece Pr p B' κ D' Nprev).om.g l q t') := by
  have hramp : ramp Pr B Nprev t' = ramp Pr B' Nprev t' := by simp only [ramp, htIn]
  have hsol := raw_piece_congr_aux_solOp (B := B) (B' := B') κ p.N (s := B.tIn) (t' := t')
      (P := seedMode Pr p)
    (P' := seedMode Pr p) ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩ hR hΦ hν
  refine ⟨⟨rfl, fun l q ↦ ?_⟩, ⟨rfl, fun l q ↦ ?_⟩⟩
  · funext x
    change ramp Pr B Nprev t' * (Raw.solOp B κ D p.N B.tIn (seedMode Pr p)).th.g l q t' x =
      ramp Pr B' Nprev t' * (Raw.solOp B' κ D' p.N B'.tIn (seedMode Pr p)).th.g l q t' x
    rw [hramp, ← htIn, hsol.1.2 l q]
  · funext x
    change ramp Pr B Nprev t' * (Raw.solOp B κ D p.N B.tIn (seedMode Pr p)).om.g l q t' x =
      ramp Pr B' Nprev t' * (Raw.solOp B' κ D' p.N B'.tIn (seedMode Pr p)).om.g l q t' x
    rw [hramp, ← htIn, hsol.2.2 l q]

/-- Agreement of backgrounds and kinematic data up to `t` gives agreement of `ν` and of every
background quantity that the recipe reads on `[tIn, t]`. -/
theorem raw_piece_congr_aux_data {M : ℕ} {B B' : Background} {D D' : KinData M} {t : ℝ}
    (hB : BgAgree B B' t) (hD : KinAgree B.tIn D D' t) (ht : B.tIn ≤ t) (κ N : ℝ) :
    B.nu κ N = B'.nu κ N ∧ ∀ s ∈ Icc B.tIn t,
      D.X s = D'.X s ∧ D.xi N s = D'.xi N s ∧ B.G s = B'.G s ∧ (∀ k : ℕ, B.PMTh k s = B'.PMTh k s) ∧
      (∀ k : ℕ, B.PMU k s = B'.PMU k s) ∧ (∀ k : ℕ, B.PMOm k s = B'.PMOm k s) := by
  obtain ⟨htIn, -, -, hf⟩ := hB
  have hG : ∀ s ∈ Icc B.tIn t, B.G s = B'.G s := fun s hs ↦ by simp only [Background.G, (hf s hs).1]
  refine ⟨?_, fun s hs ↦ ⟨?_, ?_, hG s hs, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · simp only [Background.nu, Background.Aflat, ← htIn, hG B.tIn ⟨le_rfl, ht⟩]
  · funext x; simp only [KinData.X, hD.1 s hs]
  · simp only [KinData.xi, KinData.xiN, Layer.xiN, hD.1 s hs]
  · simp only [Background.PMTh, (hf s hs).1]
  · funext x; simp only [Background.PMU, (hf s hs).2.1]
  · simp only [Background.PMOm, (hf s hs).2.2]

/-- Jets of the stirring flow. `∇^⊥H` and `ΔH` are smooth, equal to `x^⊥` and `2` on the ball of
radius `2`, so at the origin `∇^⊥H` has only first order mixed partials and `ΔH` only its value. -/
theorem steering_invisible_aux_jets (Pr : Profiles) :
    ContDiff ℝ ∞ (perpGrad Pr.H) ∧ ContDiff ℝ ∞ (lap Pr.H) ∧
    (∀ x ∈ ball (0 : R2) 2, perpGrad Pr.H x = perp x ∧ lap Pr.H x = 2) ∧
    (∀ (i : Fin 2) (a b : ℕ), a + b ≠ 1 →
      Analysis.mixedPartial a b (fun x ↦ perpGrad Pr.H x i) 0 = 0) ∧
    (∀ (a b : ℕ), a + b ≠ 0 → Analysis.mixedPartial a b (fun x ↦ lap Pr.H x) 0 = 0) := by
  have hH := Pr.hH.smooth
  have hpds : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i Pr.H) := fun i ↦ contDiff_top_partialDeriv (i := i) hH
  have hpg : ContDiff ℝ ∞ (perpGrad Pr.H) := by
    unfold perpGrad
    exact ((hpds 1).neg.smul contDiff_const).add ((hpds 0).smul contDiff_const)
  have hlap : ContDiff ℝ ∞ (lap Pr.H) := by
    unfold lap
    exact (contDiff_top_partialDeriv (i := 0) (hpds 0)).add
        (contDiff_top_partialDeriv (i := 1) (hpds 1))
  have hHQ : ∀ x ∈ ball (0 : R2) 2, Pr.H =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := fun x hx ↦
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by
      rw [Pr.hH.core y (le_of_lt (mem_ball_zero_iff.mp hy))]; ring
  have hpd : ∀ (i : Fin 2), ∀ x ∈ ball (0 : R2) 2, pd i Pr.H x = x i := by
    intro i x hx
    unfold pd
    rw [(hHQ x hx).fderiv_eq,
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]
    simp [e, EuclideanSpace.inner_single_right]
  have hpd' : ∀ i : Fin 2, EqOn (pd i Pr.H) (fun y : R2 ↦ y i) (ball (0 : R2) 2) :=
    fun i x hx ↦ hpd i x hx
  have hpd2 : ∀ (i j : Fin 2), ∀ x ∈ ball (0 : R2) 2, pd i (pd j Pr.H) x = if j =
      i then 1 else 0 := by
    intro i j x hx
    have h1 : pd i (pd j Pr.H) x = pd i (fun y : R2 ↦ y j) x := by
      change fderiv ℝ (pd j Pr.H) x (e i) = fderiv ℝ (fun y : R2 ↦ y j) x (e i)
      rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) (hpd' j)).fderiv_eq]
    rw [h1]
    exact congrFun (Analysis.partialDeriv_coord i j) x
  have hcore : ∀ x ∈ ball (0 : R2) 2, perpGrad Pr.H x = perp x ∧ lap Pr.H x = 2 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · unfold perpGrad perp; rw [hpd 0 x hx, hpd 1 x hx]
    · unfold lap; rw [hpd2 0 0 x hx, hpd2 1 1 x hx]; norm_num
  have h0 : (0 : R2) ∈ ball (0 : R2) 2 := mem_ball_self (by norm_num)
  refine ⟨hpg, hlap, hcore, fun i a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · have hlin : EqOn (fun x ↦ perpGrad Pr.H x i)
        (fun x ↦ (if i = 0 then (-1 : ℝ) else 1) * Analysis.monom (if i = 0 then 0 else 1)
          (if i = 0 then 1 else 0) x)
        (ball (0 : R2) 2) := by
      intro x hx
      simp only [(hcore x hx).1]
      fin_cases i <;> simp [perp, e, Analysis.monom]
    unfold Analysis.mixedPartial
    rw [iterPartial_congr isOpen_ball hlin _ h0]
    change Analysis.mixedPartial a b _ 0 = 0
    rw [Analysis.mixedPartial_const_mul_monom_zero, ite_eq_right]
    fin_cases i <;> simp <;> omega
  · have hlin : EqOn (fun x ↦ lap Pr.H x) (fun x ↦ (2 : ℝ) * Analysis.monom 0 0 x)
        (ball (0 : R2) 2) := by
      intro x hx
      simp only [(hcore x hx).2, Analysis.monom, pow_zero, mul_one]
    unfold Analysis.mixedPartial
    rw [iterPartial_congr isOpen_ball hlin _ h0]
    change Analysis.mixedPartial a b _ 0 = 0
    rw [Analysis.mixedPartial_const_mul_monom_zero, ite_eq_right]
    omega

end Evolution
end BoussinesqBlowup

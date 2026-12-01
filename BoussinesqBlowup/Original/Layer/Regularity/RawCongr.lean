/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit

public import BoussinesqBlowup.Original.Layer.Regularity.RawRecipe
import BoussinesqBlowup.Original.Layer.Regularity.RecipeReg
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

Two congruence results for the raw layer recipe of `BoussinesqBlowup.Layer.Regularity.RawRecipe`.
`raw_fields_congr` says that the raw layer up to time `t` only depends on the background and the
kinematic data up to `t` (`BgAgree`, `KinAgree`). `steering_invisible` says that adding a stirring
flow `a(s) ∇^⊥H` to the background velocity, with `a(s) ΔH` in the vorticity, changes no piece and
no layer field. Near the origin `∇^⊥H` is the linear field `x ↦ x^⊥` and `ΔH` is constant, while the
passed on error reads the background velocity only beyond its linear part and the vorticity only
through its gradient (`steering_invisible_aux_Ft`).

The `raw_piece_congr_aux_*` lemmas check, operation by operation, that presentations equal at one
time stay equal after each step of the recipe.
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

/-- The approximate velocity presentation `uMpres` preserves agreement at time `t` when the phases
agree at `t`. -/
private theorem raw_piece_congr_aux_uMpres {P P' : Analysis.Pres} {t : ℝ} (M : ℕ)
    {X X' : ℝ → R2 → ℝ}
    (hX : X t = X' t)
    (N : ℝ) (m : Fin 2) (hP : P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) :
    (uMpres M X N P m).L = (uMpres M X' N P' m).L ∧
      ∀ (l : ℕ) (s : Fin 2), (uMpres M X N P m).g l s t = (uMpres M X' N P' m).g l s t := by
  obtain ⟨hPL, hPg⟩ := hP
  refine ⟨by simp only [uMpres, hPL], fun l s ↦ ?_⟩
  funext x
  simp only [uMpres, hPg, hX]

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

/-- The two torque terms of the vorticity forcing preserve agreement at time `t` when the phases
agree at `t`. -/
private theorem raw_piece_congr_aux_torque {M : ℕ} {Z Z' : ℕ → Pres2} {t : ℝ} (κ N : ℝ)
    {D D' : KinData M}
    (hX : D.X t = D'.X t) (j : ℕ)
    (hZ : (Z j).th.L = (Z' j).th.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z j).th.g l s t = (Z' j).th.g l s t) :
    ((Raw.Def46.FtOm_torqueCurv κ D N Z j).L = (Raw.Def46.FtOm_torqueCurv κ D' N Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Raw.Def46.FtOm_torqueCurv κ D N Z j).g l s t =
        (Raw.Def46.FtOm_torqueCurv κ D' N Z' j).g l s t) ∧
    ((Raw.Def46.FtOm_torqueEnv κ Z j).L = (Raw.Def46.FtOm_torqueEnv κ Z' j).L ∧
      ∀ (l : ℕ) (s : Fin 2), (Raw.Def46.FtOm_torqueEnv κ Z j).g l s t =
        (Raw.Def46.FtOm_torqueEnv κ Z' j).g l s t) := by
  obtain ⟨hL, hg⟩ := hZ
  refine ⟨⟨by simp only [Raw.Def46.FtOm_torqueCurv, hL], fun l s ↦ ?_⟩,
    ⟨by simp only [Raw.Def46.FtOm_torqueEnv, hL], fun l s ↦ ?_⟩⟩
  · funext x; simp only [Raw.Def46.FtOm_torqueCurv, hg, hX]
  · funext x; simp only [Raw.Def46.FtOm_torqueEnv, hg]

/-- The passed on error `Ft` at time `t` reads the background only through `G`, the temperature
parts `PMTh k`, the velocity beyond its linear part `PMU M - PMU 1` and the gradient of `PMOm M`. If
these agree at `t`, along with the phases, wave vectors and earlier pieces, so does `Ft`. -/
private theorem steering_invisible_aux_Ft {M : ℕ} {B B' : Background} (κ : ℝ)
    {D D' : KinData M} (N : ℝ)
    {Z Z' : ℕ → Pres2} (j : ℕ) {t : ℝ}
    (hZ : ∀ i, i ≤ j →
      ((Z i).th.L = (Z' i).th.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).om.g l s t = (Z' i).om.g l s t))
    (hX : D.X t = D'.X t) (hxi : D.xi N t = D'.xi N t) (hG : B.G t = B'.G t)
    (hTh : ∀ k : ℕ, B.PMTh k t = B'.PMTh k t)
    (hU : ∀ i : Fin 2, (fun t x ↦ B.PMU M t x i - B.PMU 1 t x i) t =
      (fun t x ↦ B'.PMU M t x i - B'.PMU 1 t x i) t)
    (hOm : ∀ i : Fin 2, (fun t x ↦ pd i (B.PMOm M t) x) t = (fun t x ↦ pd i (B'.PMOm M t) x) t) :
    ((Raw.Def46.Ft B κ D N Z j).th.L = (Raw.Def46.Ft B' κ D' N Z' j).th.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Raw.Def46.Ft B κ D N Z j).th.g l s t =
          (Raw.Def46.Ft B' κ D' N Z' j).th.g l s t) ∧
      ((Raw.Def46.Ft B κ D N Z j).om.L = (Raw.Def46.Ft B' κ D' N Z' j).om.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Raw.Def46.Ft B κ D N Z j).om.g l s t =
          (Raw.Def46.Ft B' κ D' N Z' j).om.g l s t) := by
  have hj := hZ j le_rfl
  have hsj := raw_piece_congr_aux_sumTo (Z := Z) (Z' := Z') (t := t) j (fun i _ h2 ↦ hZ i h2)
  have hsj1 := raw_piece_congr_aux_sumTo (Z := Z) (Z' := Z') (t := t) (j - 1)
    (fun i _ h2 ↦ hZ i (h2.trans (Nat.sub_le j 1)))
  have huM : ∀ {P P' : Analysis.Pres},
      (P.L = P'.L ∧ ∀ (l : ℕ) (s : Fin 2), P.g l s t = P'.g l s t) →
      ∀ m : Fin 2, (uMpres M D.X N P m).L = (uMpres M D'.X N P' m).L ∧
        ∀ (l : ℕ) (s : Fin 2), (uMpres M D.X N P m).g l s t = (uMpres M D'.X N P' m).g l s t :=
    fun hP m ↦ raw_piece_congr_aux_uMpres M hX N m hP
  have hquad := raw_piece_congr_aux_Ppos (raw_piece_congr_aux_add
    (raw_piece_congr_aux_dot (fun m ↦ huM hj.2 m) (fun m ↦
      raw_piece_congr_aux_presGrad hX N m hsj.1))
    (raw_piece_congr_aux_dot (fun m ↦ huM hsj1.2 m) (fun m ↦
      raw_piece_congr_aux_presGrad hX N m hj.1)))
  have htay := raw_piece_congr_aux_add
    (raw_piece_congr_aux_smulFun (a := fun t x ↦ pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x)
      (a' := fun t x ↦ pd 0 (B'.PMTh M t) x - pd 0 (B'.PMTh 1 t) x)
        (by funext x; simp only [hTh]) (huM hj.2 0))
    (raw_piece_congr_aux_smulFun (a := fun t x ↦ pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x)
      (a' := fun t x ↦ pd 1 (B'.PMTh M t) x - pd 1 (B'.PMTh 1 t) x)
        (by funext x; simp only [hTh]) (huM hj.2 1))
  have hfro := raw_piece_congr_aux_add
    (raw_piece_congr_aux_smulFun (a := fun t _ ↦ B.G t 0)
      (a' := fun t _ ↦ B'.G t 0) (by funext _; simp only [hG])
      (raw_piece_congr_aux_add (huM hj.2 0)
        (raw_piece_congr_aux_neg (raw_piece_congr_aux_uFrPres hxi 0 hj.2))))
    (raw_piece_congr_aux_smulFun (a := fun t _ ↦ B.G t 1)
      (a' := fun t _ ↦ B'.G t 1) (by funext _; simp only [hG])
      (raw_piece_congr_aux_add (huM hj.2 1)
        (raw_piece_congr_aux_neg (raw_piece_congr_aux_uFrPres hxi 1 hj.2))))
  have htra := raw_piece_congr_aux_add
    (raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (a' := fun t x ↦ B'.PMU M t x 0 - B'.PMU 1 t x 0) (hU 0)
        (raw_piece_congr_aux_presGradCoeff 0 hj.1))
    (raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (a' := fun t x ↦ B'.PMU M t x 1 - B'.PMU 1 t x 1) (hU 1)
        (raw_piece_congr_aux_presGradCoeff 1 hj.1))
  have hth :=
    raw_piece_congr_aux_add (raw_piece_congr_aux_add (raw_piece_congr_aux_add hquad htay) hfro) htra
  have hoquad := raw_piece_congr_aux_Ppos (raw_piece_congr_aux_add
    (raw_piece_congr_aux_dot (fun m ↦ huM hj.2 m)
      (fun m ↦ raw_piece_congr_aux_presGrad hX N m (raw_piece_congr_aux_omToTrig hsj.2)))
    (raw_piece_congr_aux_dot (fun m ↦ huM hsj1.2 m)
      (fun m ↦ raw_piece_congr_aux_presGrad hX N m (raw_piece_congr_aux_omToTrig hj.2))))
  have hotay := raw_piece_congr_aux_add
    (raw_piece_congr_aux_smulFun (a := fun t x ↦ pd 0 (B.PMOm M t) x)
      (a' := fun t x ↦ pd 0 (B'.PMOm M t) x)
      (hOm 0) (huM hj.2 0))
    (raw_piece_congr_aux_smulFun (a := fun t x ↦ pd 1 (B.PMOm M t) x)
      (a' := fun t x ↦ pd 1 (B'.PMOm M t) x)
      (hOm 1) (huM hj.2 1))
  have hotra := raw_piece_congr_aux_add
    (raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0)
      (a' := fun t x ↦ B'.PMU M t x 0 - B'.PMU 1 t x 0) (hU 0)
      (raw_piece_congr_aux_presGradCoeff 0 (raw_piece_congr_aux_omToTrig hj.2)))
    (raw_piece_congr_aux_smulFun (a := fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1)
      (a' := fun t x ↦ B'.PMU M t x 1 - B'.PMU 1 t x 1) (hU 1)
      (raw_piece_congr_aux_presGradCoeff 1 (raw_piece_congr_aux_omToTrig hj.2)))
  obtain ⟨hcurv, henv⟩ := raw_piece_congr_aux_torque κ N hX j hj.1
  have hom := raw_piece_congr_aux_trigToOm (raw_piece_congr_aux_add (raw_piece_congr_aux_add
    (raw_piece_congr_aux_add (raw_piece_congr_aux_add hoquad hotay) hotra) hcurv) henv)
  exact ⟨hth, hom⟩

/-- The passed on error `Ft` agrees at time `t` for two backgrounds and kinematic data that agree at
`t`, given agreement of the earlier pieces. This is `steering_invisible_aux_Ft` in the form used by
`raw_piece_congr_aux_fam`. -/
private theorem raw_piece_congr_aux_Ft {M : ℕ} {B B' : Background} (κ : ℝ)
    {D D' : KinData M} (N : ℝ)
    {Z Z' : ℕ → Pres2} (j : ℕ) {t : ℝ}
    (hZ : ∀ i, i ≤ j →
      ((Z i).th.L = (Z' i).th.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ (l : ℕ) (s : Fin 2), (Z i).om.g l s t = (Z' i).om.g l s t))
    (hX : D.X t = D'.X t) (hxi : D.xi N t = D'.xi N t) (hG : B.G t = B'.G t)
    (hTh : ∀ k : ℕ, B.PMTh k t = B'.PMTh k t) (hU : ∀ k : ℕ, B.PMU k t = B'.PMU k t)
    (hOm : ∀ k : ℕ, B.PMOm k t = B'.PMOm k t) :
    ((Raw.Def46.Ft B κ D N Z j).th.L = (Raw.Def46.Ft B' κ D' N Z' j).th.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Raw.Def46.Ft B κ D N Z j).th.g l s t =
          (Raw.Def46.Ft B' κ D' N Z' j).th.g l s t) ∧
      ((Raw.Def46.Ft B κ D N Z j).om.L = (Raw.Def46.Ft B' κ D' N Z' j).om.L ∧
        ∀ (l : ℕ) (s : Fin 2), (Raw.Def46.Ft B κ D N Z j).om.g l s t =
          (Raw.Def46.Ft B' κ D' N Z' j).om.g l s t) :=
  steering_invisible_aux_Ft κ N j hZ hX hxi hG hTh (fun i ↦ by funext x; simp only [hU])
    (fun i ↦ by funext x; simp only [hOm])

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

/-- Every piece of the raw family agrees on `[tIn, t]` for backgrounds and kinematic data that agree
up to `t`, by induction on the piece index. -/
private theorem raw_piece_congr_aux_fam (Pr : Profiles) (p : LayerParams) (κ Nprev : ℝ) {M : ℕ}
    (B B' : Background)
    (D D' : KinData M) (t : ℝ) (hB : BgAgree B B' t) (hD : KinAgree B.tIn D D' t) (ht : B.tIn ≤ t) :
    ∀ (j i : ℕ), ∀ t' ∈ Icc B.tIn t,
      ((Raw.pieceFam Pr p B κ D Nprev j i).th.L = (Raw.pieceFam Pr p B' κ D' Nprev j i).th.L ∧
          ∀ (l : ℕ) (q : Fin 2), (Raw.pieceFam Pr p B κ D Nprev j i).th.g l q t' =
            (Raw.pieceFam Pr p B' κ D' Nprev j i).th.g l q t') ∧
        ((Raw.pieceFam Pr p B κ D Nprev j i).om.L = (Raw.pieceFam Pr p B' κ D' Nprev j i).om.L ∧
          ∀ (l : ℕ) (q : Fin 2), (Raw.pieceFam Pr p B κ D Nprev j i).om.g l q t' =
            (Raw.pieceFam Pr p B' κ D' Nprev j i).om.g l q t') := by
  obtain ⟨hν, hdat⟩ := raw_piece_congr_aux_data hB hD ht κ p.N
  have htIn : B.tIn = B'.tIn := hB.1
  intro j
  induction j with
  | zero =>
    intro i t' _
    exact ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩
  | succ j ih =>
    intro i t' ht'
    by_cases hi : i ≤ j
    · have e : Raw.pieceFam Pr p B κ D Nprev (j + 1) i = Raw.pieceFam Pr p B κ D Nprev j i := by
        simp only [Raw.pieceFam, hi, ite_true]
      have e' : Raw.pieceFam Pr p B' κ D' Nprev (j + 1) i =
          Raw.pieceFam Pr p B' κ D' Nprev j i := by
        simp only [Raw.pieceFam, hi, ite_true]
      rw [e, e']
      exact ih i t' ht'
    by_cases hi2 : i = j + 1
    · by_cases hj0 : j = 0
      · have e : Raw.pieceFam Pr p B κ D Nprev (j + 1) i = Raw.mainPiece Pr p B κ D Nprev := by
          simp only [Raw.pieceFam, hi2, hj0, ite_true]; simp
        have e' : Raw.pieceFam Pr p B' κ D' Nprev (j + 1) i = Raw.mainPiece Pr p B' κ D' Nprev := by
          simp only [Raw.pieceFam, hi2, hj0, ite_true]; simp
        rw [e, e']
        have htin : B.tIn ∈ Icc B.tIn t := ⟨le_rfl, ht⟩
        exact raw_piece_congr_aux_mainPiece Pr p κ Nprev htIn (hD.2 t' ht' B.tIn htin).2
            (hD.2 B.tIn htin t' ht').1 hν
      · have e : Raw.pieceFam Pr p B κ D Nprev (j + 1) i =
            Raw.Def46.nextPiece B κ D p.N (Raw.pieceFam Pr p B κ D Nprev j) j := by
          simp only [Raw.pieceFam, hi2, hj0, ite_true, ite_false]; simp
        have e' : Raw.pieceFam Pr p B' κ D' Nprev (j + 1) i =
            Raw.Def46.nextPiece B' κ D' p.N (Raw.pieceFam Pr p B' κ D' Nprev j) j := by
          simp only [Raw.pieceFam, hi2, hj0, ite_true, ite_false]; simp
        rw [e, e']
        refine raw_piece_congr_aux_duhamel κ p.N htIn ht'.1 (fun s hs ↦ ?_)
          (fun s hs ↦ (hD.2 t' ht' s ⟨hs.1, hs.2.trans ht'.2⟩).2)
          (fun s hs ↦ (hD.2 s ⟨hs.1, hs.2.trans ht'.2⟩ t' ht').1) hν
        have hs' : s ∈ Icc B.tIn t := ⟨hs.1, hs.2.trans ht'.2⟩
        obtain ⟨hX, hxi, hG, hTh, hU, hOm⟩ := hdat s hs'
        have hF := raw_piece_congr_aux_Ft κ p.N j (fun i' _ ↦ ih i' s hs') hX hxi hG hTh hU hOm
        exact ⟨raw_piece_congr_aux_neg hF.1, raw_piece_congr_aux_neg hF.2⟩
    · have e : Raw.pieceFam Pr p B κ D Nprev (j + 1) i = Pres2.zero := by
        simp only [Raw.pieceFam, hi, hi2, ite_false]
      have e' : Raw.pieceFam Pr p B' κ D' Nprev (j + 1) i = Pres2.zero := by
        simp only [Raw.pieceFam, hi, hi2, ite_false]
      rw [e, e']
      exact ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩

/-- The raw layer only depends on the past. If two backgrounds and two sets of kinematic data agree
up to `t`, then the raw temperature, vorticity and velocity agree on `[tIn, t]`. -/
theorem raw_fields_congr (Pr : Profiles) (p : LayerParams) (κ Nprev : ℝ) (B B' : Background)
    (D D' : KinData p.M) (t : ℝ) (hB : BgAgree B B' t) (hD : KinAgree B.tIn D D' t)
    (ht : B.tIn ≤ t) :
    ∀ t' ∈ Icc B.tIn t,
      Raw.thetaLayer Pr p B κ D Nprev t' = Raw.thetaLayer Pr p B' κ D' Nprev t' ∧
      Raw.omegaPieces Pr p B κ D Nprev t' = Raw.omegaPieces Pr p B' κ D' Nprev t' ∧
      Raw.corrCoeff Pr p B κ D Nprev t' = Raw.corrCoeff Pr p B' κ D' Nprev t' ∧
      Raw.omegaLayer Pr p B κ D Nprev t' = Raw.omegaLayer Pr p B' κ D' Nprev t' ∧
      Raw.uLayer Pr p B κ D Nprev t' = Raw.uLayer Pr p B' κ D' Nprev t' := by
  intro t' ht'
  obtain ⟨-, hdat⟩ := raw_piece_congr_aux_data hB hD ht κ p.N
  obtain ⟨hX, -⟩ := hdat t' ht'
  have hfam := fun j ↦ raw_piece_congr_aux_fam Pr p κ Nprev B B' D D' t hB hD ht j j t' ht'
  have hθ : Raw.thetaLayer Pr p B κ D Nprev t' = Raw.thetaLayer Pr p B' κ D' Nprev t' := by
    funext x
    unfold Raw.thetaLayer
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨⟨hL, hg⟩, -⟩ := hfam j
    simp only [Raw.piece, Pres2.realTh, Pres2.phase, hL, hg, hX]
  have hω : Raw.omegaPieces Pr p B κ D Nprev t' = Raw.omegaPieces Pr p B' κ D' Nprev t' := by
    funext x
    unfold Raw.omegaPieces
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨-, ⟨hL, hg⟩⟩ := hfam j
    simp only [Raw.piece, Pres2.realOm, Pres2.phase, hL, hg, hX]
  have hc : Raw.corrCoeff Pr p B κ D Nprev t' = Raw.corrCoeff Pr p B' κ D' Nprev t' := by
    unfold Raw.corrCoeff; rw [hω]
  have hΩ : Raw.omegaLayer Pr p B κ D Nprev t' = Raw.omegaLayer Pr p B' κ D' Nprev t' := by
    funext x
    unfold Raw.omegaLayer
    rw [hω, hc]
  have hu : Raw.uLayer Pr p B κ D Nprev t' = Raw.uLayer Pr p B' κ D' Nprev t' := by
    unfold Raw.uLayer; rw [hΩ]
  exact ⟨hθ, hω, hc, hΩ, hu⟩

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

/-- Taylor truncation is linear: the truncation of `f + c g` is that of `f` plus `c` times that of
`g`. -/
private theorem steering_invisible_aux_taylor_lin (k : ℕ) {f g : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g)
    (c : ℝ) : Analysis.taylorTrunc k (fun z ↦ f z + c * g z) = fun x ↦
      Analysis.taylorTrunc k f x + c * Analysis.taylorTrunc k g x := by
  have hmp : ∀ a b : ℕ, Analysis.mixedPartial a b (fun z ↦ f z + c * g z) 0 =
      Analysis.mixedPartial a b f 0 + c * Analysis.mixedPartial a b g 0 := by
    intro a b
    unfold Analysis.mixedPartial
    rw [Analysis.iterPartial_add (hf.of_le (by exact_mod_cast le_top))
      ((contDiff_const.mul hg).of_le (by exact_mod_cast le_top)) _ le_rfl]
    simp only [Analysis.iterPartial_const_mul]
  funext x
  unfold Analysis.taylorTrunc
  simp only [hmp]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A function whose mixed partials at the origin vanish except in order `1` has the same Taylor
truncation of every order `k ≥ 1`. -/
private theorem steering_invisible_aux_taylor_one {g : R2 → ℝ}
    (hg : ∀ a b : ℕ, a + b ≠ 1 → Analysis.mixedPartial a b g 0 = 0)
    (k : ℕ) (hk : 1 ≤ k) : Analysis.taylorTrunc k g = Analysis.taylorTrunc 1 g := by
  funext x
  unfold Analysis.taylorTrunc
  have hvan : ∀ i, i ≠ 1 → ∑ j ∈ Finset.range (i + 1),
      x 0 ^ j * x 1 ^ (i - j) / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
        Analysis.mixedPartial j (i - j) g 0 = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j ≤ i := by have := Finset.mem_range.mp hj; omega
    rw [hg j (i - j) (by omega), mul_zero]
  rw [Finset.sum_eq_single 1 (fun i _ hi ↦ hvan i hi) (fun h ↦
      absurd (Finset.mem_range.mpr (by omega)) h),
    Finset.sum_eq_single 1 (fun i _ hi ↦ hvan i hi) (fun h ↦
      absurd (Finset.mem_range.mpr (by omega)) h)]

/-- A function whose mixed partials at the origin vanish except in order `0` has constant Taylor
truncation, its value at the origin. -/
private theorem steering_invisible_aux_taylor_zero {g : R2 → ℝ}
    (hg : ∀ a b : ℕ, a + b ≠ 0 → Analysis.mixedPartial a b g 0 = 0)
    (k : ℕ) : Analysis.taylorTrunc k g = fun _ ↦ Analysis.mixedPartial 0 0 g 0 := by
  funext x
  unfold Analysis.taylorTrunc
  have hvan : ∀ i, i ≠ 0 → ∑ j ∈ Finset.range (i + 1),
      x 0 ^ j * x 1 ^ (i - j) / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
        Analysis.mixedPartial j (i - j) g 0 = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j ≤ i := by have := Finset.mem_range.mp hj; omega
    rw [hg j (i - j) (by omega), mul_zero]
  rw [Finset.sum_eq_single 0 (fun i _ hi ↦ hvan i hi) (fun h ↦
      absurd (Finset.mem_range.mpr (by omega)) h)]
  simp

/-- The Duhamel integral is the same over two backgrounds with the same start and the same `ν` when
the sources agree at all times. -/
private theorem steering_invisible_aux_duhamel {M : ℕ} {B B' : Background} (κ : ℝ)
    (D : KinData M) (N : ℝ)
    {H H' : Pres2} (htIn : B.tIn = B'.tIn)
    (hH : ∀ s, (H.th.L = H'.th.L ∧ ∀ (l : ℕ) (q : Fin 2), H.th.g l q s = H'.th.g l q s) ∧
      (H.om.L = H'.om.L ∧ ∀ (l : ℕ) (q : Fin 2), H.om.g l q s = H'.om.g l q s))
    (hν : B.nu κ N = B'.nu κ N) (t' : ℝ) :
    ((Raw.duhamel B κ D N H).th.L = (Raw.duhamel B' κ D N H').th.L ∧
        ∀ (l : ℕ) (q : Fin 2), (Raw.duhamel B κ D N H).th.g l q t' =
          (Raw.duhamel B' κ D N H').th.g l q t') ∧
      ((Raw.duhamel B κ D N H).om.L = (Raw.duhamel B' κ D N H').om.L ∧
        ∀ (l : ℕ) (q : Fin 2), (Raw.duhamel B κ D N H).om.g l q t' =
          (Raw.duhamel B' κ D N H').om.g l q t') := by
  obtain ⟨⟨hL1, -⟩, ⟨hL2, -⟩⟩ := hH B.tIn
  have key := fun s ↦ raw_piece_congr_aux_solOp (D := D) (D' := D) (t' := t') κ N (hH s) rfl rfl hν
  refine ⟨⟨by simp only [Raw.duhamel, hL1, hL2], fun l q ↦ ?_⟩,
      ⟨by simp only [Raw.duhamel, hL1, hL2], fun l q ↦ ?_⟩⟩
  · funext x
    change ∫ s in B.tIn..t', (Raw.solOp B κ D N s H).th.g l q t' x = ∫ s in B'.tIn..t',
        (Raw.solOp B' κ D N s H').th.g l q t' x
    rw [← htIn]
    exact intervalIntegral.integral_congr fun s _ ↦ congrFun ((key s).1.2 l q) x
  · funext x
    change ∫ s in B.tIn..t', (Raw.solOp B κ D N s H).om.g l q t' x = ∫ s in B'.tIn..t',
        (Raw.solOp B' κ D N s H').om.g l q t' x
    rw [← htIn]
    exact intervalIntegral.integral_congr fun s _ ↦ congrFun ((key s).2.2 l q) x

/-- Two presentations that agree at every time are equal. -/
private theorem steering_invisible_aux_ext {P Q : Pres2}
    (h : ∀ t, ((P.th.L = Q.th.L ∧ ∀ (l : ℕ) (s : Fin 2), P.th.g l s t = Q.th.g l s t) ∧
      (P.om.L = Q.om.L ∧ ∀ (l : ℕ) (s : Fin 2), P.om.g l s t = Q.om.g l s t))) : P = Q := by
  obtain ⟨⟨L1, g1⟩, ⟨L2, g2⟩⟩ := P
  obtain ⟨⟨L1', g1'⟩, ⟨L2', g2'⟩⟩ := Q
  obtain ⟨⟨hL1, -⟩, ⟨hL2, -⟩⟩ := h 0
  simp only at hL1 hL2
  subst hL1
  subst hL2
  have e1 : g1 = g1' := funext fun l ↦ funext fun s ↦ funext fun t ↦ (h t).1.2 l s
  have e2 : g2 = g2' := funext fun l ↦ funext fun s ↦ funext fun t ↦ (h t).2.2 l s
  subst e1
  subst e2
  rfl

/-- The stirrer is invisible to the layer recipe. If `B'` is `B` with the stirring flow `a(s) ∇^⊥H`
added to its velocity and `a(s) ΔH` to its vorticity, then with the same kinematic data every raw
piece is the same, and so are the layer temperature, vorticity of the pieces, correction
coefficient, vorticity and velocity. -/
theorem steering_invisible (Pr : Profiles) (p : LayerParams) (κ Nprev : ℝ) (B B' : Background)
    (D : KinData p.M)
    (a : ℝ → ℝ) (htIn : B.tIn = B'.tIn)
    (hTh : ∀ s, B.Th s = B'.Th s) (hU : ∀ s x, B'.U s x = B.U s x + a s • perpGrad Pr.H x)
    (hOm : ∀ s x, B'.Om s x = B.Om s x + a s * lap Pr.H x)
    (hsm : ∀ s, ContDiff ℝ ∞ (B.U s) ∧ ContDiff ℝ ∞ (B.Om s)) :
    (∀ j, Raw.piece Pr p B κ D Nprev j = Raw.piece Pr p B' κ D Nprev j) ∧
    ∀ t', Raw.thetaLayer Pr p B κ D Nprev t' = Raw.thetaLayer Pr p B' κ D Nprev t' ∧
      Raw.omegaPieces Pr p B κ D Nprev t' = Raw.omegaPieces Pr p B' κ D Nprev t' ∧
      Raw.corrCoeff Pr p B κ D Nprev t' = Raw.corrCoeff Pr p B' κ D Nprev t' ∧
      Raw.omegaLayer Pr p B κ D Nprev t' = Raw.omegaLayer Pr p B' κ D Nprev t' ∧
      Raw.uLayer Pr p B κ D Nprev t' = Raw.uLayer Pr p B' κ D Nprev t' := by
  obtain ⟨hpg, hlapS, -, hjetJ, hjetL⟩ := steering_invisible_aux_jets Pr
  have hM1 : 1 ≤ p.M := reg_solOp_size_aux_M p
  have hGt : ∀ s, B.G s = B'.G s := fun s ↦ by simp only [Background.G, hTh s]
  have hν : B.nu κ p.N = B'.nu κ p.N := by
    simp only [Background.nu, Background.Aflat, ← htIn, hGt B.tIn]
  have hPMTh : ∀ s (k : ℕ), B.PMTh k s = B'.PMTh k s := fun s k ↦ by
    simp only [Background.PMTh, hTh s]
  have hpgi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ perpGrad Pr.H x i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hpg
  have hUi : ∀ s (i : Fin 2), (fun z ↦ B'.U s z i) = fun z ↦
      B.U s z i + a s * perpGrad Pr.H z i := by
    intro s i; funext z
    rw [hU s z]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hUsm : ∀ s (i : Fin 2), ContDiff ℝ ∞ (fun z ↦ B.U s z i) := fun s i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp (hsm s).1
  have hPMUd : ∀ s (i : Fin 2), (fun t x ↦ B.PMU p.M t x i - B.PMU 1 t x i) s =
      (fun t x ↦ B'.PMU p.M t x i - B'.PMU 1 t x i) s := by
    intro s i
    funext x
    simp only [PMU_apply_eq_taylorTrunc, hUi s i,
        steering_invisible_aux_taylor_lin _ (hUsm s i) (hpgi i),
      steering_invisible_aux_taylor_one (hjetJ i) p.M hM1]
    ring
  have hOmf : ∀ s, B'.Om s = fun x ↦ B.Om s x + a s * lap Pr.H x := fun s ↦ funext (hOm s)
  have hPMOmd : ∀ s (i : Fin 2), (fun t x ↦ pd i (B.PMOm p.M t) x) s =
      (fun t x ↦ pd i (B'.PMOm p.M t) x) s := by
    intro s i
    funext x
    have hT : B'.PMOm p.M s = fun y ↦
        B.PMOm p.M s y + a s * Analysis.mixedPartial 0 0 (lap Pr.H) 0 := by
      change Analysis.taylorTrunc p.M (B'.Om s) = fun y ↦ Analysis.taylorTrunc p.M (B.Om s) y + _
      rw [hOmf s, steering_invisible_aux_taylor_lin _ (hsm s).2 hlapS,
          steering_invisible_aux_taylor_zero hjetL]
    change pd i (B.PMOm p.M s) x = pd i (B'.PMOm p.M s) x
    rw [hT]
    simp only [pd]
    rw [fderiv_add_const]
  have hfam : ∀ (j i : ℕ) (t' : ℝ),
      ((Raw.pieceFam Pr p B κ D Nprev j i).th.L = (Raw.pieceFam Pr p B' κ D Nprev j i).th.L ∧
          ∀ (l : ℕ) (q : Fin 2), (Raw.pieceFam Pr p B κ D Nprev j i).th.g l q t' =
            (Raw.pieceFam Pr p B' κ D Nprev j i).th.g l q t') ∧
        ((Raw.pieceFam Pr p B κ D Nprev j i).om.L = (Raw.pieceFam Pr p B' κ D Nprev j i).om.L ∧
          ∀ (l : ℕ) (q : Fin 2), (Raw.pieceFam Pr p B κ D Nprev j i).om.g l q t' =
            (Raw.pieceFam Pr p B' κ D Nprev j i).om.g l q t') := by
    intro j
    induction j with
    | zero =>
      intro i t'
      exact ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩
    | succ j ih =>
      intro i t'
      by_cases hi : i ≤ j
      · have e : Raw.pieceFam Pr p B κ D Nprev (j + 1) i = Raw.pieceFam Pr p B κ D Nprev j i := by
          simp only [Raw.pieceFam, hi, ite_true]
        have e' : Raw.pieceFam Pr p B' κ D Nprev (j + 1) i =
            Raw.pieceFam Pr p B' κ D Nprev j i := by
          simp only [Raw.pieceFam, hi, ite_true]
        rw [e, e']
        exact ih i t'
      by_cases hi2 : i = j + 1
      · by_cases hj0 : j = 0
        · have e : Raw.pieceFam Pr p B κ D Nprev (j + 1) i = Raw.mainPiece Pr p B κ D Nprev := by
            simp only [Raw.pieceFam, hi2, hj0]; simp
          have e' : Raw.pieceFam Pr p B' κ D Nprev (j + 1) i = Raw.mainPiece Pr p B' κ D Nprev := by
            simp only [Raw.pieceFam, hi2, hj0]; simp
          rw [e, e']
          exact raw_piece_congr_aux_mainPiece Pr p κ Nprev htIn rfl rfl hν
        · have e : Raw.pieceFam Pr p B κ D Nprev (j + 1) i =
              Raw.Def46.nextPiece B κ D p.N (Raw.pieceFam Pr p B κ D Nprev j) j := by
            simp only [Raw.pieceFam, hi2, hj0]; simp
          have e' : Raw.pieceFam Pr p B' κ D Nprev (j + 1) i =
              Raw.Def46.nextPiece B' κ D p.N (Raw.pieceFam Pr p B' κ D Nprev j) j := by
            simp only [Raw.pieceFam, hi2, hj0]; simp
          rw [e, e']
          refine steering_invisible_aux_duhamel κ D p.N htIn (fun s ↦ ?_) hν t'
          have hF := steering_invisible_aux_Ft (D := D)
              (D' := D) κ p.N j (t := s) (fun i' _ ↦ ih i' s) rfl rfl
            (hGt s) (hPMTh s) (hPMUd s) (hPMOmd s)
          exact ⟨raw_piece_congr_aux_neg hF.1, raw_piece_congr_aux_neg hF.2⟩
      · have e : Raw.pieceFam Pr p B κ D Nprev (j + 1) i = Pres2.zero := by
          simp only [Raw.pieceFam, hi, hi2, ite_false]
        have e' : Raw.pieceFam Pr p B' κ D Nprev (j + 1) i = Pres2.zero := by
          simp only [Raw.pieceFam, hi, hi2, ite_false]
        rw [e, e']
        exact ⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩
  have hpiece : ∀ j, Raw.piece Pr p B κ D Nprev j = Raw.piece Pr p B' κ D Nprev j := fun j ↦
    steering_invisible_aux_ext fun t' ↦ hfam j j t'
  refine ⟨hpiece, fun t' ↦ ?_⟩
  have hθ : Raw.thetaLayer Pr p B κ D Nprev t' = Raw.thetaLayer Pr p B' κ D Nprev t' := by
    funext x; simp only [Raw.thetaLayer, hpiece]
  have hω : Raw.omegaPieces Pr p B κ D Nprev t' = Raw.omegaPieces Pr p B' κ D Nprev t' := by
    funext x; simp only [Raw.omegaPieces, hpiece]
  have hc : Raw.corrCoeff Pr p B κ D Nprev t' = Raw.corrCoeff Pr p B' κ D Nprev t' := by
    unfold Raw.corrCoeff; rw [hω]
  have hΩ : Raw.omegaLayer Pr p B κ D Nprev t' = Raw.omegaLayer Pr p B' κ D Nprev t' := by
    funext x
    unfold Raw.omegaLayer
    rw [hω, hc]
  have hu : Raw.uLayer Pr p B κ D Nprev t' = Raw.uLayer Pr p B' κ D Nprev t' := by
    unfold Raw.uLayer; rw [hΩ]
  exact ⟨hθ, hω, hc, hΩ, hu⟩

end Evolution
end BoussinesqBlowup

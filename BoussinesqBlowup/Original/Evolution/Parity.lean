/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.Parity
import BoussinesqBlowup.Original.CurlInversion.Basic
import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip

public import BoussinesqBlowup.Original.Evolution.Tower
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.ODE.ExistUnique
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
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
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
# Parity of the layers and stagnation at the origin

Every layer is odd in temperature, even in vorticity and odd in velocity under `x ↦ -x`, so the
velocity vanishes at the origin and the stirring site is a stagnation point. `raw_parity` proves
this for the raw recipe of one layer, piece by piece through the Duhamel construction, and
`layer_parity` restates it for the recipe layers of `BoussinesqBlowup.Layer`.
`solution_site_stagnation` carries the parity along a solution of the tower equation: phases that
start odd stay odd, every layer has the parity above, and the full velocity `Ufull` vanishes at the
origin.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace BoussinesqBlowup
namespace Evolution

open Layer

/-- The curvature torque term of the vorticity forcing flips the parity of its input. If the
temperature pieces have parity `σ (-1)^sl` and the phase is odd, the torque pieces have parity
`-σ (-1)^sl`. -/
private theorem raw_parity_aux_TqC {M : ℕ} {D : KinData M} (κ : ℝ) {N t σ : ℝ}
    (hX : Analysis.IsOdd (D.X t))
    {Z : ℕ → Pres2} {j : ℕ} (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Z j).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((Z j).th).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtOm_torqueCurv κ D N Z j).g l sl t (-y) =
      (-σ) * (-1) ^ (sl : ℕ) * (Raw.Def46.FtOm_torqueCurv κ D N Z j).g l sl t y) := by
  have hX' : ∀ y, D.X t (-y) = (-1) * D.X t y := fun y ↦ by rw [hX y]; ring
  intro l s y
  have hdX : pd 0 (D.X t) (-y) = pd 0 (D.X t) y := by
    rw [(pd_comp_neg_of_parity hX' 0).1 y]; ring
  change (∑ q : Fin 2, requad q 0
      (-(κ * ((Z j).th.g l q t (-y) * (N * l * (pd 0 (D.X t) (-y) - pd 0 (D.X t) 0))))) s) =
    -σ * (-1) ^ (s : ℕ) * ∑ q : Fin 2, requad q 0
      (-(κ * ((Z j).th.g l q t y * (N * l * (pd 0 (D.X t) y - pd 0 (D.X t) 0))))) s
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h l 0 y, h l 1 y, hdX]
  fin_cases s <;> simp [requad] <;> ring

/-- The envelope torque term of the vorticity forcing flips the parity of the temperature pieces
from `σ (-1)^sl` to `-σ (-1)^sl`. -/
private theorem raw_parity_aux_TqE (κ : ℝ) {t σ : ℝ} {Z : ℕ → Pres2} {j : ℕ}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Z j).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((Z j).th).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtOm_torqueEnv κ Z j).g l sl t (-y) =
      (-σ) * (-1) ^ (sl : ℕ) * (Raw.Def46.FtOm_torqueEnv κ Z j).g l sl t y) := by
  intro l s y
  have hd : ∀ q : Fin 2, pd 0 ((Z j).th.g l q t) (-y) =
      -σ * (-1) ^ (q : ℕ) * pd 0 ((Z j).th.g l q t) y := by
    intro q
    rw [(pd_comp_neg_of_parity (ε := σ * (-1) ^ (q : ℕ)) (fun y ↦ by rw [h l q y]) 0).1 y]
    ring
  change (∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) (-y))) 0 s) =
    -σ * (-1) ^ (s : ℕ) * ∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) y)) 0 s
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hd 0, hd 1]
  fin_cases s <;> simp [requad] <;> ring

/-- The solution operator `Raw.solOp` keeps the parity of temperature and vorticity pieces. -/
private theorem raw_parity_aux_Sol {M : ℕ} (B : Background) (κ : ℝ) (D : KinData M) (N s : ℝ)
    {P : Pres2} {σ : ℝ}
    (hth : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.th).g l sl s (-y) =
      σ * (-1) ^ (sl : ℕ) * (P.th).g l sl s y))
      (hom : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.om).g l sl s (-y) =
        σ * (-1) ^ (sl : ℕ) * (P.om).g l sl s y)) (t : ℝ) :
    ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Raw.solOp B κ D N s P).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((Raw.solOp B κ D N s P).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Raw.solOp B κ D N s P).om).g l sl t (-y) =
        σ * (-1) ^ (sl : ℕ) * ((Raw.solOp B κ D N s P).om).g l sl t y)) := by
  have hb : ∀ y, D.backLabel t s (-y) = -D.backLabel t s y := fun y ↦ by
    change D.Phi s t (-y) = -D.Phi s t y
    exact map_neg _ _
  have key : ∀ (l : ℕ) (q : Fin 2) (y : R2),
      (P.th.coef l q s (D.backLabel t s (-y))) • e 0 +
          (P.om.coef l q s (D.backLabel t s (-y)) / (B.nu κ N * l)) • e 1 =
        (σ * (-1) ^ (q : ℕ)) • ((P.th.coef l q s (D.backLabel t s y)) • e 0 +
          (P.om.coef l q s (D.backLabel t s y) / (B.nu κ N * l)) • e 1) := by
    intro l q y
    rw [hb, pres_coef_parity hth l q _, pres_coef_parity hom l q _, smul_add,
      smul_smul, smul_smul, mul_div_assoc]
  constructor
  · intro l q y
    simp only [Raw.solOp, Raw.solOpPair]
    rw [key l q y, ContinuousLinearMap.map_smul, PiLp.smul_apply, smul_eq_mul]
  · intro l q y
    simp only [Raw.solOp, Raw.solOpPair]
    rw [key l q y, ContinuousLinearMap.map_smul, PiLp.smul_apply, smul_eq_mul]
    ring

/-- The Duhamel integral keeps the parity of the pieces, given that the forcing has that parity at
all earlier times. -/
private theorem raw_parity_aux_Duh {M : ℕ} (B : Background) (κ : ℝ) (D : KinData M) (N τ : ℝ)
    {H : Pres2} {σ : ℝ}
    (h : ∀ s ∈ Icc B.tIn τ, ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((H).th).g l sl s (-y) =
      σ * (-1) ^ (sl : ℕ) * ((H).th).g l sl s y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((H).om).g l sl s (-y) =
        σ * (-1) ^ (sl : ℕ) * ((H).om).g l sl s y))) {t : ℝ} (ht : t ∈ Icc B.tIn τ) :
    ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Raw.duhamel B κ D N H).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((Raw.duhamel B κ D N H).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Raw.duhamel B κ D N H).om).g l sl t (-y) =
        σ * (-1) ^ (sl : ℕ) * ((Raw.duhamel B κ D N H).om).g l sl t y)) := by
  have hsub : ∀ s ∈ uIcc B.tIn t, s ∈ Icc B.tIn τ := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  constructor
  · intro l q y
    change (∫ s in B.tIn..t, (Raw.solOp B κ D N s H).th.g l q t (-y)) =
      σ * (-1) ^ (q : ℕ) * ∫ s in B.tIn..t, (Raw.solOp B κ D N s H).th.g l q t y
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    exact (raw_parity_aux_Sol B κ D N s (h s (hsub s hs)).1 (h s (hsub s hs)).2 t).1 l q y
  · intro l q y
    change (∫ s in B.tIn..t, (Raw.solOp B κ D N s H).om.g l q t (-y)) =
      σ * (-1) ^ (q : ℕ) * ∫ s in B.tIn..t, (Raw.solOp B κ D N s H).om.g l q t y
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    exact (raw_parity_aux_Sol B κ D N s (h s (hsub s hs)).1 (h s (hsub s hs)).2 t).2 l q y

/-- For an odd background temperature, odd velocity and even vorticity, the first partial
derivatives of the temperature parts `PMTh k` are even, the velocity parts `PMU k` are odd and the
first partial derivatives of the vorticity parts `PMOm k` are odd. -/
private theorem raw_parity_aux_Bg (B : Background) {t : ℝ} (hTh : Analysis.IsOdd (B.Th t))
    (hU : ∀ x, B.U t (-x) = -B.U t x)
    (hOm : Analysis.IsEven (B.Om t)) :
    (∀ (k : ℕ) (i : Fin 2) (y : R2), pd i (B.PMTh k t) (-y) = pd i (B.PMTh k t) y) ∧
    (∀ (k : ℕ) (i : Fin 2) (y : R2), B.PMU k t (-y) i = -(B.PMU k t y i)) ∧
    (∀ (k : ℕ) (i : Fin 2) (y : R2), pd i (B.PMOm k t) (-y) = -(pd i (B.PMOm k t) y)) := by
  have hTh' : ∀ y, B.Th t (-y) = (-1) * B.Th t y := fun y ↦ by rw [hTh y]; ring
  have hU' : ∀ (i : Fin 2) (y : R2), B.U t (-y) i = (-1) * B.U t y i := by
    intro i y
    rw [hU y, PiLp.neg_apply]
    ring
  have hOm' : ∀ y, B.Om t (-y) = 1 * B.Om t y := fun y ↦ by rw [hOm y]; ring
  refine ⟨fun k i y ↦ ?_, fun k i y ↦ ?_, fun k i y ↦ ?_⟩
  · unfold Background.PMTh
    rw [(pd_comp_neg_of_parity (taylorTrunc_comp_neg_of_parity hTh' k) i).1 y]
    ring
  · have h0 := taylorTrunc_comp_neg_of_parity (g := fun y ↦ B.U t y 0) (hU' 0) k y
    have h1 := taylorTrunc_comp_neg_of_parity (g := fun y ↦ B.U t y 1) (hU' 1) k y
    fin_cases i <;> simp [Background.PMU, Analysis.taylorTruncVec, h0, h1]
  · unfold Background.PMOm
    rw [(pd_comp_neg_of_parity (taylorTrunc_comp_neg_of_parity hOm' k) i).1 y]
    ring

/-- The forcing `Raw.Def46.Ft` of a piece keeps the parity `(-1)^sl` in temperature and vorticity
when the background and the phase have the standard parities. -/
private theorem raw_parity_aux_Ft {M : ℕ} (B : Background) (κ : ℝ) (D : KinData M) (N : ℝ) {t : ℝ}
    (hTh : Analysis.IsOdd (B.Th t)) (hU : ∀ x, B.U t (-x) = -B.U t x)
    (hOm : Analysis.IsEven (B.Om t))
    (hX : Analysis.IsOdd (D.X t)) {Z : ℕ → Pres2}
    (hZ : ∀ i, ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Z i).th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((Z i).th).g l sl t y) ∧
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Z i).om).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((Z i).om).g l sl t y))) (j : ℕ) :
    ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Raw.Def46.Ft B κ D N Z j).th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((Raw.Def46.Ft B κ D N Z j).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Raw.Def46.Ft B κ D N Z j).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Raw.Def46.Ft B κ D N Z j).om).g l sl t y)) := by
  obtain ⟨hPMTh, hPMU, hPMOm⟩ := raw_parity_aux_Bg B hTh hU hOm
  have hS :
      ∀ n, ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Def46.sumTo Z n).th).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Def46.sumTo Z n).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Def46.sumTo Z n).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Def46.sumTo Z n).om).g l sl t y)) :=
    fun n ↦ pres2_sum_parity (F := fun i ↦ Z (i + 1)) (fun i ↦ hZ (i + 1)) n
  have hUMj : ∀ m, (∀ (l : ℕ) (sl : Fin 2) (y : R2), (uMpres M D.X N (Z j).om m).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (uMpres M D.X N (Z j).om m).g l sl t y) :=
    fun m ↦ uMpres_parity M hX (hZ j).2 m
  have hUMs : ∀ m, (∀ (l : ℕ) (sl : Fin 2) (y : R2),
      (uMpres M D.X N (Def46.sumTo Z (j - 1)).om m).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (uMpres M D.X N (Def46.sumTo Z (j - 1)).om m).g l sl t y) :=
    fun m ↦ uMpres_parity M hX (hS (j - 1)).2 m
  have hq : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.quadTh D N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Raw.Def46.quadTh D N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_dot_parity hUMj (fun m ↦ presGrad_parity (N := N) hX (hS j).1 m))
      (pres_dot_parity hUMs (fun m ↦ presGrad_parity (N := N) hX (hZ j).1 m)))
      (by norm_num)
  have hT1 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtTh_quad D N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Raw.Def46.FtTh_quad D N Z j).g l sl t y) :=
    pres_Ppos_parity hq
  have hT2 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtTh_taylor B D N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Raw.Def46.FtTh_taylor B D N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_smulFun_parity (a := fun t x ↦ pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x)
        (τ := 1)
        (fun y ↦ by
          show pd 0 (B.PMTh M t) (-y) - pd 0 (B.PMTh 1 t) (-y) =
              1 * (pd 0 (B.PMTh M t) y - pd 0 (B.PMTh 1 t) y)
          rw [hPMTh M 0 y, hPMTh 1 0 y]; ring) (hUMj 0))
      (pres_smulFun_parity (a := fun t x ↦ pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x)
              (τ := 1)
        (fun y ↦ by
          show pd 1 (B.PMTh M t) (-y) - pd 1 (B.PMTh 1 t) (-y) =
              1 * (pd 1 (B.PMTh M t) y - pd 1 (B.PMTh 1 t) y)
          rw [hPMTh M 1 y, hPMTh 1 1 y]; ring) (hUMj 1)))
      (by norm_num)
  have hT3 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtTh_frozen B D N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Raw.Def46.FtTh_frozen B D N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_smulFun_parity (a := fun t _ ↦ B.G t 0) (τ := 1) (fun _ ↦ by ring)
        (pres_add_parity (hUMj 0)
          (pres_neg_parity (uFrPres_parity (ξ := D.xi N) (hZ j).2 0))))
      (pres_smulFun_parity (a := fun t _ ↦ B.G t 1) (τ := 1) (fun _ ↦ by ring)
        (pres_add_parity (hUMj 1)
          (pres_neg_parity (uFrPres_parity (ξ := D.xi N) (hZ j).2 1)))))
      (by norm_num)
  have hT4 : (∀ (l : ℕ) (sl : Fin 2) (y : R2),
      (Raw.Def46.FtTh_transport (M := M) B Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Raw.Def46.FtTh_transport (M := M) B Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_smulFun_parity (a := fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0) (τ := -1)
        (fun y ↦ by
          change B.PMU M t (-y) 0 - B.PMU 1 t (-y) 0 = -1 * (B.PMU M t y 0 - B.PMU 1 t y 0)
          rw [hPMU M 0 y, hPMU 1 0 y]; ring)
        (presGradCoeff_parity (hZ j).1 0))
      (pres_smulFun_parity (a := fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1) (τ := -1)
        (fun y ↦ by
          change B.PMU M t (-y) 1 - B.PMU 1 t (-y) 1 = -1 * (B.PMU M t y 1 - B.PMU 1 t y 1)
          rw [hPMU M 1 y, hPMU 1 1 y]; ring)
        (presGradCoeff_parity (hZ j).1 1)))
      (by norm_num)
  have hThS : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtTh B D N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Raw.Def46.FtTh B D N Z j).g l sl t y) :=
    pres_add_parity
      (pres_add_parity (pres_add_parity hT1 hT2) hT3) hT4
  have hqO : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.quadOm D N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Raw.Def46.quadOm D N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_dot_parity hUMj
        (fun m ↦ presGrad_parity (N := N) hX (omToTrig_parity (hS j).2) m))
      (pres_dot_parity hUMs
        (fun m ↦ presGrad_parity (N := N) hX (omToTrig_parity (hZ j).2) m)))
      (by norm_num)
  have hO1 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtOm_quad D N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Raw.Def46.FtOm_quad D N Z j).g l sl t y) :=
    pres_Ppos_parity hqO
  have hO2 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtOm_taylor B D N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Raw.Def46.FtOm_taylor B D N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_smulFun_parity (a := fun t x ↦ pd 0 (B.PMOm M t) x) (τ := -1)
        (fun y ↦ by
          show pd 0 (B.PMOm M t) (-y) = -1 * pd 0 (B.PMOm M t) y
          rw [hPMOm M 0 y]; ring) (hUMj 0))
      (pres_smulFun_parity (a := fun t x ↦ pd 1 (B.PMOm M t) x) (τ := -1)
        (fun y ↦ by
          show pd 1 (B.PMOm M t) (-y) = -1 * pd 1 (B.PMOm M t) y
          rw [hPMOm M 1 y]; ring) (hUMj 1)))
      (by norm_num)
  have hO3 : (∀ (l : ℕ) (sl : Fin 2) (y : R2),
      (Raw.Def46.FtOm_transport (M := M) B Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Raw.Def46.FtOm_transport (M := M) B Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_smulFun_parity (a := fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0) (τ := -1)
        (fun y ↦ by
          change B.PMU M t (-y) 0 - B.PMU 1 t (-y) 0 = -1 * (B.PMU M t y 0 - B.PMU 1 t y 0)
          rw [hPMU M 0 y, hPMU 1 0 y]; ring)
        (presGradCoeff_parity (omToTrig_parity (hZ j).2) 0))
      (pres_smulFun_parity (a := fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1) (τ := -1)
        (fun y ↦ by
          change B.PMU M t (-y) 1 - B.PMU 1 t (-y) 1 = -1 * (B.PMU M t y 1 - B.PMU 1 t y 1)
          rw [hPMU M 1 y, hPMU 1 1 y]; ring)
        (presGradCoeff_parity (omToTrig_parity (hZ j).2) 1)))
      (by norm_num)
  have hO4 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtOm_torqueCurv κ D N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Raw.Def46.FtOm_torqueCurv κ D N Z j).g l sl t y) :=
    raw_parity_aux_TqC κ hX (hZ j).1
  have hO5 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtOm_torqueEnv κ Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Raw.Def46.FtOm_torqueEnv κ Z j).g l sl t y) :=
    raw_parity_aux_TqE κ (hZ j).1
  have hOmS : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Raw.Def46.FtOmTrig B κ D N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Raw.Def46.FtOmTrig B κ D N Z j).g l sl t y) :=
    pres_add_parity (pres_add_parity (pres_add_parity
      (pres_add_parity hO1 hO2) hO3) hO4) hO5
  exact ⟨hThS, parity_congr (trigToOm_parity hOmS) (by norm_num)⟩

/-- Every piece `Raw.pieceFam` of the raw layer has parity `(-1)^sl` in temperature and vorticity,
by induction on the piece index. -/
private theorem raw_parity_aux_fam (Pr : Profiles) (p : LayerParams) (κ Nprev : ℝ) (B : Background)
    (D : KinData p.M) (τ : ℝ)
    (hTh : ∀ t ∈ Icc B.tIn τ, Analysis.IsOdd (B.Th t))
    (hU : ∀ t ∈ Icc B.tIn τ, ∀ x, B.U t (-x) = -B.U t x)
    (hOm : ∀ t ∈ Icc B.tIn τ, Analysis.IsEven (B.Om t))
    (hX : ∀ t ∈ Icc B.tIn τ, Analysis.IsOdd (D.X t)) :
    ∀ (j i : ℕ), ∀ s ∈ Icc B.tIn τ,
      ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Raw.pieceFam Pr p B κ D Nprev j i).th).g l sl s (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Raw.pieceFam Pr p B κ D Nprev j i).th).g l sl s y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Raw.pieceFam Pr p B κ D Nprev j i).om).g l sl s (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Raw.pieceFam Pr p B κ D Nprev j i).om).g l sl s y)) := by
  have hf : Analysis.IsEven Pr.f := by
    intro x
    calc Pr.f (-x) = Pr.f (!₂[-(x 0), -(x 1)]) := by congr 1; ext i; fin_cases i <;> simp
      _ = Pr.f (!₂[-((!₂[x 0, -(x 1)] : R2) 0), (!₂[x 0, -(x 1)] : R2) 1]) := rfl
      _ = Pr.f (!₂[x 0, -(x 1)]) := Pr.hf.even1 _
      _ = Pr.f x := Pr.hf.even2 x
  intro j
  induction j with
  | zero =>
      intro i s _
      exact ⟨pres_zero_parity s 1, pres_zero_parity s 1⟩
  | succ j ih =>
      intro i s hs
      simp only [Raw.pieceFam]
      split_ifs with h1 h2 h3
      · exact ih i s hs
      · exact pres2_smulTime_parity (ramp Pr B Nprev)
          (raw_parity_aux_Sol B κ D p.N B.tIn (seedMode_parity hf p B.tIn).1
            (seedMode_parity hf p B.tIn).2 s)
      · exact raw_parity_aux_Duh B κ D p.N τ
          (fun s' hs' ↦ pres2_neg_parity
            (raw_parity_aux_Ft B κ D p.N (hTh s' hs') (hU s' hs') (hOm s' hs') (hX s' hs')
              (fun i ↦ ih i s' hs') j)) hs
      · exact ⟨pres_zero_parity s 1, pres_zero_parity s 1⟩

/-- Parity of one raw layer. If the background temperature is odd, its velocity odd, its vorticity
even and the phase odd on `[tIn, τ]`, then the raw layer temperature is odd, its vorticity pieces
and vorticity are even, its velocity is odd and so vanishes at the origin. -/
private theorem raw_parity (Pr : Profiles) (p : LayerParams) (κ Nprev : ℝ) (B : Background)
    (D : KinData p.M) (τ : ℝ)
    (hTh : ∀ t ∈ Icc B.tIn τ, Analysis.IsOdd (B.Th t))
    (hU : ∀ t ∈ Icc B.tIn τ, ∀ x, B.U t (-x) = -B.U t x)
    (hOm : ∀ t ∈ Icc B.tIn τ, Analysis.IsEven (B.Om t))
    (hX : ∀ t ∈ Icc B.tIn τ, Analysis.IsOdd (D.X t)) :
    (∀ t ∈ Icc B.tIn τ, Analysis.IsOdd (Raw.thetaLayer Pr p B κ D Nprev t)) ∧
    (∀ t ∈ Icc B.tIn τ, Analysis.IsEven (Raw.omegaPieces Pr p B κ D Nprev t)) ∧
    (∀ t ∈ Icc B.tIn τ, Analysis.IsEven (Raw.omegaLayer Pr p B κ D Nprev t)) ∧
    (∀ t ∈ Icc B.tIn τ, ∀ x, Raw.uLayer Pr p B κ D Nprev t (-x) =
      -Raw.uLayer Pr p B κ D Nprev t x) ∧
    (∀ t ∈ Icc B.tIn τ, Raw.uLayer Pr p B κ D Nprev t 0 = 0) := by
  have hfam := raw_parity_aux_fam Pr p κ Nprev B D τ hTh hU hOm hX
  have hreal : ∀ t ∈ Icc B.tIn τ, ∀ j,
      Analysis.IsOdd (Pres2.realTh D.X p.N (Raw.piece Pr p B κ D Nprev j) t) ∧
      Analysis.IsEven (Pres2.realOm D.X p.N (Raw.piece Pr p B κ D Nprev j) t) := by
    intro t ht j
    have hP := hfam j j t ht
    exact realTh_odd_realOm_even (N := p.N) (hX t ht) hP.1 hP.2
  have hθ : ∀ t ∈ Icc B.tIn τ, Analysis.IsOdd (Raw.thetaLayer Pr p B κ D Nprev t) := by
    intro t ht x
    unfold Raw.thetaLayer
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (hreal t ht j).1 x
  have hωp : ∀ t ∈ Icc B.tIn τ, Analysis.IsEven (Raw.omegaPieces Pr p B κ D Nprev t) := by
    intro t ht x
    unfold Raw.omegaPieces
    exact Finset.sum_congr rfl fun j _ ↦ (hreal t ht j).2 x
  have hχ : Analysis.IsEven Pr.χc := fun x ↦ Pr.hχc.even x
  have hω : ∀ t ∈ Icc B.tIn τ, Analysis.IsEven (Raw.omegaLayer Pr p B κ D Nprev t) := by
    intro t ht x
    unfold Raw.omegaLayer
    rw [hωp t ht x, hχ x]
  have hu : ∀ t ∈ Icc B.tIn τ, ∀ x, Raw.uLayer Pr p B κ D Nprev t (-x) =
      -Raw.uLayer Pr p B κ D Nprev t x := by
    intro t ht x
    unfold Raw.uLayer
    exact biotSavart_neg_of_even (hω t ht) x
  refine ⟨hθ, hωp, hω, hu, fun t ht ↦ ?_⟩
  have h := hu t ht 0
  rw [neg_zero] at h
  have : (2 : ℝ) • Raw.uLayer Pr p B κ D Nprev t 0 = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

namespace Tower

variable (F : Frame) (κ : ℝ) (Pr : Profiles)

/-- A polynomial with zero coefficients in every even total degree is an odd function. -/
private theorem solution_site_stagnation_aux_evalOdd {l : ℕ} (G : Analysis.Poly l)
    (hG : ∀ ij : Analysis.Idx l, Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) → G ij = 0) :
    Analysis.IsOdd (Analysis.Poly.eval G) := by
  intro x
  unfold Analysis.Poly.eval
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rcases Nat.even_or_odd ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) with he | ho
  · rw [hG ij he]; simp
  · have h : ((-x) 0) ^ (ij.1.1 : ℕ) * ((-x) 1) ^ (ij.1.2 : ℕ) =
        -((x 0) ^ (ij.1.1 : ℕ) * (x 1) ^ (ij.1.2 : ℕ)) := by
      rw [PiLp.neg_apply, PiLp.neg_apply, neg_pow, neg_pow (x 1)]
      rw [show (-1 : ℝ) ^ (ij.1.1 : ℕ) * x 0 ^ (ij.1.1 : ℕ) *
          ((-1) ^ (ij.1.2 : ℕ) * x 1 ^ (ij.1.2 : ℕ)) =
        ((-1 : ℝ) ^ ((ij.1.1 : ℕ) + (ij.1.2 : ℕ))) *
          (x 0 ^ (ij.1.1 : ℕ) * x 1 ^ (ij.1.2 : ℕ)) by rw [pow_add]; ring,
        ho.neg_one_pow]
      ring
    rw [mul_assoc (G ij), h]; ring

/-- An odd polynomial has zero coefficients in every even total degree. -/
private theorem solution_site_stagnation_aux_coeffOdd {l : ℕ} (G : Analysis.Poly l)
    (hG : Analysis.IsOdd (Analysis.Poly.eval G)) :
    ∀ ij : Analysis.Idx l, Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) → G ij = 0 := by
  intro ij he
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Analysis.Poly.eval G) := Analysis.D3_2_equiv_aux2 G
  obtain ⟨j', hj'⟩ := he
  have h := Analysis.R3_even_derivs_vanish (Analysis.Poly.eval G) hsm hG j' ij.1.1 (by omega)
  have hidx : 2 * j' - (ij.1.1 : ℕ) = (ij.1.2 : ℕ) := by omega
  rw [hidx] at h
  have hjet := congrFun (Analysis.D3_1_jet_eval l G) ij
  simp only [Analysis.jet] at hjet
  rw [← hjet]
  exact h

/-- Coefficients of the even-degree part of a polynomial: they are those of `G` in even total degree
and zero otherwise. -/
private theorem solution_site_stagnation_aux_coeffEven {l : ℕ} (G : Analysis.Poly l) (p q : ℕ) :
    Analysis.Poly.coeff (fun ij : Analysis.Idx l ↦
      if Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) then G ij else 0) p q =
      if Even (p + q) then Analysis.Poly.coeff G p q else 0 := by
  unfold Analysis.Poly.coeff
  split_ifs with h1 h2 h2 <;> simp_all

/-- If the velocity jet vanishes in every even total degree, then `truncField` commutes with keeping
the even-degree part of the phase. -/
private theorem solution_site_stagnation_aux_truncEven (k l : ℕ) (u : ℝ → R2 → R2) (t : ℝ)
    (hu : ∀ (m : Fin 2) (a b : ℕ), Even (a + b) → Analysis.truncJet k (u t) m a b = 0)
    (G : Analysis.Poly l) :
    Analysis.truncField k l u t (fun ij : Analysis.Idx l ↦
      if Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) then G ij else 0) =
      fun ij : Analysis.Idx l ↦ if Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) then
        Analysis.truncField k l u t G ij else 0 := by
  funext ij
  set Ge : Analysis.Poly l := fun ij : Analysis.Idx l ↦
      if Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) then G ij else 0 with hGe
  have hce : ∀ p q, Analysis.Poly.coeff Ge p q =
      if Even (p + q) then Analysis.Poly.coeff G p q else 0 :=
    fun p q ↦ by rw [hGe]; exact solution_site_stagnation_aux_coeffEven G p q
  obtain ⟨⟨i', j'⟩, hij⟩ := ij
  set i : ℕ := i'.val
  set j : ℕ := j'.val
  simp only [Analysis.truncField, Analysis.Poly.ofFn]
  change -(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          Analysis.truncJet k (u t) 0 a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
            Ge.coeff (i - a + 1) (j - b) / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b)))
      -(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          Analysis.truncJet k (u t) 1 a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
            Ge.coeff (i - a) (j - b + 1) / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))) =
    if Even (i + j) then
      -(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          Analysis.truncJet k (u t) 0 a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
            G.coeff (i - a + 1) (j - b) / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b)))
      -(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          Analysis.truncJet k (u t) 1 a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
            G.coeff (i - a) (j - b + 1) / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b)))
    else 0
  split_ifs with hpar
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      have ha' := Finset.mem_range.1 ha
      have hb' := Finset.mem_range.1 hb
      rcases Nat.even_or_odd (a + b) with he | ho
      · rw [hu 0 a b he]; simp
      · have hev : Even (i - a + 1 + (j - b)) := by grind
        rw [hce, ite_eq_left hev]
    · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      have ha' := Finset.mem_range.1 ha
      have hb' := Finset.mem_range.1 hb
      rcases Nat.even_or_odd (a + b) with he | ho
      · rw [hu 1 a b he]; simp
      · have hev : Even (i - a + (j - b + 1)) := by grind
        rw [hce, ite_eq_left hev]
  · have h0 : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
        Analysis.truncJet k (u t) 0 a b *
          ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
            Ge.coeff (i - a + 1) (j - b) /
              ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b)) = 0 := by
      grind
    have h1 : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
        Analysis.truncJet k (u t) 1 a b *
          ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
            Ge.coeff (i - a) (j - b + 1) /
              ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b)) = 0 := by
      intro a ha b hb
      have ha' := Finset.mem_range.1 ha
      have hb' := Finset.mem_range.1 hb
      rcases Nat.even_or_odd (a + b) with he | ho
      · rw [hu 1 a b he]; simp
      · rw [hce, ite_eq_right]
        · simp
        · rintro ⟨r, hr⟩
          obtain ⟨s, hs⟩ := ho
          exact hpar ⟨r + s, by omega⟩
    rw [Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ h0 a ha b hb,
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ h1 a ha b hb]
    ring

/-- The truncated jet of a smooth odd velocity field vanishes in every even total degree. -/
private theorem solution_site_stagnation_aux_truncJetEven (k : ℕ) {U : R2 → R2}
    (hsm : ∀ m : Fin 2, ContDiff ℝ ∞ (fun x ↦ U x m))
    (hodd : ∀ x, U (-x) = -U x) :
    ∀ (m : Fin 2) (a b : ℕ), Even (a + b) → Analysis.truncJet k U m a b = 0 := by
  intro m a b he
  unfold Analysis.truncJet
  split_ifs with h
  · unfold Analysis.vjet
    obtain ⟨j', hj'⟩ := he
    have hoddm : Analysis.IsOdd (fun x ↦ U x m) := fun x ↦ by cas
    have h1 := Analysis.R3_even_derivs_vanish (fun x ↦ U x m) (hsm m) hoddm j' a (by omega)
    rwa [show 2 * j' - a = b by omega] at h1
  · rfl

/-- If the velocity jets vanish in every even total degree, then the phase equation keeps the
even-degree coefficients of the phase at zero once they start at zero. -/
private theorem solution_site_stagnation_aux_evenZero (M : ℕ) (U : ℝ → R2 → R2)
    (t₀ T' : ℝ) (ht : t₀ ≤ T')
    (X : ℝ → Analysis.Poly M)
    (hU : ∀ t ∈ Icc t₀ T', ∀ (m : Fin 2) (a b : ℕ), Even (a + b) →
      Analysis.truncJet M (U t) m a b = 0)
    (hJ : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ M →
      ContinuousOn (fun t ↦ Analysis.truncJet M (U t) m p q) (Icc t₀ T'))
    (hX : ∀ t ∈ Icc t₀ T', HasDerivWithinAt X (Analysis.truncField M M U t (X t)) (Icc t₀ T') t)
    (h0 : ∀ ij : Analysis.Idx M, Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) → X t₀ ij = 0) :
    ∀ t ∈ Icc t₀ T', ∀ ij : Analysis.Idx M, Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) → X t ij = 0 := by
  set E : ℝ → Analysis.Poly M :=
    fun t ij ↦ if Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) then X t ij else 0 with hE
  have hEeq : ∀ t ∈ Icc t₀ T',
      HasDerivWithinAt E (Analysis.truncField M M U t (E t)) (Icc t₀ T') t := by
    intro t ht'
    have hTE : Analysis.truncField M M U t (E t) =
        fun ij : Analysis.Idx M ↦ if Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ)) then
          Analysis.truncField M M U t (X t) ij else 0 :=
      solution_site_stagnation_aux_truncEven M M U t (hU t ht') (X t)
    rw [hTE]
    refine hasDerivWithinAt_pi.2 fun ij ↦ ?_
    have hc := hasDerivWithinAt_pi.1 (hX t ht') ij
    by_cases hpar : Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ))
    · simp only [hE, hpar, ite_true]
      exact hc
    · simp only [hE, hpar, ite_false]
      exact hasDerivWithinAt_const _ _ _
  set Jf : ℝ → ℝ := fun t ↦ ∑ m : Fin 2, ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
    |Analysis.truncJet M (U t) m p q|
  have hJc : ContinuousOn Jf (Icc t₀ T') := by
    refine continuousOn_finsetSum _ fun m _ ↦ continuousOn_finsetSum _ fun p _ ↦
      continuousOn_finsetSum _ fun q _ ↦ ?_
    by_cases hpq : p + q ≤ M
    · exact (hJ m p q hpq).norm
    · have hz : ∀ t, Analysis.truncJet M (U t) m p q = 0 := fun t ↦ by
        unfold Analysis.truncJet; rw [ite_eq_right hpq]
      simp only [hz, abs_zero]; exact continuousOn_const
  obtain ⟨tm, -, htm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht) hJc
  have hbound : ∀ t ∈ Icc t₀ T', ∀ (m : Fin 2) (p q : ℕ), p + q ≤ M →
      |Analysis.truncJet M (U t) m p q| ≤ Jf tm := by
    intro t ht' m p q hpq
    refine le_trans ?_ (htm ht')
    change |Analysis.truncJet M (U t) m p q| ≤ ∑ m : Fin 2, ∑ p ∈ Finset.range (M + 1),
        ∑ q ∈ Finset.range (M + 1),
      |Analysis.truncJet M (U t) m p q|
    have h3 : |Analysis.truncJet M (U t) m p q| ≤ ∑ q' ∈ Finset.range (M + 1),
        |Analysis.truncJet M (U t) m p q'| :=
      Finset.single_le_sum (f := fun q' ↦ |Analysis.truncJet M (U t) m p q'|)
            (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have h2 : ∑ q' ∈ Finset.range (M + 1), |Analysis.truncJet M (U t) m p q'| ≤
        ∑ p' ∈ Finset.range (M + 1), ∑ q' ∈ Finset.range (M + 1),
          |Analysis.truncJet M (U t) m p' q'| :=
      Finset.single_le_sum (f := fun p' ↦ ∑ q' ∈ Finset.range (M + 1),
        |Analysis.truncJet M (U t) m p' q'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega))
    have h1 : ∑ p' ∈ Finset.range (M + 1), ∑ q' ∈ Finset.range (M + 1),
        |Analysis.truncJet M (U t) m p' q'| ≤
        ∑ m' : Fin 2, ∑ p' ∈ Finset.range (M + 1), ∑ q' ∈ Finset.range (M + 1),
          |Analysis.truncJet M (U t) m' p' q'| :=
      Finset.single_le_sum (f := fun m' ↦ ∑ p' ∈ Finset.range (M + 1), ∑ q' ∈ Finset.range (M + 1),
          |Analysis.truncJet M (U t) m' p' q'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ m)
    exact h3.trans (h2.trans h1)
  obtain ⟨C, hC0, hC⟩ := truncField_sub_le M M
  have hlip : ∀ t ∈ Ico t₀ T',
      LipschitzOnWith (Real.toNNReal (C * Jf tm)) (Analysis.truncField M M U t) univ := by
    intro t ht'
    refine LipschitzOnWith.of_dist_le_mul fun G₁ _ G₂ _ ↦ ?_
    have h :=
      (hC U U t G₁ G₂ (Jf tm) 0 (hbound t (Ico_subset_Icc_self ht'))
          (hbound t (Ico_subset_Icc_self ht'))
      (fun m p q _ ↦ by simp)).1
    have hJ0 : 0 ≤ Jf tm := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hC0 hJ0)]
    rw [mul_zero, add_zero] at h
    rw [mul_assoc]; exact h
  have hz : ∀ t, Analysis.truncField M M U t 0 = 0 := fun t ↦ by
    funext ij
    simp [Analysis.truncField, Analysis.Poly.ofFn, Analysis.Poly.coeff]
  have hE0 : E t₀ = 0 := by
    funext ij
    by_cases hpar : Even ((ij.1.1 : ℕ) + (ij.1.2 : ℕ))
    · simp only [hE, hpar, ite_true]; exact h0 ij hpar
    · simp only [hE, hpar, ite_false]; rfl
  have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun t G ↦ Analysis.truncField M M U t G)
      (s := fun _ ↦ univ)
    hlip (fun t ht' ↦ (hEeq t ht').continuousWithinAt)
    (fun t ht' ↦ (hEeq t (Ico_subset_Icc_self ht')).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht'.2) (Icc_subset_Icc_left ht'.1)))
    (fun _ _ ↦ mem_univ _) continuousOn_const
    (fun t _ ↦ by
      change HasDerivWithinAt (fun _ : ℝ ↦ (0 : Analysis.Poly M))
          (Analysis.truncField M M U t 0) (Ici t) t
      rw [hz]; exact hasDerivWithinAt_const _ _ _)
    (fun _ _ ↦ mem_univ _) hE0
  intro t ht' ij hpar
  have h := congrFun (huniq ht') ij
  simp only [hE, hpar, ite_true] at h
  exact h

/-- The base layer is odd in temperature, even in vorticity and odd in velocity. -/
private theorem solution_site_stagnation_aux_base (f : ℝ → E F) (s : ℝ) :
    Analysis.IsOdd ((baseLF F Pr f).th s) ∧ Analysis.IsEven ((baseLF F Pr f).om s) ∧
      ∀ x, (baseLF F Pr f).u s (-x) = -(baseLF F Pr f).u s x := by
  have hrot : ∀ (a : ℝ) (x : R2), Tower.rot a (-x) = -Tower.rot a x := by
    intro a x
    unfold Tower.rot
    simp only [PiLp.neg_apply, mul_neg, neg_add, sub_neg_eq_add]
    module
  have hχ : ∀ (a : ℝ) (x : R2), Pr.χ0 (Tower.rot a (-x)) = Pr.χ0 (Tower.rot a x) := fun a x ↦ by
    rw [hrot, Pr.hχ.even]
  have hbpsi : ∀ z : R2,
      (-(Om0Of F f s / F.base.N0 ^ 2) * Real.cos (inner ℝ (F.base.N0 • frameE2 (ψOf F f s)) (-z)) *
          Pr.χ0 (Tower.rot (-(ψOf F f s)) (-z))) =
        1 * (-(Om0Of F f s / F.base.N0 ^ 2) *
          Real.cos (inner ℝ (F.base.N0 • frameE2 (ψOf F f s)) z) *
          Pr.χ0 (Tower.rot (-(ψOf F f s)) z)) := by
    intro z
    rw [inner_neg_right, Real.cos_neg, hχ]; ring
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · change F.base.Theta0 * Real.sin (inner ℝ (F.base.N0 • frameE2 (ψOf F f s)) (-x)) *
        Pr.χ0 (Tower.rot (-(ψOf F f s)) (-x)) =
      -(F.base.Theta0 * Real.sin (inner ℝ (F.base.N0 • frameE2 (ψOf F f s)) x) *
        Pr.χ0 (Tower.rot (-(ψOf F f s)) x))
    rw [inner_neg_right, Real.sin_neg, hχ]; ring
  · change curl2 (perpGrad (fun x ↦ -(Om0Of F f s / F.base.N0 ^ 2) *
          Real.cos (inner ℝ (F.base.N0 • frameE2 (ψOf F f s)) x) *
            Pr.χ0 (Tower.rot (-(ψOf F f s)) x))) (-x) =
      curl2 (perpGrad (fun x ↦ -(Om0Of F f s / F.base.N0 ^ 2) *
          Real.cos (inner ℝ (F.base.N0 • frameE2 (ψOf F f s)) x) *
            Pr.χ0 (Tower.rot (-(ψOf F f s)) x))) x
    set v := perpGrad (fun x ↦ -(Om0Of F f s / F.base.N0 ^ 2) *
          Real.cos (inner ℝ (F.base.N0 • frameE2 (ψOf F f s)) x) *
            Pr.χ0 (Tower.rot (-(ψOf F f s)) x))
    have hvodd : ∀ z, v (-z) = -v z := fun z ↦ perpGrad_neg_of_even hbpsi z
    have h1 : ∀ z, (fun y ↦ v y 1) (-z) = (-1) * (fun y ↦ v y 1) z := fun z ↦ by cas
    have h0 : ∀ z, (fun y ↦ v y 0) (-z) = (-1) * (fun y ↦ v y 0) z := fun z ↦ by cas
    unfold curl2
    rw [(pd_comp_neg_of_parity h1 0).1 x, (pd_comp_neg_of_parity h0 1).1 x]
    ring
  · exact perpGrad_neg_of_even hbpsi x

/-- Parity along a solution of the tower equation. If the phases are odd up to `t₀` and solve the
phase equation with the full velocity on `[t₀, T']`, then the phases stay odd, every layer is odd in
temperature, even in vorticity and odd in velocity, and `Ufull` vanishes at the origin. -/
theorem solution_site_stagnation (φ : SteeringLaw F) (t₀ T' : ℝ) (f : ℝ → E F) (ht : t₀ ≤ T')
    (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t₀)
    (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hslice : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) T', ∀ q : Fin 2,
      ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr f (i.val + 1)).U t x q))
    (hFψ : ContinuousOn (fun t ↦ Fψ F κ Pr φ f t) (Icc t₀ T'))
    (hbgjets : ∀ i : Fin (F.k + 1), ∀ (q : Fin 2) (a b : ℕ), a + b ≤ (F.P (i.val + 1)).M →
      ContinuousOn (fun t ↦ (bg0 F κ Pr f (i.val + 1)).jU q a b t) (Icc (F.tIn (i.val + 1)) T'))
    (hhist : ∀ i : Fin (F.k + 1), ∀ s ∈ Icc (F.tIn (i.val + 1)) t₀,
      Analysis.IsOdd (Analysis.Poly.eval (XtOf F f i s)))
    (hX : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc t₀ T',
      HasDerivWithinAt (XtOf F f i)
        (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (Ufull F κ Pr φ f (i.val + 1)) t (XtOf F f i t))
        (Icc t₀ T') t) :
    (∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) T',
      Analysis.IsOdd (Analysis.Poly.eval (XtOf F f i t))) ∧
    (∀ n, n ≤ F.k + 1 → ∀ t ∈ Icc t₀ T', Ufull F κ Pr φ f n t 0 = 0) ∧
    (∀ n, n ≤ F.k + 1 → ∀ t ∈ Icc (F.tIn n) T', 0 ≤ t →
      Analysis.IsOdd ((fieldOf F κ Pr f n).th t) ∧ Analysis.IsEven ((fieldOf F κ Pr f n).om t) ∧
      ∀ x, (fieldOf F κ Pr f n).u t (-x) = -(fieldOf F κ Pr f n).u t x) := by
  have hH : ∀ z : R2, Pr.H (-z) = 1 * Pr.H z := fun z ↦ by
    rw [one_mul]; exact Pr.hH.radial _ _ (norm_neg z)
  obtain ⟨hHsm, -, -⟩ := tower_field_aux_H Pr
  have key : ∀ n, n ≤ F.k + 1 →
      (∀ j, j ≤ n → ∀ t ∈ Icc (F.tIn j) T',
        Analysis.IsOdd ((fieldOf F κ Pr f j).th t) ∧ Analysis.IsEven ((fieldOf F κ Pr f j).om t) ∧
          ∀ x, (fieldOf F κ Pr f j).u t (-x) = -(fieldOf F κ Pr f j).u t x) ∧
      (∀ j (hj : j < F.k + 1), j + 1 ≤ n → ∀ t ∈ Icc (F.tIn (j + 1)) T',
        Analysis.IsOdd (Analysis.Poly.eval (XtOf F f ⟨j, hj⟩ t))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun j hj t _ ↦ ?_, fun j hj hjn ↦ absurd hjn (by omega)⟩
      have hj0 : j = 0 := by omega
      subst hj0
      rw [(fieldOf_succ F κ Pr f 0 (by omega)).2.1]
      exact solution_site_stagnation_aux_base F Pr f t
    | succ n ih =>
      intro hn1
      have hn : n < F.k + 1 := by omega
      obtain ⟨ihF, ihX⟩ := ih (by omega)
      obtain ⟨hfs, -, hTh, hU, hOm⟩ := fieldOf_succ F κ Pr f n hn
      have hbgTh : ∀ t ∈ Icc (F.tIn (n + 1)) T', Analysis.IsOdd ((bg0 F κ Pr f (n + 1)).Th t) := by
        intro t ht' x
        rw [hTh t (-x), hTh t x, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦
          (ihF j (by have := Finset.mem_range.1 hj; omega) t
            ⟨(hmono j (n + 1) (by have := Finset.mem_range.1 hj; omega)).trans ht'.1, ht'.2⟩).1 x
      have hbgU : ∀ t ∈ Icc (F.tIn (n + 1)) T', ∀ x, (bg0 F κ Pr f (n + 1)).U t (-x) =
          -(bg0 F κ Pr f (n + 1)).U t x := by
        intro t ht' x
        rw [hU t (-x), hU t x, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦
          (ihF j (by have := Finset.mem_range.1 hj; omega) t
            ⟨(hmono j (n + 1) (by have := Finset.mem_range.1 hj; omega)).trans ht'.1, ht'.2⟩).2.2 x
      have hbgOm : ∀ t ∈ Icc (F.tIn (n + 1)) T', Analysis.IsEven ((bg0 F κ Pr f (n + 1)).Om t) := by
        intro t ht' x
        rw [hOm t (-x), hOm t x]
        exact Finset.sum_congr rfl fun j hj ↦
          (ihF j (by have := Finset.mem_range.1 hj; omega) t
            ⟨(hmono j (n + 1) (by have := Finset.mem_range.1 hj; omega)).trans ht'.1, ht'.2⟩).2.1 x
      have hUfodd : ∀ t ∈ Icc t₀ T', ∀ x, Ufull F κ Pr φ f (n + 1) t (-x) =
          -Ufull F κ Pr φ f (n + 1) t x := by
        intro t ht' x
        change Fψ F κ Pr φ f t • perpGrad Pr.H (-x) + (bg0 F κ Pr f (n + 1)).U t (-x) =
          -(Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f (n + 1)).U t x)
        rw [perpGrad_neg_of_even hH x,
            hbgU t ⟨(htIn (n + 1) hn1).trans ht'.1, ht'.2⟩ x, smul_neg, neg_add]
      have hUfsm : ∀ t ∈ Icc t₀ T', ∀ m : Fin 2,
          ContDiff ℝ ∞ (fun x ↦ Ufull F κ Pr φ f (n + 1) t x m) := by
        intro t ht' m
        have hs := hslice ⟨n, hn⟩ t ⟨(htIn (n + 1) hn1).trans ht'.1, ht'.2⟩ m
        change ContDiff ℝ ∞ (fun x ↦
            (Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f (n + 1)).U t x) m)
        have e1 : (fun x ↦ (Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f (n + 1)).U t x) m) =
            fun x ↦ Fψ F κ Pr φ f t * perpGrad Pr.H x m + (bg0 F κ Pr f (n + 1)).U t x m := by rfl
        rw [e1]
        exact (contDiff_const.mul (hHsm m)).add hs
      have hUeven : ∀ t ∈ Icc t₀ T', ∀ (m : Fin 2) (a b : ℕ), Even (a + b) →
          Analysis.truncJet (F.P (n + 1)).M (Ufull F κ Pr φ f (n + 1) t) m a b = 0 :=
        fun t ht' ↦ solution_site_stagnation_aux_truncJetEven _ (hUfsm t ht') (hUfodd t ht')
      have hJc : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (n + 1)).M →
          ContinuousOn (fun t ↦ Analysis.truncJet (F.P (n + 1)).M
            (Ufull F κ Pr φ f (n + 1) t) m p q)
            (Icc t₀ T') := by
        intro m p q hpq
        have hc : ContinuousOn (fun t ↦
            Fψ F κ Pr φ f t * Analysis.mixedPartial p q (fun x ↦ perpGrad Pr.H x m) 0 +
            (bg0 F κ Pr f (n + 1)).jU m p q t) (Icc t₀ T') :=
          (hFψ.mul continuousOn_const).add
            ((hbgjets ⟨n, hn⟩ m p q hpq).mono (Icc_subset_Icc_left (htIn (n + 1) hn1)))
        exact hc.congr fun t ht' ↦
          (tower_field_aux_Ufull F κ Pr φ f (n + 1) t
            (hslice ⟨n, hn⟩ t ⟨(htIn (n + 1) hn1).trans ht'.1, ht'.2⟩) _).1
            m p q hpq
      have hXodd : ∀ t ∈ Icc (F.tIn (n + 1)) T',
          Analysis.IsOdd (Analysis.Poly.eval (XtOf F f ⟨n, hn⟩ t)) := by
        intro t ht'
        rcases le_or_gt t t₀ with hle | hgt
        · exact hhist ⟨n, hn⟩ t ⟨ht'.1, hle⟩
        · have h0 := solution_site_stagnation_aux_coeffOdd _
              (hhist ⟨n, hn⟩ t₀ ⟨htIn (n + 1) hn1, le_rfl⟩)
          have hz := solution_site_stagnation_aux_evenZero (F.P (n + 1)).M
              (Ufull F κ Pr φ f (n + 1)) t₀ T' ht
            (XtOf F f ⟨n, hn⟩) hUeven hJc (hX ⟨n, hn⟩) h0 t ⟨hgt.le, ht'.2⟩
          exact solution_site_stagnation_aux_evalOdd _ hz
      refine ⟨fun j hj t ht' ↦ ?_, fun j hj hjn t ht' ↦ ?_⟩
      · rcases Nat.lt_or_ge j (n + 1) with hjlt | hjge
        · exact ihF j (by omega) t ht'
        · have hjeq : j = n + 1 := by omega
          subst hjeq
          rw [hfs]
          obtain ⟨hθ, -, hω, hu, -⟩ :=
            raw_parity Pr (F.P (n + 1)) κ (F.Nof n) (bg0 F κ Pr f (n + 1)) (kinOf F f ⟨n, hn⟩) T'
            hbgTh hbgU hbgOm (fun t ht'' ↦ hXodd t ht'')
          exact ⟨hθ t ht', hω t ht', hu t ht'⟩
      · rcases Nat.lt_or_ge (j + 1) (n + 1) with hjlt | hjge
        · exact ihX j hj (by omega) t ht'
        · have hjeq : j = n := by omega
          subst hjeq
          exact hXodd t ht'
  obtain ⟨hF, hXall⟩ := key (F.k + 1) le_rfl
  have hUodd : ∀ n, n ≤ F.k + 1 → ∀ t ∈ Icc t₀ T', ∀ x,
      Ufull F κ Pr φ f n t (-x) = -Ufull F κ Pr φ f n t x := by
    intro n hn t ht' x
    change Fψ F κ Pr φ f t • perpGrad Pr.H (-x) + (bg0 F κ Pr f n).U t (-x) =
      -(Fψ F κ Pr φ f t • perpGrad Pr.H x + (bg0 F κ Pr f n).U t x)
    rw [perpGrad_neg_of_even hH x, smul_neg, neg_add]
    congr 1
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      change (∑ i : Fin 0, (fieldsUpTo F κ Pr f 0 i).u t (-x)) =
          -(∑ i : Fin 0, (fieldsUpTo F κ Pr f 0 i).u t x)
      simp
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨-, -, -, hU, -⟩ := fieldOf_succ F κ Pr f n' (by omega)
      rw [hU t (-x), hU t x, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦
        (hF j (by have := Finset.mem_range.1 hj; omega) t
          ⟨(hmono j (n' + 1) (by have := Finset.mem_range.1 hj; omega)).trans
            ((htIn (n' + 1) hn).trans ht'.1), ht'.2⟩).2.2 x
  refine ⟨fun i t ht' ↦ hXall i.val i.isLt (by omega) t ht', fun n hn t ht' ↦
      ?_, fun n hn t ht' _ ↦ hF n hn t ht'⟩
  have h := hUodd n hn t ht' 0
  rw [neg_zero] at h
  have h2 : (2 : ℝ) • Ufull F κ Pr φ f n t 0 = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end Tower

/-- The curl of an odd planar vector field is even. -/
theorem layer_parity_aux_curl_even (u : R2 → R2) (hu : ∀ x, u (-x) = -u x) (x : R2) :
    curl2 u (-x) = curl2 u x := by
  have key : ∀ i j : Fin 2, pd i (fun y ↦ u y j) (-x) = pd i (fun y ↦ u y j) x := by
    intro i j
    have h1 := CurlInversion.pd_comp_neg (fun y ↦ u y j) i x
    have h2 : (fun y ↦ u (-y) j) = fun y ↦ -(u y j) := by funext y; rw [hu]; rfl
    have hneg : pd i (fun y ↦ -(u y j)) x = -pd i (fun y ↦ u y j) x := by
      unfold pd
      rw [show (fun y ↦ -(u y j)) = -(fun y ↦ u y j) from rfl, fderiv_neg]
      rfl
    rw [h2, hneg] at h1
    have : pd i (fun y ↦ u y j) (- -x) = pd i (fun y ↦ u y j) x := by rw [neg_neg]
    linarith [h1]
  unfold curl2; rw [key 0 1, key 1 0]

/-- Under `S4Hyp R p K`, the layer of the recipe `R` is odd in temperature, even in vorticity and
odd in velocity on `[tIn, τ]`. -/
theorem layer_parity (Pr : Profiles) (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B) (K : S4Const)
    (Nprev : ℝ) (hS4 : S4Hyp R p K) :
    ∀ t ∈ Icc B.tIn B.τ, Analysis.IsOdd (Layer.thetaLayer Pr p R Nprev t) ∧
    Analysis.IsEven (Layer.omegaLayer Pr p R Nprev t) ∧
      ∀ x, Layer.uLayer Pr p R Nprev t (-x) = -Layer.uLayer Pr p R Nprev t x := by
  have hwf := hS4.wf
  have hOm : ∀ t ∈ Icc B.tIn B.τ, Analysis.IsEven (B.Om t) := by
    intro t ht x; rw [hwf.Om_eq t ht (-x), hwf.Om_eq t ht x]; exact layer_parity_aux_curl_even _
        (hwf.oddU t ht) x
  have hX : ∀ t ∈ Icc B.tIn B.τ, Analysis.IsOdd (R.X t) := fun t ht ↦ (hS4.phaseHX t ht).odd
  obtain ⟨h1, -, h3, h4, -⟩ := raw_parity Pr p κ Nprev B R.kd B.τ hwf.oddTh hwf.oddU hOm hX
  intro t ht
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [thetaLayer_kd, thetaLayer_kd]; exact h1 t ht x
  · rw [omegaLayer_kd, omegaLayer_kd]; exact h3 t ht x
  · rw [uLayer_kd]; exact h4 t ht x

end Evolution
end BoussinesqBlowup

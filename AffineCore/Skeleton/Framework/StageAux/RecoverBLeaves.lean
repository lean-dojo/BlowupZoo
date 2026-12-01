/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.RecoverB
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.Angles
import AffineCore.Framework.ODE.Along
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Recovering the tilt boxes of the blend

Recovery leaves for two boxes of the blend of a later stage. The tilt of the layer below the newest
starts flat at `ta`, its rate is at most `α |tilt| + f₀`, and with `α (cc - ta) ≤ 1` the Grönwall
bound of `RecoverB` keeps it below `f₀ (cc - ta) e`, which is inside the recovered band when that is
below `phiPrevR tiltScale` (`phiPrev_recover`). The relative tilt of the newest layer drifts at rate
at most `D` and so stays in its recovered band (`varthetaTop_recover`). The vorticity of the layer
below drifts at most linearly (`omegaPrev_drift`).
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore.Skeleton.StageAux.RecoverBLeaves

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric

/-- The field without kick of a stage is `fieldWith` under the control with frozen data `0`. -/
theorem preField_eq_fieldWith (pd : ProtocolData) (j : ℕ) :
    (setupAt pd j).preField pd.pr pd.th =
      StageField.fieldWith pd.pr.eta (setupAt pd j).P
        (StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
          ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0)) := by rfl

/-- `|bcoef · Theta| ≤ |Aamp| · |tilt|` for a layer with nonnegative frequency. -/
theorem abs_bcoef_mul_Theta_le {m : ℕ} (P : Planting (m + 1)) (x : StageState (m + 1))
    (i : Fin (m + 1)) (hN : 0 ≤ P.Nlay i) :
    |Readings.bcoef P x i * x.Theta i| ≤ |Readings.Aamp P x i| * |tiltIdx P x i| := by
  have h1 := Angles.abs_zeta_one_le_norm_mul_abs_tilt P x i
  unfold Readings.bcoef Readings.Aamp Readings.Pamp tiltIdx
  rw [abs_mul, abs_mul, abs_of_nonneg hN, abs_mul, abs_mul, abs_of_nonneg hN,
    abs_of_nonneg (norm_nonneg _), abs_neg]
  have hΘ : 0 ≤ |x.Theta i| := abs_nonneg _
  calc P.Nlay i * |Readings.zeta P x i 0| * |x.Theta i|
      ≤ P.Nlay i * (‖Readings.zeta P x i‖ * |Real.arcsin (Readings.ehat P x i 0)|) * |x.Theta i| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hN) hΘ
    _ = P.Nlay i * ‖Readings.zeta P x i‖ * |x.Theta i| *
        |Real.arcsin (Readings.ehat P x i 0)| := by ring

/-- In the assumed blend boxes, the gradient amplitude of the layer below the newest is at most
`(1 + aPrevTolA) sigma (j - 1)^2`. -/
theorem abs_Aamp_prev_le {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h : (blendBoxes c pd j).InAssumed x) (hσ : 0 < sigAt pd (j - 1)) :
    |Readings.Aamp (setupAt pd j).P x (prevIdx j)| ≤
      (1 + c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 := by
  have hb := bound_of_inAssumed_blend h (spec_AratioPrev_mem_blend c pd j)
  simp only [specAratioPrev] at hb
  have hσ2 : 0 < sigAt pd (j - 1) ^ 2 := by positivity
  obtain ⟨hlo, hhi⟩ := hb
  rw [div_le_iff₀ hσ2] at hhi
  rw [le_div_iff₀ hσ2] at hlo
  rw [abs_le]
  constructor <;> nlinarith

/-- Along a blend run in the assumed boxes with the tilt of the layer below at most `Φ`, its
vorticity changes by at most `(1 + aPrevTolA) sigma (j - 1)^2 Φ (t - ta)`. -/
theorem omegaPrev_drift (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) {ta cc Φ : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) ta cc x)
    (hA : ∀ t ∈ Icc ta cc, (blendBoxes c pd j).InAssumed (x t))
    (hΦ : ∀ t ∈ Icc ta cc, |tiltIdx (setupAt pd j).P (x t) (prevIdx j)| ≤ Φ)
    (hσ : 0 < sigAt pd (j - 1))
    (hN : 0 ≤ (setupAt pd j).P.Nlay (prevIdx j)) :
    ∀ t ∈ Icc ta cc, |(x t).Omega (prevIdx j) - (x ta).Omega (prevIdx j)| ≤
      (1 + c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Φ * (t - ta) := by
  rw [preField_eq_fieldWith] at hx
  have hcont := Along.continuousOn_Omega hx (prevIdx j)
  have hder : ∀ t ∈ Ioo ta cc, HasDerivAt (fun s ↦ (x s).Omega (prevIdx j))
      (Readings.bcoef (setupAt pd j).P (x t) (prevIdx j) * (x t).Theta (prevIdx j)) t :=
    fun t ht ↦ Along.hasDerivAt_Omega hx ht (prevIdx j)
  have hrate : ∀ t ∈ Ioo ta cc,
      |Readings.bcoef (setupAt pd j).P (x t) (prevIdx j) * (x t).Theta (prevIdx j)| ≤
        (1 + c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Φ := by
    intro t ht
    have ht' : t ∈ Icc ta cc := Ioo_subset_Icc_self ht
    have h1 := abs_bcoef_mul_Theta_le (setupAt pd j).P (x t) (prevIdx j) hN
    have h2 := abs_Aamp_prev_le (hA t ht') hσ
    have h3 := hΦ t ht'
    have h4 : 0 ≤ |tiltIdx (setupAt pd j).P (x t) (prevIdx j)| := abs_nonneg _
    calc _ ≤ _ := h1
      _ ≤ (1 + c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Φ :=
        mul_le_mul h2 h3 h4 ((abs_nonneg _).trans h2)
  intro t ht
  exact RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hcont hder hrate t ht

/-- In the admissible states of a later stage, the covector of the layer below the newest points
upward. -/
theorem zeta_prev_two_pos {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j) (hth : 0 ≤ pd.th.z2Lo)
    {x : StageState (j + 1)} (hx : x ∈ (setupAt pd j).U pd.th) :
    0 < Readings.zeta (setupAt pd j).P x (prevIdx j) 1 := by
  have h := (hx (prevIdx j)).2.2 (by change j + 1 ≤ (j - 1) + 2; omega)
  exact hth.trans_lt h

/-- If the tilt of the layer below the newest starts at `0` at `ta` and its rate is at most
`α |tilt| + f₀` with `α (cc - ta) ≤ 1`, it stays below `f₀ (cc - ta) e` on `[ta, cc]`. -/
theorem phiPrev_sharp_of_rate (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j)
    (hth : 0 ≤ pd.th.z2Lo) {ta cc α f₀ : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) ta cc x)
    (h0 : tiltIdx (setupAt pd j).P (x ta) (prevIdx j) = 0) (hα : 0 ≤ α) (hf₀ : 0 ≤ f₀)
    (hrate : ∀ t ∈ Ioo ta cc,
      |-(StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
          ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t (x t)) -
        Readings.SigmaIdx pd.pr.eta (setupAt pd j).P t (x t) (prevIdx j)| ≤
        α * |tiltIdx (setupAt pd j).P (x t) (prevIdx j)| + f₀)
    (hαℓ : α * (cc - ta) ≤ 1) :
    ∀ t ∈ Icc ta cc, |tiltIdx (setupAt pd j).P (x t) (prevIdx j)| ≤
      f₀ * (cc - ta) * Real.exp 1 := by
  have hU : ∀ s ∈ Icc ta cc, 0 < Readings.zeta (setupAt pd j).P (x s) (prevIdx j) 1 :=
    fun s hs ↦ zeta_prev_two_pos hj hth (hx.mem s hs)
  rw [preField_eq_fieldWith] at hx
  have h := RecoverB.tilt_abs_le_of_solvesOn hx (prevIdx j) hU h0 hα hf₀ hrate
  intro t ht
  have h1 := h t ht
  have hta : t - ta ≤ cc - ta := by linarith [ht.2]
  have ht0 : 0 ≤ t - ta := by linarith [ht.1]
  have h2 : f₀ * (t - ta) * Real.exp (α * (t - ta)) ≤ f₀ * (cc - ta) * Real.exp 1 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hta hf₀) _ (Real.exp_pos _).le
      (mul_nonneg hf₀ (ht0.trans hta))
    exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hta hα).trans hαℓ)
  exact h1.trans h2

/-- Recovery of the tilt box of the layer below the newest during the blend, when
`f₀ (cc - ta) e ≤ phiPrevR tiltScale`. -/
theorem phiPrev_recover (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j)
    (hth : 0 ≤ pd.th.z2Lo) {ta cc α f₀ : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) ta cc x)
    (h0 : tiltIdx (setupAt pd j).P (x ta) (prevIdx j) = 0) (hα : 0 ≤ α) (hf₀ : 0 ≤ f₀)
    (hrate : ∀ t ∈ Ioo ta cc,
      |-(StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
          ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t (x t)) -
        Readings.SigmaIdx pd.pr.eta (setupAt pd j).P t (x t) (prevIdx j)| ≤
        α * |tiltIdx (setupAt pd j).P (x t) (prevIdx j)| + f₀)
    (hαℓ : α * (cc - ta) ≤ 1)
    (hbudget : f₀ * (cc - ta) * Real.exp 1 ≤ c.phiPrevR * tiltScaleAt pd j) :
    ∀ t ∈ Icc ta cc, (specPhiPrevB c pd j).lo' ≤ (specPhiPrevB c pd j).f (x t) ∧
      (specPhiPrevB c pd j).f (x t) ≤ (specPhiPrevB c pd j).hi' := by
  intro t ht
  have habs := (phiPrev_sharp_of_rate pd j hj hth hx h0 hα hf₀ hrate hαℓ t ht).trans hbudget
  simp only [specPhiPrevB]
  exact ⟨by linarith [(abs_le.1 habs).1], (abs_le.1 habs).2⟩

/-- In the admissible states, the newest covector points upward. -/
theorem zeta_top_two_pos {pd : ProtocolData} {j : ℕ} (hth : 0 ≤ pd.th.z2Lo)
    {x : StageState (j + 1)} (hx : x ∈ (setupAt pd j).U pd.th) :
    0 < Readings.zeta (setupAt pd j).P x (Fin.last j) 1 := by
  have h := (hx (Fin.last j)).2.2 (by show j + 1 ≤ (Fin.last j).val + 2; simp)
  exact hth.trans_lt h

/-- In the admissible states with `lenLo ≥ 0`, every covector is nonzero. -/
theorem zeta_ne_zero_of_mem_U {pd : ProtocolData} {j : ℕ} (hth : 0 ≤ pd.th.lenLo)
    {x : StageState (j + 1)} (hx : x ∈ (setupAt pd j).U pd.th) (i : Fin (j + 1)) :
    Readings.zeta (setupAt pd j).P x i ≠ 0 := by
  have h := (hx i).2.1
  intro h0
  rw [h0, norm_zero] at h
  exact absurd (hth.trans_lt h) (lt_irrefl _)

/-- The relative tilt of the newest layer is its tilt minus the tilt of the layer below. -/
theorem varthetaIdx_last {j : ℕ} (hj : 1 ≤ j) (P : Planting (j + 1)) (x : StageState (j + 1)) :
    varthetaIdx P x (Fin.last j) = tiltIdx P x (Fin.last j) - tiltIdx P x (prevIdx j) := by
  unfold varthetaIdx
  have h : ¬ ((Fin.last j).val = 0) := by simp; omega
  rw [dite_eq_right h]
  rfl

/-- Recovery of the relative tilt box of the newest layer during the blend, when its drift rate `D`
over the blend stays within `vthTopDriftR tiltScale`. -/
theorem varthetaTop_recover (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j)
    (hth : 0 ≤ pd.th.z2Lo) (hthl : 0 ≤ pd.th.lenLo) {cc D : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th)
      ((setupAt pd j).ta pd.pr pd.th) cc x)
    (h0 : x ((setupAt pd j).ta pd.pr pd.th) = blendStart pd j)
    (hrate : ∀ t ∈ Ioo ((setupAt pd j).ta pd.pr pd.th) cc,
      |Readings.SigmaIdx pd.pr.eta (setupAt pd j).P t (x t) (prevIdx j) -
        Readings.SigmaIdx pd.pr.eta (setupAt pd j).P t (x t) (Fin.last j)| ≤ D)
    (hbudget : D * (cc - (setupAt pd j).ta pd.pr pd.th) ≤ c.vthTopDriftR * tiltScaleAt pd j) :
    ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) cc,
      (specVarthetaTopB c pd j).lo' ≤ (specVarthetaTopB c pd j).f (x t) ∧
        (specVarthetaTopB c pd j).f (x t) ≤ (specVarthetaTopB c pd j).hi' := by
  have hU2t := fun s hs ↦ zeta_top_two_pos hth (hx.mem s hs)
  have hU2p := fun s hs ↦ zeta_prev_two_pos hj hth (hx.mem s hs)
  have hne := fun i s hs ↦ zeta_ne_zero_of_mem_U hthl (hx.mem s hs) i
  rw [preField_eq_fieldWith] at hx
  have hcont : ContinuousOn (fun s ↦ varthetaIdx (setupAt pd j).P (x s) (Fin.last j))
      (Icc ((setupAt pd j).ta pd.pr pd.th) cc) := by
    simp only [varthetaIdx_last hj]
    exact (Along.continuousOn_tilt hx (Fin.last j) (fun s hs ↦ hne _ s hs)).sub
      (Along.continuousOn_tilt hx (prevIdx j) (fun s hs ↦ hne _ s hs))
  have hder : ∀ t ∈ Ioo ((setupAt pd j).ta pd.pr pd.th) cc,
      HasDerivAt (fun s ↦ varthetaIdx (setupAt pd j).P (x s) (Fin.last j))
        (Readings.SigmaIdx pd.pr.eta (setupAt pd j).P t (x t) (prevIdx j) -
          Readings.SigmaIdx pd.pr.eta (setupAt pd j).P t (x t) (Fin.last j)) t := by
    intro t ht
    simp only [varthetaIdx_last hj]
    exact Along.hasDerivAt_tilt_sub hx ht (prevIdx j) (Fin.last j)
      (hU2p t (Ioo_subset_Icc_self ht)) (hU2t t (Ioo_subset_Icc_self ht))
  intro t ht
  have hd := RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hcont hder hrate t ht
  rw [h0] at hd
  have hD : 0 ≤ D ∨ t = (setupAt pd j).ta pd.pr pd.th := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inr h.symm
    · obtain ⟨s, hs⟩ : ∃ s, s ∈ Ioo ((setupAt pd j).ta pd.pr pd.th) cc :=
        ⟨(((setupAt pd j).ta pd.pr pd.th) + t) / 2, by constructor <;> linarith [ht.2]⟩
      exact Or.inl ((abs_nonneg _).trans (hrate s hs))
  have hle : D * (t - (setupAt pd j).ta pd.pr pd.th) ≤ c.vthTopDriftR * tiltScaleAt pd j := by
    rcases hD with hD | hD
    · exact (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hD).trans hbudget
    · rw [hD, sub_self, mul_zero]
      have : 0 ≤ D * (cc - (setupAt pd j).ta pd.pr pd.th) := by
        rw [hD] at ht
        rcases eq_or_lt_of_le ht.2 with h | h
        · rw [← h, sub_self, mul_zero]
        · obtain ⟨s, hs⟩ : ∃ s, s ∈ Ioo ((setupAt pd j).ta pd.pr pd.th) cc :=
            ⟨(((setupAt pd j).ta pd.pr pd.th) + cc) / 2, by constructor <;> linarith⟩
          exact mul_nonneg ((abs_nonneg _).trans (hrate s hs)) (by linarith)
      linarith
  simp only [specVarthetaTopB]
  obtain ⟨h1, h2⟩ := abs_le.1 (hd.trans hle)
  exact ⟨by linarith, by linarith⟩

end AffineCore.Skeleton.StageAux.RecoverBLeaves

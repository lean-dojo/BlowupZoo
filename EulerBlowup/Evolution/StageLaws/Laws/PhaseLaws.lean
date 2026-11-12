/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave

public import EulerBlowup.Evolution.Tower.Field
public import BoussinesqBlowup.Evolution.StageLaws.StageLaw
import BoussinesqBlowup.ReducedSystem.Dressed.OverTiltFlow
import PDE.FDeriv.PartialDeriv
import CAS.CEGA
import BoussinesqBlowup.TowerEstimates.Reduced
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.RingTheory.PiTensorProduct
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
import Mathlib.Topology.Sheaves.Init

/-!
# The phase laws of a stage

We define the phase laws of a stage: the window law `lawW`, the steering rate that cancels the
strain of the parent, the open-loop law `lawO`, the over-tilt law `lawV` and the hold law `lawH`,
glued by phase into the steering law `lawU`. We also define the clamps `clampOp` and `clampC`, the
child coefficient `Cof` with its derivative `CdotBG`, and the frame `frameOf` and history
`historyOf` of the stage. Each phase law is regular in the sense of `LawReg`, uniformly over phase
data in the box (`lawW_reg`, `lawO_reg`, `lawV_reg`, `lawH_reg`), and `lawU` is the law of each
phase on that phase (`lawU_eq_on_phases`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.ReducedSystem
open BoussinesqBlowup.Evolution.Tower
    (PhaseData PhaseBox pNorm dPu dPC dHold slowOf svOf PsiProf dPsiS dPsiC bound_lipschitz_mul)

variable {g : RingGeom} (F : Frame g)

/-- The sum of the gradients of the older layers. -/
def sumOlder (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)) : R2 →L[ℝ] R2 :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (F.k + 1) ↦ i.val < F.k), J i

/-- The wave vector of the child layer `k + 1`: the linear part of its phase jet. -/
@[expose] def childXi (z : E F) : R2 := Analysis.Poly.linVec (z.2.2.2.2.2 (Fin.last F.k)).1

/-- The wave vector of the parent layer `k`. -/
@[expose] def parentXi (z : E F) : R2 :=
  if h : F.k = 0 then frameE2 z.1 else Analysis.Poly.linVec (z.2.2.2.2.2 ⟨F.k - 1, by omega⟩).1

/-- The clamp `(RJ / max |A| RJ) A`, which leaves operators of norm at most `RJ` alone and scales
the others down to norm `RJ`. -/
@[expose] def clampOp (RJ : ℝ) (A : R2 →L[ℝ] R2) : R2 →L[ℝ] R2 := (RJ / max ‖A‖ RJ) • A

/-- The clamp applied to each gradient of a family. -/
def clampGr (RJ : ℝ) (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)) : Fin (F.k + 1) → (R2 →L[ℝ] R2) :=
  fun i ↦ clampOp RJ (J i)

/-- The growth factor of the parent layer read from the state, 1 when `k = 0`. -/
@[expose] def growthOf (z : E F) : ℝ :=
  if h : F.k = 0 then 1 else ((z.2.2.2.2.2 ⟨F.k - 1, by omega⟩).2.2 (e 0)) 0

/-- The gradient amplitude of the parent read from the state. -/
@[expose] def AgradOf (z : E F) : ℝ :=
  if F.k = 0 then F.base.A0 else
  |Tower.TowerData.sgnAmp * (F.P F.k).thetaSeed * growthOf F z| * ‖(F.P F.k).N • parentXi F z‖

/-- The level `⟨ξ_child^⊥, ξ_parent⟩` of the two wave vectors. -/
@[expose] def level (z : E F) : ℝ := inner ℝ (perp (childXi F z)) (parentXi F z)

/-- The coefficient `ψ₀ ⟨ξ_child, ξ_parent⟩ / level`, the child coefficient of the stage. -/
@[expose] def Cof (ψ₀ : ℝ) (z : E F) : ℝ := ψ₀ * inner ℝ (childXi F z) (parentXi F z) / level F z

/-- The time derivative of `Cof` along the flow, in terms of the parent and child gradients `D₀`,
`D₁`. -/
@[expose] def CdotBG (ψ₀ lam : ℝ) (z : E F) (D₀ D₁ : R2 →L[ℝ] R2) : ℝ :=
  let ξ := childXi F z
  let η := parentXi F z
  let Nm := inner ℝ ξ η
  let Lv := max (level F z) lam
  let Nd := -inner ℝ ξ (D₁ η) - inner ℝ (D₀ ξ) η
  let Ld := inner ℝ ξ (D₁ (perp η)) - inner ℝ (D₀ (perp ξ)) η
  ψ₀ * ((Nd * Lv - Nm * Ld) / Lv ^ 2)

/-- The quarter turn as a linear map. -/
@[expose] def Jop : R2 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin !![(0 : ℝ), -1; 1, 0])

/-- The steering gradient at the child node, for unit rate. -/
@[expose] def steerS1 (z : E F) : R2 →L[ℝ] R2 :=
  vStGrad F (g.rad z.2.2.2.1) (z.2.2.2.2.1 (Fin.last (F.k + 1)) - z.2.2.2.1)

/-- The steering gradient at the parent node, for unit rate. -/
@[expose] def steerS0 (z : E F) : R2 →L[ℝ] R2 :=
  if h : F.k = 0 then Jop else vStGrad F (g.rad z.2.2.2.1) (z.2.2.2.2.1 ⟨F.k, by omega⟩ - z.2.2.2.1)

/-- The gradient at the child node from the gradient family. -/
@[expose] def Dhat1 (D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) : R2 →L[ℝ] R2 := D (Fin.last F.k)

/-- The gradient at the parent node, zero when `k = 0`. -/
@[expose] def Dhat0 (D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) : R2 →L[ℝ] R2 :=
  if h : F.k = 0 then 0 else D ⟨F.k - 1, by omega⟩

/-- The part of the derivative of `Cof` coming from the layer gradients. -/
@[expose] def Cdot0 (ψ₀ lam : ℝ) (z : E F) (D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) : ℝ :=
  CdotBG F ψ₀ lam z (Dhat0 F D) (Dhat1 F D)

/-- The part of the derivative of `Cof` per unit steering rate. -/
@[expose] def Cdot1 (ψ₀ lam : ℝ) (z : E F) : ℝ := CdotBG F ψ₀ lam z (steerS0 F z) (steerS1 F z)

/-- The derivative of `Cof` at steering rate `a`: `Cdot0 + a Cdot1`. -/
@[expose] def CdotAt (ψ₀ lam : ℝ) (z : E F) (D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) (a : ℝ) : ℝ :=
  CdotBG F ψ₀ lam z (Dhat0 F D + a • steerS0 F z) (Dhat1 F D + a • steerS1 F z)

/-- The denominator clamp `max d (1/2)`. -/
@[expose] def denClamp (d : ℝ) : ℝ := max d (1 / 2)

/-- The numerator of the window law: the parent strain `⟨ξ, D̂₀ ξ^⊥⟩ / |ξ|²` with clamped
gradients. -/
@[expose] def aW (RJ : ℝ) (z : E F) (D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) : ℝ :=
  inner ℝ (parentXi F z) (clampOp RJ (Dhat0 F D) (perp (parentXi F z))) / ‖parentXi F z‖ ^ 2

/-- The denominator of the window law: minus the steering strain of the parent wave vector. -/
@[expose] def sigW (z : E F) : ℝ :=
  -inner ℝ (parentXi F z) (steerS0 F z (perp (parentXi F z))) / ‖parentXi F z‖ ^ 2

/-- The window law `aW / denClamp sigW`: the steering rate that cancels the strain of the parent. -/
@[expose] def lawW (RJ : ℝ) : SteeringLaw F := fun _ z _ D ↦ aW F RJ z D / denClamp (sigW F z)

/-- The coefficient `Cof` clamped to `[Cfloor, Chi]`, with the level clamped below by `levFloor`. -/
@[expose] def clampC (pd : PhaseData) (z : E F) : ℝ :=
  min (max (pd.psi0 * inner ℝ (childXi F z) (parentXi F z) /
    max (level F z) pd.levFloor) pd.Cfloor) pd.Chi

/-- The open-loop law: the window law plus the flat manoeuvre step at rate `varpi`. -/
@[expose] def lawO (pd : PhaseData) (RJ : ℝ) : SteeringLaw F := fun t z _ D ↦
  (aW F RJ z D + pd.varpi * pd.psi0 * deriv flatStep (pd.varpi * (t - pd.manStart))) /
    denClamp (sigW F z)

/-- The over-tilt law, solving for the rate that makes the over-tilt control follow its schedule. -/
@[expose] def lawV (pd : PhaseData) (RJ : ℝ) : SteeringLaw F := fun t z _ D ↦
  (aW F RJ z D + pd.varpi * pd.psi0 * dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) +
      pd.psi0 * dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) * Cdot0 F pd.psi0 pd.levFloor z
        (clampGr F RJ D)) /
    denClamp (sigW F z - pd.psi0 * dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) *
      Cdot1 F pd.psi0 pd.levFloor z)

/-- The hold law after the over-tilt. -/
@[expose] def lawH (pd : PhaseData) (RJ : ℝ) : SteeringLaw F := fun _t z _ D ↦
  (aW F RJ z D + pd.psi0 * dHold pd (clampC F pd z) *
    Cdot0 F pd.psi0 pd.levFloor z (clampGr F RJ D)) /
    denClamp (sigW F z - pd.psi0 * dHold pd (clampC F pd z) * Cdot1 F pd.psi0 pd.levFloor z)

/-- The steering law of the stage, gluing `lawW`, `lawO`, `lawV` and `lawH` by phase. -/
@[expose] def lawU (pd : PhaseData) (RJ : ℝ) : SteeringLaw F := fun t z _ D ↦
  (aW F RJ z D + pd.varpi * dPsiS pd (slowOf pd t) (clampC F pd z) +
      dPsiC pd (slowOf pd t) (clampC F pd z) * Cdot0 F pd.psi0 pd.levFloor z (clampGr F RJ D)) /
    denClamp (sigW F z - dPsiC pd (slowOf pd t) (clampC F pd z) * Cdot1 F pd.psi0 pd.levFloor z)

/-- The frame of stage `k` of a ring tower, with the parameters `pn` of the new layer and
horizon. -/
@[expose] def frameOf {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ)
    (pn : LayerParams) (horizon : ℝ) : Frame g :=
  ⟨k, fun m ↦ if m ≤ k then T.pl.P m else pn, T.pl.base, b, fun m ↦ T.pl.tIn (min m (k + 1)),
    fun m ↦ T.pl.frameAt (min m (k + 1)), horizon⟩

/-- The history of stage `k`: the state of the tower system read off the recorded ring tower at each
time. -/
@[expose] def historyOf {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ)
    (pn : LayerParams) (horizon : ℝ) : ℝ → E (frameOf T b k pn horizon) :=
  fun s ↦ (T'.pl.ψ s, T'.pl.Om0 s, T'.basePhaseOff s, T'.xc s, fun j ↦
    T'.node j.val (max s (T.pl.tIn j.val)), fun i ↦
    (Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
      (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))),
      T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)),
      T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1))))

/-- The rate of ψ along the recorded tower. -/
@[expose] def rateHist {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : Tower.TowerData g κc Pr) : ℝ →
    ℝ := deriv T'.pl.ψ

/-- The components of states are 1-Lipschitz. -/
private theorem lawW_reg_aux_comp_lip (z z' : E F) (i : Fin (F.k + 1)) :
    |z.1 - z'.1| ≤ ‖z - z'‖ ∧ ‖(z.2.2.2.2.2 i).1 - (z'.2.2.2.2.2 i).1‖ ≤ ‖z - z'‖ ∧
      ‖(z.2.2.2.2.2 i).2.1 - (z'.2.2.2.2.2 i).2.1‖ ≤ ‖z - z'‖ ∧
        ‖(z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2‖ ≤ ‖z - z'‖ := by
  have h0 : ‖(z - z').1‖ ≤ ‖z - z'‖ := norm_fst_le _
  have h2 : ‖(z - z').2.2.2.2.2‖ ≤ ‖z - z'‖ :=
    (norm_snd_le _).trans ((norm_snd_le _).trans
      ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))))
  have hi : ‖(z - z').2.2.2.2.2 i‖ ≤ ‖z - z'‖ := (norm_le_pi_norm _ i).trans h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Real.norm_eq_abs] using h0
  · exact (norm_fst_le _).trans (by simpa using hi)
  · exact ((norm_fst_le _).trans (norm_snd_le _)).trans (by simpa using hi)
  · exact ((norm_snd_le _).trans (norm_snd_le _)).trans (by simpa using hi)

/-- The child wave vector is bounded by `2R` on the region and 2-Lipschitz. -/
theorem lawW_reg_aux_childXi {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} :
    (∀ z ∈ Region F R γ c r₀, ‖childXi F z‖ ≤ 2 * R) ∧
      ∀ z z' : E F, ‖childXi F z - childXi F z'‖ ≤ 2 * ‖z - z'‖ := by
  refine ⟨fun z hz ↦ (timeRows_xi_aux_linVec _).trans
      (by linarith [(hz.2.2.2.2.2 (Fin.last F.k)).1]),
    fun z z' ↦ ?_⟩
  unfold childXi
  exact (Evolution.linVec_sub_le _ _).1.trans
      (mul_le_mul_of_nonneg_left (lawW_reg_aux_comp_lip F z z' _).2.1
    (by norm_num))

/-- The parent wave vector is bounded by `2R + 1` on the region and 2-Lipschitz. -/
theorem lawW_reg_aux_parentXi {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} (hR : 0 ≤ R) :
    (∀ z ∈ Region F R γ c r₀, ‖parentXi F z‖ ≤ 2 * R + 1) ∧
      ∀ z z' : E F, ‖parentXi F z - parentXi F z'‖ ≤ 2 * ‖z - z'‖ := by
  by_cases hk : F.k = 0
  · refine ⟨fun z _ ↦ ?_, fun z z' ↦ ?_⟩
    · simp only [parentXi, hk, dite_true];
          rw [TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2]; linarith
    · simp only [parentXi, hk, dite_true]
      exact (Evolution.Tower.lawW_reg_aux_frameE2_lip _ _).trans
          (mul_le_mul_of_nonneg_left (lawW_reg_aux_comp_lip F z z' 0).1
        (by norm_num))
  · refine ⟨fun z hz ↦ ?_, fun z z' ↦ ?_⟩
    · simp only [parentXi, hk, dite_false]
      exact (timeRows_xi_aux_linVec _).trans (by linarith [(hz.2.2.2.2.2 ⟨F.k - 1, by omega⟩).1])
    · simp only [parentXi, hk, dite_false]
      exact (Evolution.linVec_sub_le _ _).1.trans (mul_le_mul_of_nonneg_left
        (lawW_reg_aux_comp_lip F z z' _).2.1 (by norm_num))

/-- The clamp has norm at most `RJ` and is 2-Lipschitz. -/
private theorem lawW_reg_aux_clampOp {RJ : ℝ} (hRJ : 0 ≤ RJ) (A B : R2 →L[ℝ] R2) :
    ‖clampOp RJ A‖ ≤ RJ ∧ ‖clampOp RJ A - clampOp RJ B‖ ≤ 2 * ‖A - B‖ := by
  rcases eq_or_lt_of_le hRJ with h0 | hpos
  · subst h0
    have hz : ∀ C : R2 →L[ℝ] R2, clampOp 0 C = 0 := fun C ↦ by
      unfold clampOp; rw [zero_div]; exact zero_smul ℝ C
    rw [hz, hz, sub_zero, norm_zero]
    exact ⟨le_rfl, by positivity⟩
  · refine ⟨?_, Layer.linPropagator_exists_clamp_aux hpos A B⟩
    have hm : 0 < max ‖A‖ RJ := hpos.trans_le (le_max_right _ _)
    unfold clampOp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hpos hm),
        div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hRJ

/-- The clamped family has norm at most `RJ` and is 2-Lipschitz. -/
private theorem lawW_reg_aux_clampGr {RJ : ℝ} (hRJ : 0 ≤ RJ)
    (J J' : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    ‖clampGr F RJ J‖ ≤ RJ ∧ ‖clampGr F RJ J - clampGr F RJ J'‖ ≤ 2 * ‖J - J'‖ := by
  refine ⟨(pi_norm_le_iff_of_nonneg hRJ).mpr fun i ↦ (lawW_reg_aux_clampOp hRJ (J i) (J i)).1,
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩
  change ‖clampOp RJ (J i) - clampOp RJ (J' i)‖ ≤ 2 * ‖J - J'‖
  exact (lawW_reg_aux_clampOp hRJ (J i) (J' i)).2.trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (J - J') i) (by norm_num))

/-- Bound and difference of a partial sum of gradients. -/
private theorem lawW_reg_aux_sumJ (s : Finset (Fin (F.k + 1)))
    (J J' : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    ‖∑ i ∈ s, J i‖ ≤ (F.k + 1) * ‖J‖ ∧ (∑ i ∈ s, J i) - (∑ i ∈ s, J' i) = ∑ i ∈ s, (J - J') i := by
  refine ⟨?_, by rw [← Finset.sum_sub_distrib]; rfl⟩
  calc ‖∑ i ∈ s, J i‖ ≤ ∑ i ∈ s, ‖J i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, ‖J‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm J i
    _ = s.card * ‖J‖ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (F.k + 1) * ‖J‖ := by
        have : (s.card : ℝ) ≤ F.k + 1 := by
          have := s.card_le_univ; simp only [Fintype.card_fin] at this; exact_mod_cast this
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

/-- On the region the parent wave vector has length at least `min c 1`. -/
private theorem lawW_reg_aux_parentXi_low {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} :
    ∀ z ∈ Region F R γ c r₀, min c 1 ≤ ‖parentXi F z‖ := by
  intro z hz
  by_cases hk : F.k = 0
  · simp only [parentXi, hk,
        dite_true]; rw [TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2];
          exact min_le_right _ _
  · simp only [parentXi, hk, dite_false]
    exact (min_le_left _ _).trans (hz.2.2.2.2.2 ⟨F.k - 1, by omega⟩).2.2.2.2.2.2.2.2.1

/-- A time-independent law bounded by `B` and `L`-Lipschitz on the region is regular (`LawReg`). -/
private theorem lawW_reg_aux_pack (φ : SteeringLaw F) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (B L : ℝ) (hL : 0 ≤ L)
    (hind : ∀ t t' z J D, φ t z J D = φ t' z J D)
    (hB : ∀ z ∈ Region F R γ c r₀, ∀ (J D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) (t : ℝ), |φ t z J D| ≤ B)
    (hLip : ∀ z ∈ Region F R γ c r₀, ∀ z' ∈ Region F R γ c r₀,
      ∀ (J J' D D' : Fin (F.k + 1) → (R2 →L[ℝ] R2)) (t : ℝ),
      |φ t z J D - φ t z' J' D'| ≤ L * (‖z - z'‖ + ‖J - J'‖ + ‖D - D'‖)) :
    LawReg F φ T R γ c r₀ L B := by
  refine ⟨?_, fun t _ z hz J D ↦ hB z hz J D t, fun t _ z hz z' hz' J J' D D' ↦
      hLip z hz z' hz' J J' D D' t⟩
  rw [Metric.continuousOn_iff]
  intro w hw ε hε
  refine ⟨ε / (3 * L + 1), by positivity, fun w' hw' hd ↦ ?_⟩
  rw [Real.dist_eq, hind w'.1 w.1]
  have h1 := hLip w'.2.1 hw'.2.1 w.2.1 hw.2.1 w'.2.2.1 w.2.2.1 w'.2.2.2 w.2.2.2 w.1
  have hz : ‖w'.2.1 - w.2.1‖ ≤ dist w' w := by
    rw [dist_eq_norm]; exact (norm_fst_le _).trans (norm_snd_le (w' - w))
  have hJ : ‖w'.2.2.1 - w.2.2.1‖ ≤ dist w' w := by
    rw [dist_eq_norm]; exact ((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le (w' - w))
  have hD : ‖w'.2.2.2 - w.2.2.2‖ ≤ dist w' w := by
    rw [dist_eq_norm]; exact ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_snd_le (w' - w))
  calc |φ w.1 w'.2.1 w'.2.2.1 w'.2.2.2 - φ w.1 w.2.1 w.2.2.1 w.2.2.2|
      ≤ L * (‖w'.2.1 - w.2.1‖ + ‖w'.2.2.1 - w.2.2.1‖ + ‖w'.2.2.2 - w.2.2.2‖) := h1
    _ ≤ L * (3 * dist w' w) := mul_le_mul_of_nonneg_left (by linarith) hL
    _ < ε := by
        have : L * (3 * dist w' w) ≤ (3 * L + 1) * dist w' w := by
          nlinarith [dist_nonneg (x := w') (y := w)]
        refine this.trans_lt ?_
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hd

/-- `y ↦ η(|y|)` is smooth. -/
theorem lawW_reg_aux_eta_smooth : ContDiff ℝ ∞ (fun y : R2 ↦ F.rbase.η ‖y‖) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ < g.R₀ / 2
  · have hev : (fun y : R2 ↦ F.rbase.η ‖y‖) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy))
        fun y' hy' ↦ F.rbase.η_one _ (le_of_lt (mem_ball_zero_iff.mp hy'))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hy0 : y ≠ 0 := by
      intro h; rw [h, norm_zero] at hy; exact hy (by linarith [g.R₀_pos])
    exact (F.rbase.η_smooth.contDiffAt).comp y (contDiffAt_norm ℝ hy0)

/-- The unit-rate steering velocity is smooth off the axis. -/
theorem lawW_reg_aux_vSt_smooth :
    ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ vSt F 1 p.1 p.2) {p : ℝ × R2 | 0 < p.1 + p.2 1} := by
  have hΨ : ContDiff ℝ ∞ (fun q : ℝ × R2 ↦ -(1 * q.1 * F.rbase.η ‖q.2‖ * ‖q.2‖ ^ 2 / 2)) :=
    (((contDiff_const.mul contDiff_fst).mul ((lawW_reg_aux_eta_smooth F).comp contDiff_snd)).mul
      ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const _ |>.neg
  have hpd : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : ℝ × R2 ↦
      pd i (fun y ↦ -(1 * p.1 * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) p.2) := by
    intro i
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦
        fderiv ℝ (fun y ↦ -(1 * p.1 * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) p.2) :=
      ContDiff.fderiv (𝕜 := ℝ) (f := fun (p : ℝ × R2) (y : R2) ↦
        -(1 * p.1 * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2))
        (g := fun p : ℝ × R2 ↦ p.2)
        (hΨ.comp (contDiff_fst.prodMk contDiff_snd) |>.comp
          ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)
    exact h1.clm_apply contDiff_const
  have hpg : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦
      perpGrad (fun y ↦ -(1 * p.1 * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) p.2) := by
    unfold perpGrad
    exact ((hpd 1).neg.smul contDiff_const).add ((hpd 0).smul contDiff_const)
  have hco : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ p.1 + p.2 1) :=
    contDiff_fst.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)
  have hinv : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ (p.1 + p.2 1)⁻¹) {p : ℝ × R2 | 0 < p.1 + p.2 1} :=
    hco.contDiffOn.inv fun p hp ↦ (ne_of_gt hp)
  unfold vSt
  exact (hinv.smul hpg.contDiffOn).neg

/-- The steering gradients `steerS1`, `steerS0` are bounded and Lipschitz on the region. -/
private theorem lawW_reg_aux_steer (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) :
    ∃ Bs Ls : ℝ, 0 ≤ Bs ∧ 0 ≤ Ls ∧
      (∀ z ∈ Region F R γ c r₀, ‖steerS1 F z‖ ≤ Bs ∧ ‖steerS0 F z‖ ≤ Bs) ∧
      ∀ z ∈ Region F R γ c r₀, ∀ z' ∈ Region F R γ c r₀,
        ‖steerS1 F z - steerS1 F z'‖ ≤ Ls * ‖z - z'‖ ∧ ‖steerS0 F z - steerS0 F z'‖ ≤
          Ls * ‖z - z'‖ := by
  set U : Set (ℝ × R2) := {p : ℝ × R2 | 0 < p.1 + p.2 1}
  have hUo : IsOpen U := isOpen_lt continuous_const
    (continuous_fst.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))
  set Φ : ℝ × R2 → R2 := fun p ↦ vSt F 1 p.1 p.2
  have hΦs : ContDiffOn ℝ ∞ Φ U := lawW_reg_aux_vSt_smooth F
  set P : ℝ × R2 → (R2 →L[ℝ] R2) := fun p ↦ (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ ℝ R2)
  have hPeq : ∀ p ∈ U, vStGrad F p.1 p.2 = P p := by
    intro p hp
    have hd : DifferentiableAt ℝ Φ (p.1, p.2) :=
      (hΦs.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hp)
    change fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 = _
    exact (hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  have hPs : ContDiffOn ℝ 1 P U := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ Φ) U := hΦs.fderiv_of_isOpen hUo (by norm_cast)
    exact ((ContinuousLinearMap.compL ℝ R2 (ℝ × R2) R2).flip
        (ContinuousLinearMap.inr ℝ ℝ R2)).contDiff.comp_contDiffOn h1
  set K : Set (ℝ × R2) := Icc (g.r₀ - g.R₀ / 2) (g.r₀ + g.R₀ / 2) ×ˢ closedBall (0 : R2) g.R₀
  have hKU : K ⊆ U := by
    rintro ⟨a, x⟩ ⟨ha, hx⟩
    have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
    have h2 : ‖x‖ ≤ g.R₀ := mem_closedBall_zero_iff.mp hx
    have h3 := g.R₀_le; have h4 := g.r₀_pos
    change 0 < a + x 1
    linarith [ha.1, neg_abs_le (x 1)]
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKconv : Convex ℝ K := (convex_Icc _ _).prod (convex_closedBall _ _)
  obtain ⟨Bs, hBs⟩ := hKc.exists_bound_of_continuousOn (hPs.continuousOn.mono hKU)
  obtain ⟨M, hM⟩ :=
    hKc.exists_bound_of_continuousOn ((hPs.continuousOn_fderiv_of_isOpen hUo le_rfl).mono hKU)
  have hBs0 : 0 ≤ Bs := by
    have hp : ((g.r₀, (0 : R2)) : ℝ × R2) ∈ K :=
      ⟨⟨by linarith [g.R₀_pos], by linarith [g.R₀_pos]⟩, mem_closedBall_self g.R₀_pos.le⟩
    exact (norm_nonneg _).trans (hBs _ hp)
  have hM0 : 0 ≤ M := by
    have hp : ((g.r₀, (0 : R2)) : ℝ × R2) ∈ K :=
      ⟨⟨by linarith [g.R₀_pos], by linarith [g.R₀_pos]⟩, mem_closedBall_self g.R₀_pos.le⟩
    exact (norm_nonneg _).trans (hM _ hp)
  have hlip : ∀ p ∈ K, ∀ q ∈ K, ‖P p - P q‖ ≤ M * ‖p - q‖ := fun p hp q hq ↦
    hKconv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hPs.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hKU hx)))
        hM hq hp
  have hmem : ∀ z ∈ Region F R γ c r₀, ∀ j : Fin (F.k + 2),
      ((g.rad z.2.2.2.1, z.2.2.2.2.1 j - z.2.2.2.1) : ℝ × R2) ∈ K := by
    intro z hz j
    have hxc : ‖z.2.2.2.1‖ ≤ g.R₀ / 2 := hz.2.2.2.1
    have hxj : ‖z.2.2.2.2.1 j‖ ≤ g.R₀ / 2 := hz.2.2.2.2.1 j
    have h1 : |z.2.2.2.1 1| ≤ ‖z.2.2.2.1‖ := abs_apply_le_norm _ 1
    refine ⟨⟨?_, ?_⟩, mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans (by linarith))⟩
    · change g.r₀ - g.R₀ / 2 ≤ g.r₀ + z.2.2.2.1 1
      linarith [neg_abs_le (z.2.2.2.1 1)]
    · change g.r₀ + z.2.2.2.1 1 ≤ g.r₀ + g.R₀ / 2
      linarith [le_abs_self (z.2.2.2.1 1)]
  have hcomp : ∀ (z z' : E F) (j : Fin (F.k + 2)),
      ‖((g.rad z.2.2.2.1, z.2.2.2.2.1 j - z.2.2.2.1) : ℝ × R2) -
        (g.rad z'.2.2.2.1, z'.2.2.2.2.1 j - z'.2.2.2.1)‖ ≤ 3 * ‖z - z'‖ := by
    intro z z' j
    have hxc : ‖z.2.2.2.1 - z'.2.2.2.1‖ ≤ ‖z - z'‖ :=
      (norm_fst_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le (z - z'))))
    have hxj : ‖z.2.2.2.2.1 j - z'.2.2.2.2.1 j‖ ≤ ‖z - z'‖ :=
      (norm_le_pi_norm (z.2.2.2.2.1 - z'.2.2.2.2.1) j).trans
        ((norm_fst_le _).trans ((norm_snd_le _).trans
          ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le (z - z'))))))
    have h1 : |(z.2.2.2.1 - z'.2.2.2.1) 1| ≤ ‖z.2.2.2.1 - z'.2.2.2.1‖ := abs_apply_le_norm _ 1
    rw [Prod.mk_sub_mk, Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖g.r₀ + z.2.2.2.1 1 - (g.r₀ + z'.2.2.2.1 1)‖ ≤ _
      rw [Real.norm_eq_abs, show g.r₀ + z.2.2.2.1 1 - (g.r₀ + z'.2.2.2.1 1) =
          (z.2.2.2.1 - z'.2.2.2.1) 1 by simp]
      linarith [norm_nonneg (z - z')]
    · calc ‖z.2.2.2.2.1 j - z.2.2.2.1 - (z'.2.2.2.2.1 j - z'.2.2.2.1)‖
          = ‖(z.2.2.2.2.1 j - z'.2.2.2.2.1 j) - (z.2.2.2.1 - z'.2.2.2.1)‖ := by congr 1; abel
        _ ≤ ‖z.2.2.2.2.1 j - z'.2.2.2.2.1 j‖ + ‖z.2.2.2.1 - z'.2.2.2.1‖ := norm_sub_le _ _
        _ ≤ 3 * ‖z - z'‖ := by linarith [norm_nonneg (z - z')]
  have hS1 : ∀ z ∈ Region F R γ c r₀, steerS1 F z =
      P (g.rad z.2.2.2.1, z.2.2.2.2.1 (Fin.last (F.k + 1)) - z.2.2.2.1) :=
    fun z hz ↦ hPeq _ (hKU (hmem z hz _))
  refine ⟨Bs + ‖Jop‖, 3 * M, by positivity, by positivity, fun z hz ↦
      ⟨?_, ?_⟩, fun z hz z' hz' ↦ ⟨?_, ?_⟩⟩
  · rw [hS1 z hz]; exact (hBs _ (hmem z hz _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · by_cases hk : F.k = 0
    · simp only [steerS0, hk, dite_true]; exact le_add_of_nonneg_left hBs0
    · simp only [steerS0, hk, dite_false]
      rw [hPeq _ (hKU (hmem z hz ⟨F.k, by omega⟩))]
      exact (hBs _ (hmem z hz _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [hS1 z hz, hS1 z' hz']
    exact (hlip _ (hmem z hz _) _ (hmem z' hz' _)).trans
      ((mul_le_mul_of_nonneg_left (hcomp z z' _) hM0).trans (le_of_eq (by ring)))
  · by_cases hk : F.k = 0
    · simp only [steerS0, hk, dite_true, sub_self, norm_zero]; positivity
    · simp only [steerS0, hk, dite_false]
      rw [hPeq _ (hKU (hmem z hz ⟨F.k, by omega⟩)), hPeq _ (hKU (hmem z' hz' ⟨F.k, by omega⟩))]
      exact (hlip _ (hmem z hz _) _ (hmem z' hz' _)).trans
        ((mul_le_mul_of_nonneg_left (hcomp z z' _) hM0).trans (le_of_eq (by ring)))

/-- `Dhat0` is linear and does not increase norms. -/
private theorem lawW_reg_aux_dhat0_sub (D D' : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    Dhat0 F D - Dhat0 F D' = Dhat0 F (D - D') ∧ ‖Dhat0 F D‖ ≤ ‖D‖ := by
  unfold Dhat0
  by_cases hk : F.k = 0
  · simp only [hk, dite_true, sub_zero, norm_zero]; exact ⟨trivial, norm_nonneg _⟩
  · simp only [hk, dite_false, Pi.sub_apply]; exact ⟨trivial, norm_le_pi_norm D _⟩

/-- `aW` and `sigW` are bounded and Lipschitz on the region times the gradient balls. -/
theorem lawW_reg_aux_aW_sig {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} {RJ T : ℝ} (hR : 0 ≤ R)
    (hc : 0 < c) (hRJ : 0 ≤ RJ) :
    let S : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
      Icc 0 T ×ˢ Region F R γ c r₀ ×ˢ univ ×ˢ univ
    ∃ Ba La Bs Ls : ℝ, 0 ≤ Ba ∧ 0 ≤ La ∧ 0 ≤ Bs ∧ 0 ≤ Ls ∧
      (∀ w ∈ S, |aW F RJ w.2.1 w.2.2.2| ≤ Ba) ∧
      (∀ w ∈ S, ∀ w' ∈ S, |aW F RJ w.2.1 w.2.2.2 - aW F RJ w'.2.1 w'.2.2.2| ≤ La * ‖w - w'‖) ∧
      (∀ w ∈ S, |sigW F w.2.1| ≤ Bs) ∧
      (∀ w ∈ S, ∀ w' ∈ S, |sigW F w.2.1 - sigW F w'.2.1| ≤ Ls * ‖w - w'‖) := by
  intro S
  have hz : ∀ w ∈ S, ∀ w' ∈ S, ‖w.2.1 - w'.2.1‖ ≤ ‖w - w'‖ := fun w _ w' _ ↦
    (norm_fst_le _).trans (norm_snd_le (w - w'))
  have hD : ∀ w ∈ S, ∀ w' ∈ S, ‖w.2.2.2 - w'.2.2.2‖ ≤ ‖w - w'‖ := fun w _ w' _ ↦
    ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_snd_le (w - w'))
  have hX : 0 ≤ 2 * R + 1 := by positivity
  obtain ⟨hpB, hpL⟩ := lawW_reg_aux_parentXi F (R := R) (γ := γ) (c := c) (r₀ := r₀) hR
  have pB : ∀ w ∈ S, ‖parentXi F w.2.1‖ ≤ 2 * R + 1 := fun w hw ↦ hpB w.2.1 hw.2.1
  have pL : ∀ w ∈ S, ∀ w' ∈ S, ‖parentXi F w.2.1 - parentXi F w'.2.1‖ ≤ 2 * ‖w - w'‖ :=
    fun w hw w' hw' ↦
    (hpL w.2.1 w'.2.1).trans (mul_le_mul_of_nonneg_left (hz w hw w' hw') (by norm_num))
  have ppB : ∀ w ∈ S, ‖perp (parentXi F w.2.1)‖ ≤ 2 * R + 1 := fun w hw ↦ by
    rw [Tower.frame2D_facts_aux_norm_perp]; exact pB w hw
  have ppL : ∀ w ∈ S, ∀ w' ∈ S, ‖perp (parentXi F w.2.1) - perp (parentXi F w'.2.1)‖ ≤
      2 * ‖w - w'‖ :=
    fun w hw w' hw' ↦ by
      rw [BoussinesqBlowup.Evolution.reg_uFrPres_lip_aux_perp_sub,
          Tower.frame2D_facts_aux_norm_perp]
      exact pL w hw w' hw'
  have cB : ∀ w ∈ S, ‖clampOp RJ (Dhat0 F w.2.2.2)‖ ≤ RJ :=
    fun w _ ↦ (lawW_reg_aux_clampOp hRJ _ (0 : R2 →L[ℝ] R2)).1
  have cL : ∀ w ∈ S, ∀ w' ∈ S, ‖clampOp RJ (Dhat0 F w.2.2.2) - clampOp RJ (Dhat0 F w'.2.2.2)‖ ≤
      2 * ‖w - w'‖ :=
    fun w hw w' hw' ↦ by
    refine (lawW_reg_aux_clampOp hRJ _ (Dhat0 F w'.2.2.2)).2.trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [(lawW_reg_aux_dhat0_sub F w.2.2.2 w'.2.2.2).1]
    exact (lawW_reg_aux_dhat0_sub F (w.2.2.2 - w'.2.2.2) 0).2.trans (hD w hw w' hw')
  obtain ⟨Bs0, Ls0, hBs0, hLs0, sB, sL⟩ := lawW_reg_aux_steer F R γ c r₀
  have s0B : ∀ w ∈ S, ‖steerS0 F w.2.1‖ ≤ Bs0 := fun w hw ↦ (sB w.2.1 hw.2.1).2
  have s0L : ∀ w ∈ S, ∀ w' ∈ S, ‖steerS0 F w.2.1 - steerS0 F w'.2.1‖ ≤ Ls0 * ‖w - w'‖ :=
    fun w hw w' hw' ↦
    (sL _ hw.2.1 _ hw'.2.1).2.trans (mul_le_mul_of_nonneg_left (hz w hw w' hw') hLs0)
  have gB : ∀ w ∈ S, |‖parentXi F w.2.1‖| ≤ 2 * R + 1 := fun w hw ↦ by rw [abs_norm]; exact pB w hw
  have gL : ∀ w ∈ S, ∀ w' ∈ S, |‖parentXi F w.2.1‖ - ‖parentXi F w'.2.1‖| ≤ 2 * ‖w - w'‖ :=
    fun w hw w' hw' ↦
    (abs_norm_sub_norm_le _ _).trans (pL w hw w' hw')
  obtain ⟨Bd, Ld, _, hLd, _, dL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_mul (S := S) ⟨hX, by norm_num, hX, by norm_num⟩ gB gL gB gL
  have hm : 0 < min c 1 := lt_min hc one_pos
  have dlow : ∀ w ∈ S, (min c 1) ^ 2 ≤ ‖parentXi F w.2.1‖ * ‖parentXi F w.2.1‖ := fun w hw ↦ by
    rw [sq]
    have h := lawW_reg_aux_parentXi_low F (R := R) (γ := γ) (c := c) (r₀ := r₀) w.2.1 hw.2.1
    exact mul_le_mul h h hm.le (norm_nonneg _)
  obtain ⟨Bi, Li, hBi, hLi, iB, iL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inv (S := S) (pow_pos hm 2) hLd dlow dL
  have hsq : ∀ z : E F, ‖parentXi F z‖ ^ 2 = ‖parentXi F z‖ * ‖parentXi F z‖ := fun z ↦ sq _
  obtain ⟨B1, L1, hB1, hL1, a1B, a1L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_clm (S := S) ⟨hRJ, by norm_num, hX, by norm_num⟩ cB cL ppB ppL
  obtain ⟨Bn, Ln, hBn, hLn, nB, nL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inner (S := S) ⟨hX, by norm_num, hB1, hL1⟩ pB pL a1B a1L
  obtain ⟨Ba, La, hBa, hLa, aB, aL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_mul (S := S) ⟨hBn, hLn, hBi, hLi⟩ nB nL iB iL
  obtain ⟨B2, L2, hB2, hL2, s1B, s1L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_clm (S := S) ⟨hBs0, hLs0, hX, by norm_num⟩ s0B s0L ppB ppL
  obtain ⟨Bm, Lm, hBm, hLm, mB, mL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inner (S := S) ⟨hX, by norm_num, hB2, hL2⟩ pB pL s1B s1L
  obtain ⟨mB', mL'⟩ := Evolution.Tower.lawW_reg_aux_bl_neg (S := S) mB mL
  obtain ⟨Bs, Ls, hBs, hLs, gsB, gsL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_mul (S := S) ⟨hBm, hLm, hBi, hLi⟩ mB' mL' iB iL
  have haW : ∀ w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)),
      aW F RJ w.2.1 w.2.2.2 = inner ℝ (parentXi F w.2.1)
        (clampOp RJ (Dhat0 F w.2.2.2) (perp (parentXi F w.2.1))) *
        (‖parentXi F w.2.1‖ * ‖parentXi F w.2.1‖)⁻¹ := fun w ↦ by
    unfold aW; rw [div_eq_mul_inv, hsq]
  have hsig : ∀ z : E F, sigW F z = -inner ℝ (parentXi F z) (steerS0 F z (perp (parentXi F z))) *
      (‖parentXi F z‖ * ‖parentXi F z‖)⁻¹ := fun z ↦ by
    unfold sigW; rw [div_eq_mul_inv, hsq]
  refine ⟨Ba, La, Bs, Ls, hBa, hLa, hBs, hLs, fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_, fun w hw ↦ ?_,
    fun w hw w' hw' ↦ ?_⟩
  · rw [haW]; exact aB w hw
  · rw [haW, haW]; exact aL w hw w' hw'
  · rw [hsig]; exact gsB w hw
  · rw [hsig, hsig]; exact gsL w hw w' hw'

/-- The norm of a difference of tuples is at most the sum of the norms of the component
differences. -/
private theorem lawW_reg_aux_norm4 (t : ℝ) (z z' : E F)
    (J J' D D' : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    ‖((t, z, J, D) : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) -
      (t, z', J', D')‖ ≤
      ‖z - z'‖ + ‖J - J'‖ + ‖D - D'‖ := by
  have h0 := norm_nonneg (z - z'); have h1 := norm_nonneg (J - J'); have h2 := norm_nonneg (D - D')
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero]
  exact max_le (by positivity) (max_le (by linarith) (max_le (by linarith) (by linarith)))

/-- The window law is regular: `LawReg` with some constants `Lφ`, `Mφ`. -/
theorem lawW_reg (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) (hR : 0 ≤ R) (hc : 0 < c) {RJ : ℝ}
    (hRJ : 0 ≤ RJ) :
    ∃ Lφ Mφ : ℝ, 0 ≤ Lφ ∧ 0 ≤ Mφ ∧ LawReg F (lawW F RJ) T R γ c r₀ Lφ Mφ := by
  obtain ⟨Ba, La, Bs, Ls, hBa, hLa, hBs, hLs, aB, aL, sB, sL⟩ :=
    lawW_reg_aux_aW_sig F (R := R) (γ := γ) (c := c) (r₀ := r₀) (RJ := RJ) (T := max T 0) hR hc hRJ
  set S : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    Icc 0 (max T 0) ×ˢ Region F R γ c r₀ ×ˢ univ ×ˢ univ
  obtain ⟨Bm, Lm, _, hLm, _, mL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_max_const (S := S) (1 / 2 : ℝ) ⟨hBs, hLs⟩ sB sL
  have mlow : ∀ w ∈ S, (1 / 2 : ℝ) ≤ max (sigW F w.2.1) (1 / 2) := fun _ _ ↦ le_max_right _ _
  obtain ⟨Bi, Li, hBi, hLi, iB, iL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inv (S := S) (by norm_num : (0 : ℝ) < 1 / 2) hLm mlow mL
  obtain ⟨B, L, hB, hL, fB, fL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_mul (S := S) ⟨hBa, hLa, hBi, hLi⟩ aB aL iB iL
  have hφ : ∀ t z J D, lawW F RJ t z J D = aW F RJ z D * (max (sigW F z) (1 / 2))⁻¹ := by
    intro t z J D; simp only [lawW, denClamp, div_eq_mul_inv]
  have h0 : (0 : ℝ) ∈ Icc 0 (max T 0) := ⟨le_rfl, le_max_right _ _⟩
  refine ⟨L, B, hL, hB, lawW_reg_aux_pack F (lawW F RJ) T R γ c r₀ B L hL (fun _ _ _ _ _ ↦ rfl)
    (fun z hz J D t ↦ ?_) (fun z hz z' hz' J J' D D' t ↦ ?_)⟩
  · rw [hφ]; exact fB (0, z, J, D) ⟨h0, hz, mem_univ _, mem_univ _⟩
  · rw [hφ, hφ]
    have h := fL (0, z, J, D) ⟨h0, hz, mem_univ _, mem_univ _⟩ (0, z', J', D') ⟨h0, hz',
        mem_univ _, mem_univ _⟩
    exact h.trans (mul_le_mul_of_nonneg_left (lawW_reg_aux_norm4 F 0 z z' J J' D D') hL)

/-- The open-loop law is regular, uniformly over phase data in the box. -/
theorem lawO_reg (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) (hR : 0 ≤ R)
    (hc : 0 < c) {RJ : ℝ}
    (hRJ : 0 ≤ RJ) :
    ∃ Lφ Mφ : ℝ, 0 ≤ Lφ ∧ 0 ≤ Mφ ∧ ∀ pd : PhaseData, pd.InBox B →
    LawReg F (lawO F pd RJ) B.Tera R γ c r₀ Lφ Mφ := by
  obtain ⟨Hb, hHbdef⟩ : ∃ Hb : ℝ, Hb = |Real.exp (-4) / flatZ| := ⟨_, rfl⟩
  have hHb0 : 0 ≤ Hb := by rw [hHbdef]; exact abs_nonneg _
  have hH : ∀ x, |deriv flatStep x| ≤ Hb := fun x ↦ by
    rw [hHbdef, abs_of_nonneg (flatStep_monotone.2 x)]
    exact (flatStep_deriv_le x).trans (le_abs_self _)
  obtain ⟨Lw, Mw, hLw, hMw, hW⟩ := lawW_reg F B.Tera R γ c r₀ hR hc hRJ
  obtain ⟨Ba, La, Bs, Ls, _, _, hBs, hLs, aB, aL, sB, sL⟩ :=
    lawW_reg_aux_aW_sig F (R := R) (γ := γ) (c := c) (r₀ := r₀) (RJ := RJ)
      (T := max B.Tera 0) hR hc hRJ
  set S : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    Icc 0 (max B.Tera 0) ×ˢ Region F R γ c r₀ ×ˢ univ ×ˢ univ
  obtain ⟨Bm, Lm, _, hLm, _, mL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_max_const (S := S) (1 / 2 : ℝ) ⟨hBs, hLs⟩ sB sL
  have mlow : ∀ w ∈ S, (1 / 2 : ℝ) ≤ max (sigW F w.2.1) (1 / 2) := fun _ _ ↦ le_max_right _ _
  obtain ⟨Bi, Li, hBi, hLi, iB, iL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inv (S := S) (by norm_num : (0 : ℝ) < 1 / 2) hLm mlow mL
  have hHc : Continuous (deriv flatStep) := flatStep_contDiff.continuous_deriv (by simp)
  refine ⟨Lw + |B.varpiHi| * |B.psiHi| * Hb * Li, Mw + |B.varpiHi| * |B.psiHi| * Hb * Bi,
      by positivity, by positivity,
    fun pd hpd ↦ ?_⟩
  have hϖ : |pd.varpi| ≤ |B.varpiHi| :=
    abs_le_abs hpd.varpi.2 (by linarith [hB.varpi, hpd.varpi.1, hpd.varpi.2])
  have hψ : |pd.psi0| ≤ |B.psiHi| :=
    abs_le_abs hpd.psi.2 (by linarith [hB.psi, hpd.psi.1, hpd.psi.2])
  set h : ℝ → ℝ := fun t ↦ pd.varpi * pd.psi0 *
      deriv flatStep (pd.varpi * (t - pd.manStart)) with hh
  have hφ : ∀ t z J D, lawO F pd RJ t z J D = lawW F RJ t z J D +
      h t * (max (sigW F z) (1 / 2))⁻¹ := by
    intro t z J D; simp only [lawO, lawW, hh, denClamp, div_eq_mul_inv]; ring
  have hhB : ∀ t, |h t| ≤ |B.varpiHi| * |B.psiHi| * Hb := fun t ↦ by
    simp only [hh]; rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hϖ hψ (abs_nonneg _) (abs_nonneg _)) (hH _) (abs_nonneg _)
        (by positivity)
  have hsub : ∀ t ∈ Icc 0 B.Tera, t ∈ Icc 0 (max B.Tera 0) :=
    fun t ht ↦ ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
  refine ⟨?_, ?_, ?_⟩
  · have hinv :
        ContinuousOn (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
          (R2 →L[ℝ] R2)) ↦
        (max (sigW F w.2.1) (1 / 2))⁻¹) (Icc 0 B.Tera ×ˢ Region F R γ c r₀ ×ˢ univ ×ˢ univ) := by
      rw [Metric.continuousOn_iff]
      intro w hw ε hε
      refine ⟨ε / (Li + 1), by positivity, fun w' hw' hd ↦ ?_⟩
      rw [Real.dist_eq]
      have hwS : w ∈ S := ⟨hsub _ hw.1, hw.2⟩
      have hw'S : w' ∈ S := ⟨hsub _ hw'.1, hw'.2⟩
      calc |(max (sigW F w'.2.1) (1 / 2))⁻¹ - (max (sigW F w.2.1) (1 / 2))⁻¹| ≤
            Li * ‖w' - w‖ := iL w' hw'S w hwS
        _ ≤ (Li + 1) * dist w' w := by rw [dist_eq_norm]; nlinarith [norm_nonneg (w' - w)]
        _ < ε := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hd
    have h2 :
        Continuous (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
          (R2 →L[ℝ] R2)) ↦ h w.1) :=
      by simp only [hh]; exact continuous_const.mul (hHc.comp
        (continuous_const.mul (continuous_fst.sub continuous_const)))
    have := hW.cont.add (h2.continuousOn.mul hinv)
    refine this.congr (fun w _ ↦ ?_)
    exact hφ w.1 w.2.1 w.2.2.1 w.2.2.2
  · intro t ht z hz J D
    rw [hφ]
    have h1 := hW.bound t ht z hz J D
    have h2 : |h t * (max (sigW F z) (1 / 2))⁻¹| ≤ |B.varpiHi| * |B.psiHi| * Hb * Bi := by
      rw [abs_mul]
      exact mul_le_mul (hhB t) (iB (t, z, J, D) ⟨hsub t ht, hz, mem_univ _, mem_univ _⟩)
          (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · intro t ht z hz z' hz' J J' D D'
    rw [hφ, hφ]
    have h1 := hW.lip t ht z hz z' hz' J J' D D'
    have h2 := iL (t, z, J, D) ⟨hsub t ht, hz, mem_univ _, mem_univ _⟩ (t, z', J', D') ⟨hsub t ht,
        hz', mem_univ _, mem_univ _⟩
    have h3 := lawW_reg_aux_norm4 F t z z' J J' D D'
    have heq : lawW F RJ t z J D + h t * (max (sigW F z) (1 / 2))⁻¹ -
        (lawW F RJ t z' J' D' + h t * (max (sigW F z') (1 / 2))⁻¹) =
        (lawW F RJ t z J D - lawW F RJ t z' J' D') +
          h t * ((max (sigW F z) (1 / 2))⁻¹ - (max (sigW F z') (1 / 2))⁻¹) := by
      linarith
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul]
    refine add_le_add h1 ?_
    calc |h t| * |(max (sigW F z) (1 / 2))⁻¹ - (max (sigW F z') (1 / 2))⁻¹|
        ≤ (|B.varpiHi| * |B.psiHi| * Hb) * (Li * (‖z - z'‖ + ‖J - J'‖ + ‖D - D'‖)) :=
          mul_le_mul (hhB t) (h2.trans (mul_le_mul_of_nonneg_left h3 hLi)) (abs_nonneg _)
            (by positivity)
      _ = |B.varpiHi| * |B.psiHi| * Hb * Li * (‖z - z'‖ + ‖J - J'‖ + ‖D - D'‖) := by ring

/-- The steering gradient is smooth off the axis. -/
theorem lawV_reg_aux_vStGrad_smooth :
    ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ vStGrad F p.1 p.2) {p : ℝ × R2 | 0 < p.1 + p.2 1} := by
  have hUo : IsOpen {p : ℝ × R2 | 0 < p.1 + p.2 1} := isOpen_lt continuous_const
    (continuous_fst.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))
  have hΦs := lawW_reg_aux_vSt_smooth F
  have hPs : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦
      (fderiv ℝ (fun p : ℝ × R2 ↦ vSt F 1 p.1 p.2) p).comp (ContinuousLinearMap.inr ℝ ℝ R2))
      {p : ℝ × R2 | 0 < p.1 + p.2 1} :=
    ((ContinuousLinearMap.compL ℝ R2 (ℝ × R2) R2).flip
      (ContinuousLinearMap.inr ℝ ℝ R2)).contDiff.comp_contDiffOn
      (hΦs.fderiv_of_isOpen hUo (by simp))
  refine hPs.congr fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ (fun p : ℝ × R2 ↦ vSt F 1 p.1 p.2) (p.1, p.2) :=
    (hΦs.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hp)
  change fderiv ℝ (fun x ↦ (fun p : ℝ × R2 ↦ vSt F 1 p.1 p.2) (p.1, x)) p.2 = _
  exact (hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

/-- Bounds and Lipschitz constants add for sums. -/
theorem lawV_reg_aux_e_add {α : Type*} [NormedAddCommGroup α] {S : Set α} {f g : α → ℝ}
    {Bf Lf Bg Lg : ℝ}
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖)
    (hgB : ∀ w ∈ S, |g w| ≤ Bg) (hgL : ∀ w ∈ S, ∀ w' ∈ S, |g w - g w'| ≤ Lg * ‖w - w'‖) :
    (∀ w ∈ S, |f w + g w| ≤ Bf + Bg) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |(f w + g w) - (f w' + g w')| ≤ (Lf + Lg) * ‖w - w'‖ := by grind

/-- Bounds and Lipschitz constants add for differences. -/
theorem lawV_reg_aux_e_sub {α : Type*} [NormedAddCommGroup α] {S : Set α} {f g : α → ℝ}
    {Bf Lf Bg Lg : ℝ}
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖)
    (hgB : ∀ w ∈ S, |g w| ≤ Bg) (hgL : ∀ w ∈ S, ∀ w' ∈ S, |g w - g w'| ≤ Lg * ‖w - w'‖) :
    (∀ w ∈ S, |f w - g w| ≤ Bf + Bg) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |(f w - g w) - (f w' - g w')| ≤ (Lf + Lg) * ‖w - w'‖ := by grind

/-- Bound and Lipschitz constant of `max f c`. -/
theorem lawV_reg_aux_e_max_const {α : Type*} [NormedAddCommGroup α] {S : Set α} {f : α → ℝ}
    {Bf Lf : ℝ} (c : ℝ)
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖) :
    (∀ w ∈ S, |max (f w) c| ≤ Bf + |c|) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |max (f w) c - max (f w') c| ≤ Lf * ‖w - w'‖ := by
  refine ⟨fun w hw ↦ ?_, fun w hw w' hw' ↦ (abs_max_sub_max_le_abs _ _ _).trans (hfL w hw w' hw')⟩
  rcases le_total (f w) c with h | h
  · rw [max_eq_right h]; linarith [abs_nonneg (f w), hfB w hw]
  · rw [max_eq_left h]; linarith [abs_nonneg c, hfB w hw]

/-- Bound and Lipschitz constant of `1 / f` for `f ≥ lam > 0`. -/
theorem lawV_reg_aux_e_inv {α : Type*} [NormedAddCommGroup α] {S : Set α}
    {f : α → ℝ} {Lf lam : ℝ}
    (hlam : 0 < lam)
    (hfl : ∀ w ∈ S, lam ≤ f w) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖) :
    (∀ w ∈ S, |(f w)⁻¹| ≤ lam⁻¹) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |(f w)⁻¹ - (f w')⁻¹| ≤ (Lf / lam ^ 2) * ‖w - w'‖ := by
  refine ⟨fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_⟩
  · have hf : 0 < f w := hlam.trans_le (hfl w hw)
    rw [abs_of_pos (inv_pos.2 hf)]; exact inv_anti₀ hlam (hfl w hw)
  · have hf : 0 < f w := hlam.trans_le (hfl w hw)
    have hf' : 0 < f w' := hlam.trans_le (hfl w' hw')
    have hLf : 0 ≤ Lf * ‖w - w'‖ := (abs_nonneg _).trans (hfL w hw w' hw')
    rw [inv_sub_inv hf.ne' hf'.ne', abs_div, abs_mul, abs_of_pos hf, abs_of_pos hf', abs_sub_comm,
      div_le_iff₀ (mul_pos hf hf')]
    calc |f w - f w'| ≤ Lf * ‖w - w'‖ := hfL w hw w' hw'
      _ = Lf / lam ^ 2 * ‖w - w'‖ * (lam * lam) := by field_simp
      _ ≤ Lf / lam ^ 2 * ‖w - w'‖ * (f w * f w') :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hfl w hw) (hfl w' hw') hlam.le hf.le)
            (by rw [mul_comm, ← mul_div_assoc]; exact div_nonneg
                 (by rw [mul_comm]; exact hLf) (sq_nonneg _))

/-- `CdotBG` is bounded and Lipschitz along bounded Lipschitz inputs. -/
private theorem lawV_reg_aux_cdot {α : Type*} [NormedAddCommGroup α] {S : Set α} (zf : α → E F)
    (D0 D1 : α → (R2 →L[ℝ] R2))
    {X BD LD lam Ψ : ℝ} (hX : 0 ≤ X) (hBD : 0 ≤ BD) (hLD : 0 ≤ LD) (hlam : 0 < lam) (hΨ : 0 ≤ Ψ)
    (cB : ∀ w ∈ S, ‖childXi F (zf w)‖ ≤ X)
    (cL : ∀ w ∈ S, ∀ w' ∈ S, ‖childXi F (zf w) - childXi F (zf w')‖ ≤ 2 * ‖w - w'‖)
    (pB : ∀ w ∈ S, ‖parentXi F (zf w)‖ ≤ X)
    (pL : ∀ w ∈ S, ∀ w' ∈ S, ‖parentXi F (zf w) - parentXi F (zf w')‖ ≤ 2 * ‖w - w'‖)
    (d0B : ∀ w ∈ S, ‖D0 w‖ ≤ BD) (d0L : ∀ w ∈ S, ∀ w' ∈ S, ‖D0 w - D0 w'‖ ≤ LD * ‖w - w'‖)
    (d1B : ∀ w ∈ S, ‖D1 w‖ ≤ BD) (d1L : ∀ w ∈ S, ∀ w' ∈ S, ‖D1 w - D1 w'‖ ≤ LD * ‖w - w'‖) :
    ∃ Bc Lc : ℝ, 0 ≤ Bc ∧ 0 ≤ Lc ∧ ∀ ψ₀ : ℝ, |ψ₀| ≤ Ψ →
      (∀ w ∈ S, |CdotBG F ψ₀ lam (zf w) (D0 w) (D1 w)| ≤ Bc) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |CdotBG F ψ₀ lam (zf w) (D0 w) (D1 w) -
        CdotBG F ψ₀ lam (zf w') (D0 w') (D1 w')| ≤
        Lc * ‖w - w'‖ := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have pcB : ∀ w ∈ S, ‖perp (childXi F (zf w))‖ ≤ X := fun w hw ↦ by
    rw [Tower.frame2D_facts_aux_norm_perp]; exact cB w hw
  have pcL : ∀ w ∈ S, ∀ w' ∈ S, ‖perp (childXi F (zf w)) - perp (childXi F (zf w'))‖ ≤
      2 * ‖w - w'‖ :=
    fun w hw w' hw' ↦ by
      rw [BoussinesqBlowup.Evolution.reg_uFrPres_lip_aux_perp_sub,
          Tower.frame2D_facts_aux_norm_perp]
      exact cL w hw w' hw'
  have ppB : ∀ w ∈ S, ‖perp (parentXi F (zf w))‖ ≤ X := fun w hw ↦ by
    rw [Tower.frame2D_facts_aux_norm_perp]; exact pB w hw
  have ppL : ∀ w ∈ S, ∀ w' ∈ S, ‖perp (parentXi F (zf w)) - perp (parentXi F (zf w'))‖ ≤
      2 * ‖w - w'‖ :=
    fun w hw w' hw' ↦ by
      rw [BoussinesqBlowup.Evolution.reg_uFrPres_lip_aux_perp_sub,
          Tower.frame2D_facts_aux_norm_perp]
      exact pL w hw w' hw'
  obtain ⟨BNm, LNm, hBNm, hLNm, NmB, NmL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inner (S := S) ⟨hX, h2, hX, h2⟩ cB cL pB pL
  obtain ⟨Blv, Llv, hBlv, hLlv, lvB, lvL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inner (S := S) ⟨hX, h2, hX, h2⟩ pcB pcL pB pL
  obtain ⟨BLv, LLv, hBLv, hLLv, LvB, LvL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_max_const (S := S) lam ⟨hBlv, hLlv⟩ lvB lvL
  have Lvlow : ∀ w ∈ S, lam ≤ max (inner ℝ (perp (childXi F (zf w))) (parentXi F (zf w))) lam :=
    fun w _ ↦ le_max_right _ _
  obtain ⟨Biv, Liv, hBiv, hLiv, ivB, ivL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inv (S := S) hlam hLLv Lvlow LvL
  obtain ⟨B1, L1, hB1, hL1, s1B, s1L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_clm (S := S) ⟨hBD, hLD, hX, h2⟩ d1B d1L pB pL
  obtain ⟨B2, L2, hB2, hL2, s0B, s0L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_clm (S := S) ⟨hBD, hLD, hX, h2⟩ d0B d0L cB cL
  obtain ⟨B3, L3, hB3, hL3, s1pB, s1pL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_clm (S := S) ⟨hBD, hLD, hX, h2⟩ d1B d1L ppB ppL
  obtain ⟨B4, L4, hB4, hL4, s0pB, s0pL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_clm (S := S) ⟨hBD, hLD, hX, h2⟩ d0B d0L pcB pcL
  obtain ⟨B5, L5, hB5, hL5, n1B, n1L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inner (S := S) ⟨hX, h2, hB1, hL1⟩ cB cL s1B s1L
  obtain ⟨B6, L6, hB6, hL6, n2B, n2L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inner (S := S) ⟨hB2, hL2, hX, h2⟩ s0B s0L pB pL
  obtain ⟨B7, L7, hB7, hL7, l1B, l1L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inner (S := S) ⟨hX, h2, hB3, hL3⟩ cB cL s1pB s1pL
  obtain ⟨B8, L8, hB8, hL8, l2B, l2L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inner (S := S) ⟨hB4, hL4, hX, h2⟩ s0pB s0pL pB pL
  obtain ⟨nn1B, nn1L⟩ := Evolution.Tower.lawW_reg_aux_bl_neg (S := S) n1B n1L
  obtain ⟨BNd, LNd, hBNd, hLNd, NdB, NdL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_sub (S := S) ⟨hB5, hL5, hB6, hL6⟩ nn1B nn1L n2B n2L
  obtain ⟨BLd, LLd, hBLd, hLLd, LdB, LdL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_sub (S := S) ⟨hB7, hL7, hB8, hL8⟩ l1B l1L l2B l2L
  obtain ⟨Bm1, Lm1, hBm1, hLm1, m1B, m1L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_mul (S := S) ⟨hBNd, hLNd, hBLv, hLLv⟩ NdB NdL LvB LvL
  obtain ⟨Bm2, Lm2, hBm2, hLm2, m2B, m2L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_mul (S := S) ⟨hBNm, hLNm, hBLd, hLLd⟩ NmB NmL LdB LdL
  obtain ⟨Bnu, Lnu, hBnu, hLnu, nuB, nuL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_sub (S := S) ⟨hBm1, hLm1, hBm2, hLm2⟩ m1B m1L m2B m2L
  obtain ⟨Bq1, Lq1, hBq1, hLq1, q1B, q1L⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_mul (S := S) ⟨hBnu, hLnu, hBiv, hLiv⟩ nuB nuL ivB ivL
  obtain ⟨Bq, Lq, hBq, hLq, qB, qL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_mul (S := S) ⟨hBq1, hLq1, hBiv, hLiv⟩ q1B q1L ivB ivL
  have hCd : ∀ (ψ₀ : ℝ) (w : α), CdotBG F ψ₀ lam (zf w) (D0 w) (D1 w) =
      ψ₀ * (((-inner ℝ (childXi F (zf w)) ((D1 w) (parentXi F (zf w))) -
        inner ℝ ((D0 w) (childXi F (zf w))) (parentXi F (zf w))) *
        max (inner ℝ (perp (childXi F (zf w))) (parentXi F (zf w))) lam -
        inner ℝ (childXi F (zf w)) (parentXi F (zf w)) *
          (inner ℝ (childXi F (zf w)) ((D1 w) (perp (parentXi F (zf w)))) -
            inner ℝ ((D0 w) (perp (childXi F (zf w)))) (parentXi F (zf w)))) *
        (max (inner ℝ (perp (childXi F (zf w))) (parentXi F (zf w))) lam)⁻¹ *
        (max (inner ℝ (perp (childXi F (zf w))) (parentXi F (zf w))) lam)⁻¹) := by
    intro ψ₀ w
    simp only [CdotBG, level, div_eq_mul_inv, sq, mul_inv]
    ring
  refine ⟨Ψ * Bq, Ψ * Lq, by positivity, by positivity, fun ψ₀ hψ ↦
      ⟨fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_⟩⟩
  · rw [hCd, abs_mul]; exact mul_le_mul hψ (qB w hw) (abs_nonneg _) hΨ
  · rw [hCd, hCd, ← mul_sub, abs_mul]
    exact (mul_le_mul hψ (qL w hw w' hw') (abs_nonneg _) hΨ).trans (le_of_eq (mul_assoc _ _ _).symm)

/-- `clampC` is bounded and Lipschitz along bounded Lipschitz inputs. -/
private theorem lawV_reg_aux_clamp {α : Type*} [NormedAddCommGroup α] {S : Set α} (zf : α → E F)
    {X lam Ψ : ℝ} (Cfl Chi : ℝ)
    (hX : 0 ≤ X) (hlam : 0 < lam) (hΨ : 0 ≤ Ψ) (hCC : Cfl ≤ Chi)
    (cB : ∀ w ∈ S, ‖childXi F (zf w)‖ ≤ X)
    (cL : ∀ w ∈ S, ∀ w' ∈ S, ‖childXi F (zf w) - childXi F (zf w')‖ ≤ 2 * ‖w - w'‖)
    (pB : ∀ w ∈ S, ‖parentXi F (zf w)‖ ≤ X)
    (pL : ∀ w ∈ S, ∀ w' ∈ S, ‖parentXi F (zf w) - parentXi F (zf w')‖ ≤ 2 * ‖w - w'‖) :
    ∃ Lcl : ℝ, 0 ≤ Lcl ∧ ∀ ψ₀ : ℝ, |ψ₀| ≤ Ψ →
      (∀ w ∈ S,
        min (max (ψ₀ * inner ℝ (childXi F (zf w)) (parentXi F (zf w)) /
          max (level F (zf w)) lam) Cfl) Chi ∈
        Icc Cfl Chi) ∧
      ∀ w ∈ S, ∀ w' ∈ S,
        |min (max (ψ₀ * inner ℝ (childXi F (zf w)) (parentXi F (zf w)) /
            max (level F (zf w)) lam) Cfl) Chi -
          min (max (ψ₀ * inner ℝ (childXi F (zf w')) (parentXi F (zf w')) /
            max (level F (zf w')) lam) Cfl) Chi| ≤
          Lcl * ‖w - w'‖ := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have pcB : ∀ w ∈ S, ‖perp (childXi F (zf w))‖ ≤ X := fun w hw ↦ by
    rw [Tower.frame2D_facts_aux_norm_perp]; exact cB w hw
  have pcL : ∀ w ∈ S, ∀ w' ∈ S, ‖perp (childXi F (zf w)) - perp (childXi F (zf w'))‖ ≤
      2 * ‖w - w'‖ :=
    fun w hw w' hw' ↦ by
      rw [BoussinesqBlowup.Evolution.reg_uFrPres_lip_aux_perp_sub,
          Tower.frame2D_facts_aux_norm_perp]
      exact cL w hw w' hw'
  obtain ⟨BNm, LNm, hBNm, hLNm, NmB, NmL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inner (S := S) ⟨hX, h2, hX, h2⟩ cB cL pB pL
  obtain ⟨Blv, Llv, hBlv, hLlv, lvB, lvL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inner (S := S) ⟨hX, h2, hX, h2⟩ pcB pcL pB pL
  obtain ⟨BLv, LLv, _, hLLv, _, LvL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_max_const (S := S) lam ⟨hBlv, hLlv⟩ lvB lvL
  have Lvlow : ∀ w ∈ S, lam ≤ max (inner ℝ (perp (childXi F (zf w))) (parentXi F (zf w))) lam :=
    fun w _ ↦ le_max_right _ _
  obtain ⟨Biv, Liv, hBiv, hLiv, ivB, ivL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_inv (S := S) hlam hLLv Lvlow LvL
  obtain ⟨Br, Lr, _, hLr, _, rL⟩ :=
    Evolution.Tower.lawW_reg_aux_bl_mul (S := S) ⟨hBNm, hLNm, hBiv, hLiv⟩ NmB NmL ivB ivL
  have hcl : ∀ (ψ₀ : ℝ) (w : α), ψ₀ * inner ℝ (childXi F (zf w)) (parentXi F (zf w)) /
      max (level F (zf w)) lam =
      ψ₀ * (inner ℝ (childXi F (zf w)) (parentXi F (zf w)) *
        (max (inner ℝ (perp (childXi F (zf w))) (parentXi F (zf w))) lam)⁻¹) := by
    intro ψ₀ w; simp only [level, div_eq_mul_inv, mul_assoc]
  refine ⟨Ψ * Lr, by positivity, fun ψ₀ hψ ↦
      ⟨fun w _ ↦ ⟨le_min (le_max_right _ _) hCC, min_le_right _ _⟩,
    fun w hw w' hw' ↦ ?_⟩⟩
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [hcl, hcl, ← mul_sub, abs_mul]
  exact (mul_le_mul hψ (rL w hw w' hw') (abs_nonneg _) hΨ).trans (le_of_eq (mul_assoc _ _ _).symm)

/-- A law bounded by `B` and Lipschitz in all four arguments on the region is regular. -/
theorem lawV_reg_aux_pack4 (φ : SteeringLaw F) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (B L : ℝ) (hL : 0 ≤ L)
    (hB : ∀ w ∈ Icc 0 T ×ˢ Region F R γ c r₀ ×ˢ (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ×ˢ
        (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))), |φ w.1 w.2.1 w.2.2.1 w.2.2.2| ≤ B)
    (hLip : ∀ w ∈ Icc 0 T ×ˢ Region F R γ c r₀ ×ˢ (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ×ˢ
        (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))),
      ∀ w' ∈ Icc 0 T ×ˢ Region F R γ c r₀ ×ˢ (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ×ˢ
        (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))),
      |φ w.1 w.2.1 w.2.2.1 w.2.2.2 - φ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2| ≤ L * ‖w - w'‖) :
    LawReg F φ T R γ c r₀ L B := by
  refine ⟨?_, fun t ht z hz J D ↦ hB (t, z, J, D) ⟨ht, hz, mem_univ _, mem_univ _⟩,
    fun t ht z hz z' hz' J J' D D' ↦ ?_⟩
  · rw [Metric.continuousOn_iff]
    intro w hw ε hε
    refine ⟨ε / (L + 1), by positivity, fun w' hw' hd ↦ ?_⟩
    rw [Real.dist_eq]
    calc |φ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2 - φ w.1 w.2.1 w.2.2.1 w.2.2.2| ≤
          L * ‖w' - w‖ := hLip w' hw' w hw
      _ ≤ (L + 1) * dist w' w := by rw [dist_eq_norm]; nlinarith [norm_nonneg (w' - w)]
      _ < ε := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hd
  · have h := hLip (t, z, J, D) ⟨ht, hz, mem_univ _, mem_univ _⟩ (t, z', J', D') ⟨ht, hz',
        mem_univ _, mem_univ _⟩
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hL)
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_le_iff]
    refine ⟨by positivity, ?_, ?_, ?_⟩ <;>
        linarith [norm_nonneg (z - z'), norm_nonneg (J - J'), norm_nonneg (D - D')]

/-- Bounds for `Dhat0` and `Dhat1` of clamped gradients. -/
private theorem lawV_reg_aux_dhat {RJ : ℝ} (hRJ : 0 ≤ RJ) (D D' : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    ‖Dhat1 F (clampGr F RJ D)‖ ≤ RJ ∧
    ‖Dhat1 F (clampGr F RJ D) - Dhat1 F (clampGr F RJ D')‖ ≤ 2 * ‖D - D'‖ ∧
    ‖Dhat0 F (clampGr F RJ D)‖ ≤ RJ ∧ ‖Dhat0 F (clampGr F RJ D) - Dhat0 F (clampGr F RJ D')‖ ≤
      2 * ‖D - D'‖ := by
  have h1 : ∀ i, ‖clampOp RJ (D i)‖ ≤ RJ ∧ ‖clampOp RJ (D i) - clampOp RJ (D' i)‖ ≤
      2 * ‖D - D'‖ := fun i ↦
    ⟨(lawW_reg_aux_clampOp hRJ (D i) (D i)).1, (lawW_reg_aux_clampOp hRJ (D i) (D' i)).2.trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (D - D') i) (by norm_num))⟩
  refine ⟨(h1 _).1, (h1 _).2, ?_, ?_⟩
  · by_cases hk : F.k = 0
    · simp only [Dhat0, hk, dite_true, norm_zero]; exact hRJ
    · simp only [Dhat0, hk, dite_false]; exact (h1 _).1
  · by_cases hk : F.k = 0
    · simp only [Dhat0, hk, dite_true, sub_self, norm_zero]; positivity
    · simp only [Dhat0, hk, dite_false]; exact (h1 _).2

/-- Bounds and Lipschitz constants of the wave vectors, steering gradients and level on the
region. -/
private theorem lawV_reg_aux_reads4 {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} {RJ T : ℝ} (hR : 0 ≤ R)
    (hRJ : 0 ≤ RJ) :
    let S : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
      Icc 0 T ×ˢ Region F R γ c r₀ ×ˢ univ ×ˢ univ
    (∀ w ∈ S, ‖childXi F w.2.1‖ ≤ 2 * R + 1) ∧
    (∀ w ∈ S, ∀ w' ∈ S, ‖childXi F w.2.1 - childXi F w'.2.1‖ ≤ 2 * ‖w - w'‖) ∧
    (∀ w ∈ S, ‖parentXi F w.2.1‖ ≤ 2 * R + 1) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ‖parentXi F w.2.1 - parentXi F w'.2.1‖ ≤ 2 * ‖w - w'‖) ∧
    (∀ w ∈ S, ‖sumOlder F (clampGr F RJ w.2.2.1)‖ ≤ (F.k + 1) * RJ) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ‖sumOlder F (clampGr F RJ w.2.2.1) - sumOlder F (clampGr F RJ w'.2.2.1)‖ ≤
        (2 * (F.k + 1)) * ‖w - w'‖) ∧
    (∀ w ∈ S, ‖Dhat0 F (clampGr F RJ w.2.2.2)‖ ≤ RJ) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ‖Dhat0 F (clampGr F RJ w.2.2.2) -
        Dhat0 F (clampGr F RJ w'.2.2.2)‖ ≤ 2 * ‖w - w'‖) ∧
    (∀ w ∈ S, ‖Dhat1 F (clampGr F RJ w.2.2.2)‖ ≤ RJ) ∧
      (∀ w ∈ S, ∀ w' ∈ S, ‖Dhat1 F (clampGr F RJ w.2.2.2) -
        Dhat1 F (clampGr F RJ w'.2.2.2)‖ ≤ 2 * ‖w - w'‖) ∧
    (∀ w ∈ S, ∀ w' ∈ S, ‖w.2.1 - w'.2.1‖ ≤ ‖w - w'‖) ∧
    (∀ w ∈ S, ∀ w' ∈ S, |w.1 - w'.1| ≤ ‖w - w'‖) := by
  intro S
  have hz : ∀ w ∈ S, ∀ w' ∈ S, ‖w.2.1 - w'.2.1‖ ≤ ‖w - w'‖ := fun w _ w' _ ↦
    (norm_fst_le _).trans (norm_snd_le (w - w'))
  have hJ : ∀ w ∈ S, ∀ w' ∈ S, ‖w.2.2.1 - w'.2.2.1‖ ≤ ‖w - w'‖ := fun w _ w' _ ↦
    ((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le (w - w'))
  have hD : ∀ w ∈ S, ∀ w' ∈ S, ‖w.2.2.2 - w'.2.2.2‖ ≤ ‖w - w'‖ := fun w _ w' _ ↦
    ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_snd_le (w - w'))
  have ht : ∀ w ∈ S, ∀ w' ∈ S, |w.1 - w'.1| ≤ ‖w - w'‖ := fun w _ w' _ ↦ by
    have := norm_fst_le (w - w'); rwa [Real.norm_eq_abs] at this
  obtain ⟨hcB, hcL⟩ := lawW_reg_aux_childXi F (R := R) (γ := γ) (c := c) (r₀ := r₀)
  obtain ⟨hpB, hpL⟩ := lawW_reg_aux_parentXi F (R := R) (γ := γ) (c := c) (r₀ := r₀) hR
  have hk0 : (0 : ℝ) ≤ F.k + 1 := by positivity
  have hJl : ∀ w ∈ S, ∀ w' ∈ S, ‖clampGr F RJ w.2.2.1 - clampGr F RJ w'.2.2.1‖ ≤ 2 * ‖w - w'‖ :=
    fun w hw w' hw' ↦
    (lawW_reg_aux_clampGr F hRJ w.2.2.1 w'.2.2.1).2.trans
      (mul_le_mul_of_nonneg_left (hJ w hw w' hw') (by norm_num))
  refine ⟨fun w hw ↦ (hcB w.2.1 hw.2.1).trans (by linarith),
    fun w hw w' hw' ↦ (hcL w.2.1 w'.2.1).trans
      (mul_le_mul_of_nonneg_left (hz w hw w' hw') (by norm_num)),
    fun w hw ↦ hpB w.2.1 hw.2.1,
    fun w hw w' hw' ↦ (hpL w.2.1 w'.2.1).trans
      (mul_le_mul_of_nonneg_left (hz w hw w' hw') (by norm_num)),
    fun w _ ↦ (lawW_reg_aux_sumJ F _ _ (clampGr F RJ w.2.2.1)).1.trans
      (mul_le_mul_of_nonneg_left (lawW_reg_aux_clampGr F hRJ w.2.2.1 w.2.2.1).1 hk0),
    fun w hw w' hw' ↦ ?_,
    fun w _ ↦ (lawV_reg_aux_dhat F hRJ w.2.2.2 w.2.2.2).2.2.1,
    fun w hw w' hw' ↦ (lawV_reg_aux_dhat F hRJ w.2.2.2 w'.2.2.2).2.2.2.trans
      (mul_le_mul_of_nonneg_left (hD w hw w' hw') (by norm_num)),
    fun w _ ↦ (lawV_reg_aux_dhat F hRJ w.2.2.2 w.2.2.2).1,
    fun w hw w' hw' ↦ (lawV_reg_aux_dhat F hRJ w.2.2.2 w'.2.2.2).2.1.trans
      (mul_le_mul_of_nonneg_left (hD w hw w' hw') (by norm_num)),
    hz, ht⟩
  unfold sumOlder
  rw [(lawW_reg_aux_sumJ F _ (clampGr F RJ w.2.2.1) (clampGr F RJ w'.2.2.1)).2]
  refine (lawW_reg_aux_sumJ F _ (clampGr F RJ w.2.2.1 - clampGr F RJ w'.2.2.1)
    (clampGr F RJ w.2.2.1 - clampGr F RJ w'.2.2.1)).1.trans ?_
  calc (F.k + 1 : ℝ) * ‖clampGr F RJ w.2.2.1 - clampGr F RJ w'.2.2.1‖ ≤
        (F.k + 1) * (2 * ‖w - w'‖) :=
        mul_le_mul_of_nonneg_left (hJl w hw w' hw') hk0
    _ = (2 * (F.k + 1)) * ‖w - w'‖ := by ring

/-- Core bound of `lawV_reg`: the over-tilt law is bounded and Lipschitz on the region, uniformly
over the box. -/
theorem lawV_reg_aux_core (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hR : 0 ≤ R) (hc : 0 < c)
    {RJ : ℝ} (hRJ : 0 ≤ RJ) :
    let S : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
      Icc 0 B.Tera ×ˢ Region F R γ c r₀ ×ˢ univ ×ˢ univ
    ∃ Bc Lc Lcl BP LP Mw Lw : ℝ, 0 ≤ Bc ∧ 0 ≤ Lc ∧ 0 ≤ Lcl ∧ 0 ≤ BP ∧ 0 ≤ LP ∧ 0 ≤ Mw ∧ 0 ≤ Lw ∧
      ∀ pd : PhaseData, pd.InBox B →
      (∀ w ∈ S, |Cdot0 F pd.psi0 pd.levFloor w.2.1 (clampGr F RJ w.2.2.2)| ≤ Bc) ∧
      (∀ w ∈ S, ∀ w' ∈ S, |Cdot0 F pd.psi0 pd.levFloor w.2.1 (clampGr F RJ w.2.2.2) -
        Cdot0 F pd.psi0 pd.levFloor w'.2.1 (clampGr F RJ w'.2.2.2)| ≤ Lc * ‖w - w'‖) ∧
      (∀ w ∈ S, |Cdot1 F pd.psi0 pd.levFloor w.2.1| ≤ Bc) ∧
      (∀ w ∈ S, ∀ w' ∈ S, |Cdot1 F pd.psi0 pd.levFloor w.2.1 -
        Cdot1 F pd.psi0 pd.levFloor w'.2.1| ≤ Lc * ‖w - w'‖) ∧
      (∀ w ∈ S, clampC F pd w.2.1 ∈ Icc B.Cfloor B.Chi) ∧
      (∀ w ∈ S, ∀ w' ∈ S, |clampC F pd w.2.1 - clampC F pd w'.2.1| ≤ Lcl * ‖w - w'‖) ∧
      (∀ w ∈ S, |dPu pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1)| ≤ BP) ∧
      (∀ w ∈ S, ∀ w' ∈ S, |dPu pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1) -
        dPu pd (pd.varpi * (w'.1 - pd.tCross)) (clampC F pd w'.2.1)| ≤ LP * ‖w - w'‖) ∧
      (∀ w ∈ S, |dPC pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1)| ≤ BP) ∧
      (∀ w ∈ S, ∀ w' ∈ S, |dPC pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1) -
        dPC pd (pd.varpi * (w'.1 - pd.tCross)) (clampC F pd w'.2.1)| ≤ LP * ‖w - w'‖) ∧
      (∀ w ∈ S, |lawW F RJ w.1 w.2.1 w.2.2.1 w.2.2.2| ≤ Mw) ∧
      (∀ w ∈ S, ∀ w' ∈ S, |lawW F RJ w.1 w.2.1 w.2.2.1 w.2.2.2 -
        lawW F RJ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2| ≤ Lw * ‖w - w'‖) := by
  intro S
  have hΨ0 : 0 ≤ |B.psiHi| := abs_nonneg _
  have hΦ0 : 0 ≤ |B.varpiHi| := abs_nonneg _
  have hX : 0 ≤ 2 * R + 1 := by positivity
  obtain ⟨Lw, Mw, hLw, hMw, hW⟩ := lawW_reg F B.Tera R γ c r₀ hR hc hRJ
  obtain ⟨cB, cL, pB, pL, _, _, h0B, h0L, h1B, h1L, zL, tL⟩ :=
    lawV_reg_aux_reads4 F (R := R) (γ := γ) (c := c) (r₀ := r₀) (RJ := RJ) (T := B.Tera) hR hRJ
  obtain ⟨Bs, Ls, _, hLs, sB, sL⟩ := lawW_reg_aux_steer F R γ c r₀
  have s1B : ∀ w ∈ S, ‖steerS1 F w.2.1‖ ≤ Bs := fun w hw ↦ (sB w.2.1 hw.2.1).1
  have s0B : ∀ w ∈ S, ‖steerS0 F w.2.1‖ ≤ Bs := fun w hw ↦ (sB w.2.1 hw.2.1).2
  have s1L : ∀ w ∈ S, ∀ w' ∈ S, ‖steerS1 F w.2.1 - steerS1 F w'.2.1‖ ≤ Ls * ‖w - w'‖ :=
    fun w hw w' hw' ↦
    (sL _ hw.2.1 _ hw'.2.1).1.trans (mul_le_mul_of_nonneg_left (zL w hw w' hw') hLs)
  have s0L : ∀ w ∈ S, ∀ w' ∈ S, ‖steerS0 F w.2.1 - steerS0 F w'.2.1‖ ≤ Ls * ‖w - w'‖ :=
    fun w hw w' hw' ↦
    (sL _ hw.2.1 _ hw'.2.1).2.trans (mul_le_mul_of_nonneg_left (zL w hw w' hw') hLs)
  have hBD : 0 ≤ max RJ Bs := le_max_of_le_left hRJ
  have hLD : 0 ≤ max 2 Ls := le_max_of_le_left (by norm_num)
  obtain ⟨Bc0, Lc0, hBc0, hLc0, hC0⟩ := lawV_reg_aux_cdot F (S := S) (fun w ↦ w.2.1)
    (fun w ↦ Dhat0 F (clampGr F RJ w.2.2.2)) (fun w ↦ Dhat1 F (clampGr F RJ w.2.2.2))
      (lam := B.levFloor)
    hX hBD hLD hB.lev hΨ0 cB cL pB pL
    (fun w hw ↦ (h0B w hw).trans (le_max_left _ _))
    (fun w hw w' hw' ↦ (h0L w hw w' hw').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun w hw ↦ (h1B w hw).trans (le_max_left _ _))
    (fun w hw w' hw' ↦ (h1L w hw w' hw').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  obtain ⟨Bc1, Lc1, _, _, hC1⟩ := lawV_reg_aux_cdot F (S := S) (fun w ↦ w.2.1)
    (fun w ↦ steerS0 F w.2.1) (fun w ↦ steerS1 F w.2.1)
      (lam := B.levFloor) hX hBD hLD hB.lev hΨ0 cB cL pB pL
    (fun w hw ↦ (s0B w hw).trans (le_max_right _ _))
    (fun w hw w' hw' ↦ (s0L w hw w' hw').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    (fun w hw ↦ (s1B w hw).trans (le_max_right _ _))
    (fun w hw w' hw' ↦ (s1L w hw w' hw').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  obtain ⟨Lcl, hLcl, hCl⟩ := lawV_reg_aux_clamp F (S := S) (fun w ↦ w.2.1)
      (lam := B.levFloor) B.Cfloor B.Chi
    hX hB.lev hΨ0 hB.CC cB cL pB pL
  obtain ⟨BP, LP, hBP, hLP, hP⟩ :=
    Evolution.Tower.flatOverTiltControl_box_bounds B.psiLo B.psiHi B.sigLo B.sigHi B.Dlo B.Dhi
    (-(|B.varpiHi| * |B.TcrossHi|)) (|B.varpiHi| * |B.Tera|) B.Cfloor B.Chi hB.psi
      hB.psiHi hB.D hB.C
  refine ⟨max Bc0 Bc1, max Lc0 Lc1, Lcl, BP, LP * (|B.varpiHi| + Lcl), Mw, 3 * Lw,
      le_max_of_le_left hBc0,
    le_max_of_le_left hLc0, hLcl, hBP, by positivity, hMw, by positivity, fun pd hpd ↦ ?_⟩
  have hψ : |pd.psi0| ≤ |B.psiHi| :=
    abs_le_abs hpd.psi.2 (by linarith [hB.psi, hpd.psi.1, hpd.psi.2])
  have hϖ : |pd.varpi| ≤ |B.varpiHi| :=
    abs_le_abs hpd.varpi.2 (by linarith [hB.varpi, hpd.varpi.1, hpd.varpi.2])
  have hψI : pd.psi0 ∈ Icc B.psiLo B.psiHi := hpd.psi
  have hσI : pd.sigv ∈ Icc B.sigLo B.sigHi := hpd.sig
  have hDI : pd.D ∈ Icc B.Dlo B.Dhi := hpd.D
  have hcl : ∀ z, clampC F pd z =
      min (max (pd.psi0 * inner ℝ (childXi F z) (parentXi F z) /
        max (level F z) B.levFloor) B.Cfloor) B.Chi := by
    intro z; simp only [clampC, hpd.lev, hpd.Cfloor, hpd.Chi]
  obtain ⟨c0B, c0L⟩ := hC0 pd.psi0 hψ
  obtain ⟨c1B, c1L⟩ := hC1 pd.psi0 hψ
  obtain ⟨clI, clL⟩ := hCl pd.psi0 hψ
  have hu : ∀ w ∈ S, pd.varpi * (w.1 - pd.tCross) ∈
      Icc (-(|B.varpiHi| * |B.TcrossHi|)) (|B.varpiHi| * |B.Tera|) := by
    intro w hw
    have ht : w.1 ∈ Icc 0 B.Tera := hw.1
    have hϖ0 : 0 ≤ pd.varpi := (hB.varpi.trans_le hpd.varpi.1).le
    have hϖ1 : pd.varpi ≤ |B.varpiHi| := hpd.varpi.2.trans (le_abs_self _)
    constructor
    · have h1 : pd.varpi * pd.tCross ≤ |B.varpiHi| * |B.TcrossHi| :=
        mul_le_mul hϖ1 (hpd.cross.2.trans (le_abs_self _)) hpd.cross.1 (abs_nonneg _)
      nlinarith [ht.1, hϖ0]
    · have h1 : pd.varpi * w.1 ≤ |B.varpiHi| * |B.Tera| :=
        mul_le_mul hϖ1 (ht.2.trans (le_abs_self _)) ht.1 (abs_nonneg _)
      nlinarith [hpd.cross.1, hϖ0]
  have hut : ∀ w ∈ S, ∀ w' ∈ S,
      |pd.varpi * (w.1 - pd.tCross) - pd.varpi * (w'.1 - pd.tCross)| ≤ |B.varpiHi| * ‖w - w'‖ := by
    intro w hw w' hw'
    rw [← mul_sub, abs_mul, show w.1 - pd.tCross - (w'.1 - pd.tCross) = w.1 - w'.1 by ring]
    exact mul_le_mul hϖ (tL w hw w' hw') (abs_nonneg _) hΦ0
  have hPt : ∀ w ∈ S, ∀ w' ∈ S,
      (|dPu pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1)| ≤ BP ∧
        |dPC pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1)| ≤ BP) ∧
      |dPu pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1) -
        dPu pd (pd.varpi * (w'.1 - pd.tCross)) (clampC F pd w'.2.1)| ≤
          LP * (|B.varpiHi| + Lcl) * ‖w - w'‖ ∧
      |dPC pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1) -
        dPC pd (pd.varpi * (w'.1 - pd.tCross)) (clampC F pd w'.2.1)| ≤
          LP * (|B.varpiHi| + Lcl) * ‖w - w'‖ := by
    intro w hw w' hw'
    have hm := clI w hw; have hm' := clI w' hw'
    rw [← hcl] at hm hm'
    obtain ⟨⟨-, hb1, hb2⟩, -, hl1, hl2⟩ :=
      hP pd.psi0 hψI pd.sigv hσI pd.D hDI _ (hu w hw) _ (hu w' hw')
      (clampC F pd w.2.1) hm (clampC F pd w'.2.1) hm'
    have hcc : |clampC F pd w.2.1 - clampC F pd w'.2.1| ≤ Lcl * ‖w - w'‖ := by cas
    have hsum : |pd.varpi * (w.1 - pd.tCross) - pd.varpi * (w'.1 - pd.tCross)| +
        |clampC F pd w.2.1 - clampC F pd w'.2.1| ≤ (|B.varpiHi| + Lcl) * ‖w - w'‖ := by
      rw [add_mul]; exact add_le_add (hut w hw w' hw') hcc
    unfold dPu dPC
    exact ⟨⟨hb1, hb2⟩, hl1.trans
        ((mul_le_mul_of_nonneg_left hsum hLP).trans (le_of_eq (mul_assoc _ _ _).symm)),
      hl2.trans ((mul_le_mul_of_nonneg_left hsum hLP).trans (le_of_eq (mul_assoc _ _ _).symm))⟩
  refine ⟨fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_, fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_,
    fun w hw ↦ by rw [hcl]; exact clI w hw, fun w hw w' hw' ↦ by
      rw [hcl, hcl]; exact clL w hw w' hw',
    fun w hw ↦ (hPt w hw w hw).1.1, fun w hw w' hw' ↦ (hPt w hw w' hw').2.1,
    fun w hw ↦ (hPt w hw w hw).1.2, fun w hw w' hw' ↦ (hPt w hw w' hw').2.2,
    fun w hw ↦ hW.bound w.1 hw.1 w.2.1 hw.2.1 _ _, fun w hw w' hw' ↦ ?_⟩
  · change |CdotBG F pd.psi0 pd.levFloor w.2.1 (Dhat0 F (clampGr F RJ w.2.2.2))
        (Dhat1 F (clampGr F RJ w.2.2.2))| ≤ _
    rw [hpd.lev]; exact (c0B w hw).trans (le_max_left _ _)
  · change |CdotBG F pd.psi0 pd.levFloor w.2.1 (Dhat0 F (clampGr F RJ w.2.2.2))
        (Dhat1 F (clampGr F RJ w.2.2.2)) -
      CdotBG F pd.psi0 pd.levFloor w'.2.1 (Dhat0 F (clampGr F RJ w'.2.2.2))
        (Dhat1 F (clampGr F RJ w'.2.2.2))| ≤ _
    rw [hpd.lev]
    exact (c0L w hw w' hw').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · change |CdotBG F pd.psi0 pd.levFloor w.2.1 (steerS0 F w.2.1) (steerS1 F w.2.1)| ≤ _
    rw [hpd.lev]; exact (c1B w hw).trans (le_max_right _ _)
  · change |CdotBG F pd.psi0 pd.levFloor w.2.1 (steerS0 F w.2.1) (steerS1 F w.2.1) -
      CdotBG F pd.psi0 pd.levFloor w'.2.1 (steerS0 F w'.2.1) (steerS1 F w'.2.1)| ≤ _
    rw [hpd.lev]
    exact (c1L w hw w' hw').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · have e : lawW F RJ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2 = lawW F RJ w.1 w'.2.1 w'.2.2.1 w'.2.2.2 := rfl
    rw [e]
    refine (hW.lip w.1 hw.1 w.2.1 hw.2.1 w'.2.1 hw'.2.1 w.2.2.1 w'.2.2.1 w.2.2.2 w'.2.2.2).trans ?_
    have hJ : ‖w.2.2.1 - w'.2.2.1‖ ≤ ‖w - w'‖ :=
      ((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le (w - w'))
    have hD : ‖w.2.2.2 - w'.2.2.2‖ ≤ ‖w - w'‖ :=
      ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_snd_le (w - w'))
    nlinarith [zL w hw w' hw', hLw]

/-- The over-tilt law is regular, uniformly over phase data in the box. -/
theorem lawV_reg (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hR : 0 ≤ R) (hc : 0 < c)
    {RJ : ℝ} (hRJ : 0 ≤ RJ) :
    ∃ Lφ Mφ : ℝ, 0 ≤ Lφ ∧ 0 ≤ Mφ ∧ ∀ pd : PhaseData, pd.InBox B →
    LawReg F (lawV F pd RJ) B.Tera R γ c r₀ Lφ Mφ := by
  obtain ⟨Bc, Lc, Lcl, BP, LP, Mw, Lw, hBc, hLc, _, hBP, hLP, _, _, hcore⟩ :=
    lawV_reg_aux_core F B hB R γ c r₀ hR hc hRJ
  obtain ⟨Ba, La, Bs, Ls, hBa, hLa, _, hLs, haS⟩ :=
    lawW_reg_aux_aW_sig F (R := R) (γ := γ) (c := c) (r₀ := r₀) (RJ := RJ) (T := B.Tera) hR hc hRJ
  have hΨ0 : 0 ≤ |B.psiHi| := abs_nonneg _
  have hΦ0 : 0 ≤ |B.varpiHi| := abs_nonneg _
  refine ⟨?_, ?_, ?_, ?_, fun pd hpd ↦ ?_⟩
  rotate_left 4
  · obtain ⟨c0B, c0L, c1B, c1L, -, -, PuB, PuL, PCB, PCL, -, -⟩ := hcore pd hpd
    obtain ⟨aB, aL, sB, sL⟩ := haS
    have hψ : |pd.psi0| ≤ |B.psiHi| :=
      abs_le_abs hpd.psi.2 (by linarith [hB.psi, hpd.psi.1, hpd.psi.2])
    have hϖ : |pd.varpi| ≤ |B.varpiHi| :=
      abs_le_abs hpd.varpi.2 (by linarith [hB.varpi, hpd.varpi.1, hpd.varpi.2])
    set S : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
      Icc 0 B.Tera ×ˢ Region F R γ c r₀ ×ˢ univ ×ˢ univ
    have kψB : ∀ w ∈ S, |(fun _ ↦ pd.psi0) w| ≤ |B.psiHi| := fun _ _ ↦ hψ
    have kψL : ∀ w ∈ S, ∀ w' ∈ S, |(fun _ ↦ pd.psi0) w - (fun _ ↦ pd.psi0) w'| ≤ 0 * ‖w - w'‖ :=
      fun _ _ _ _ ↦ by simp
    have kcB : ∀ w ∈ S, |(fun _ ↦ pd.varpi * pd.psi0) w| ≤ |B.varpiHi| * |B.psiHi| := fun _ _ ↦ by
      change |pd.varpi * pd.psi0| ≤ _; rw [abs_mul]; exact mul_le_mul hϖ hψ (abs_nonneg _) hΦ0
    have kcL : ∀ w ∈ S, ∀ w' ∈ S,
        |(fun _ ↦ pd.varpi * pd.psi0) w - (fun _ ↦ pd.varpi * pd.psi0) w'| ≤ 0 * ‖w - w'‖ :=
      fun _ _ _ _ ↦ by simp
    have t2 := bound_lipschitz_mul (S := S) (mul_nonneg hΦ0 hΨ0) kcB kcL PuB PuL
    have t3a := bound_lipschitz_mul (S := S) hΨ0 kψB kψL PCB PCL
    have t3 := bound_lipschitz_mul (S := S) (mul_nonneg hΨ0 hBP) t3a.1 t3a.2 c0B c0L
    have n1 := lawV_reg_aux_e_add (S := S) aB aL t2.1 t2.2
    have nn := lawV_reg_aux_e_add (S := S) n1.1 n1.2 t3.1 t3.2
    have d2 := bound_lipschitz_mul (S := S) (mul_nonneg hΨ0 hBP) t3a.1 t3a.2 c1B c1L
    have dd := lawV_reg_aux_e_sub (S := S) sB sL d2.1 d2.2
    have dm := lawV_reg_aux_e_max_const (S := S) (1 / 2 : ℝ) dd.1 dd.2
    have dlow : ∀ w ∈ S, (1 / 2 : ℝ) ≤
        max (sigW F w.2.1 - (fun _ ↦ pd.psi0) w * dPC pd (pd.varpi * (w.1 - pd.tCross))
          (clampC F pd w.2.1) *
          Cdot1 F pd.psi0 pd.levFloor w.2.1) (1 / 2) := fun _ _ ↦ le_max_right _ _
    have di := lawV_reg_aux_e_inv (S := S) (by norm_num : (0 : ℝ) < 1 / 2) dlow dm.2
    have fin := bound_lipschitz_mul (S := S) (by positivity) nn.1 nn.2 di.1 di.2
    refine lawV_reg_aux_pack4 F (lawV F pd RJ) B.Tera R γ c r₀ _ _ ?_ (fun w hw ↦ ?_)
        (fun w hw w' hw' ↦ ?_)
    rotate_left 1
    · simpa only [lawV, denClamp, div_eq_mul_inv] using fin.1 w hw
    · simpa only [lawV, denClamp, div_eq_mul_inv] using fin.2 w hw w' hw'
    · positivity
  · positivity
  · positivity

/-- The hold law is regular, uniformly over phase data in the box. -/
theorem lawH_reg (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hR : 0 ≤ R) (hc : 0 < c)
    {RJ : ℝ} (hRJ : 0 ≤ RJ) :
    ∃ Lφ Mφ : ℝ, 0 ≤ Lφ ∧ 0 ≤ Mφ ∧ ∀ pd : PhaseData, pd.InBox B →
    LawReg F (lawH F pd RJ) B.Tera R γ c r₀ Lφ Mφ := by
  obtain ⟨Bc, Lc, Lcl, BP, LP, Mw, Lw, hBc, hLc, hLcl, _, _, _, _, hcore⟩ :=
    lawV_reg_aux_core F B hB R γ c r₀ hR hc hRJ
  obtain ⟨Ba, La, Bs, Ls, hBa, hLa, _, hLs, haS⟩ :=
    lawW_reg_aux_aW_sig F (R := R) (γ := γ) (c := c) (r₀ := r₀) (RJ := RJ) (T := B.Tera) hR hc hRJ
  obtain ⟨BH, LH, hBH, hLH, hH⟩ :=
    Evolution.Tower.holdControl_box_bounds B.psiLo B.psiHi B.Cfloor B.Chi hB.psi hB.C
  have hΨ0 : 0 ≤ |B.psiHi| := abs_nonneg _
  refine ⟨?_, ?_, ?_, ?_, fun pd hpd ↦ ?_⟩
  rotate_left 4
  · obtain ⟨c0B, c0L, c1B, c1L, clI, clL, -, -, -, -, -, -⟩ := hcore pd hpd
    obtain ⟨aB, aL, sB, sL⟩ := haS
    have hψ : |pd.psi0| ≤ |B.psiHi| :=
      abs_le_abs hpd.psi.2 (by linarith [hB.psi, hpd.psi.1, hpd.psi.2])
    have hψI : pd.psi0 ∈ Icc B.psiLo B.psiHi := hpd.psi
    set S : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
      Icc 0 B.Tera ×ˢ Region F R γ c r₀ ×ˢ univ ×ˢ univ
    have kψB : ∀ w ∈ S, |(fun _ ↦ pd.psi0) w| ≤ |B.psiHi| := fun _ _ ↦ hψ
    have kψL : ∀ w ∈ S, ∀ w' ∈ S, |(fun _ ↦ pd.psi0) w - (fun _ ↦ pd.psi0) w'| ≤ 0 * ‖w - w'‖ :=
      fun _ _ _ _ ↦ by simp
    have HB : ∀ w ∈ S, |dHold pd (clampC F pd w.2.1)| ≤ BH := fun w hw ↦
      (hH pd.psi0 hψI _ (clI w hw) _ (clI w hw)).1
    have HL : ∀ w ∈ S, ∀ w' ∈ S, |dHold pd (clampC F pd w.2.1) - dHold pd (clampC F pd w'.2.1)| ≤
        (LH * Lcl) * ‖w - w'‖ :=
      fun w hw w' hw' ↦ (hH pd.psi0 hψI _ (clI w hw) _ (clI w' hw')).2.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (clL w hw w' hw') hLH)
    have t3a := bound_lipschitz_mul (S := S) hΨ0 kψB kψL HB HL
    have t3 := bound_lipschitz_mul (S := S) (mul_nonneg hΨ0 hBH) t3a.1 t3a.2 c0B c0L
    have nn := lawV_reg_aux_e_add (S := S) aB aL t3.1 t3.2
    have d2 := bound_lipschitz_mul (S := S) (mul_nonneg hΨ0 hBH) t3a.1 t3a.2 c1B c1L
    have dd := lawV_reg_aux_e_sub (S := S) sB sL d2.1 d2.2
    have dm := lawV_reg_aux_e_max_const (S := S) (1 / 2 : ℝ) dd.1 dd.2
    have dlow : ∀ w ∈ S, (1 / 2 : ℝ) ≤
        max (sigW F w.2.1 - (fun _ ↦ pd.psi0) w * dHold pd (clampC F pd w.2.1) *
          Cdot1 F pd.psi0 pd.levFloor w.2.1) (1 / 2) := fun _ _ ↦ le_max_right _ _
    have di := lawV_reg_aux_e_inv (S := S) (by norm_num : (0 : ℝ) < 1 / 2) dlow dm.2
    have fin := bound_lipschitz_mul (S := S) (by positivity) nn.1 nn.2 di.1 di.2
    refine lawV_reg_aux_pack4 F (lawH F pd RJ) B.Tera R γ c r₀ _ _ ?_ (fun w hw ↦ ?_)
        (fun w hw w' hw' ↦ ?_)
    rotate_left 1
    · simpa only [lawH, denClamp, div_eq_mul_inv] using fin.1 w hw
    · simpa only [lawH, denClamp, div_eq_mul_inv] using fin.2 w hw w' hw'
    · positivity
  · positivity
  · positivity

/-- On each phase `lawU` is the law of that phase. -/
theorem lawU_eq_on_phases (pd : PhaseData) (RJ : ℝ) (hϖ : 0 < pd.varpi) (hsv : 1 ≤ svOf pd)
    (hD : ReducedSystem.u0 ≤ pd.D) (t : ℝ) (z : E F)
    (J D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    (t < pd.manStart → lawU F pd RJ t z J D = lawW F RJ t z J D) ∧
    (pd.manStart < t → t < pd.tCross → lawU F pd RJ t z J D = lawO F pd RJ t z J D) ∧
    (pd.tCross < t → t < pd.tCross + pd.D / pd.varpi → lawU F pd RJ t z J D =
      lawV F pd RJ t z J D) ∧
    (pd.tCross + pd.D / pd.varpi < t → lawU F pd RJ t z J D = lawH F pd RJ t z J D) := by
  have hu0 : 0 < ReducedSystem.u0 := by norm_num [ReducedSystem.u0]
  have hD0 : 0 < pd.D := hu0.trans_le hD
  have hϖ0 : pd.varpi ≠ 0 := hϖ.ne'
  have hs : slowOf pd t - svOf pd = pd.varpi * (t - pd.tCross) := by
    unfold Evolution.Tower.slowOf Evolution.Tower.svOf; ring
  refine ⟨fun h1 ↦ ?_, fun _ h2 ↦ ?_, fun h1 _ ↦ ?_, fun h1 ↦ ?_⟩
  · have hslt : slowOf pd t < 0 := by unfold Evolution.Tower.slowOf; nlinarith
    have hsv : slowOf pd t < svOf pd := by linarith
    obtain ⟨hS, hC⟩ := BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_pre pd hsv
        (clampC F pd z)
    unfold lawU lawW
    rw [hS, hC, BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_H_deriv_zero (Or.inl hslt)]
    simp only [zero_mul, mul_zero, add_zero, sub_zero]
  · have hsv : slowOf pd t < svOf pd := by
      unfold Evolution.Tower.slowOf Evolution.Tower.svOf; nlinarith
    obtain ⟨hS, hC⟩ := BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_pre pd hsv
        (clampC F pd z)
    unfold lawU lawO
    rw [hS, hC]
    simp only [zero_mul, add_zero, sub_zero]
    unfold Evolution.Tower.slowOf
    ring
  · have hsv : svOf pd < slowOf pd t := by
      unfold Evolution.Tower.slowOf Evolution.Tower.svOf; nlinarith
    obtain ⟨hS, hC⟩ := BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_post pd hsv
        (clampC F pd z)
    unfold lawU lawV
    rw [hS, hC, hs, mul_assoc pd.psi0 (dPC pd _ _), mul_assoc pd.psi0 (dPC pd _ _)]
    ring
  · have hsv : svOf pd < slowOf pd t := by
      unfold Evolution.Tower.slowOf Evolution.Tower.svOf; have : 0 < pd.D / pd.varpi :=
        div_pos hD0 hϖ; nlinarith
    have huD : pd.D < pd.varpi * (t - pd.tCross) := by
      have h := mul_lt_mul_of_pos_left h1 hϖ
      rw [mul_add, mul_div_cancel₀ _ hϖ0] at h
      linarith
    obtain ⟨hS, hC⟩ := BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_post pd hsv
        (clampC F pd z)
    rw [hs] at hS hC
    have hPu : dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) = 0 := by
      unfold dPu
      have hev :
          (fun x ↦ ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D x (clampC F pd z)) =ᶠ[𝓝
            (pd.varpi * (t - pd.tCross))]
          fun _ ↦ holdControl pd.psi0 (clampC F pd z) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds huD) fun x hx ↦
          BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_hold _ _ _ _ _ hD (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const]
    have hPC : dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) = dHold pd (clampC F pd z) := by
      unfold dPC dHold
      congr 1
      funext x
      exact BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_hold _ _ _ _ _ hD huD.le
    unfold lawU lawH
    rw [hS, hC, hPu, hPC, mul_zero, mul_zero, add_zero]

/-- The clamp does nothing to gradients below `RJ`. -/
theorem lawU_smooth_aux_clampGr_eq {RJ : ℝ} {J : Fin (F.k + 1) → (R2 →L[ℝ] R2)}
    (hJ : ∀ i, ‖J i‖ < RJ) :
    clampGr F RJ J = J := by
  funext i
  have hRJ : 0 < RJ := (norm_nonneg _).trans_lt (hJ i)
  change (RJ / max ‖J i‖ RJ) • J i = J i
  rw [max_eq_right (hJ i).le, div_self hRJ.ne', one_smul]

/-- The child wave vector is smooth on states. -/
theorem lawU_smooth_aux_childXi : ContDiff ℝ ∞ (fun z : E F ↦ childXi F z) := by
  have h : ContDiff ℝ ∞ (fun z : E F ↦ (z.2.2.2.2.2 (Fin.last F.k)).1) :=
    contDiff_fst.comp ((contDiff_pi.mp contDiff_id (Fin.last F.k)).comp
      (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))
  unfold childXi
  exact (Evolution.regN_Ft_aux_linVec _).comp h

/-- The parent wave vector is smooth on states. -/
theorem lawU_smooth_aux_parentXi : ContDiff ℝ ∞ (fun z : E F ↦ parentXi F z) := by
  by_cases hk : F.k = 0
  · simp only [parentXi, hk, dite_true]
    exact Evolution.Tower.lawU_smooth_aux_frameE2.comp contDiff_fst
  · simp only [parentXi, hk, dite_false]
    have h : ContDiff ℝ ∞ (fun z : E F ↦ (z.2.2.2.2.2 (⟨F.k - 1, by omega⟩ : Fin (F.k + 1))).1) :=
      contDiff_fst.comp ((contDiff_pi.mp contDiff_id (⟨F.k - 1, by omega⟩ : Fin (F.k + 1))).comp
        (contDiff_snd.comp (contDiff_snd.comp
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))
    exact (Evolution.regN_Ft_aux_linVec _).comp h

/-- The level is smooth on states. -/
theorem lawU_smooth_aux_level : ContDiff ℝ ∞ (fun z : E F ↦ level F z) := by
  unfold level
  exact ContDiff.inner ℝ (Evolution.regN_Ft_aux_perp.comp (lawU_smooth_aux_childXi F))
      (lawU_smooth_aux_parentXi F)

end Evolution
end Ring
end EulerBlowup

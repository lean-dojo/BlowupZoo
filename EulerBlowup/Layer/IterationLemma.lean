/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus

public import EulerBlowup.Layer.Amplitude
public import EulerBlowup.Layer.Iteration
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
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The iteration lemma on the ring

Lemma 4.7 for the ring layer. A `RingLayer` bundles a node background, a recipe, the pieces `Z` and
their sources `H`, and `RingIterHyp` says that each piece is the Duhamel integral of the previous
source with smooth sources and logarithmic gauges. The Duhamel step `duhamelStep_ring` turns a
source bound for piece `j` into an envelope bound for piece `j + 1`, and
`exists_envBoundAt_srcBoundAt_ring` iterates it
from the base bound `BaseHolds` and the source tables `TablesHold` to bound every piece and its
source. `cnorm_piece_le_prev_envScale_ring` adds the sharper `N ^ (-2β)` bound for the low orders.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

/-- The data of one ring layer: buoyancy `κ`, ring geometry, node background, recipe, the pieces
`Z j` and their sources `H j` as presentations, and the constants `γ`, `CR'`, `T`. -/
structure RingLayer (p : Layer.LayerParams) where
  /-- The buoyancy constant. -/
  κ : ℝ
  /-- The ring geometry. -/
  geom : RingGeom
  /-- The node background of the layer. -/
  B : NodeBackground geom
  /-- The recipe of the layer on the node background `B`, with its kinematics. -/
  R : NodeRecipeKin κ p.M B
  /-- The pieces `Z j` of the layer, as presentations. -/
  Z : ℕ → Layer.Pres2
  /-- The sources `H j` of the pieces, as presentations. -/
  H : ℕ → Layer.Pres2
  /-- The deformation constant, a bound on the linear flow `Phi` and on the source supports. -/
  γ : ℝ
  /-- The constant in the relative bound on the amplitude propagator. -/
  CR' : ℝ
  /-- A bound on the length of the stage. -/
  T : ℝ

/-- Hypotheses of the ring iteration: each piece `Z (j + 1)` is the Duhamel integral of `H j`, the
sources are jointly smooth with continuous jets, `N ≥ e`, the constants `γ`, `CR'`, `σ` and `T` are
at most `(log N) ^ Cg`, and the amplitude bound holds. -/
structure RingIterHyp {p : Layer.LayerParams} (L : RingLayer p) (Cg : ℝ) : Prop where
  /-- Each piece `Z (j + 1)` with `j ≥ 1` is the Duhamel integral of the source `H j`. -/
  duh : ∀ j, 1 ≤ j → L.Z (j + 1) = duhamel L.R p.N (L.H j)
  /-- For `j ≥ 1` the `th` and `om` envelopes of `H j` are jointly smooth on the stage. -/
  srcSmooth : ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (L.H j).th.g l q z.1 z.2) (Icc L.B.tIn L.B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (L.H j).om.g l q z.1 z.2) (Icc L.B.tIn L.B.τ ×ˢ univ)
  /-- For `j ≥ 1` the `th` and `om` envelopes of `H j` are supported in the closed ball of
  radius `γ · ell` at every time of the stage. -/
  srcSupp : ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2), ∀ s ∈ Icc L.B.tIn L.B.τ,
    tsupport ((L.H j).th.g l q s) ⊆ Metric.closedBall (0 : R2) (L.γ * p.ell) ∧
    tsupport ((L.H j).om.g l q s) ⊆ Metric.closedBall (0 : R2) (L.γ * p.ell)
  /-- The linear flow `Phi` has norm at most `γ` on the stage. -/
  deform : ∀ s ∈ Icc L.B.tIn L.B.τ, ∀ t ∈ Icc L.B.tIn L.B.τ, ‖L.R.Phi t s‖ ≤ L.γ
  /-- `Phi t s ∘ Phi s t` is the identity for `s` and `t` in the stage. -/
  flowInv : ∀ s ∈ Icc L.B.tIn L.B.τ, ∀ t ∈ Icc L.B.tIn L.B.τ, (L.R.Phi t s).comp (L.R.Phi s t) =
    ContinuousLinearMap.id ℝ R2
  /-- `γ ≥ 1`. -/
  one_le_γ : 1 ≤ L.γ
  /-- The seed `thetaSeed` is nonnegative. -/
  seed_nonneg : 0 ≤ p.thetaSeed
  /-- `‖R̂(t, s)‖ growth(s) ≤ CR' growth(t)` for `s ≤ t` in the stage. -/
  prop : ∀ s ∈ Icc L.B.tIn L.B.τ, ∀ t ∈ Icc s L.B.τ, ‖L.R.Rhat t s‖ * L.R.growth s ≤
    L.CR' * L.R.growth t
  /-- The propagator `R̂` is jointly continuous on the stage. -/
  propCont : ContinuousOn (fun q : ℝ × ℝ ↦ L.R.Rhat q.1 q.2)
    (Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ)
  /-- The linear flow `Phi` is jointly continuous on the stage. -/
  flowCont : ContinuousOn (fun q : ℝ × ℝ ↦ L.R.Phi q.1 q.2) (Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ)
  /-- The stage has length at most `T`. -/
  era : L.B.τ - L.B.tIn ≤ L.T
  /-- `N ≥ e`. -/
  exp_le_N : Real.exp 1 ≤ p.N
  /-- `γ`, `CR'`, `σ` and `T` are at most `(log N) ^ Cg`, and `σ` and `T` are nonnegative. -/
  gauge : L.γ ≤ Real.log p.N ^ Cg ∧ L.CR' ≤ Real.log p.N ^ Cg ∧ L.B.sigma L.κ ≤ Real.log p.N ^ Cg ∧
    L.T ≤ Real.log p.N ^ Cg ∧ 0 ≤ L.B.sigma L.κ ∧ 0 ≤ L.T
  /-- The amplitude bound `AmpBound` holds. -/
  amp : AmpBound p L.R

/-- Source bound with an arbitrary exponent `a` of `N` in place of `-3β/2`. -/
@[expose]
def SrcBoundAtExp {M : ℕ} {g : RingGeom} (H : ℕ → Layer.Pres2) (p : Layer.LayerParams) (κ : ℝ)
    (B : NodeBackground g)
    (R : NodeRecipeKin κ M B) (C : ℝ) (i m : ℕ) (t : ℝ) (a : ℝ) : Prop :=
  ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm m ((H i).th.g l q t) ≤
      ENNReal.ofReal (C * Real.log p.N ^ C * B.sigma κ * envScale p R i t *
        Layer.lamPow p m * p.N ^ a) ∧
    Analysis.cnorm m ((H i).om.g l q t) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        (C * Real.log p.N ^ C * B.sigma κ * envScale p R i t * Layer.lamPow p m * p.N ^ a))

/-- Envelope bound for piece `i + 1` with an extra factor `N ^ a`. -/
def EnvBoundAtExp {M : ℕ} {g : RingGeom} (Z : ℕ → Layer.Pres2) (p : Layer.LayerParams) (κ : ℝ)
    (B : NodeBackground g)
    (R : NodeRecipeKin κ M B) (C : ℝ) (i m : ℕ) (t : ℝ) (a : ℝ) : Prop :=
  ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm m ((Z (i + 1)).th.g l q t) ≤
      ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R i t * Layer.lamPow p m * p.N ^ a) ∧
    Analysis.cnorm m ((Z (i + 1)).om.g l q t) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        (C * Real.log p.N ^ C * envScale p R i t * Layer.lamPow p m * p.N ^ a))

/-- The solution operator mode by mode: its swirl and vorticity envelopes are the entries of the
propagator applied to the source envelopes carried back along the linear flow. -/
private theorem s_pot_6_aux41 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (H : Layer.Pres2) (l : ℕ) (q : Fin 2) (s t : ℝ) (x : R2) :
    (solOp R N s H).th.g l q t x =
      (R.Rhat t s (e 0)) 0 * H.th.coef l q s (R.Phi s t x) +
        ((R.Rhat t s (e 1)) 0 / (B.nu κ N * l)) * H.om.coef l q s (R.Phi s t x) ∧
    (solOp R N s H).om.g l q t x = (B.nu κ N * l) *
      ((R.Rhat t s (e 0)) 1 * H.th.coef l q s (R.Phi s t x) +
        ((R.Rhat t s (e 1)) 1 / (B.nu κ N * l)) * H.om.coef l q s (R.Phi s t x)) := by
  simp only [solOp, solOpPair, NodeRecipeKin.backLabel, map_add, map_smul, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring

/-- The evolved source envelopes are smooth in space and their jets are jointly continuous in the
two times and the offset, which the Duhamel integral needs. -/
private theorem s_pot_6_aux43 {p : Layer.LayerParams} (L : RingLayer p) (Cg : ℝ)
    (hI : RingIterHyp L Cg)
    (hlt : L.B.tIn < L.B.τ) (j : ℕ) (hj : 1 ≤ j) (l : ℕ) (q : Fin 2) :
    ((∀ tt ∈ Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun (z : ℝ × ℝ) x ↦ (solOp L.R p.N z.2 (L.H j)).th.g l q z.1 x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : (ℝ × ℝ) × R2 ↦
        iteratedPartialDeriv w ((fun (z : ℝ × ℝ) x ↦
          (solOp L.R p.N z.2 (L.H j)).th.g l q z.1 x) qz.1) qz.2)
        ((Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ) ×ˢ univ)) ∧
    ((∀ tt ∈ Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun (z : ℝ × ℝ) x ↦ (solOp L.R p.N z.2 (L.H j)).om.g l q z.1 x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : (ℝ × ℝ) × R2 ↦
        iteratedPartialDeriv w ((fun (z : ℝ × ℝ) x ↦
          (solOp L.R p.N z.2 (L.H j)).om.g l q z.1 x) qz.1) qz.2)
        ((Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ) ×ˢ univ)) := by
  have hth := Analysis.Reg_auxD_P_coef (J := Icc L.B.tIn L.B.τ) (P := (L.H j).th)
    (fun l' s' ↦ Layer.piece_smooth_auxJoint hlt (hI.srcSmooth j hj l' s').1) l q
  have hom := Analysis.Reg_auxD_P_coef (J := Icc L.B.tIn L.B.τ) (P := (L.H j).om)
    (fun l' s' ↦ Layer.piece_smooth_auxJoint hlt (hI.srcSmooth j hj l' s').2) l q
  exact L.R.layerKin.contDiff_continuousOn_jets_solOp p.N hI.flowCont hI.propCont l q hth hom

/-- A `C^m` bound `r` on an envelope bounds every derivative of order at most `m` by `max r 0`. -/
theorem duhamelStep_ring_margin_s_for_3_auxCoef (P : Analysis.Pres) (l : ℕ) (q : Fin 2)
    (s : ℝ) (m : ℕ)
    {r : ℝ} (h : Analysis.cnorm m (P.g l q s) ≤ ENNReal.ofReal r) :
    ∀ v : List (Fin 2), v.length ≤ m → ∀ y, |iteratedPartialDeriv v (P.coef l q s) y| ≤ max r 0 :=
  fun v hv y ↦ Layer.abs_iteratedPartialDeriv_le_of_cnorm_le
    ((Analysis.cnorm_coef_le P l q s m).1.trans h) v hv y

/-- Core estimate of `duhamelStep_ring_margin` for one mode: the Duhamel integral of an evolved
source satisfying the source bound with constant `Ch` satisfies the envelope bound with the explicit
constant `2 ^ (m + 1) |Ch| + |Ch| + (m + 3) |Cg| + 1`. -/
private theorem duhamelStep_ring_margin_s_for_3_auxCore (Cg : ℝ) (m j : ℕ) (Ch a : ℝ)
    {p : Layer.LayerParams}
    (L : RingLayer p) (hI : RingIterHyp L Cg) (hlog : 1 ≤ Real.log p.N) (l : ℕ) (q : Fin 2)
    (hKθ : (∀ tt ∈ Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun (pp : ℝ × ℝ) x ↦ (solOp L.R p.N pp.2 (L.H j)).th.g l q pp.1 x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : (ℝ × ℝ) × R2 ↦
        iteratedPartialDeriv w ((fun (pp : ℝ × ℝ) x ↦
          (solOp L.R p.N pp.2 (L.H j)).th.g l q pp.1 x) qz.1) qz.2)
        ((Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ) ×ˢ univ))
    (hKω : (∀ tt ∈ Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun (pp : ℝ × ℝ) x ↦ (solOp L.R p.N pp.2 (L.H j)).om.g l q pp.1 x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : (ℝ × ℝ) × R2 ↦
        iteratedPartialDeriv w ((fun (pp : ℝ × ℝ) x ↦
          (solOp L.R p.N pp.2 (L.H j)).om.g l q pp.1 x) qz.1) qz.2)
        ((Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ) ×ˢ univ))
    (hcθ : ∀ s ∈ Icc L.B.tIn L.B.τ, ContDiff ℝ (⊤ : ℕ∞) ((L.H j).th.coef l q s))
    (hcω : ∀ s ∈ Icc L.B.tIn L.B.τ, ContDiff ℝ (⊤ : ℕ∞) ((L.H j).om.coef l q s))
    (hSrc : ∀ s ∈ Icc L.B.tIn L.B.τ,
      Analysis.cnorm m ((L.H j).th.g l q s) ≤
        ENNReal.ofReal (Ch * Real.log p.N ^ Ch * L.B.sigma L.κ * envScale p L.R j s *
          Layer.lamPow p m *
          p.N ^ a) ∧
      Analysis.cnorm m ((L.H j).om.g l q s) ≤
        ENNReal.ofReal (L.B.nu L.κ p.N * l *
          (Ch * Real.log p.N ^ Ch * L.B.sigma L.κ * envScale p L.R j s *
            Layer.lamPow p m * p.N ^ a)))
    (t : ℝ) (ht : t ∈ Icc L.B.tIn L.B.τ) :
    Analysis.cnorm m ((duhamel L.R p.N (L.H j)).th.g l q t) ≤
      ENNReal.ofReal ((2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 3) * |Cg| + 1) *
        Real.log p.N ^ (2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 3) * |Cg| + 1) *
        envScale p L.R j t * Layer.lamPow p m * p.N ^ a) ∧
    Analysis.cnorm m ((duhamel L.R p.N (L.H j)).om.g l q t) ≤
      ENNReal.ofReal (L.B.nu L.κ p.N * l *
        ((2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 3) * |Cg| + 1) *
          Real.log p.N ^ (2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 3) * |Cg| + 1) *
          envScale p L.R j t * Layer.lamPow p m * p.N ^ a)) := by
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hI.exp_le_N
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hI.exp_le_N
  set C : ℝ := 2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 3) * |Cg| + 1 with hCdef
  obtain ⟨hγg, hRg, hσg, hTg, hσ0, hT0⟩ := hI.gauge
  set Lg := Real.log p.N with hLdef
  have hLpos : 0 < Lg := by linarith
  have hγ1 : 1 ≤ L.γ := hI.one_le_γ
  have hγpos : 0 < L.γ := by linarith
  have hG0 : ∀ s ∈ Icc L.B.tIn L.B.τ, 0 ≤ L.R.growth s := fun s hs ↦ (hI.amp s hs).1
  have hGt : L.CR' < 0 → L.R.growth t = 0 := by
    intro hneg
    have h := hI.prop t ht t ⟨le_rfl, ht.2⟩
    rw [L.R.prop.init t ht, ContinuousLinearMap.norm_id, one_mul] at h
    nlinarith [hG0 t ht]
  have hν0 : 0 ≤ L.B.nu L.κ p.N := by
    change 0 ≤ p.N * Real.sqrt (L.κ / L.B.Aflat)
    exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hlam : 0 < Layer.lamPow p m := Layer.lamPow_pos p m
  have henv : ∀ s ∈ Icc L.B.tIn L.B.τ, 0 ≤ envScale p L.R j s := fun s hs ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hG0 s hs) hth.le) (Real.rpow_nonneg hNpos.le _)
  set E : ℝ := envScale p L.R j t * Layer.lamPow p m * p.N ^ a with hEdef
  have hE0 : 0 ≤ E := by have := henv t ht; simp only [hEdef]; positivity
  set W : ℝ → ℝ := fun s ↦ Lg ^ Ch * L.B.sigma L.κ * envScale p L.R j s * Layer.lamPow p m * p.N ^ a
    with hWdef
  have hW0 : ∀ s ∈ Icc L.B.tIn L.B.τ, 0 ≤ W s := fun s hs ↦ by
    have : 0 < Lg ^ Ch := Real.rpow_pos_of_pos hLpos _
    have := henv s hs; simp only [hWdef]; positivity
  set Q : ℝ := |Ch| * L.CR' * (Lg ^ |Ch| * L.B.sigma L.κ * E) with hQdef
  have hQ0 : 0 ≤ Q := by
    have : 0 < Lg ^ |Ch| := Real.rpow_pos_of_pos hLpos _
    rcases le_or_gt 0 L.CR' with hR0 | hRneg
    · simp only [hQdef]; positivity
    · have hE : E = 0 := by simp only [hEdef, envScale, hGt hRneg]; ring
      simp only [hQdef, hE]; simp
  have hkey : ∀ s ∈ Icc L.B.tIn t, ‖L.R.Rhat t s‖ * max (Ch * W s) 0 ≤ Q := by
    intro s hs
    have hs' : s ∈ Icc L.B.tIn L.B.τ := ⟨hs.1, hs.2.trans ht.2⟩
    have hmax : max (Ch * W s) 0 ≤ |Ch| * W s := by
      refine max_le ?_ (mul_nonneg (abs_nonneg _) (hW0 s hs'))
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (hW0 s hs')
    have hprop := hI.prop s hs' t ⟨hs.2, ht.2⟩
    have hLCh : Lg ^ Ch ≤ Lg ^ |Ch| := Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
    have hrest : 0 ≤ p.thetaSeed * p.N ^ (-(p.β * ((j : ℝ) - 1))) * Layer.lamPow p m * p.N ^ a := by
      have : 0 < p.N ^ (-(p.β * ((j : ℝ) - 1))) := Real.rpow_pos_of_pos hNpos _
      positivity
    have h0 : 0 ≤ ‖L.R.Rhat t s‖ * L.R.growth s := mul_nonneg (norm_nonneg _) (hG0 s hs')
    have h1 : 0 ≤ |Ch| * Lg ^ |Ch| * L.B.sigma L.κ := by
      have : 0 ≤ Lg ^ |Ch| := Real.rpow_nonneg hLpos.le _
      positivity
    calc ‖L.R.Rhat t s‖ * max (Ch * W s) 0 ≤ ‖L.R.Rhat t s‖ * (|Ch| * W s) :=
          mul_le_mul_of_nonneg_left hmax (norm_nonneg _)
      _ = |Ch| * Lg ^ Ch * L.B.sigma L.κ * ((‖L.R.Rhat t s‖ * L.R.growth s) *
            (p.thetaSeed * p.N ^ (-(p.β * ((j : ℝ) - 1))) * Layer.lamPow p m * p.N ^ a)) := by
          simp only [hWdef, envScale]; ring
      _ ≤ |Ch| * Lg ^ |Ch| * L.B.sigma L.κ * ((L.CR' * L.R.growth t) *
            (p.thetaSeed * p.N ^ (-(p.β * ((j : ℝ) - 1))) * Layer.lamPow p m * p.N ^ a)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLCh (abs_nonneg _)) hσ0)
            (mul_le_mul_of_nonneg_right hprop hrest) (mul_nonneg h0 hrest) h1
      _ = Q := by simp only [hQdef, hEdef, envScale]; ring
  have hbθ : ∀ s ∈ Icc L.B.tIn L.B.τ, ∀ v : List (Fin 2), v.length ≤ m → ∀ y,
      |iteratedPartialDeriv v ((L.H j).th.coef l q s) y| ≤ max (Ch * W s) 0 := by
    intro s hs v hv y
    have h1' : Analysis.cnorm m ((L.H j).th.g l q s) ≤ ENNReal.ofReal (Ch * W s) := by
      refine (hSrc s hs).1.trans (le_of_eq ?_); congr 1; simp only [hWdef, hLdef]; ring
    exact duhamelStep_ring_margin_s_for_3_auxCoef _ l q s m h1' v hv y
  have hbω : ∀ s ∈ Icc L.B.tIn L.B.τ, ∀ v : List (Fin 2), v.length ≤ m → ∀ y,
      |iteratedPartialDeriv v ((L.H j).om.coef l q s) y| ≤
          max (L.B.nu L.κ p.N * l * (Ch * W s)) 0 := by
    intro s hs v hv y
    have h1' : Analysis.cnorm m ((L.H j).om.g l q s) ≤
        ENNReal.ofReal (L.B.nu L.κ p.N * l * (Ch * W s)) := by
      refine (hSrc s hs).2.trans (le_of_eq ?_); congr 1; simp only [hWdef, hLdef]; ring
    exact duhamelStep_ring_margin_s_for_3_auxCoef _ l q s m h1' v hv y
  have hint : ∀ (i : Fin 2), ∀ s ∈ Icc L.B.tIn t, ∀ w : List (Fin 2), w.length ≤ m → ∀ x,
      |iteratedPartialDeriv w (fun x ↦
          (L.R.Rhat t s (e 0)) i * (L.H j).th.coef l q s (L.R.Phi s t x) +
        ((L.R.Rhat t s (e 1)) i / (L.B.nu L.κ p.N * l)) * (L.H j).om.coef l q s
          (L.R.Phi s t x)) x| ≤
        2 * (2 * L.γ) ^ m * Q := by
    intro i s hs w hw x
    have hs' : s ∈ Icc L.B.tIn L.B.τ := ⟨hs.1, hs.2.trans ht.2⟩
    have hM0 : 0 ≤ max (Ch * W s) 0 := le_max_right _ _
    have hMω0 : 0 ≤ max (L.B.nu L.κ p.N * l * (Ch * W s)) 0 := le_max_right _ _
    have hc1 : |(L.R.Rhat t s (e 1)) i / (L.B.nu L.κ p.N * l)| *
        max (L.B.nu L.κ p.N * l * (Ch * W s)) 0 ≤
        ‖L.R.Rhat t s‖ * max (Ch * W s) 0 := by
      rcases eq_or_ne (L.B.nu L.κ p.N * l) 0 with hz | hnz
      · rw [hz, div_zero, abs_zero, zero_mul]
        positivity
      · have hνl : 0 < L.B.nu L.κ p.N * l :=
          lt_of_le_of_ne (mul_nonneg hν0 (Nat.cast_nonneg l)) (Ne.symm hnz)
        have hmaxeq : max (L.B.nu L.κ p.N * l * (Ch * W s)) 0 =
            (L.B.nu L.κ p.N * l) * max (Ch * W s) 0 := by
          rw [mul_max_of_nonneg _ _ hνl.le, mul_zero]
        rw [hmaxeq, abs_div, abs_of_pos hνl]
        calc |(L.R.Rhat t s (e 1)) i| / (L.B.nu L.κ p.N * l) *
              ((L.B.nu L.κ p.N * l) * max (Ch * W s) 0)
            = |(L.R.Rhat t s (e 1)) i| * max (Ch * W s) 0 := by
              rw [← mul_assoc, div_mul_cancel₀ _ hnz]
          _ ≤ ‖L.R.Rhat t s‖ * max (Ch * W s) 0 :=
              mul_le_mul_of_nonneg_right
                (BoussinesqBlowup.Layer.abs_apply_e_le_opNorm _ i 1) hM0
    have hcore := Layer.abs_deriv_evolved_coef_le (L.R.Phi s t) L.γ (hI.deform t ht s hs') hγ1
      ((L.H j).th.coef l q s) ((L.H j).om.coef l q s) (hcθ s hs') (hcω s hs') m _ _ hM0 hMω0
        (hbθ s hs') (hbω s hs')
      ((L.R.Rhat t s (e 0)) i) ((L.R.Rhat t s (e 1)) i / (L.B.nu L.κ p.N * l)) ‖L.R.Rhat t s‖
        (norm_nonneg _)
      (BoussinesqBlowup.Layer.abs_apply_e_le_opNorm _ i 0) hc1 w hw x
    refine hcore.trans ?_
    have := hkey s hs
    calc 2 * ‖L.R.Rhat t s‖ * (2 * L.γ) ^ m * max (Ch * W s) 0
        = 2 * (2 * L.γ) ^ m * (‖L.R.Rhat t s‖ * max (Ch * W s) 0) := by ring
      _ ≤ 2 * (2 * L.γ) ^ m * Q := mul_le_mul_of_nonneg_left this (by positivity)
  have hBnd0 : 0 ≤ 2 * (2 * L.γ) ^ m * Q := by positivity
  have hC1 : 2 ^ (m + 1) * |Ch| ≤ C := by
    have := abs_nonneg Ch; have := abs_nonneg Cg; rw [hCdef]; nlinarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  have hgain : L.T * (2 * (2 * L.γ) ^ m * Q) ≤ C * Lg ^ C * E := by
    rcases le_or_gt 0 L.CR' with hR0 | hRneg
    · have hpow : L.γ ^ m * L.CR' * L.T * L.B.sigma L.κ ≤ Lg ^ (Cg * ((m : ℝ) + 3)) := by
        calc L.γ ^ m * L.CR' * L.T * L.B.sigma L.κ ≤
              (Lg ^ Cg) ^ m * Lg ^ Cg * Lg ^ Cg * Lg ^ Cg := by
              apply mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hγpos.le hγg m) hRg hR0
                (by positivity)) hTg hT0 (by positivity)) hσg hσ0 (by positivity)
          _ = Lg ^ (Cg * ((m : ℝ) + 3)) := by
              rw [← Real.rpow_natCast (Lg ^ Cg) m, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos,
                ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
      have hLtot : Lg ^ |Ch| * Lg ^ (Cg * ((m : ℝ) + 3)) ≤ Lg ^ C := by
        rw [← Real.rpow_add hLpos]
        apply Real.rpow_le_rpow_of_exponent_le hlog
        have : Cg * ((m : ℝ) + 3) ≤ ((m : ℝ) + 3) * |Cg| := by
          nlinarith [le_abs_self Cg, abs_nonneg Cg]
        have : 0 ≤ 2 ^ (m + 1) * |Ch| := by positivity
        rw [hCdef]; linarith
      calc L.T * (2 * (2 * L.γ) ^ m * Q)
          = (2 ^ (m + 1) * |Ch|) * (L.γ ^ m * L.CR' * L.T * L.B.sigma L.κ) * Lg ^ |Ch| * E := by
            simp only [hQdef]; rw [mul_pow]; ring
        _ ≤ C * Lg ^ (Cg * ((m : ℝ) + 3)) * Lg ^ |Ch| * E := by gcongr
        _ = C * (Lg ^ |Ch| * Lg ^ (Cg * ((m : ℝ) + 3))) * E := by ring
        _ ≤ C * Lg ^ C * E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLtot hC0) hE0
    · have hE : E = 0 := by simp only [hEdef, envScale, hGt hRneg]; ring
      have hQ : Q = 0 := by simp only [hQdef, hE]; ring
      rw [hQ, hE]; simp
  have hTt : |t - L.B.tIn| ≤ L.T := by
    rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2, hI.era]
  have hslot : ∀ (i : Fin 2) (pref : ℝ), 0 ≤ pref →
      (∀ s x,
        (if i =
          0 then
          (solOp L.R p.N s (L.H j)).th.g l q t x else (solOp L.R p.N s (L.H j)).om.g l q t x) =
        pref * ((L.R.Rhat t s (e 0)) i * (L.H j).th.coef l q s (L.R.Phi s t x) +
          ((L.R.Rhat t s (e 1)) i / (L.B.nu L.κ p.N * l)) * (L.H j).om.coef l q s
            (L.R.Phi s t x))) →
      Analysis.cnorm m (fun x ↦ ∫ s in L.B.tIn..t,
        (if i =
          0 then
          (solOp L.R p.N s (L.H j)).th.g l q t x else (solOp L.R p.N s (L.H j)).om.g l q t x)) ≤
        ENNReal.ofReal (pref * (C * Lg ^ C * E)) := by
    intro i pref hpref hform
    have hpk : (∀ s ∈ Icc L.B.tIn t, ContDiff ℝ (⊤ : ℕ∞) ((fun s x ↦
        (if i =
          0 then
          (solOp L.R p.N s (L.H j)).th.g l q t x else (solOp L.R p.N s (L.H j)).om.g l q t x)) s)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((fun s x ↦
        (if i =
          0 then
          (solOp L.R p.N s (L.H j)).th.g l q t x else (solOp L.R p.N s (L.H j)).om.g l q t x))
          qz.1) qz.2)
          (Icc L.B.tIn t ×ˢ univ) := by
      have hmaps : MapsTo (fun s : ℝ ↦ (t, s)) (Icc L.B.tIn t)
          (Icc L.B.tIn L.B.τ ×ˢ Icc L.B.tIn L.B.τ) :=
        fun s hs ↦ mk_mem_prod ht ⟨hs.1, hs.2.trans ht.2⟩
      have hcont : ContinuousOn (fun s : ℝ ↦ (t, s)) (Icc L.B.tIn t) :=
        (continuousOn_const.prodMk continuousOn_id)
      by_cases hi : i = 0
      · have := Analysis.Reg_auxD_param hcont hmaps hKθ
        simp only [hi, ite_true]
        exact this
      · have := Analysis.Reg_auxD_param hcont hmaps hKω
        simp only [hi, ite_false]
        exact this
    have hbdK : ∀ s ∈ Icc L.B.tIn t, ∀ w : List (Fin 2), w.length ≤ m → ∀ x,
        |iteratedPartialDeriv w ((fun s x ↦
          (if i =
            0 then
            (solOp L.R p.N s (L.H j)).th.g l q t x else (solOp L.R p.N s (L.H j)).om.g l q t x)) s)
            x| ≤
          pref * (2 * (2 * L.γ) ^ m * Q) := by
      intro s hs w hw x
      have hfun : (fun x ↦ (if i = 0 then (solOp L.R p.N s (L.H j)).th.g l q t x
          else (solOp L.R p.N s (L.H j)).om.g l q t x)) =
          fun x ↦ pref * ((L.R.Rhat t s (e 0)) i * (L.H j).th.coef l q s (L.R.Phi s t x) +
            ((L.R.Rhat t s (e 1)) i / (L.B.nu L.κ p.N * l)) * (L.H j).om.coef l q s
              (L.R.Phi s t x)) :=
        funext (hform s)
      change |iteratedPartialDeriv w (fun x ↦ (if i = 0 then (solOp L.R p.N s (L.H j)).th.g l q t x
        else (solOp L.R p.N s (L.H j)).om.g l q t x)) x| ≤ _
      rw [hfun, Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg hpref]
      exact mul_le_mul_of_nonneg_left (hint i s hs w hw x) hpref
    have hDUI := Analysis.iteratedPartialDeriv_intervalIntegral m L.B.tIn t t ht.1 le_rfl (fun s x ↦
        (if i =
          0 then
          (solOp L.R p.N s (L.H j)).th.g l q t x else (solOp L.R p.N s (L.H j)).om.g l q t x))
      (pref * (2 * (2 * L.γ) ^ m * Q)) (mul_nonneg hpref hBnd0)
      (fun s hs ↦ (hpk.1 s hs).of_le (by exact_mod_cast le_top)) hbdK (fun w _ ↦ hpk.2 w)
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    rw [hDUI w hw]
    have hptw : ∀ s ∈ Set.uIoc L.B.tIn t, ‖iteratedPartialDeriv w ((fun s x ↦
        (if i =
          0 then
          (solOp L.R p.N s (L.H j)).th.g l q t x else (solOp L.R p.N s (L.H j)).om.g l q t x)) s)
          x‖ ≤
        pref * (2 * (2 * L.γ) ^ m * Q) := by
      intro s hs
      have hs2 : s ∈ Icc L.B.tIn t := by
        rw [Set.uIoc_of_le ht.1] at hs; exact ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs]
      exact hbdK s hs2 w hw x
    have hI' := intervalIntegral.norm_integral_le_of_norm_le_const hptw
    rw [Real.norm_eq_abs] at hI'
    refine hI'.trans ?_
    calc pref * (2 * (2 * L.γ) ^ m * Q) * |t - L.B.tIn|
        ≤ pref * (2 * (2 * L.γ) ^ m * Q) * L.T :=
          mul_le_mul_of_nonneg_left hTt (mul_nonneg hpref hBnd0)
      _ = pref * (L.T * (2 * (2 * L.γ) ^ m * Q)) := by ring
      _ ≤ pref * (C * Lg ^ C * E) := mul_le_mul_of_nonneg_left hgain hpref
  constructor
  · have h := hslot 0 1 zero_le_one (fun s x ↦ by
      rw [ite_eq_left rfl, (s_pot_6_aux41 L.R p.N (L.H j) l q s t x).1, one_mul])
    simp only [ite_true, one_mul] at h
    refine h.trans (le_of_eq ?_)
    simp only [hEdef]; ring_nf
  · have hνl : 0 ≤ L.B.nu L.κ p.N * l := mul_nonneg hν0 (Nat.cast_nonneg l)
    have h := hslot 1 (L.B.nu L.κ p.N * l) hνl (fun s x ↦ by
      rw [ite_eq_right (by decide), (s_pot_6_aux41 L.R p.N (L.H j) l q s t x).2])
    simp only [show ((1 : Fin 2) = 0) = False by decide, ite_false] at h
    refine h.trans (le_of_eq ?_)
    simp only [hEdef]; ring_nf

/-- The Duhamel step with margin `N ^ a`: a source bound on piece `j` with exponent `a` gives an
envelope bound on piece `j + 1` with the same exponent. -/
private theorem duhamelStep_ring_margin (β Cg a : ℝ) :
    ∀ (m j : ℕ), 1 ≤ j → ∀ Ch : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β →
      ∀ (L : RingLayer p), RingIterHyp L Cg →
      (∀ s ∈ Icc L.B.tIn L.B.τ, SrcBoundAtExp L.H p L.κ L.B L.R Ch j m s a) →
      ∀ t ∈ Icc L.B.tIn L.B.τ, EnvBoundAtExp L.Z p L.κ L.B L.R C j m t a := by
  intro m j hj Ch
  refine ⟨2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 3) * |Cg| + 1, ?_⟩
  intro p _ L hI hSrc t ht l q
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hI.exp_le_N
  have hlog : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hI.exp_le_N
  rw [hI.duh j hj]
  rcases lt_or_ge L.B.tIn L.B.τ with hlt | hge
  · obtain ⟨hKθ, hKω⟩ := s_pot_6_aux43 L Cg hI hlt j hj l q
    have hcθ : ∀ s ∈ Icc L.B.tIn L.B.τ, ContDiff ℝ (⊤ : ℕ∞) ((L.H j).th.coef l q s) := by
      intro s hs
      have hg : ContDiff ℝ (⊤ : ℕ∞) ((L.H j).th.g l q s) :=
        (hI.srcSmooth j hj l q).1.comp_contDiff (contDiff_prodMk_right s) (fun x ↦ ⟨hs, mem_univ _⟩)
      rcases Analysis.coef_eq_g_or_eq_zero (L.H j).th l q s with h | h <;> rw [h]
      · exact hg
      · exact contDiff_const
    have hcω : ∀ s ∈ Icc L.B.tIn L.B.τ, ContDiff ℝ (⊤ : ℕ∞) ((L.H j).om.coef l q s) := by
      intro s hs
      have hg : ContDiff ℝ (⊤ : ℕ∞) ((L.H j).om.g l q s) :=
        (hI.srcSmooth j hj l q).2.comp_contDiff (contDiff_prodMk_right s) (fun x ↦ ⟨hs, mem_univ _⟩)
      rcases Analysis.coef_eq_g_or_eq_zero (L.H j).om l q s with h | h <;> rw [h]
      · exact hg
      · exact contDiff_const
    exact duhamelStep_ring_margin_s_for_3_auxCore Cg m j Ch a L hI hlog l q hKθ hKω hcθ hcω
      (fun s hs ↦ hSrc s hs l q) t ht
  · have htt : t = L.B.tIn := le_antisymm (ht.2.trans hge) ht.1
    have hr : 0 ≤ (2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 3) * |Cg| + 1) *
        Real.log p.N ^ (2 ^ (m + 1) * |Ch| + |Ch| + ((m : ℝ) + 3) * |Cg| + 1) *
        envScale p L.R j t * Layer.lamPow p m * p.N ^ a := by
      have h2 : 0 ≤ envScale p L.R j t := by
        unfold envScale
        exact mul_nonneg (mul_nonneg (hI.amp t ht).1 hI.seed_nonneg) (Real.rpow_nonneg hNpos.le _)
      have h3 : 0 ≤ Layer.lamPow p m := (Layer.lamPow_pos p m).le
      positivity
    have hν0 : 0 ≤ L.B.nu L.κ p.N * l :=
      mul_nonneg (mul_nonneg hNpos.le (Real.sqrt_nonneg _)) (Nat.cast_nonneg l)
    constructor
    · change Analysis.cnorm m (fun x ↦
          ∫ s in L.B.tIn..t, (solOp L.R p.N s (L.H j)).th.g l q t x) ≤ _
      subst htt
      simp only [intervalIntegral.integral_same]
      exact Analysis.cnorm_zero_le m _ hr
    · change Analysis.cnorm m (fun x ↦
          ∫ s in L.B.tIn..t, (solOp L.R p.N s (L.H j)).om.g l q t x) ≤ _
      subst htt
      simp only [intervalIntegral.integral_same]
      exact Analysis.cnorm_zero_le m _ (mul_nonneg hν0 hr)

/-- Monotonicity of `C (log N) ^ C E N ^ a` in `|C|` and in the exponent, for `N > 1`. -/
private theorem duhamelStep_ring_aux_abs (N C E a b : ℝ) (hN : 1 < N) (hE : 0 ≤ E)
    (hab : N ^ a ≤ N ^ b) :
    C * Real.log N ^ C * E * N ^ a ≤ |C| * Real.log N ^ |C| * E * N ^ b := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hNa : 0 < N ^ a := Real.rpow_pos_of_pos (by linarith) _
  have hNb : 0 ≤ N ^ b := Real.rpow_nonneg (by linarith) _
  by_cases hC : 0 ≤ C
  · rw [abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left hab (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hL.le _)) hE)
  · push Not at hC
    have h0 : 0 ≤ Real.log N ^ C * E * N ^ a :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hL.le _) hE) hNa.le
    have h1 : C * Real.log N ^ C * E * N ^ a ≤ 0 := by nlinarith
    have h2 : 0 ≤ |C| * Real.log N ^ |C| * E * N ^ b :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hL.le _)) hE) hNb
    linarith

/-- The Duhamel step of Lemma 4.7 on the ring: if the source of piece `j` satisfies `SrcBoundAt` on
the stage, then piece `j + 1` satisfies `EnvBoundAt` with a constant depending only on `β`, `Cg`,
`m`, `j` and the source constant. -/
private theorem duhamelStep_ring (β Cg : ℝ) :
    ∀ (m j : ℕ), 1 ≤ j → ∀ Ch : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β →
      ∀ (L : RingLayer p), RingIterHyp L Cg →
      (∀ s ∈ Icc L.B.tIn L.B.τ, SrcBoundAt L.H p L.κ L.B L.R Ch j m s) →
      ∀ t ∈ Icc L.B.tIn L.B.τ, EnvBoundAt L.Z p L.κ L.B L.R C (j + 1) m t := by
  intro m j hj Ch
  obtain ⟨C, hC⟩ := duhamelStep_ring_margin β Cg (-(3 * β / 2)) m j hj Ch
  refine ⟨|C|, fun p hβ L hI hsrc t ht ↦ ?_⟩
  have hN1 : 1 < p.N :=
    lt_of_lt_of_le (by have := Real.add_one_le_exp (1 : ℝ); linarith) hI.exp_le_N
  have hNpos : 0 < p.N := by linarith
  have hβp : 0 < p.β := p.β_pos
  have hexp : -(3 * p.β / 2) = -(3 * β / 2) := by rw [hβ]
  have hsrc' : ∀ s ∈ Icc L.B.tIn L.B.τ,
      SrcBoundAtExp L.H p L.κ L.B L.R Ch j m s (-(3 * β / 2)) := by
    intro s hs
    rw [← hexp]
    exact hsrc s hs
  intro l q
  obtain ⟨h1, h2⟩ := hC p hβ L hI hsrc' t ht l q
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv0 : 0 ≤ envScale p L.R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hI.amp t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : 0 ≤ Layer.lamPow p m := (Layer.lamPow_pos p m).le
  have hν : 0 ≤ L.B.nu L.κ p.N := by
    change 0 ≤ p.N * Real.sqrt (L.κ / L.B.Aflat); positivity
  have henv1 : envScale p L.R (j + 1) t = envScale p L.R j t * p.N ^ (-p.β) := by
    unfold envScale
    rw [show (-(p.β * (((j + 1 : ℕ) : ℝ) - 1))) = -(p.β * ((j : ℝ) - 1)) + -p.β by push_cast; ring,
      Real.rpow_add hNpos]
    ring
  have hab : p.N ^ (-(3 * β / 2)) ≤ p.N ^ (-p.β) :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by rw [← hβ]; linarith)
  have key : C * Real.log p.N ^ C * envScale p L.R j t * Layer.lamPow p m * p.N ^ (-(3 * β / 2)) ≤
      |C| * Real.log p.N ^ |C| * envScale p L.R (j + 1) t * Layer.lamPow p m := by
    have h := duhamelStep_ring_aux_abs p.N C (envScale p L.R j t * Layer.lamPow p m) _ _ hN1
      (mul_nonneg henv0 hlam) hab
    rw [henv1]
    calc C * Real.log p.N ^ C * envScale p L.R j t * Layer.lamPow p m * p.N ^ (-(3 * β / 2))
        = C * Real.log p.N ^ C * (envScale p L.R j t * Layer.lamPow p m) * p.N ^
          (-(3 * β / 2)) := by ring
      _ ≤ |C| * Real.log p.N ^ |C| * (envScale p L.R j t * Layer.lamPow p m) * p.N ^ (-p.β) := h
      _ = |C| * Real.log p.N ^ |C| * (envScale p L.R j t * p.N ^ (-p.β)) *
          Layer.lamPow p m := by ring
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal key),
    h2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left key (mul_nonneg hν (Nat.cast_nonneg l))))⟩

/-- The base of the iteration: past a threshold in `N`, the first piece of every good layer
satisfies the envelope bound at every order. -/
@[expose] def BaseHolds (β Cg : ℝ) (good : ∀ p : Layer.LayerParams, RingLayer p → Prop) : Prop :=
  ∃ Nthr : ℝ, ∀ m : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
    ∀ (L : RingLayer p), good p L → RingIterHyp L Cg →
    ∀ t ∈ Icc L.B.tIn L.B.τ, EnvBoundAt L.Z p L.κ L.B L.R C 1 m t

/-- The source tables hold: past a threshold in `N`, envelope bounds on the pieces up to `j` at
order `m + 2 M + 3` give the source bound on piece `j` at order `m`. -/
@[expose] def TablesHold (β Cg : ℝ) (good : ∀ p : Layer.LayerParams, RingLayer p → Prop) : Prop :=
  ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
    β → Nthr ≤ p.N →
    ∀ (L : RingLayer p), good p L → RingIterHyp L Cg → j ≤ p.M →
    EnvBoundUpTo L.Z p L.κ L.B L.R C₀ j (m + 2 * p.M + 3) →
    ∀ s ∈ Icc L.B.tIn L.B.τ, SrcBoundAt L.H p L.κ L.B L.R C j m s

/-- The envelope bound is monotone in its constant, from `C` to any `C' ≥ |C|`. -/
theorem envBoundAt_mono {κ : ℝ} {rg : RingGeom} {B : NodeBackground rg}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (Z : ℕ → Layer.Pres2) {C C' : ℝ} (i m : ℕ) (t : ℝ)
    (hL : 1 ≤ Real.log p.N)
    (hN : 0 < p.N) (hν : 0 ≤ B.nu κ p.N) (henv : 0 ≤ envScale p R i t) (hC : |C| ≤ C')
    (h : EnvBoundAt Z p κ B R C i m t) : EnvBoundAt Z p κ B R C' i m t := by
  have hlam : 0 ≤ Layer.lamPow p m := by unfold Layer.lamPow; exact Real.rpow_nonneg hN.le _
  have hLpos : 0 < Real.log p.N := by linarith
  have hkey : C * Real.log p.N ^ C ≤ C' * Real.log p.N ^ C' := by
    have h1 : Real.log p.N ^ C ≤ Real.log p.N ^ C' :=
      Real.rpow_le_rpow_of_exponent_le hL ((le_abs_self C).trans hC)
    have h0 : 0 ≤ Real.log p.N ^ C := Real.rpow_nonneg hLpos.le _
    calc C * Real.log p.N ^ C ≤
          |C| * Real.log p.N ^ C := mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ C' * Real.log p.N ^ C' := mul_le_mul hC h1 h0 ((abs_nonneg C).trans hC)
  have hmul : C * Real.log p.N ^ C * envScale p R i t * Layer.lamPow p m ≤
      C' * Real.log p.N ^ C' * envScale p R i t * Layer.lamPow p m := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey henv) hlam
    simpa [mul_assoc] using this
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal hmul), h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left hmul (mul_nonneg hν (Nat.cast_nonneg l))

/-- The envelope bound of a ring layer is monotone in its constant. -/
private theorem ringLayer_envBoundAt_mono {p : Layer.LayerParams} (L : RingLayer p) {C C' : ℝ}
    (i m : ℕ) (t : ℝ)
    (hL : 1 ≤ Real.log p.N) (hN : 0 < p.N) (hν : 0 ≤ L.B.nu L.κ p.N) (henv : 0 ≤ envScale p L.R i t)
    (hC : |C| ≤ C') (h : EnvBoundAt L.Z p L.κ L.B L.R C i m t) :
    EnvBoundAt L.Z p L.κ L.B L.R C' i m t :=
  envBoundAt_mono p L.R L.Z i m t hL hN hν henv hC h

/-- The source bound of a ring layer is monotone in its constant. -/
private theorem ringLayer_srcBoundAt_mono {p : Layer.LayerParams} (L : RingLayer p) {C C' : ℝ}
    (i m : ℕ) (t : ℝ)
    (hL : 1 ≤ Real.log p.N) (hN : 0 < p.N) (hν : 0 ≤ L.B.nu L.κ p.N) (henv : 0 ≤ envScale p L.R i t)
    (hσ : 0 ≤ L.B.sigma L.κ) (hC : |C| ≤ C') (h : SrcBoundAt L.H p L.κ L.B L.R C i m t) :
    SrcBoundAt L.H p L.κ L.B L.R C' i m t := by
  have hlam : 0 ≤ Layer.lamPow p m := by unfold Layer.lamPow; exact Real.rpow_nonneg hN.le _
  have hNa : 0 ≤ p.N ^ (-(3 * p.β / 2)) := Real.rpow_nonneg hN.le _
  have hLpos : 0 < Real.log p.N := by linarith
  have hkey : C * Real.log p.N ^ C ≤ C' * Real.log p.N ^ C' := by
    have h1 : Real.log p.N ^ C ≤ Real.log p.N ^ C' :=
      Real.rpow_le_rpow_of_exponent_le hL ((le_abs_self C).trans hC)
    have h0 : 0 ≤ Real.log p.N ^ C := Real.rpow_nonneg hLpos.le _
    calc C * Real.log p.N ^ C ≤
          |C| * Real.log p.N ^ C := mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ C' * Real.log p.N ^ C' := mul_le_mul hC h1 h0 ((abs_nonneg C).trans hC)
  have hmul : C * Real.log p.N ^ C * L.B.sigma L.κ * envScale p L.R i t * Layer.lamPow p m * p.N ^
      (-(3 * p.β / 2)) ≤
      C' * Real.log p.N ^ C' * L.B.sigma L.κ * envScale p L.R i t * Layer.lamPow p m * p.N ^
        (-(3 * p.β / 2)) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey hσ) henv) hlam) hNa
    simpa [mul_assoc] using this
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal hmul), h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left hmul (mul_nonneg hν (Nat.cast_nonneg l))

/-- Positivity facts under the iteration hypotheses: `N > 0`, `log N ≥ 1`, `ν ≥ 0` and
`envScale ≥ 0`. -/
private theorem env_basic_pos_of_ringIterHyp {p : Layer.LayerParams} (L : RingLayer p) {Cg : ℝ}
    (hI : RingIterHyp L Cg)
    (hNe : Real.exp 1 ≤ p.N) (i : ℕ) (t : ℝ) (ht : t ∈ Icc L.B.tIn L.B.τ) :
    0 < p.N ∧ 1 ≤ Real.log p.N ∧ 0 ≤ L.B.nu L.κ p.N ∧ 0 ≤ envScale p L.R i t := by
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hν : 0 ≤ L.B.nu L.κ p.N := by
    change 0 ≤ p.N * Real.sqrt (L.κ / L.B.Aflat); positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p L.R i t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hI.amp t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  exact ⟨hNpos, hlog, hν, henv⟩

/-- Induction of Lemma 4.7: from the base and the tables, envelope bounds hold for all pieces up to
`j` and all orders up to `mtop`, with one constant. -/
private theorem exists_envBoundUpTo_of_baseHolds_of_tablesHold (β Cg : ℝ)
    (good : ∀ p : Layer.LayerParams, RingLayer p → Prop) (hbase : BaseHolds β Cg good)
    (htab : TablesHold β Cg good) :
    ∃ Nthr : ℝ, ∀ (j : ℕ), 1 ≤ j → ∀ mtop : ℕ, ∃ C₀ : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ (L : RingLayer p), good p L → RingIterHyp L Cg → j ≤ p.M →
      EnvBoundUpTo L.Z p L.κ L.B L.R C₀ j mtop := by
  obtain ⟨Nb, hNb⟩ := hbase
  obtain ⟨Ns, hNs⟩ := htab
  have hNd := duhamelStep_ring β Cg
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2) with hM₀
  refine ⟨max (Real.exp 1) (max Nb Ns), ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
      intro mtop
      choose Cb hCb using hNb
      refine ⟨∑ m' ∈ Finset.range (mtop + 1), |Cb m'|, ?_⟩
      intro p hβ hN L hgood hI _ i hi1 hi2 m' hm' s hs
      have hi : i = 1 := by omega
      subst hi
      have hNb' : Nb ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
      have hNe : Real.exp 1 ≤ p.N := (le_max_left _ _).trans hN
      obtain ⟨hNpos, hlog, hν, henv⟩ := env_basic_pos_of_ringIterHyp L hI hNe 1 s hs
      refine ringLayer_envBoundAt_mono L 1 m' s hlog hNpos hν henv ?_
          (hCb m' p hβ hNb' L hgood hI s hs)
      exact Finset.single_le_sum (f := fun m' ↦ |Cb m'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
  | succ j hj ih =>
      intro mtop
      obtain ⟨C₀, hC₀⟩ := ih (mtop + 2 * M₀ + 3)
      have hstep : ∀ m' : ℕ, ∃ Cd : ℝ, ∀ (p : Layer.LayerParams), p.β = β →
          max (Real.exp 1) (max Nb Ns) ≤ p.N →
          ∀ (L : RingLayer p), good p L → RingIterHyp L Cg → j + 1 ≤ p.M → m' ≤ mtop →
          ∀ t ∈ Icc L.B.tIn L.B.τ, EnvBoundAt L.Z p L.κ L.B L.R Cd (j + 1) m' t := by
        intro m'
        obtain ⟨Cs, hCs⟩ := hNs m' j hj C₀
        obtain ⟨Cd, hCd⟩ := hNd m' j hj Cs
        refine ⟨Cd, fun p hβ hN L hgood hI hjM hm' t ht ↦ ?_⟩
        have hNs' : Ns ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
        have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
        have hup : EnvBoundUpTo L.Z p L.κ L.B L.R C₀ j (m' + 2 * p.M + 3) := by
          intro i hi1 hi2 m'' hm'' s hs
          exact hC₀ p hβ hN L hgood hI (by omega) i hi1 hi2 m'' (by rw [hMeq] at hm''; omega) s hs
        exact hCd p hβ L hI (fun s hs ↦ hCs p hβ hNs' L hgood hI (by omega) hup s hs) t ht
      choose Cd hCd using hstep
      obtain ⟨C₁, hC₁⟩ := ih mtop
      refine ⟨|C₁| + ∑ m' ∈ Finset.range (mtop + 1), |Cd m'|, ?_⟩
      intro p hβ hN L hgood hI hjM i hi1 hi2 m' hm' s hs
      have hNe : Real.exp 1 ≤ p.N := (le_max_left _ _).trans hN
      obtain ⟨hNpos, hlog, hν, henv⟩ := env_basic_pos_of_ringIterHyp L hI hNe i s hs
      have hsum0 : 0 ≤ ∑ m' ∈ Finset.range (mtop + 1), |Cd m'| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rcases Nat.lt_or_ge i (j + 1) with hij | hij
      · exact ringLayer_envBoundAt_mono L i m' s hlog hNpos hν henv (by linarith)
          (hC₁ p hβ hN L hgood hI (by omega) i hi1 (by omega) m' hm' s hs)
      · have hi : i = j + 1 := by omega
        subst hi
        refine ringLayer_envBoundAt_mono L (j + 1) m' s hlog hNpos hν henv ?_
          (hCd m' p hβ hN L hgood hI hjM hm' s hs)
        have := Finset.single_le_sum (f := fun m' ↦ |Cd m'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (by omega : m' < mtop + 1))
        linarith [abs_nonneg C₁]

/-- Lemma 4.7 on the ring: past a threshold in `N`, every piece `j ≤ M` of a good ring layer
satisfies the envelope bound and its source satisfies the source bound at every order and every time
of the stage. -/
theorem exists_envBoundAt_srcBoundAt_ring (β Cg : ℝ)
    (good : ∀ p : Layer.LayerParams, RingLayer p → Prop)
    (hbase : BaseHolds β Cg good) (htab : TablesHold β Cg good) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ (L : RingLayer p), good p L → RingIterHyp L Cg → j ≤ p.M →
      ∀ t ∈ Icc L.B.tIn L.B.τ,
        EnvBoundAt L.Z p L.κ L.B L.R C j m t ∧ SrcBoundAt L.H p L.κ L.B L.R C j m t := by
  obtain ⟨Nu, hup⟩ := exists_envBoundUpTo_of_baseHolds_of_tablesHold β Cg good hbase htab
  obtain ⟨Ns, hNs⟩ := htab
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2) with hM₀
  refine ⟨max (Real.exp 1) (max Nu Ns), fun m j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hup j hj m
  obtain ⟨C₀', hC₀'⟩ := hup j hj (m + 2 * M₀ + 3)
  obtain ⟨Cs, hCs⟩ := hNs m j hj C₀'
  refine ⟨|C₀| + |Cs|, fun p hβ hN L hgood hI hjM t ht ↦ ?_⟩
  have hNe : Real.exp 1 ≤ p.N := (le_max_left _ _).trans hN
  have hNu' : Nu ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNs' : Ns ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hNpos, hlog, hν, henv⟩ := env_basic_pos_of_ringIterHyp L hI hNe j t ht
  have hσ : 0 ≤ L.B.sigma L.κ := Real.sqrt_nonneg _
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  constructor
  · exact ringLayer_envBoundAt_mono L j m t hlog hNpos hν henv (by linarith [abs_nonneg Cs])
      (hC₀ p hβ hNu' L hgood hI hjM j hj le_rfl m le_rfl t ht)
  · have hE : EnvBoundUpTo L.Z p L.κ L.B L.R C₀' j (m + 2 * p.M + 3) := by grind
    exact ringLayer_srcBoundAt_mono L j m t hlog hNpos hν henv hσ (by linarith [abs_nonneg C₀])
      (hCs p hβ hNs' L hgood hI hjM hE t ht)

/-- The envelope bound also holds for the piece `j + 1` after the last source used. -/
theorem exists_envBoundAt_succ_ring (β Cg : ℝ) (good : ∀ p : Layer.LayerParams, RingLayer p → Prop)
    (hbase : BaseHolds β Cg good) (htab : TablesHold β Cg good) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ (L : RingLayer p), good p L → RingIterHyp L Cg → j ≤ p.M →
      ∀ t ∈ Icc L.B.tIn L.B.τ, EnvBoundAt L.Z p L.κ L.B L.R C (j + 1) m t := by
  obtain ⟨Nl, hl⟩ := exists_envBoundAt_srcBoundAt_ring β Cg good hbase htab
  have hNd := duhamelStep_ring β Cg
  refine ⟨Nl, fun m j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := hl m j hj
  obtain ⟨Cd, hCd⟩ := hNd m j hj C
  exact ⟨Cd, fun p hβ hN L hgood hI hjM t ht ↦
    hCd p hβ L hI (fun s hs ↦ (hC p hβ hN L hgood hI hjM s hs).2) t ht⟩

/-- The strong form of the tables, with the source bound carrying `N ^ (-2β)`. -/
@[expose]
def TablesHoldStrong (β Cg : ℝ) (good : ∀ p : Layer.LayerParams, RingLayer p → Prop) : Prop :=
  ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
    β → Nthr ≤ p.N →
    ∀ (L : RingLayer p), good p L → RingIterHyp L Cg → j ≤ p.M →
    EnvBoundUpTo L.Z p L.κ L.B L.R C₀ j (m + 2 * p.M + 3) →
    ∀ s ∈ Icc L.B.tIn L.B.τ, SrcBoundAtExp L.H p L.κ L.B L.R C j m s (-(2 * p.β))

/-- Remark 4.70 on the ring: with the strong tables, for orders `m ≤ 1` and
`2 ≤ j ≤ M + 1` the piece `j` satisfies the envelope bound of piece `j - 1` with the extra factor
`N ^ (-2β)`. -/
theorem cnorm_piece_le_prev_envScale_ring (β Cg : ℝ)
    (good : ∀ p : Layer.LayerParams, RingLayer p → Prop)
    (hbase : BaseHolds β Cg good) (htab : TablesHold β Cg good)
    (hstrong : TablesHoldStrong β Cg good) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), m ≤ 1 → 2 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ (L : RingLayer p), good p L → RingIterHyp L Cg → j ≤ p.M + 1 →
      ∀ t ∈ Icc L.B.tIn L.B.τ, ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm m ((L.Z j).th.g l q t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p L.R (j - 1) t * Layer.lamPow p m *
            p.N ^ (-(2 * p.β))) ∧
        Analysis.cnorm m ((L.Z j).om.g l q t) ≤
          ENNReal.ofReal (L.B.nu L.κ p.N * l * (C * Real.log p.N ^ C * envScale p L.R (j - 1) t *
            Layer.lamPow p m * p.N ^ (-(2 * p.β)))) := by
  obtain ⟨Nu, hup⟩ := exists_envBoundUpTo_of_baseHolds_of_tablesHold β Cg good hbase htab
  obtain ⟨Nst, hst⟩ := hstrong
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2) with hM₀
  refine ⟨max (Real.exp 1) (max Nu Nst), fun m j _ hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hup (j - 1) (by omega) (m + 2 * M₀ + 3)
  obtain ⟨Cs, hCs⟩ := hst m (j - 1) (by omega) C₀
  obtain ⟨Cd, hCd⟩ := duhamelStep_ring_margin β Cg (-(2 * β)) m (j - 1) (by omega) Cs
  refine ⟨|Cd|, fun p hβ hN L hgood hI hjM t ht l q ↦ ?_⟩
  have hNe : Real.exp 1 ≤ p.N := (le_max_left _ _).trans hN
  have hNu' : Nu ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNst' : Nst ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hNpos, _, hν, henv⟩ := env_basic_pos_of_ringIterHyp L hI hNe (j - 1) t ht
  have hN1 : 1 < p.N := lt_of_lt_of_le (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlam : 0 ≤ Layer.lamPow p m := (Layer.lamPow_pos p m).le
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  have hE : EnvBoundUpTo L.Z p L.κ L.B L.R C₀ (j - 1) (m + 2 * p.M + 3) := by grind
  have hexp : -(2 * p.β) = -(2 * β) := by rw [hβ]
  have hsrc' : ∀ s ∈ Icc L.B.tIn L.B.τ,
      SrcBoundAtExp L.H p L.κ L.B L.R Cs (j - 1) m s (-(2 * β)) := by
    grind
  obtain ⟨h1, h2⟩ := hCd p hβ L hI hsrc' t ht l q
  have hj1 : j - 1 + 1 = j := by omega
  rw [hj1] at h1 h2
  have key : Cd * Real.log p.N ^ Cd * envScale p L.R (j - 1) t * Layer.lamPow p m *
      p.N ^ (-(2 * β)) ≤
      |Cd| * Real.log p.N ^ |Cd| * envScale p L.R (j - 1) t * Layer.lamPow p m * p.N ^
          (-(2 * p.β)) := by
    have h :=
      duhamelStep_ring_aux_abs p.N Cd (envScale p L.R (j - 1) t * Layer.lamPow p m) (-(2 * β))
      (-(2 * p.β)) hN1 (mul_nonneg henv hlam) (by rw [hexp])
    calc Cd * Real.log p.N ^ Cd * envScale p L.R (j - 1) t * Layer.lamPow p m * p.N ^ (-(2 * β))
        = Cd * Real.log p.N ^ Cd * (envScale p L.R (j - 1) t * Layer.lamPow p m) * p.N ^
          (-(2 * β)) := by ring
      _ ≤ |Cd| * Real.log p.N ^ |Cd| * (envScale p L.R (j - 1) t * Layer.lamPow p m) * p.N ^
          (-(2 * p.β)) := h
      _ = _ := by ring
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal key),
    h2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left key (mul_nonneg hν (Nat.cast_nonneg l))))⟩

end Layer
end Ring
end EulerBlowup

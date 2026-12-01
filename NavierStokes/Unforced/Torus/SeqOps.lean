/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.SeqDefs
public import PDE.Analysis.LinearAlgebra.LinearMap
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The sequence and piece operators exist and have the specified action

The operators on bounded sequences and on pieces that are defined by their action exist, under the
conditions of their specifications. The main result is `Breakdown.Periodic.pieceConvSpec`: for
`0 < L ≤ 1` and a kernel, strongly continuous on `(0, ∞)`, with `‖Λ(τ)‖ ≤ C τ^(-3/4)` on `(0, 1]`,
`pieceConv L Λ w` has the action of the convolution in time and norm at most `4 C L^(1/4) ‖w‖`.
`Breakdown.Periodic.seqOpSpec` and `Breakdown.Periodic.pieceCompSpec` treat the other four
operators. `NavierStokes.Unforced.Torus.Main` passes the three to `Breakdown.Periodic.r3ChainEq`,
`Breakdown.Periodic.torusChainEq`, `Breakdown.Periodic.operatorNormBounds` and
`Breakdown.Periodic.comparisonSmall`.

## Motivation

The operators on bounded sequences and on pieces of the torus chain (question `unforced`) are
defined as some operator with a described action, or zero if none exists. Do operators with
these actions exist, and with which norms? This module constructs them and proves the three
specifications `Breakdown.Periodic.SeqOpSpec`, `Breakdown.Periodic.PieceCompSpec` and
`Breakdown.Periodic.PieceConvSpec`.

## The idea

For entries bounded by one constant `C`, the diagonal operator, the shift and the seed map
bounded sequences to bounded sequences, are linear and are bounded by `C`, respectively by
the norm of the seed map. So they are bounded operators. The composition with a fixed
operator is the composition on continuous curves. For the convolution, let
`‖Λ(τ)‖ ≤ C τ^(-3/4)` on `(0, 1]` and let `Λ` be strongly
continuous on `(0, ∞)`. After the substitution `r = s - σ` the integrand is
`w(s - r) Λ(r) ζ(s - r)`, bounded by `‖w‖ C ‖ζ‖ r^(-3/4)`, and `∫₀ᶜ r^(-3/4) dr = 4 c^(1/4)`.
So the integral exists, is bounded by `4 C L^(1/4) ‖w‖ ‖ζ‖`, depends continuously on `s` by
dominated convergence, and is linear in `ζ`. Once an operator with the action exists, the
definition by choice returns one with the same action.

## Main results

* **general lemma** `Breakdown.Periodic.seqOpSpec`: the specification of `seqOp`, `seqShift` and
  `seqSeed` holds.
* **general lemma** `Breakdown.Periodic.pieceCompSpec`: the specification of `pieceComp` holds.
* **general lemma** `Breakdown.Periodic.pieceConvSpec`: the specification of `pieceConv` holds.
* **definition** `Breakdown.Periodic.SeqOps.Internal.opCLM`,
  `Breakdown.Periodic.SeqOps.Internal.shiftCLM`,
  `Breakdown.Periodic.SeqOps.Internal.seedCLM`,
  `Breakdown.Periodic.SeqOps.Internal.convCLM`: the four operators, constructed.
* **definition** `Breakdown.Periodic.SeqOps.Internal.convKernel`: the integrand
  `r ↦ w(s - r) Λ(r) ζ(s - r)`.
* **general lemma** `Breakdown.Periodic.SeqOps.Internal.convKernel_integrable`: the integrand is
  integrable on `[0, c]` for `0 ≤ c ≤ 1`.
* **general lemma** `Breakdown.Periodic.SeqOps.Internal.norm_convFun_le`,
  `Breakdown.Periodic.SeqOps.Internal.convFun_continuousOn`: the bound
  `4 C L^(1/4) ‖w‖ ‖ζ‖` of the convolution, and its continuity in `s` on `[0, L]`.
* and 15 further lemmas and 5 auxiliary definitions.
* **general lemma** `Breakdown.continuousOn_apply_shift`, in the last section of the file: basic
  facts that several modules use. Each has its own docstring.

## Relations

The operators and the specifications are defined in `NavierStokes.Unforced.Torus.SeqDefs`.
`NavierStokes.Unforced.Torus.Main` passes the three results to
`Breakdown.Periodic.baseInverse`, `Breakdown.Periodic.r3ChainEq`,
`Breakdown.Periodic.torusChainEq`, `Breakdown.Periodic.opDiffBounds`,
`Breakdown.Periodic.operatorNormBounds` and `Breakdown.Periodic.comparisonSmall`. The modules
`NavierStokes.Unforced.Torus.CompareEntryR3`, `NavierStokes.Unforced.Torus.CompareEntryTorus`
and `NavierStokes.Unforced.Torus.CompareWindow` use the lemmas on the convolution integrand.

The module uses the shared lemma `PDE.Analysis.integral_rpow_neg_three_quarters` of
`PDE.Analysis.MeasureTheory.IntervalIntegral`.

## What stays open

Nothing: the three specifications are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace SeqOps.Internal

section Seq

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def opFun (A : ℕ → E →L[ℝ] X) {C : ℝ} (hA : ∀ n, ‖A n‖ ≤ C) (g : lp (fun _ : ℕ => E) ∞) :
    lp (fun _ : ℕ => X) ∞ :=
  ⟨fun n => A n (g n), memℓp_infty ⟨C * ‖g‖, by
    rintro _ ⟨n, rfl⟩
    exact norm_apply_lp_apply_le_mul_norm A hA g n⟩⟩

theorem opFun_apply (A : ℕ → E →L[ℝ] X) {C : ℝ} (hA : ∀ n, ‖A n‖ ≤ C)
    (g : lp (fun _ : ℕ => E) ∞) (n : ℕ) : opFun A hA g n = A n (g n) := rfl

def opCLM (A : ℕ → E →L[ℝ] X) {C : ℝ} (hA : ∀ n, ‖A n‖ ≤ C) (hC : 0 ≤ C) :
    lp (fun _ : ℕ => E) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞ :=
  LinearMap.mkContinuous
    { toFun := opFun A hA
      map_add' := fun g h => lp.ext <| funext fun n => by
        simp only [lp.coeFn_add, Pi.add_apply, opFun_apply, map_add]
      map_smul' := fun c g => lp.ext <| funext fun n => by
        simp only [lp.coeFn_smul, Pi.smul_apply, opFun_apply, map_smul, RingHom.id_apply] }
    C (fun g => lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg _))
      (fun n => norm_apply_lp_apply_le_mul_norm A hA g n))

def shiftFun (B : ℕ → X →L[ℝ] X) {C : ℝ} (hB : ∀ n, ‖B n‖ ≤ C) (hC : 0 ≤ C)
    (g : lp (fun _ : ℕ => X) ∞) : lp (fun _ : ℕ => X) ∞ :=
  ⟨fun n => if n = 0 then 0 else B (n - 1) (g (n - 1)), memℓp_infty ⟨C * ‖g‖, by
    rintro _ ⟨n, rfl⟩
    exact norm_ite_zero_apply_lp_pred_le B hB hC g n⟩⟩

theorem shiftFun_apply (B : ℕ → X →L[ℝ] X) {C : ℝ} (hB : ∀ n, ‖B n‖ ≤ C) (hC : 0 ≤ C)
    (g : lp (fun _ : ℕ => X) ∞) (n : ℕ) :
    shiftFun B hB hC g n = if n = 0 then 0 else B (n - 1) (g (n - 1)) := rfl

def shiftCLM (B : ℕ → X →L[ℝ] X) {C : ℝ} (hB : ∀ n, ‖B n‖ ≤ C) (hC : 0 ≤ C) :
    lp (fun _ : ℕ => X) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞ :=
  LinearMap.mkContinuous
    { toFun := shiftFun B hB hC
      map_add' := fun g h => lp.ext <| funext fun n => by
        simp only [lp.coeFn_add, Pi.add_apply, shiftFun_apply, map_add]
        split_ifs <;> simp
      map_smul' := fun c g => lp.ext <| funext fun n => by
        simp only [lp.coeFn_smul, Pi.smul_apply, shiftFun_apply, map_smul, RingHom.id_apply]
        split_ifs <;> simp }
    C (fun g => lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg _))
      (fun n => norm_ite_zero_apply_lp_pred_le B hB hC g n))

def seedFun (A₀ : E →L[ℝ] X) (e : E) : lp (fun _ : ℕ => X) ∞ :=
  ⟨fun n => if n = 0 then A₀ e else 0, memℓp_infty ⟨‖A₀ e‖, by
    rintro _ ⟨n, rfl⟩
    exact norm_ite_apply_zero_le A₀ e n⟩⟩

theorem seedFun_apply (A₀ : E →L[ℝ] X) (e : E) (n : ℕ) :
    seedFun A₀ e n = if n = 0 then A₀ e else 0 := rfl

def seedCLM (A₀ : E →L[ℝ] X) : E →L[ℝ] lp (fun _ : ℕ => X) ∞ :=
  LinearMap.mkContinuous
    { toFun := seedFun A₀
      map_add' := fun e f => lp.ext <| funext fun n => by
        simp only [lp.coeFn_add, Pi.add_apply, seedFun_apply, map_add]
        split_ifs <;> simp
      map_smul' := fun c e => lp.ext <| funext fun n => by
        simp only [lp.coeFn_smul, Pi.smul_apply, seedFun_apply, map_smul, RingHom.id_apply]
        split_ifs <;> simp }
    ‖A₀‖ (fun e => lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n => (norm_ite_apply_zero_le A₀ e n).trans (A₀.le_opNorm e)))

end Seq

section Conv

variable {Y Z X : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem extend_add {T : ℝ} (f g : Piece Y T) (s : ℝ) :
    extendPiece (f + g) s = extendPiece f s + extendPiece g s := by
  unfold extendPiece
  split_ifs with h
  · rfl
  · simp

theorem extend_smul {T : ℝ} (c : ℝ) (f : Piece Y T) (s : ℝ) :
    extendPiece (c • f) s = c • extendPiece f s := by
  unfold extendPiece
  split_ifs with h
  · rfl
  · simp

theorem extend_continuous {T : ℝ} (f : Piece Y T) : Continuous (extendPiece f) := by
  unfold extendPiece
  split_ifs with h
  · exact f.continuous.comp continuous_projIcc
  · exact continuous_const

theorem norm_extend_le {T : ℝ} (f : Piece Y T) (s : ℝ) : ‖extendPiece f s‖ ≤ ‖f‖ := by
  unfold extendPiece
  split_ifs with h
  · exact ContinuousMap.norm_coe_le_norm f _
  · simp

/-- The integrand `r ↦ w(s - r) • Λ r (ζ(s - r))` of the convolution of pieces, with `w` and `ζ`
extended from `[0, L]` to all real arguments by `extendPiece`. -/
def convKernel (Λ : ℝ → Z →L[ℝ] X) {L : ℝ} (w : C(Icc (0 : ℝ) L, ℝ)) (ζ : Piece Z L)
    (s r : ℝ) : X :=
  extendPiece w (s - r) • Λ r (extendPiece ζ (s - r))

variable (Λ : ℝ → Z →L[ℝ] X) {L C : ℝ} (w : C(Icc (0 : ℝ) L, ℝ))

theorem convKernel_continuousOn (hC : 0 ≤ C)
    (hΛ : ∀ τ, 0 < τ → τ ≤ 1 → ‖Λ τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)))
    (hΛc : ∀ ζ, ContinuousOn (fun τ => Λ τ ζ) (Ioi 0)) (ζ : Piece Z L) (s : ℝ) :
    ContinuousOn (convKernel Λ w ζ s) (Ioc 0 1) := by
  intro r₀ hr₀
  have hw : Continuous (fun r : ℝ => extendPiece w (s - r)) :=
    (extend_continuous w).comp (continuous_const.sub continuous_id)
  have hz : Continuous (fun r : ℝ => extendPiece ζ (s - r)) :=
    (extend_continuous ζ).comp (continuous_const.sub continuous_id)
  have hB : ∀ᶠ r in 𝓝[Ioc 0 1] r₀, ‖Λ r‖ ≤ C * (r₀ / 2) ^ (-(3 / 4 : ℝ)) := by
    have h2 : ∀ᶠ r in 𝓝[Ioc 0 1] r₀, r₀ / 2 < r :=
      nhdsWithin_le_nhds (lt_mem_nhds (by linarith [hr₀.1]))
    filter_upwards [h2, self_mem_nhdsWithin] with r hr hr'
    refine (hΛ r hr'.1 hr'.2).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hr₀.1]) hr.le (by norm_num)
  exact Tendsto.smul ((hw.tendsto r₀).mono_left nhdsWithin_le_nhds)
    (tendsto_apply_of_continuousOn_of_norm_le Λ hΛc (τ := fun r => r) hr₀.1 (tendsto_id.mono_left nhdsWithin_le_nhds)
      ((hz.tendsto r₀).mono_left nhdsWithin_le_nhds) hB)

theorem convKernel_continuous_left (ζ : Piece Z L) (r : ℝ) :
    Continuous (fun s => convKernel Λ w ζ s r) := by
  have hw : Continuous (fun s : ℝ => extendPiece w (s - r)) :=
    (extend_continuous w).comp (continuous_id.sub continuous_const)
  have hz : Continuous (fun s : ℝ => extendPiece ζ (s - r)) :=
    (extend_continuous ζ).comp (continuous_id.sub continuous_const)
  exact hw.smul ((Λ r).continuous.comp hz)

theorem norm_convKernel_le (hC : 0 ≤ C)
    (hΛ : ∀ τ, 0 < τ → τ ≤ 1 → ‖Λ τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ))) (ζ : Piece Z L) (s r : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖convKernel Λ w ζ s r‖ ≤ ‖w‖ * C * ‖ζ‖ * r ^ (-(3 / 4 : ℝ)) := by
  unfold convKernel
  rw [norm_smul]
  calc ‖extendPiece w (s - r)‖ * ‖Λ r (extendPiece ζ (s - r))‖
      ≤ ‖w‖ * (C * r ^ (-(3 / 4 : ℝ)) * ‖ζ‖) :=
        mul_le_mul (norm_extend_le w _) (((Λ r).le_opNorm _).trans
          (mul_le_mul (hΛ r hr hr1) (norm_extend_le ζ _) (norm_nonneg _)
            (mul_nonneg hC (Real.rpow_nonneg hr.le _)))) (norm_nonneg _) (norm_nonneg _)
    _ = ‖w‖ * C * ‖ζ‖ * r ^ (-(3 / 4 : ℝ)) := by ring

/-- For `Λ` with `‖Λ τ‖ ≤ C τ^(-3/4)` on `(0, 1]`, the integrand `convKernel Λ w ζ s` is integrable
on `[0, c]` for `0 ≤ c ≤ 1`. It assumes `C ≥ 0` and that `τ ↦ Λ τ ζ` is continuous on `(0, ∞)` for
every `ζ`. -/
theorem convKernel_integrable (hC : 0 ≤ C)
    (hΛ : ∀ τ, 0 < τ → τ ≤ 1 → ‖Λ τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)))
    (hΛc : ∀ ζ, ContinuousOn (fun τ => Λ τ ζ) (Ioi 0)) (ζ : Piece Z L) (s : ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) : IntervalIntegrable (convKernel Λ w ζ s) volume 0 c := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc]
  refine Integrable.mono' (integrableOn_Ioc_mul_rpow_neg_three_quarters (‖w‖ * C * ‖ζ‖) hc)
    (((convKernel_continuousOn Λ w hC hΛ hΛc ζ s).mono (Ioc_subset_Ioc_right hc1)).aestronglyMeasurable
      measurableSet_Ioc) ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
    norm_convKernel_le Λ w hC hΛ ζ s r hr.1 (hr.2.trans hc1)

def convFun (ζ : Piece Z L) (s : ℝ) : X := ∫ r in (0 : ℝ)..s, convKernel Λ w ζ s r

theorem convFun_eq (ζ : Piece Z L) (s : ℝ) :
    ∫ σ in (0 : ℝ)..s, (extendPiece w σ) • Λ (s - σ) (extendPiece ζ σ) = convFun Λ w ζ s := by
  calc ∫ σ in (0 : ℝ)..s, (extendPiece w σ) • Λ (s - σ) (extendPiece ζ σ)
      = ∫ σ in (0 : ℝ)..s, convKernel Λ w ζ s (s - σ) := by
        simp only [convKernel, sub_sub_cancel]
    _ = ∫ r in s - s..s - 0, convKernel Λ w ζ s r :=
        intervalIntegral.integral_comp_sub_left (convKernel Λ w ζ s) s
    _ = convFun Λ w ζ s := by rw [sub_self, sub_zero]; rfl

theorem norm_convFun_le (hL1 : L ≤ 1) (hC : 0 ≤ C)
    (hΛ : ∀ τ, 0 < τ → τ ≤ 1 → ‖Λ τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ))) (ζ : Piece Z L) (s : ℝ)
    (hs : s ∈ Icc 0 L) : ‖convFun Λ w ζ s‖ ≤ 4 * C * L ^ (1 / 4 : ℝ) * ‖w‖ * ‖ζ‖ := by
  have hK : 0 ≤ ‖w‖ * C * ‖ζ‖ := mul_nonneg (mul_nonneg (norm_nonneg _) hC) (norm_nonneg _)
  have hr : s ^ (1 / 4 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hs.1 hs.2 (by norm_num)
  calc ‖convFun Λ w ζ s‖ ≤ ∫ r in (0 : ℝ)..s, ‖w‖ * C * ‖ζ‖ * r ^ (-(3 / 4 : ℝ)) :=
        intervalIntegral.norm_integral_le_of_norm_le hs.1
          (Eventually.of_forall fun r hr =>
            norm_convKernel_le Λ w hC hΛ ζ s r hr.1 (hr.2.trans (hs.2.trans hL1)))
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
    _ = ‖w‖ * C * ‖ζ‖ * (4 * s ^ (1 / 4 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow_neg_three_quarters]
    _ ≤ ‖w‖ * C * ‖ζ‖ * (4 * L ^ (1 / 4 : ℝ)) := by gcongr
    _ = 4 * C * L ^ (1 / 4 : ℝ) * ‖w‖ * ‖ζ‖ := by ring

theorem convFun_continuousOn (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hC : 0 ≤ C)
    (hΛ : ∀ τ, 0 < τ → τ ≤ 1 → ‖Λ τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)))
    (hΛc : ∀ ζ, ContinuousOn (fun τ => Λ τ ζ) (Ioi 0)) (ζ : Piece Z L) :
    ContinuousOn (convFun Λ w ζ) (Icc 0 L) := by
  have hrep : ∀ s ∈ Icc 0 L, convFun Λ w ζ s =
      ∫ r in Ioc 0 L, (Iic s).indicator (convKernel Λ w ζ s) r := by
    intro s hs
    rw [convFun, intervalIntegral.integral_of_le hs.1, setIntegral_indicator measurableSet_Iic,
      Ioc_inter_Iic, inf_eq_right.2 hs.2]
  have hcont : Continuous (fun s =>
      ∫ r in Ioc 0 L, (Iic s).indicator (convKernel Λ w ζ s) r) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r => ‖w‖ * C * ‖ζ‖ * r ^ (-(3 / 4 : ℝ))) ?_ ?_ (integrableOn_Ioc_mul_rpow_neg_three_quarters _ hL0) ?_
    · exact Eventually.of_forall fun s =>
        (((convKernel_continuousOn Λ w hC hΛ hΛc ζ s).mono
          (Ioc_subset_Ioc_right hL1)).aestronglyMeasurable measurableSet_Ioc).indicator
          measurableSet_Iic
    · exact Eventually.of_forall fun s => (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        (norm_indicator_le_norm_self _ _).trans
          (norm_convKernel_le Λ w hC hΛ ζ s r hr.1 (hr.2.trans hL1))
    · have hne : ∀ᵐ r ∂(volume.restrict (Ioc 0 L)), r ≠ s₀ := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff]
        simp
      filter_upwards [hne] with r hne
      have hk := (convKernel_continuous_left Λ w ζ r).tendsto s₀
      rcases lt_or_gt_of_ne hne with h | h
      · rw [indicator_of_mem (mem_Iic.2 h.le)]
        refine hk.congr' ?_
        filter_upwards [lt_mem_nhds h] with s hs
        exact (indicator_of_mem (mem_Iic.2 hs.le) _).symm
      · rw [indicator_of_notMem (by simpa using h)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [gt_mem_nhds h] with s hs
        exact (indicator_of_notMem (by simpa using hs) _).symm
  exact hcont.continuousOn.congr hrep

theorem convFun_add (hL1 : L ≤ 1) (hC : 0 ≤ C)
    (hΛ : ∀ τ, 0 < τ → τ ≤ 1 → ‖Λ τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)))
    (hΛc : ∀ ζ, ContinuousOn (fun τ => Λ τ ζ) (Ioi 0)) (ζ ζ' : Piece Z L) (s : ℝ)
    (hs : s ∈ Icc 0 L) : convFun Λ w (ζ + ζ') s = convFun Λ w ζ s + convFun Λ w ζ' s := by
  have e : convKernel Λ w (ζ + ζ') s = fun r => convKernel Λ w ζ s r + convKernel Λ w ζ' s r := by
    funext r
    simp only [convKernel, extend_add, map_add, smul_add]
  rw [convFun, e]
  exact intervalIntegral.integral_add
    (convKernel_integrable Λ w hC hΛ hΛc ζ s hs.1 (hs.2.trans hL1))
    (convKernel_integrable Λ w hC hΛ hΛc ζ' s hs.1 (hs.2.trans hL1))

theorem convFun_smul (c : ℝ) (ζ : Piece Z L) (s : ℝ) :
    convFun Λ w (c • ζ) s = c • convFun Λ w ζ s := by
  have e : convKernel Λ w (c • ζ) s = fun r => c • convKernel Λ w ζ s r := by
    funext r
    simp only [convKernel, extend_smul, map_smul]
    rw [smul_comm]
  rw [convFun, e]
  exact intervalIntegral.integral_smul _ _

def convPiece (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hC : 0 ≤ C)
    (hΛ : ∀ τ, 0 < τ → τ ≤ 1 → ‖Λ τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)))
    (hΛc : ∀ ζ, ContinuousOn (fun τ => Λ τ ζ) (Ioi 0)) (ζ : Piece Z L) : Piece X L :=
  ⟨fun s => convFun Λ w ζ s, (convFun_continuousOn Λ w hL0 hL1 hC hΛ hΛc ζ).domRestrict⟩

def convCLM (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hC : 0 ≤ C)
    (hΛ : ∀ τ, 0 < τ → τ ≤ 1 → ‖Λ τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)))
    (hΛc : ∀ ζ, ContinuousOn (fun τ => Λ τ ζ) (Ioi 0)) : Piece Z L →L[ℝ] Piece X L :=
  LinearMap.mkContinuous
    { toFun := convPiece Λ w hL0 hL1 hC hΛ hΛc
      map_add' := fun ζ ζ' => by
        ext s
        exact convFun_add Λ w hL1 hC hΛ hΛc ζ ζ' s s.2
      map_smul' := fun c ζ => by
        ext s
        exact convFun_smul Λ w c ζ s }
    (4 * C * L ^ (1 / 4 : ℝ) * ‖w‖) (fun ζ => by
      have h0 : 0 ≤ 4 * C * L ^ (1 / 4 : ℝ) * ‖w‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg hL0 _))
          (norm_nonneg _)
      refine (ContinuousMap.norm_le _ (mul_nonneg h0 (norm_nonneg _))).2 fun s => ?_
      exact norm_convFun_le Λ w hL1 hC hΛ ζ s s.2)

end Conv

end SeqOps.Internal

open SeqOps.Internal

/-- The operators `seqOp`, `seqShift` and `seqSeed` on bounded sequences have the specified action
and norm bounds (`SeqOpSpec`). For operators with `‖A n‖ ≤ C` and `‖B n‖ ≤ C`,
`seqOp A g n = A n (g n)` and `seqShift B g n = B (n - 1) (g (n - 1))` for `n ≥ 1`, with
`seqShift B g 0 = 0`, and both have norm at most `C`. `seqSeed A₀ e` is the sequence with `A₀ e` at
`n = 0` and `0` elsewhere, and `‖seqSeed A₀‖ ≤ ‖A₀‖`. -/
theorem seqOpSpec : SeqOpSpec := by
  intro E X _ _ _ _ _ _ A C hA hC
  have hex : ∃ T : lp (fun _ : ℕ => E) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞, ∀ g n, T g n = A n (g n) :=
    ⟨opCLM A hA hC, fun _ _ => rfl⟩
  have h1 : ∀ g n, seqOp A g n = A n (g n) := by
    intro g n
    unfold seqOp
    rw [dite_eq_left hex]
    exact hex.choose_spec g n
  refine ⟨h1, ?_, fun B hB => ?_, fun A₀ => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hC fun g => ?_
    refine lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg _)) fun n => ?_
    rw [h1]
    exact norm_apply_lp_apply_le_mul_norm A hA g n
  · have hexB : ∃ T : lp (fun _ : ℕ => X) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞,
        ∀ g n, T g n = if n = 0 then 0 else B (n - 1) (g (n - 1)) :=
      ⟨shiftCLM B hB hC, fun _ _ => rfl⟩
    have h2 : ∀ g n, seqShift B g n = if n = 0 then 0 else B (n - 1) (g (n - 1)) := by
      intro g n
      unfold seqShift
      rw [dite_eq_left hexB]
      exact hexB.choose_spec g n
    refine ⟨h2, ContinuousLinearMap.opNorm_le_bound _ hC fun g => ?_⟩
    refine lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg _)) fun n => ?_
    rw [h2]
    exact norm_ite_zero_apply_lp_pred_le B hB hC g n
  · have hexS : ∃ T : E →L[ℝ] lp (fun _ : ℕ => X) ∞, ∀ e n, T e n = if n = 0 then A₀ e else 0 :=
      ⟨seedCLM A₀, fun _ _ => rfl⟩
    have h3 : ∀ e n, seqSeed A₀ e n = if n = 0 then A₀ e else 0 := by
      intro e n
      unfold seqSeed
      rw [dite_eq_left hexS]
      exact hexS.choose_spec e n
    refine ⟨h3, ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun e => ?_⟩
    refine lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n => ?_
    rw [h3]
    exact (norm_ite_apply_zero_le A₀ e n).trans (A₀.le_opNorm e)

/-- The operator `pieceComp L A` acts on pieces by composition with `A` and has norm at most `‖A‖`
(`PieceCompSpec`). For `0 ≤ L`, `pieceComp L A f s = A (f s)` for every piece `f` on `[0, L]` and
every `s`, and `‖pieceComp L A‖ ≤ ‖A‖`. -/
theorem pieceCompSpec : PieceCompSpec := by
  intro E X _ _ _ _ _ _ L A hL
  have hex : ∃ T : Piece E L →L[ℝ] Piece X L, ∀ f s, T f s = A (f s) :=
    ⟨ContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) L) A, fun _ _ => rfl⟩
  have h1 : ∀ f s, pieceComp L A f s = A (f s) := by
    intro f s
    unfold pieceComp
    rw [dite_eq_left hex]
    exact hex.choose_spec f s
  refine ⟨h1, ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_⟩
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun s => ?_
  rw [h1]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm s) (norm_nonneg _))

/-- The operator `pieceConv L Λ w` is the convolution in time and has norm at most
`4 C L^(1/4) ‖w‖`. This is `PieceConvSpec`: for `0 < L ≤ 1`, `C ≥ 0` and a kernel with
`‖Λ τ‖ ≤ C τ^(-3/4)` for `0 < τ ≤ 1` such that `τ ↦ Λ τ ζ` is continuous on `(0, ∞)` for every `ζ`,
the operator sends `ζ` to `s ↦ ∫₀ˢ w(σ) Λ(s - σ) ζ(σ) dσ`. The proof exhibits
`Breakdown.Periodic.SeqOps.Internal.convCLM` as a bounded operator with this action, by
`Breakdown.Periodic.SeqOps.Internal.convFun_eq`, so the definition by choice returns one, and gets
the norm from `Breakdown.Periodic.SeqOps.Internal.norm_convFun_le`. -/
theorem pieceConvSpec : PieceConvSpec := by
  intro Z X _ _ _ _ _ _ L Λ w C hL hL1 hC hΛ hΛc
  have hex : ∃ T : Piece Z L →L[ℝ] Piece X L, ∀ ζ (s : Icc (0 : ℝ) L),
      T ζ s = ∫ σ in (0 : ℝ)..s, (extendPiece w σ) • Λ (s - σ) (extendPiece ζ σ) :=
    ⟨convCLM Λ w hL.le hL1 hC hΛ hΛc, fun ζ s => (convFun_eq Λ w ζ s).symm⟩
  have h1 : ∀ ζ (s : Icc (0 : ℝ) L),
      pieceConv L Λ w ζ s = ∫ σ in (0 : ℝ)..s, (extendPiece w σ) • Λ (s - σ) (extendPiece ζ σ) := by
    intro ζ s
    unfold pieceConv
    rw [dite_eq_left hex]
    exact hex.choose_spec ζ s
  have h0 : 0 ≤ 4 * C * L ^ (1 / 4 : ℝ) * ‖w‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg hL.le _))
      (norm_nonneg _)
  refine ⟨h1, ContinuousLinearMap.opNorm_le_bound _ h0 fun ζ => ?_⟩
  refine (ContinuousMap.norm_le _ (mul_nonneg h0 (norm_nonneg _))).2 fun s => ?_
  rw [h1, convFun_eq]
  exact norm_convFun_le Λ w hL1 hC hΛ ζ s s.2

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal ContDiff in
/-- Let `Λ τ : Z →L[ℝ] XT` be continuous linear maps of real normed spaces such that `τ ↦ Λ τ ζ` is
continuous on `(0, ∞)` for every `ζ` and `‖Λ τ‖ ≤ K * τ ^ (-(3 / 4))` for `0 < τ ≤ 1`, with
`0 ≤ K`. If `x : ℝ → Z` is continuous, `0 ≤ e` and `u ≤ 1 - e`, then `σ ↦ Λ (1 - σ - e) (x σ)`
is continuous on `(0, u)`. Near each point of `(0, u)` the norms `‖Λ (1 - σ - e)‖` are bounded. -/
theorem continuousOn_apply_shift {Z : Type} {XT : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup XT] [NormedSpace ℝ XT] (Λ : ℝ → Z →L[ℝ] XT)
    (hc : ∀ ζ, ContinuousOn (fun τ => Λ τ ζ) (Ioi 0)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ τ, 0 < τ → τ ≤ 1 → ‖Λ τ‖ ≤ K * τ ^ (-(3 / 4 : ℝ))) {x : ℝ → Z} (hx : Continuous x)
    {u e : ℝ} (he : 0 ≤ e) (hue : u ≤ 1 - e) :
    ContinuousOn (fun σ => Λ (1 - σ - e) (x σ)) (Ioo 0 u) := by
  intro σ₀ h₀
  have ht0 : 0 < 1 - σ₀ - e := by linarith [h₀.2]
  have hτ : Continuous (fun σ : ℝ => 1 - σ - e) := by fun_prop
  have hB : ∀ᶠ σ in 𝓝[Ioo 0 u] σ₀, ‖Λ (1 - σ - e)‖ ≤ K * ((1 - σ₀ - e) / 2) ^ (-(3 / 4 : ℝ)) := by
    have h2 : ∀ᶠ σ in 𝓝[Ioo 0 u] σ₀, σ < σ₀ + (1 - σ₀ - e) / 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
    filter_upwards [h2, self_mem_nhdsWithin] with σ hσ hσ'
    refine (hb _ (by linarith) (by linarith [hσ'.1])).trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  exact tendsto_apply_of_continuousOn_of_norm_le Λ hc ht0 ((hτ.tendsto σ₀).mono_left nhdsWithin_le_nhds)
    ((hx.tendsto σ₀).mono_left nhdsWithin_le_nhds) hB

end Breakdown

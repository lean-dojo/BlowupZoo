/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ResolvedEnergySt
public import NavierStokes.Unforced.FracCell.ModeGradSquare
public import Mathlib
import PDE.Analysis.MeasureTheory.Integral
import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# Combinations of gradient and second derivative modes are square integrable on a cell

We apply the resolved energy estimate to linear combinations of gradient modes, such as the
components of the curl, and of second derivative modes. By
`Breakdown.CellCert.CellAnalysis.modeSquareIntegrable`, for a cell box and a field of second order
they are measurable on the rectangle, with `lineWeight ‖comboGrad κ m n G‖²` and
`r ‖comboThird κ m n H c‖²` integrable. `NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.SharpEnergyModeSum` use it.

## Motivation

The resolved energy estimate is applied to linear combinations of the entries of a gradient
mode, for example the components of the curl, and to the same combinations of the modes of
the second derivative. It needs them measurable and square integrable on the rectangle of the
cell. This module proves it (`ModeSquareIntegrableStatement`). It serves the analogue with
fractional dissipation (question `unforced`), and the cell layer of the unforced chain
reaches it too.

## The idea

For the gradient modes the facts are those of
`NavierStokes.Unforced.FracCell.ModeGradSquare`. The modes of the second derivative are
treated in the same way, with the kernel `thirdKernel` and the weight `r`: by the Cauchy
inequality in the angle and the change to cylindrical coordinates,
`∫ r ‖modeThird‖²` is at most a constant times the integral over `ℝ³` of the squared norm of
`H`, and `‖H‖² ≤ 9 Σ ‖H e_i e_j‖²`. A finite combination with coefficients `κ` is controlled
by `‖Σ κ f‖² ≤ (Σ ‖κ‖²)(Σ ‖f‖²)`.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.modeSquareIntegrable`: `ModeSquareIntegrableStatement`
  holds: for a cell box, a field of second order, `n` and coefficients `κ`, the function
  `comboGrad κ m n G` is measurable on the rectangle with `lineWeight ‖comboGrad‖²` integrable,
  and for each `c` the function `comboThird κ m n H c` is measurable with `r ‖comboThird‖²`
  integrable.
* **general lemma** `Breakdown.CellCert.CellAnalysis.ModeSquareIntegrable.Internal.th_meas`,
  `Breakdown.CellCert.CellAnalysis.ModeSquareIntegrable.Internal.th_sq`: `modeThird m n H a b c`
  is measurable on the rectangle, and `r ‖modeThird m n H a b c‖²` is integrable there when the
  entries of `H` are square integrable.
* **general lemma** `Breakdown.CellCert.CellAnalysis.ModeSquareIntegrable.Internal.combo_sq`,
  `Breakdown.CellCert.CellAnalysis.ModeSquareIntegrable.Internal.combo_pt`: measurability and
  weighted square integrability pass to a combination of nine functions; the pointwise bound.
* **general lemma** `Breakdown.CellCert.CellAnalysis.ModeSquareIntegrable.Internal.bil_norm_sq_le`:
  `‖T‖² ≤ 9 Σ_{i,j} ‖T e_i e_j‖²` for a bilinear map `T` on `ℝ³`.
* **definition** `Breakdown.CellCert.CellAnalysis.ModeSquareIntegrable.Internal.thirdKernel`: the
  phase times a frame component of a bilinear map;
  `Breakdown.CellCert.CellAnalysis.ModeSquareIntegrable.Internal.modeThird_eq` writes
  `modeThird` as its integral over `(-π, π)`.

There are 7 further lemmas: continuity, bounds and periodicity of the frame components.

## Relations

`Breakdown.CellCert.CellAnalysis.ModeSquareIntegrableStatement` is defined in
`NavierStokes.Unforced.FracCell.ResolvedEnergySt`. The proof uses the lemmas of
`NavierStokes.Unforced.FracCell.ModeGradSquare`. The module is imported by modules of
`FracCell` and `CertCell`; `modeSquareIntegrable` is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and by
the modules `SharpEnergy*`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.ModeSquareIntegrable.Internal

open SteadyCert Assembly
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal
open Breakdown.CellCert.CellAnalysis.ModeGradSquare.Internal

theorem combo_pt (κ : Fin 3 → Fin 3 → ℂ) (f : Fin 3 → Fin 3 → ℂ) :
    ‖∑ a : Fin 3, ∑ b : Fin 3, κ a b * f a b‖ ^ 2 ≤
      (∑ a : Fin 3, ∑ b : Fin 3, ‖κ a b‖ ^ 2) * ∑ a : Fin 3, ∑ b : Fin 3, ‖f a b‖ ^ 2 := by
  have h1 : ‖∑ a : Fin 3, ∑ b : Fin 3, κ a b * f a b‖ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖κ a b‖ * ‖f a b‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_)
    exact le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3, ‖κ a b‖ * ‖f a b‖) ^ 2 ≤
      (∑ a : Fin 3, ∑ b : Fin 3, ‖κ a b‖ ^ 2) * ∑ a : Fin 3, ∑ b : Fin 3, ‖f a b‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun a b => ‖κ a b‖ * ‖f a b‖),
      ← Fintype.sum_prod_type' (fun a b => ‖κ a b‖ ^ 2), ← Fintype.sum_prod_type' (fun a b => ‖f a b‖ ^ 2)]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

theorem combo_sq (K : CellBox) (w : ℝ × ℝ → ℝ) (hwm : AEStronglyMeasurable w (volume.restrict K.rect))
    (hw0 : ∀ p ∈ K.rect, 0 ≤ w p) (f : Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (hm : ∀ a b, AEStronglyMeasurable (f a b) (volume.restrict K.rect))
    (hi : ∀ a b, IntegrableOn (fun p => w p * ‖f a b p‖ ^ 2) K.rect) (κ : Fin 3 → Fin 3 → ℂ) :
    AEStronglyMeasurable (fun p => ∑ a : Fin 3, ∑ b : Fin 3, κ a b * f a b p) (volume.restrict K.rect) ∧
      IntegrableOn (fun p => w p * ‖∑ a : Fin 3, ∑ b : Fin 3, κ a b * f a b p‖ ^ 2) K.rect := by
  have hcm : AEStronglyMeasurable (fun p => ∑ a : Fin 3, ∑ b : Fin 3, κ a b * f a b p)
      (volume.restrict K.rect) :=
    Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun b _ => (hm a b).const_mul _
  refine ⟨hcm, ?_⟩
  set Kc : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ‖κ a b‖ ^ 2 with hKc
  have hD : IntegrableOn (fun p => Kc * ∑ a : Fin 3, ∑ b : Fin 3, w p * ‖f a b p‖ ^ 2) K.rect :=
    (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b).const_mul _
  refine hD.mono' (hwm.mul (hcm.norm.pow 2)) ?_
  refine (ae_restrict_iff' (rect_meas K)).2 (Filter.Eventually.of_forall fun p hp => ?_)
  have h0 := hw0 p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (by positivity))]
  calc w p * ‖∑ a : Fin 3, ∑ b : Fin 3, κ a b * f a b p‖ ^ 2
      ≤ w p * (Kc * ∑ a : Fin 3, ∑ b : Fin 3, ‖f a b p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (combo_pt κ (fun a b => f a b p)) h0
    _ = Kc * ∑ a : Fin 3, ∑ b : Fin 3, w p * ‖f a b p‖ ^ 2 := by
        simp only [Finset.mul_sum]; ring_nf

/-- `‖T‖² ≤ 9 Σ_{i,j} ‖T e_i e_j‖²` for a bilinear map `T` on `ℝ³`. -/
theorem bil_norm_sq_le (T : Space →L[ℝ] Space →L[ℝ] Space) :
    ‖T‖ ^ 2 ≤ 9 * ∑ i : Fin 3, ∑ j : Fin 3, ‖T (unitVector i) (unitVector j)‖ ^ 2 := by
  have h1 : ‖T‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖T (unitVector i) (unitVector j)‖ :=
    (opNorm_le_sum T).trans (Finset.sum_le_sum fun i _ => opNorm_le_sum (T (unitVector i)))
  have h2 : (∑ i : Fin 3, ∑ j : Fin 3, ‖T (unitVector i) (unitVector j)‖) ^ 2 ≤
      9 * ∑ i : Fin 3, ∑ j : Fin 3, ‖T (unitVector i) (unitVector j)‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun i j => ‖T (unitVector i) (unitVector j)‖),
      ← Fintype.sum_prod_type' (fun i j => ‖T (unitVector i) (unitVector j)‖ ^ 2)]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
      (f := fun x => ‖T (unitVector x.1) (unitVector x.2)‖)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
    norm_num at h
    exact h
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- The phase `exp(-i (azimuth m n) θ)` times the frame component `frameThird θ T a b c` of a
bilinear map `T`. `Breakdown.CellCert.CellAnalysis.ModeSquareIntegrable.Internal.modeThird_eq`
writes `modeThird` as `1/(2π)` times its integral over `θ` in `(-π, π)`. -/
def thirdKernel (m : ℕ) (n : ℤ) (a b c : Fin 3) (θ : ℝ) (T : Space →L[ℝ] Space →L[ℝ] Space) : ℂ :=
  Complex.exp (-((azimuth m n * θ : ℝ) : ℂ) * Complex.I) * (frameThird θ T a b c : ℂ)

theorem thirdKernel_cont (m : ℕ) (n : ℤ) (a b c : Fin 3) :
    Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) => thirdKernel m n a b c q.1 q.2) :=
  (phase_cont m n).mul (Complex.continuous_ofReal.comp (frameThird_cont a b c))

theorem thirdKernel_bound (m : ℕ) (n : ℤ) (a b c : Fin 3) (θ : ℝ) (T : Space →L[ℝ] Space →L[ℝ] Space) :
    ‖thirdKernel m n a b c θ T‖ ≤ ‖T‖ := by
  rw [thirdKernel, norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact frameThird_bound θ T a b c

theorem modeThird_eq (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b c : Fin 3)
    (p : ℝ × ℝ) :
    modeThird m n H a b c p =
      (1 / (2 * π) : ℂ) * ∫ θ in Ioo (-π) π, thirdKernel m n a b c θ (H (cylPoint p.1 θ p.2)) := by
  unfold modeThird
  rw [integral_eq_integral_Ioo_of_periodic]
  · rfl
  · intro θ
    simp only [phase_per, cylPoint_add_two_pi, frameThird_per]

theorem th_meas (K : CellBox) (hK : IsCellBox K) (m : ℕ) (n : ℤ)
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hH : AEStronglyMeasurable H volume) (a b c : Fin 3) :
    AEStronglyMeasurable (modeThird m n H a b c) (volume.restrict K.rect) := by
  have hF := kmeas hH (thirdKernel m n a b c) (thirdKernel_cont m n a b c)
  have e : modeThird m n H a b c = fun p =>
      (1 / (2 * π) : ℂ) * ∫ θ in Ioo (-π) π, thirdKernel m n a b c θ (H (cylPoint p.1 θ p.2)) :=
    funext fun p => modeThird_eq m n H a b c p
  rw [e]
  exact (hF.mono_measure (rect_le K hK)).const_mul _

theorem th_sq (K : CellBox) (hK : IsCellBox K) (m : ℕ) (n : ℤ)
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hH1 : AEStronglyMeasurable H volume)
    (hH2 : Integrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3, ‖H y (unitVector i) (unitVector j)‖ ^ 2))
    (a b c : Fin 3) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖modeThird m n H a b c p‖ ^ 2) K.rect := by
  have h2 : MemLp H 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hH1).2 ((hH2.const_mul 9).mono'
      ((hH1.norm.aemeasurable.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact bil_norm_sq_le (H y)
  refine ⟨(continuous_fst.aestronglyMeasurable).mul ((th_meas K hK m n hH1 a b c).norm.pow 2), ?_⟩
  set g : Space → ENNReal := fun y => ‖H y‖ₑ ^ 2 with hg_def
  set c0 : ENNReal := ‖(1 / (2 * π) : ℂ)‖ₑ ^ 2 * ENNReal.ofReal (2 * π) with hc0
  have hc0t : c0 ≠ ⊤ := by
    rw [hc0]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) ENNReal.ofReal_ne_top
  have hpt : ∀ p ∈ K.rect, ‖p.1 * ‖modeThird m n H a b c p‖ ^ 2‖ₑ ≤
      c0 * (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := by
    intro p hp
    have hw0 : 0 ≤ p.1 := le_trans hK.r_order.1 hp.1.1
    have hw' : ‖p.1‖ₑ ≤ ENNReal.ofReal p.1 := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hw0]
    have hk : ∫⁻ θ in Ioo (-π) π, ‖thirdKernel m n a b c θ (H (cylPoint p.1 θ p.2))‖ₑ ^ 2 ≤
        ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
      refine lintegral_mono fun θ => pow_le_pow_left₀ (by positivity) ?_ 2
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (thirdKernel_bound m n a b c θ _)
    have hm : ‖modeThird m n H a b c p‖ₑ ^ 2 ≤ c0 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
      rw [modeThird_eq, eNorm_mul, mul_pow, hc0, mul_assoc]
      exact mul_le_mul' le_rfl ((sq_enorm_integral_le_mul_lintegral_sq _).trans (mul_le_mul' le_rfl hk))
    rw [eNorm_mul, eNorm_pow, eNorm_norm]
    calc ‖p.1‖ₑ * ‖modeThird m n H a b c p‖ₑ ^ 2
        ≤ ENNReal.ofReal p.1 * (c0 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := mul_le_mul' hw' hm
      _ = c0 * (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := by ring
  have hgm : AEMeasurable g volume := hH1.eNorm.pow_const 2
  have hfin : ∫⁻ y, g y < ⊤ := by
    have hi := ((memLp_two_iff_integrable_sq_norm hH1).1 h2).2
    unfold HasFiniteIntegral at hi
    simpa only [eNorm_pow, eNorm_norm, hg_def] using hi
  have hint : ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal p.1 *
      ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) = ∫⁻ y, g y := by
    rw [← key g, muU_def, lintegral_prod]
    · congr 1; funext p
      dsimp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    · exact (ENNReal.measurable_ofReal.comp measurable_fst.fst).aemeasurable.mul
        (hgm.comp_quasiMeasurePreserving (muU_def ▸ qmp))
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (b := c0 * ∫⁻ y, g y) ?_ (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hc0t) hfin)
  calc ∫⁻ p in K.rect, ‖p.1 * ‖modeThird m n H a b c p‖ ^ 2‖ₑ
      ≤ ∫⁻ p in K.rect, c0 * (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) :=
        setLIntegral_mono' (rect_meas K) hpt
    _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), c0 *
          (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := lintegral_mono' (rect_le K hK) le_rfl
    _ = c0 * ∫⁻ y, g y := by rw [lintegral_const_mul' _ _ hc0t, hint]

end Breakdown.CellCert.CellAnalysis.ModeSquareIntegrable.Internal

namespace Breakdown.CellCert.CellAnalysis

open ModeSquareIntegrable.Internal ModeGradSquare.Internal LowEntry.Internal in
theorem modeSquareIntegrable : ModeSquareIntegrableStatement := by
  intro K hK m v G H hs n κ
  have hg := combo_sq K (fun p => K.lineWeight p.1)
    (((lineWeight_cont K).comp continuous_fst).aestronglyMeasurable)
    (fun p hp => by
      have h1 : K.r₁ ≤ p.1 := hp.1.1
      unfold CellBox.lineWeight
      split_ifs
      · linarith [hK.r_order.1]
      · exact zero_le_one)
    (gradMode m n G) (fun a b => gm_meas K hK m n hs.measurable_gradient a b)
    (fun a b => gm_sq K hK m n hs.measurable_gradient hs.gradient_two a b) κ
  refine ⟨hg.1, hg.2, fun c => ?_⟩
  exact combo_sq K (fun p => p.1) continuous_fst.aestronglyMeasurable
    (fun p hp => le_trans hK.r_order.1 hp.1.1)
    (fun a b => modeThird m n H a b c) (fun a b => th_meas K hK m n hs.measurable_second a b c)
    (fun a b => th_sq K hK m n hs.measurable_second hs.second_two a b c) κ

end Breakdown.CellCert.CellAnalysis

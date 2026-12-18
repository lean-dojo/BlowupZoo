/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod

public import BoussinesqBlowup.Layer.TimeRates.Core.RecipeRows

/-!
# The calculus of node rows

`NodeTimeRows J g jm mt A` says that `g` is jointly smooth near the node and that the `j'`-th time
derivative of every space derivative of order `m ≤ mt` of `g` at the origin is at most `A j' m t`.
The node rows are closed under sums, products (`nodeRows_mul`, with the convolution `nodeConv`),
inverses (`nodeRows_inv`), space derivatives (`nodeRows_pd`) and polynomial families
(`nodeRows_poly`), and `rowG_conv` and `nodeConv_shp` keep the growth `rowG` stable under the
Leibniz convolution. `nodeJet_transport` differentiates in time a jet at the node of a function
carried by the linear flow. The time rows of the site amplitudes (`timeRows_siteAmps`) and of the
inhomogeneous linear equations behind them (`ode_timeRows_inhom`) come first.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time rows of the site data of a layer. After the ramp, with time data of the background of order
`i` with rate `L` and rate bounds `bbar L ^ a` on the amplitude generator, the wave vector `ξ`, the
first column of `R̂(t, t_in)`, and the amplitudes `Θ` and `Ω` are smooth, and their `j'`-th time
derivatives are at most `rowG c j'` times `L ^ j'` or `(L + bbar σ) ^ j'` times their own size, for
`j' ≤ i + 1`. -/
theorem timeRows_siteAmps (Pr : Profiles) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (β Cg : ℝ), ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      (ContDiffOn ℝ ∞ (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ)) ∧
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          rowG c j' * L ^ j' * ‖R.xi p.N t‖ ∧
        ‖iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ) t‖ ≤
          rowG c j' * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t B.tIn (e 0)‖ ∧
        |iteratedDerivWithin j' (fun s ↦ R.Theta (ramp Pr B Nprev) p.thetaSeed s) (Icc t₁ B.τ) t| ≤
          rowG c j' * (L + bbar * B.sigma κ) ^ j' * (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed) ∧
        |iteratedDerivWithin j' (fun s ↦ R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s)
            (Icc t₁ B.τ) t| ≤
          rowG c j' * (L + bbar * B.sigma κ) ^ j' *
            (B.nu κ p.N * (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed)) := by
  obtain ⟨𝓛, h𝓛, h𝓛n⟩ := timeRows_xi_aux_adj
  refine ⟨9, by norm_num, fun β Cg ↦ ⟨0, ?_⟩⟩
  intro p _ _ κ B R K Nprev hG hS _ i L hBT t₁ bbar ht₁ ht₁τ hB
  have ht₁mem : t₁ ∈ Icc t₁ B.τ := ⟨le_rfl, ht₁τ.le⟩
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hU := uniqueDiffOn_Icc ht₁τ
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hUera := uniqueDiffOn_Icc hS.wf.tIn_lt
  have hM : 1 ≤ p.M := by
    change 1 ≤ Nat.ceil (1 / p.β ^ 2)
    exact Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by have := p.β_pos; positivity)))
  set A : ℝ → (R2 →L[ℝ] R2) := fun s ↦ -(𝓛 (B.D s)) with hAdef
  have hξode : ∀ s ∈ Icc t₁ B.τ,
      HasDerivWithinAt (fun s ↦ R.xiN s) (A s (R.xiN s)) (Icc t₁ B.τ) s := by
    intro s hs
    have h := (hasDerivWithinAt_xiN B hS.wf p.M hM R.Xt R.phase s (hera hs)).mono hera
    have hval : -(ContinuousLinearMap.adjoint (B.D s) (xiN R.Xt s)) = A s (R.xiN s) := by
      rw [hAdef]; simp only [neg_apply, h𝓛]; rfl
    rw [← hval]; exact h
  have hAC : ContDiffOn ℝ ∞ A (Icc t₁ B.τ) :=
    (𝓛.contDiff.comp_contDiffOn (hBT.smoothD.mono hera)).neg
  have hαA : ∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a A (Icc t₁ B.τ) s‖ ≤
      2 * L ^ (a + 1) := by
    intro a ha s hs
    have hDs : ContDiffOn ℝ ∞ (fun s ↦ B.D s) (Icc t₁ B.τ) := hBT.smoothD.mono hera
    have h1 : iteratedDerivWithin a A (Icc t₁ B.τ) s =
        -(𝓛 (iteratedDerivWithin a (fun s ↦ B.D s) (Icc t₁ B.τ) s)) := by
      rw [hAdef, show (fun s ↦ -(𝓛 (B.D s))) = -(fun s ↦ 𝓛 (B.D s)) from rfl,
          iteratedDerivWithin_neg]
      congr 1
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        show (fun s ↦ 𝓛 (B.D s)) = 𝓛 ∘ (fun s ↦ B.D s) from rfl,
        ContinuousLinearMap.iteratedFDerivWithin_comp_left 𝓛
          ((hDs s hs).of_le (hle a)) hU hs le_rfl]
      rfl
    rw [h1, norm_neg]
    refine (𝓛.le_opNorm _).trans ?_
    have h2 := hBT.dtD a ha s (hera hs)
    have h3 : ‖iteratedDerivWithin a (fun s ↦ B.D s) (Icc t₁ B.τ) s‖ ≤ L ^ (a + 1) := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_subset hera hU hUera (hBT.smoothD.of_le (hle a)) hs,
        ← iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact h2
    exact mul_le_mul h𝓛n h3 (norm_nonneg _) (by norm_num)
  obtain ⟨hξC, hξrows⟩ := ode_timeRows ht₁τ (fun s ↦ R.xiN s) A hAC hξode i
      (fun a ↦ 2 * L ^ (a + 1))
    (fun a ↦ by positivity) hαA
  obtain ⟨Pp, hPp⟩ := timeRows_props_aux_perpL
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hS.wf.tIn_lt.le⟩
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ht₁mem
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set gen : ℝ → (R2 →L[ℝ] R2) := fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s) with hgen
  set Ag : ℝ → (R2 →L[ℝ] R2) := fun s ↦ B.sigma κ • gen s with hAg
  have hyode : ∀ s ∈ Icc t₁ B.τ, HasDerivWithinAt (fun s ↦ R.Rhat s B.tIn (e 0))
      (Ag s (R.Rhat s B.tIn (e 0))) (Icc t₁ B.τ) s := by
    intro s hs
    have h := ((R.prop.eqn B.tIn htIn s (hera hs)).mono hera).clm_apply
      (hasDerivWithinAt_const s (Icc t₁ B.τ) (e 0 : R2))
    simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero] at h
    exact h
  have hξne : ∀ s ∈ Icc t₁ B.τ, R.xiN s ≠ 0 := fun s hs ↦ by
    have h := (hS.phaseHX s (hera hs)).grad_lower
    rw [gradSize_X_zero] at h
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h)
  have haC : ContDiffOn ℝ ∞ (fun s ↦ aCoef B R.Xt s) (Icc t₁ B.τ) := by
    have hp : ContDiffOn ℝ ∞ (fun s ↦ perp (xiN R.Xt s)) (Icc t₁ B.τ) := by
      have : (fun s ↦ perp (xiN R.Xt s)) = fun s ↦ Pp (xiN R.Xt s) := funext fun s ↦ (hPp _).symm
      rw [this]; exact Pp.contDiff.comp_contDiffOn hξC
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (xiN R.Xt s)) (B.G s)) (Icc t₁ B.τ) :=
      hp.inner ℝ (hBT.smoothG.mono hera)
    have h2 : ContDiffOn ℝ ∞ (fun s ↦ ‖xiN R.Xt s‖ ^ 2 * B.Aflat) (Icc t₁ B.τ) :=
      (hξC.norm_sq ℝ).mul contDiffOn_const
    unfold aCoef
    exact h1.neg.div h2 fun s hs ↦ mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 (hξne s hs)))
      (by linarith [hG.Aflat.1])
  have hbC : ContDiffOn ℝ ∞ (fun s ↦ bCoef R.Xt s) (Icc t₁ B.τ) := by
    unfold bCoef
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp_contDiffOn hξC
  have hgenC : ContDiffOn ℝ ∞ gen (Icc t₁ B.τ) := by
    rw [hgen]; unfold ampGen
    exact (contDiffOn_const.smulRight (haC.smul contDiffOn_const)).add
      (contDiffOn_const.smulRight (hbC.smul contDiffOn_const))
  have hAgC : ContDiffOn ℝ ∞ Ag (Icc t₁ B.τ) := hgenC.const_smul (B.sigma κ)
  have hαAg : ∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a Ag (Icc t₁ B.τ) s‖ ≤
      B.sigma κ * bbar * L ^ a := by
    intro a ha s hs
    rw [hAg, iteratedDerivWithin_fun_const_smul hs hU (B.sigma κ) ((hgenC s hs).of_le (hle a)),
        norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB a ha s hs) hσ
  obtain ⟨hyC, hyrows⟩ := ode_timeRows ht₁τ (fun s ↦ R.Rhat s B.tIn (e 0)) Ag hAgC hyode i
    (fun a ↦ B.sigma κ * bbar * L ^ a) (fun a ↦ by positivity) hαAg
  refine ⟨⟨?_, hyC⟩, ?_⟩
  · have hxi_fun' : (fun s ↦ R.xi p.N s) = fun s ↦ p.N • R.xiN s := rfl
    rw [hxi_fun']; exact hξC.const_smul p.N
  intro j' hj' t ht
  have hξgeo := odeBound_geometric (fun a ↦ 2 * L ^ (a + 1)) ‖R.xiN t‖ 2 L (norm_nonneg _)
      (by norm_num) hL1
    (fun a ↦ ⟨by positivity, le_of_eq rfl⟩) j'
  have hξ1 : ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
      ‖R.xiN t‖ * (j'.factorial : ℝ) * (9 * L) ^ j' := by
    refine ((hξrows j' hj' t ht).trans hξgeo).trans (le_of_eq ?_)
    norm_num
  have hNpos : 0 < p.N := Real.exp_pos _
  have hxi_fun : (fun s ↦ R.xi p.N s) = fun s ↦ p.N • R.xiN s := rfl
  have hfact := timeRows_props_aux_fact j'
  have hξfin : ‖iteratedDerivWithin j' (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
      rowG 9 j' * L ^ j' * ‖R.xi p.N t‖ := by
    rw [hxi_fun, iteratedDerivWithin_fun_const_smul ht hU p.N ((hξC t ht).of_le (hle j')),
        norm_smul,
      show R.xi p.N t = p.N • R.xiN t from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    calc p.N * ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖
        ≤ p.N * (‖R.xiN t‖ * (j'.factorial : ℝ) * (9 * L) ^ j') := by gcongr
      _ = ((j'.factorial : ℝ) * 9 ^ j') * L ^ j' * (p.N * ‖R.xiN t‖) := by rw [mul_pow]; ring
      _ ≤ rowG 9 j' * L ^ j' * (p.N * ‖R.xiN t‖) := by gcongr
  have hygeo := odeBound_geometric (fun a ↦ B.sigma κ * bbar * L ^ a) ‖R.Rhat t B.tIn (e 0)‖
      (B.sigma κ * bbar / L) L
    (norm_nonneg _) (by positivity) hL1 (fun a ↦
      ⟨by positivity, le_of_eq (by rw [pow_succ]; field_simp)⟩) j'
  have hfact2 : (j'.factorial : ℝ) * 3 ^ j' ≤ rowG 9 j' :=
    le_trans (by gcongr; norm_num) (timeRows_props_aux_fact j')
  have hy : ‖iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ) t‖ ≤
      rowG 9 j' * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t B.tIn (e 0)‖ := by
    refine ((hyrows j' hj' t ht).trans hygeo).trans ?_
    have hrate : 3 * (B.sigma κ * bbar / L + 1) * L = 3 * (L + bbar * B.sigma κ) := by
      field_simp; ring
    rw [hrate, mul_pow]
    calc ‖R.Rhat t B.tIn (e 0)‖ * (j'.factorial : ℝ) * (3 ^ j' * (L + bbar * B.sigma κ) ^ j')
        = ((j'.factorial : ℝ) * 3 ^ j') * (L + bbar * B.sigma κ) ^ j' *
          ‖R.Rhat t B.tIn (e 0)‖ := by ring
      _ ≤ rowG 9 j' * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t B.tIn (e 0)‖ := by gcongr
  have hramp : ∀ s ∈ Icc t₁ B.τ, ramp Pr B Nprev s = 1 :=
    fun s hs ↦ (ramp_flat Pr B Nprev hNp s).2 (ht₁.trans hs.1)
  have hcomp : ∀ (q : Fin 2),
      |iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0) q) (Icc t₁ B.τ) t| ≤
      rowG 9 j' * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t B.tIn (e 0)‖ := by
    intro q
    have h := timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) q)
        ((hyC t ht).of_le (hle j')) hU ht
    have h' : iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0) q) (Icc t₁ B.τ) t =
        (iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ) t) q := h
    rw [h']
    exact (abs_apply_le_norm _ q).trans hy
  have hTheta : Set.EqOn (fun s ↦ R.Theta (ramp Pr B Nprev) p.thetaSeed s) (fun s ↦
      p.thetaSeed * R.Rhat s B.tIn (e 0) 0)
      (Icc t₁ B.τ) := fun s hs ↦ by
    change ramp Pr B Nprev s * p.thetaSeed * R.growth s =
        _; rw [hramp s hs]; unfold RecipeKin.growth; ring
  have hOmega : Set.EqOn (fun s ↦ R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s)
      (fun s ↦ (B.nu κ p.N * p.thetaSeed) * R.Rhat s B.tIn (e 0) 1) (Icc t₁ B.τ) := fun s hs ↦ by
    change B.nu κ p.N * (ramp Pr B Nprev s * p.thetaSeed * R.whatD s) =
        _; rw [hramp s hs]; unfold RecipeKin.whatD; ring
  have hseed : 0 ≤ p.thetaSeed := by
    unfold LayerParams.thetaSeed; exact (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hν : 0 ≤ B.nu κ p.N := by
    unfold Background.nu; exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hq : ∀ (q : Fin 2), ContDiffWithinAt ℝ j' (fun s ↦ R.Rhat s B.tIn (e 0) q) (Icc t₁ B.τ) t :=
    fun q ↦ by
    have h : ContDiffWithinAt ℝ j' (fun s ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) q) (R.Rhat s B.tIn (e 0))) (Icc t₁ B.τ) t :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) q).contDiff.comp_contDiffOn hyC) t ht).of_le
        (hle j')
    exact h
  refine ⟨hξfin, hy, ?_, ?_⟩
  · rw [iteratedDerivWithin_congr hTheta ht,
        iteratedDerivWithin_const_mul ht hU p.thetaSeed (hq 0), abs_mul,
      abs_of_nonneg hseed]
    calc p.thetaSeed * |iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0) 0) (Icc t₁ B.τ) t|
        ≤ p.thetaSeed * (rowG 9 j' * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t B.tIn (e 0)‖) := by
          gcongr; exact hcomp 0
      _ = rowG 9 j' * (L + bbar * B.sigma κ) ^ j' *
          (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed) := by ring
  · rw [iteratedDerivWithin_congr hOmega ht,
        iteratedDerivWithin_const_mul ht hU (B.nu κ p.N * p.thetaSeed) (hq 1), abs_mul,
      abs_of_nonneg (mul_nonneg hν hseed)]
    calc B.nu κ p.N * p.thetaSeed * |iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0) 1)
          (Icc t₁ B.τ) t|
        ≤ B.nu κ p.N * p.thetaSeed *
          (rowG 9 j' * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t B.tIn (e 0)‖) := by
          gcongr; exact hcomp 1
      _ = rowG 9 j' * (L + bbar * B.sigma κ) ^ j' *
          (B.nu κ p.N * (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed)) := by ring

/-- Bounds on the time derivatives of a solution of `y' = A y + h`, given bounds `α` on the
derivatives of `A`, `η` on those of `h` and `M` on `y`, by the Leibniz recursion. -/
@[expose] def odeBoundInhom (α η : ℕ → ℝ) (M : ℝ) : ℕ → ℝ
  | 0 => M
  | n + 1 =>
      (∑ a : Fin (n + 1), (n.choose a.val : ℝ) * α a.val * odeBoundInhom α η M (n - a.val)) + η n
  decreasing_by omega

/-- The recursion of `odeBoundInhom` written as a sum over `range (n + 1)`. -/
theorem ode_timeRows_inhom_aux_succ (α η : ℕ → ℝ) (M : ℝ) (n : ℕ) :
    odeBoundInhom α η M (n + 1) =
      (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * α a * odeBoundInhom α η M (n - a)) + η n := by
  rw [odeBoundInhom, Finset.sum_range (fun a ↦
      (n.choose a : ℝ) * α a * odeBoundInhom α η M (n - a))]

/-- `odeBoundInhom` is nonnegative for nonnegative data. -/
private theorem ode_timeRows_inhom_aux_nonneg (α η : ℕ → ℝ) (M : ℝ) (hα : ∀ i, 0 ≤ α i)
    (hη : ∀ i, 0 ≤ η i) (hM : 0 ≤ M) :
    ∀ n, 0 ≤ odeBoundInhom α η M n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa [odeBoundInhom] using hM
    · rw [ode_timeRows_inhom_aux_succ]
      refine add_nonneg (Finset.sum_nonneg fun a _ ↦
          mul_nonneg (mul_nonneg (by positivity) (hα a)) (ih _ (by
        norm_num))) (hη n)

/-- Time derivatives of a solution of an inhomogeneous linear equation `y' = A(t) y + h(t)` on
`[a, b]`: `y` is smooth and `‖∂ₜ^i y(t)‖ ≤ odeBoundInhom α (η · t) ‖y t‖ i`. -/
theorem ode_timeRows_inhom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b)
    (y : ℝ → E) (A : ℝ → E →L[ℝ] E) (h : ℝ → E) (hA : ContDiffOn ℝ ∞ A (Icc a b))
    (hh : ContDiffOn ℝ ∞ h (Icc a b))
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (A t (y t) + h t) (Icc a b) t)
    (m : ℕ) (α : ℕ → ℝ) (η : ℕ → ℝ → ℝ)
    (hα : ∀ i ≤ m, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i A (Icc a b) t‖ ≤ α i)
    (hη : ∀ i ≤ m, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i h (Icc a b) t‖ ≤ η i t) :
    ContDiffOn ℝ ∞ y (Icc a b) ∧
      ∀ i ≤ m + 1, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i y (Icc a b) t‖ ≤
        odeBoundInhom α (fun n ↦ η n t) ‖y t‖ i := by
  have hU := uniqueDiffOn_Icc hab
  have hyC := ode_timeRows_inhom_aux_contDiffOn hab y A h hA hh hy
  refine ⟨hyC, ?_⟩
  have hderiv : ∀ t ∈ Icc a b, derivWithin y (Icc a b) t = A t (y t) + h t :=
    fun t ht ↦ (hy t ht).derivWithin (hU t ht)
  have hAy : ContDiffOn ℝ ∞ (fun s ↦ A s (y s)) (Icc a b) := hA.clm_apply hyC
  have hsucc : ∀ i, ∀ t ∈ Icc a b, iteratedDerivWithin (i + 1) y (Icc a b) t =
      iteratedDerivWithin i (fun s ↦ A s (y s)) (Icc a b) t +
        iteratedDerivWithin i h (Icc a b) t := by
    intro i t ht
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (fun s hs ↦ hderiv s hs) ht]
    have hn : (i : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    exact iteratedDerivWithin_add ht hU ((hAy.of_le hn) t ht) ((hh.of_le hn) t ht)
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi t ht
    rcases i with _ | n
    · simp [odeBoundInhom]
    · rw [hsucc n t ht, ode_timeRows_inhom_aux_succ]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hη n (by omega) t ht))
      have hn : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      have hLeib := norm_iteratedFDerivWithin_clm_apply (𝕜 := ℝ) (hA.of_le hn) (hyC.of_le hn) hU ht
          (n := n) le_rfl
      rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      refine hLeib.trans (Finset.sum_le_sum fun r hr ↦ ?_)
      have hr' : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
          norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      have h1 := hα r (by omega) t ht
      have h2 := ih (n - r) (by omega) (by omega) t ht
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _)
        (mul_nonneg (by positivity) ((norm_nonneg _).trans h1))

/-- `EuclideanSpace.single i 1` is the basis vector `e i`. -/
private theorem nodeJet_transport_aux_e (i : Fin 2) : EuclideanSpace.single i (1 : ℝ) = e i := rfl

/-- Chain rule for a partial derivative of `f ∘ L` with `L` linear:
`∂_b (f ∘ L)(x) = Σ_a (L e_b)_a ∂_a f(L x)`. -/
private theorem nodeJet_transport_aux_pd_comp (L : R2 →L[ℝ] R2) (f : R2 → ℝ) (x : R2)
    (hf : DifferentiableAt ℝ f (L x)) (b : Fin 2) :
    ∂[b] (fun y ↦ f (L y)) x = ∑ a : Fin 2, (L (e b)) a * ∂[a] f (L x) := by
  unfold PDE.partialDeriv
  simp only [nodeJet_transport_aux_e]
  have hcomp : fderiv ℝ (fun y ↦ f (L y)) x = (fderiv ℝ f (L x)).comp L := by
    rw [show (fun y ↦ f (L y)) = f ∘ L from rfl, fderiv_comp x hf L.differentiableAt, L.fderiv]
  rw [hcomp, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [eq_smul_e_add_smul_e (L (e b))]
  rw [map_add, map_smul, map_smul, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul]

/-- Iterated chain rule for `f ∘ L`: a derivative of order `|w|` is a sum over all words `c` of
products of entries of `L` times `∂^c f(L x)`. -/
theorem nodeJet_transport_aux_iter (L : R2 →L[ℝ] R2) {n : ℕ} (f : R2 → ℝ) (hf : ContDiff ℝ n f) :
    ∀ (w : List (Fin 2)), w.length ≤ n → ∀ x,
      iteratedPartialDeriv w (fun y ↦ f (L y)) x =
        ∑ c : Fin w.length → Fin 2,
          (∏ i, (L (e (w.get i))) (c i)) * iteratedPartialDeriv (List.ofFn c) f (L x)
  | [], _, x => by simp [iteratedPartialDeriv_word]
  | b :: w, hw, x => by
    have hw' : w.length ≤ n := by simp at hw; omega
    have ih := nodeJet_transport_aux_iter L f hf w hw'
    have hfun : iteratedPartialDeriv w (fun y ↦ f (L y)) =
        fun y ↦ ∑ c : Fin w.length → Fin 2,
          (∏ i, (L (e (w.get i))) (c i)) * iteratedPartialDeriv (List.ofFn c) f (L y) :=
      funext (ih)
    have hdc : ∀ c : Fin w.length → Fin 2,
        Differentiable ℝ (iteratedPartialDeriv (List.ofFn c) f) := fun c ↦
      (Analysis.cnorm_lt_top_aux2 hf (List.ofFn c) 1 (by simp at hw ⊢; omega)).differentiable
        (by norm_num)
    change ∂[b] (iteratedPartialDeriv w (fun y ↦ f (L y))) x = _
    rw [hfun]
    have hterm : ∀ c : Fin w.length → Fin 2, DifferentiableAt ℝ
        (fun y ↦ (∏ i, (L (e (w.get i))) (c i)) * iteratedPartialDeriv (List.ofFn c) f (L y)) x :=
          fun c ↦
      (((hdc c) (L x)).comp x L.differentiableAt).const_mul _
    unfold PDE.partialDeriv
    rw [fderiv_fun_sum (fun c _ ↦ hterm c), sum_apply]
    have hone : ∀ c : Fin w.length → Fin 2,
        fderiv ℝ (fun y ↦ (∏ i, (L (e (w.get i))) (c i)) * iteratedPartialDeriv
          (List.ofFn c) f (L y)) x (EuclideanSpace.single b (1 : ℝ)) =
          (∏ i, (L (e (w.get i))) (c i)) * ∑ a : Fin 2,
            (L (e b)) a * iteratedPartialDeriv (a :: List.ofFn c) f (L x) := by
      intro c
      have hd : DifferentiableAt ℝ (fun y ↦ iteratedPartialDeriv (List.ofFn c) f (L y)) x :=
        ((hdc c) (L x)).comp x L.differentiableAt
      rw [fderiv_const_mul hd, smul_apply, smul_eq_mul]
      congr 1
      have := nodeJet_transport_aux_pd_comp L (iteratedPartialDeriv (List.ofFn c) f) x
          ((hdc c) (L x)) b
      unfold PDE.partialDeriv at this
      rw [show (fun y ↦ iteratedPartialDeriv (List.ofFn c) f (L y)) =
          (fun y ↦ iteratedPartialDeriv (List.ofFn c) f (L y)) from rfl] at this
      rw [this]
      rfl
    rw [Finset.sum_congr rfl (fun c _ ↦ hone c)]
    have hsplit : ∀ F : (Fin (w.length + 1) → Fin 2) → ℝ,
        ∑ c' : Fin (w.length + 1) → Fin 2, F c' = ∑ a : Fin 2, ∑ c : Fin w.length → Fin 2,
          F (Fin.cons a c) := by
      intro F
      have h := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (w.length + 1) ↦ Fin 2)) (fun p ↦
          F (Fin.cons p.1 p.2)) F
        (fun p ↦ rfl)
      rw [← h, Fintype.sum_prod_type]
    change _ = ∑ c' : Fin (w.length + 1) → Fin 2,
      (∏ i : Fin (w.length + 1), (L (e ((b :: w).get i))) (c' i)) * iteratedPartialDeriv
        (List.ofFn c') f (L x)
    rw [hsplit, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.prod_univ_succ, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.get_cons_zero, List.get_cons_succ']
    ring

/-- `nodeJet_transport_aux_iter` for smooth `f` with the word length given as `n`. -/
private theorem nodeJet_transport_aux_iter' (L : R2 →L[ℝ] R2) (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (w : List (Fin 2)) (n : ℕ)
    (hn : w.length = n) (x : R2) :
    iteratedPartialDeriv w (fun y ↦ f (L y)) x =
      ∑ c : Fin n → Fin 2, (∏ i : Fin n, (L (e (w.get (Fin.cast hn.symm i)))) (c i)) *
        iteratedPartialDeriv (List.ofFn c) f (L x) := by
  subst hn
  have hf' : ContDiff ℝ (w.length : ℕ) f := hf.of_le (by norm_cast; exact le_top)
  simpa using nodeJet_transport_aux_iter L f hf' w le_rfl x

/-- The entries of the inverse flow `τ ↦ Φ(s, τ)` solve
`∂_τ Φ(s, τ)_{a b} = -Σ_d Φ(s, τ)_{a d} D(τ)_{d b}`. -/
private theorem nodeJet_transport_aux_entry (D : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hD : ContinuousOn D (Icc t0 t1))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator D (Icc t0 t1) Φ) (s : ℝ) (hs : s ∈ Icc t0 t1)
    (a b : Fin 2) : ∀ t ∈ Icc t0 t1,
    HasDerivWithinAt (fun τ ↦ (Φ s τ (e b)) a) (-(∑ d : Fin 2, (Φ s t (e d)) a * (D t (e b)) d))
      (Icc t0 t1) t := by
  intro t ht
  have h := linPropagator_deriv_snd D t0 t1 hD Φ hΦ s hs t ht
  have h1 : HasDerivWithinAt (fun τ ↦ Φ s τ (e b)) (-((Φ s t).comp (D t)) (e b)) (Icc t0 t1) t := by
    have := h.clm_apply (hasDerivWithinAt_const t (Icc t0 t1) (e b))
    simpa using this
  have h2 : HasDerivWithinAt (fun τ ↦ (Φ s τ (e b)) a) ((-((Φ s t).comp (D t)) (e b)) a)
      (Icc t0 t1) t := by
    have hproj :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a).hasFDerivAt.comp_hasDerivWithinAt t h1
    convert hproj using 1 <;> rfl
  convert h2 using 1
  have hexp : (Φ s t) (D t (e b)) = ((D t (e b)) 0) • (Φ s t) (e 0) +
      ((D t (e b)) 1) • (Φ s t) (e 1) := by
    conv_lhs => rw [eq_smul_e_add_smul_e (D t (e b))]
    rw [map_add, map_smul, map_smul]
  simp only [ContinuousLinearMap.comp_apply, PiLp.neg_apply, neg_inj, Fin.sum_univ_two, hexp,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Time derivative of a jet at the node of a function carried by the linear flow:
`∂ₜ ∂^w (g ∘ Φ(s, t))(0)` is minus the sum over the letters of `w` of `D(t)` applied to that letter,
a linear combination of jets of the same order. -/
theorem nodeJet_transport (D : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ) (hD : ContDiffOn ℝ ∞ D (Icc t0 t1))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator D (Icc t0 t1) Φ) (g : R2 → ℝ)
    (hg : ContDiff ℝ ∞ g)
    (s : ℝ) (hs : s ∈ Icc t0 t1) (w : List (Fin 2)) :
    ∀ t ∈ Icc t0 t1, HasDerivWithinAt (fun τ ↦ iteratedPartialDeriv w (fun x ↦ g (Φ s τ x)) 0)
      (-(∑ i : Fin w.length, ∑ c : Fin 2, (D t (e (w.get i))) c *
          iteratedPartialDeriv (w.set i c) (fun x ↦ g (Φ s t x)) 0)) (Icc t0 t1) t := by
  intro t ht
  have hL0 : ∀ τ, Φ s τ 0 = 0 := fun τ ↦ map_zero _
  have hgn : ContDiff ℝ (w.length : ℕ) g := hg.of_le (by norm_cast; exact le_top)
  have hrepr : ∀ τ, iteratedPartialDeriv w (fun x ↦ g (Φ s τ x)) 0 =
      ∑ c : Fin w.length → Fin 2, (∏ i : Fin w.length, (Φ s τ (e (w.get i))) (c i)) *
        iteratedPartialDeriv (List.ofFn c) g 0 := by
    intro τ
    have := nodeJet_transport_aux_iter (Φ s τ) g hgn w le_rfl 0
    rw [hL0 τ] at this
    exact this
  have hreprSet : ∀ (i : Fin w.length) (d : Fin 2),
      iteratedPartialDeriv (w.set i d) (fun x ↦ g (Φ s t x)) 0 =
      ∑ c : Fin w.length → Fin 2,
        (∏ j : Fin w.length, (Φ s t (e (if j = i then d else w.get j))) (c j)) *
        iteratedPartialDeriv (List.ofFn c) g 0 := by
    intro i d
    have hlen : (w.set i d).length = w.length := by rw [List.length_set]
    have hget : ∀ j : Fin w.length, (w.set i d).get (Fin.cast hlen.symm j) = if j =
        i then d else w.get j := by
      grind
    have := nodeJet_transport_aux_iter' (Φ s t) g hg (w.set i d) w.length hlen 0
    rw [hL0 t] at this
    rw [this]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.prod_congr rfl fun j _ ↦ by rw [hget j]]
  have hent := nodeJet_transport_aux_entry D t0 t1 (hD.continuousOn) Φ hΦ s hs
  have hprod : ∀ c : Fin w.length → Fin 2,
      HasDerivWithinAt (fun τ ↦ ∏ i : Fin w.length, (Φ s τ (e (w.get i))) (c i))
      (∑ i : Fin w.length, (∏ j ∈ Finset.univ.erase i, (Φ s t (e (w.get j))) (c j)) •
        (-(∑ d : Fin 2, (Φ s t (e d)) (c i) * (D t (e (w.get i))) d))) (Icc t0 t1) t := fun c ↦
    HasDerivWithinAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ hent (c i) (w.get i) t ht
  have hsum : HasDerivWithinAt (fun τ ↦ ∑ c : Fin w.length → Fin 2,
      (∏ i : Fin w.length, (Φ s τ (e (w.get i))) (c i)) * iteratedPartialDeriv (List.ofFn c) g 0)
      (∑ c : Fin w.length → Fin 2,
        (∑ i : Fin w.length, (∏ j ∈ Finset.univ.erase i, (Φ s t (e (w.get j))) (c j)) •
        (-(∑ d : Fin 2, (Φ s t (e d)) (c i) * (D t (e (w.get i))) d))) * iteratedPartialDeriv
          (List.ofFn c) g 0)
      (Icc t0 t1) t :=
    HasDerivWithinAt.fun_sum fun c _ ↦ (hprod c).mul_const _
  have hfun : (fun τ ↦ iteratedPartialDeriv w (fun x ↦ g (Φ s τ x)) 0) = fun τ ↦
      ∑ c : Fin w.length → Fin 2,
      (∏ i : Fin w.length, (Φ s τ (e (w.get i))) (c i)) * iteratedPartialDeriv (List.ofFn c) g 0 :=
        funext hrepr
  rw [hfun]
  convert hsum using 1
  simp_rw [hreprSet]
  have hsplitp : ∀ (c : Fin w.length → Fin 2) (i : Fin w.length) (d : Fin 2),
      (∏ j : Fin w.length, (Φ s t (e (if j = i then d else w.get j))) (c j)) =
        (Φ s t (e d)) (c i) * ∏ j ∈ Finset.univ.erase i, (Φ s t (e (w.get j))) (c j) := by
    intro c i d
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [ite_true]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  simp_rw [hsplitp]
  simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul, neg_mul, mul_neg, Finset.sum_neg_distrib]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Node rows of `g` on a time set `J`: `g` is jointly smooth on `J ×` some ball around the origin,
and `|∂ₜ^j' ∂^w g(t)(0)| ≤ A j' |w| t` for every word `w` of length at most `mt` and every
`j' ≤ jm`. -/
@[expose] def NodeTimeRows (J : Set ℝ) (g : ℝ → R2 → ℝ) (jm mt : ℕ) (A : ℕ → ℕ → ℝ → ℝ) : Prop :=
  (∃ ρ > 0, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (J ×ˢ Metric.ball 0 ρ)) ∧
  ∀ (w : List (Fin 2)), w.length ≤ mt → ∀ j' ≤ jm, ∀ t ∈ J,
    |iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv w (g s) 0) J t| ≤ A j' w.length t

/-- The bound on the node rows of a product: the Leibniz rule in time at order `m = 0`, and the
Leibniz rule in space for each further space derivative. -/
@[expose] def nodeConv : ℕ → (ℕ → ℕ → ℝ → ℝ) → (ℕ → ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ
  | 0, A, B, j, t => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i 0 t * B (j - i) 0 t
  | m + 1, A, B, j, t =>
      nodeConv m A (fun j k ↦ B j (k + 1)) j t + nodeConv m B (fun j k ↦ A j (k + 1)) j t

/-- If `g` is smooth on `Icc a b ×ˢ U` with `U` open, then so is each spatial partial derivative
of its time slices. -/
theorem contDiffOn_partialDeriv_slice {a b : ℝ} (hab : a < b) {U : Set R2} (hUo : IsOpen U)
    {g : ℝ → R2 → ℝ} (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ U)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∂[i] (g z.1) z.2) (Icc a b ×ˢ U) := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ U) := (uniqueDiffOn_Icc hab).prod hUo.uniqueDiffOn
  have hD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2)
      (Icc a b ×ˢ U) z ((0 : ℝ), e i)) (Icc a b ×ˢ U) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), e i)).contDiff.comp_contDiffOn
      (hg.fderivWithin hU (by norm_cast))
  refine hD.congr (fun z hz ↦ ?_)
  have hd : HasFDerivWithinAt (fun z : ℝ × R2 ↦ g z.1 z.2)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ U) z) (Icc a b ×ˢ U) z :=
    (hg.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hι : HasFDerivAt (fun y : R2 ↦ ((z.1, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hmaps : MapsTo (fun y : R2 ↦ ((z.1, y) : ℝ × R2)) U (Icc a b ×ˢ U) := fun y hy ↦ ⟨hz.1, hy⟩
  have hcomp : HasFDerivWithinAt ((fun z : ℝ × R2 ↦ g z.1 z.2) ∘ fun y : R2 ↦ ((z.1, y) : ℝ × R2))
      ((fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ U) z).comp
        (ContinuousLinearMap.inr ℝ ℝ R2)) U z.2 :=
    hd.comp z.2 hι.hasFDerivWithinAt hmaps
  have hat := hcomp.hasFDerivAt (hUo.mem_nhds hz.2)
  change fderiv ℝ (g z.1) z.2 (EuclideanSpace.single i (1 : ℝ)) = _
  rw [show g z.1 =
      ((fun z : ℝ × R2 ↦ g z.1 z.2) ∘ fun y : R2 ↦ ((z.1, y) : ℝ × R2)) from rfl, hat.fderiv]
  rfl

/-- On `[a, b] × U` with `U` a ball, a spatial partial derivative of a jointly smooth function is
jointly smooth. -/
theorem nodeRows_smooth_aux_pd {a b : ℝ} (hab : a < b) {ρ : ℝ} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρ)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∂[i] (g z.1) z.2) (Icc a b ×ˢ Metric.ball 0 ρ) :=
  contDiffOn_partialDeriv_slice hab Metric.isOpen_ball hg i

/-- Iterated spatial partial derivatives of a jointly smooth function on `[a, b] × ball` are jointly
smooth. -/
private theorem nodeRows_smooth_aux_iter {a b : ℝ} (hab : a < b) {ρ : ℝ} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρ)) :
    ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedPartialDeriv w (g z.1) z.2)
      (Icc a b ×ˢ Metric.ball 0 ρ)
  | [] => hg
  | i :: w =>
      nodeRows_smooth_aux_pd hab (g := fun t x ↦
        iteratedPartialDeriv w (g t) x) (nodeRows_smooth_aux_iter hab hg w) i

/-- Two functions jointly smooth on balls of radii `ρf` and `ρg` are both smooth on the ball of
radius `min ρf ρg`. -/
private theorem nodeRows_smooth_aux_min {a b : ℝ} {f g : ℝ → R2 → ℝ} {ρf ρg : ℝ}
    (hρf : 0 < ρf) (hρg : 0 < ρg)
    (hjf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρf))
    (hjg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρg)) :
    0 < min ρf ρg ∧ ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2)
      (Icc a b ×ˢ Metric.ball 0 (min ρf ρg)) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ Metric.ball 0 (min ρf ρg)) := by
  have h1 : Metric.ball (0 : R2) (min ρf ρg) ⊆ Metric.ball 0 ρf :=
    Metric.ball_subset_ball (min_le_left _ _)
  have h2 : Metric.ball (0 : R2) (min ρf ρg) ⊆ Metric.ball 0 ρg :=
    Metric.ball_subset_ball (min_le_right _ _)
  exact ⟨lt_min hρf hρg, hjf.mono (Set.prod_mono le_rfl h1), hjg.mono (Set.prod_mono le_rfl h2)⟩

/-- Each time slice of a function jointly smooth on `J × ball` is smooth on the ball. -/
theorem nodeRows_smooth_aux_xslice {a b : ℝ} {ρ : ℝ} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρ)) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ContDiffOn ℝ ∞ (g t) (Metric.ball 0 ρ) := by
  have hmap : ContDiff ℝ ∞ (fun x : R2 ↦ ((t, x) : ℝ × R2)) := contDiff_const.prodMk contDiff_id
  exact hg.comp hmap.contDiffOn fun x hx ↦ ⟨ht, hx⟩

/-- The jets at the origin of a jointly smooth function are smooth in time. -/
theorem nodeRows_smooth_aux_node {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : 0 < ρ) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρ))
    (w : List (Fin 2)) :
    ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (g s) 0) (Icc a b) := by
  have h := nodeRows_smooth_aux_iter hab hg w
  have hmap : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) :=
    contDiff_id.prodMk contDiff_const
  exact h.comp hmap.contDiffOn fun s hs ↦ ⟨hs, Metric.mem_ball_self hρ⟩

/-- Under node rows, every jet `∂^w g(t)(0)` is smooth in time. -/
theorem nodeRows_smooth {a b : ℝ} (hab : a < b) {g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows (Icc a b) g jm mt A) (w : List (Fin 2)) :
    ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (g s) 0) (Icc a b) := by
  obtain ⟨ρ, hρ, hj⟩ := hg.1
  exact nodeRows_smooth_aux_node hab hρ hj w

/-- Node rows are monotone in the orders and in the bound. -/
theorem nodeRows_mono {J : Set ℝ} {g : ℝ → R2 → ℝ} {jm mt jm' mt' : ℕ} {A A' : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows J g jm mt A) (hj : jm' ≤ jm) (hm : mt' ≤ mt)
    (hA : ∀ j ≤ jm', ∀ m ≤ mt', ∀ t ∈ J, A j m t ≤ A' j m t) : NodeTimeRows J g jm' mt' A' := by
  exact ⟨hg.1, fun w hw j' hj' t ht ↦
      (hg.2 w (hw.trans hm) j' (hj'.trans hj) t ht).trans (hA j' hj' w.length hw t ht)⟩

/-- Node rows of a sum: the sum of the bounds. -/
theorem nodeRows_add {a b : ℝ} (hab : a < b) {f g : ℝ → R2 → ℝ} {jm mt : ℕ} {A B : ℕ → ℕ → ℝ → ℝ}
    (hf : NodeTimeRows (Icc a b) f jm mt A) (hg : NodeTimeRows (Icc a b) g jm mt B) :
    NodeTimeRows (Icc a b) (fun t x ↦ f t x + g t x) jm mt (fun j m t ↦ A j m t + B j m t) := by
  obtain ⟨ρf, hρf, hjf⟩ := hf.1
  obtain ⟨ρg, hρg, hjg⟩ := hg.1
  obtain ⟨hρ, hjf', hjg'⟩ := nodeRows_smooth_aux_min hρf hρg hjf hjg
  refine ⟨⟨min ρf ρg, hρ, hjf'.add hjg'⟩, fun w hw j' hj' t ht ↦ ?_⟩
  have hU := uniqueDiffOn_Icc hab
  have hEq : EqOn (fun s ↦ iteratedPartialDeriv w (fun x ↦ f s x + g s x) 0)
      (fun s ↦ iteratedPartialDeriv w (f s) 0 + iteratedPartialDeriv w (g s) 0) (Icc a b) :=
        fun s hs ↦
    Evolution.cnormOn_add_le_aux_eq Metric.isOpen_ball (nodeRows_smooth_aux_xslice hjf' hs)
      (nodeRows_smooth_aux_xslice hjg' hs) w (Metric.mem_ball_self hρ)
  rw [iteratedDerivWithin_congr hEq ht,
    iteratedDerivWithin_fun_add ht hU
      (((nodeRows_smooth hab hf w) t ht).of_le (by exact_mod_cast le_top))
      (((nodeRows_smooth hab hg w) t ht).of_le (by exact_mod_cast le_top))]
  exact (abs_add_le _ _).trans (add_le_add (hf.2 w hw j' hj' t ht) (hg.2 w hw j' hj' t ht))

/-- Node rows of `c g`: the bound times `|c|`. -/
theorem nodeRows_const_mul {a b : ℝ} (hab : a < b) {g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows (Icc a b) g jm mt A) (c : ℝ) :
    NodeTimeRows (Icc a b) (fun t x ↦ c * g t x) jm mt (fun j m t ↦ |c| * A j m t) := by
  obtain ⟨ρ, hρ, hj⟩ := hg.1
  refine ⟨⟨ρ, hρ, contDiffOn_const.mul hj⟩, fun w hw j' hj' t ht ↦ ?_⟩
  have hU := uniqueDiffOn_Icc hab
  have hEq : (fun s ↦ iteratedPartialDeriv w (fun x ↦ c * g s x) 0) = fun s ↦
      c * iteratedPartialDeriv w (g s) 0 := by
    funext s; rw [Analysis.iterPartial_const_mul]
  rw [hEq, iteratedDerivWithin_const_mul ht hU c
      (((nodeRows_smooth hab hg w) t ht).of_le (by exact_mod_cast le_top)),
    abs_mul]
  exact mul_le_mul_of_nonneg_left (hg.2 w hw j' hj' t ht) (abs_nonneg c)

/-- Node rows of a partial derivative: one order of space derivatives is spent, `A j (m + 1)`. -/
theorem nodeRows_pd {a b : ℝ} (hab : a < b) {g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows (Icc a b) g jm (mt + 1) A) (i : Fin 2) :
    NodeTimeRows (Icc a b) (fun t x ↦ pd i (g t) x) jm mt (fun j m t ↦ A j (m + 1) t) := by
  obtain ⟨ρ, hρ, hj⟩ := hg.1
  refine ⟨⟨ρ, hρ, nodeRows_smooth_aux_pd hab hj i⟩, fun w hw j' hj' t ht ↦ ?_⟩
  have hEq : (fun s ↦ iteratedPartialDeriv w (fun x ↦ pd i (g s) x) 0) = fun s ↦
      iteratedPartialDeriv (w ++ [i]) (g s) 0 := by
    funext s; rw [Analysis.iterPartial_append]; rfl
  rw [hEq]
  have h := hg.2 (w ++ [i]) (by simpa using hw) j' hj' t ht
  simpa using h

/-- Leibniz bound at the node: the time derivatives of a jet of `f g` at the origin are at most
`nodeConv |w| A B`. -/
private theorem nodeRows_mul_aux_leib {a b : ℝ} (hab : a < b) (jm : ℕ) :
    ∀ (w : List (Fin 2)) (f g : ℝ → R2 → ℝ) (A B : ℕ → ℕ → ℝ → ℝ),
    NodeTimeRows (Icc a b) f jm w.length A → NodeTimeRows (Icc a b) g jm w.length B →
    ∀ j' ≤ jm, ∀ t ∈ Icc a b,
      |iteratedDerivWithin j' (fun s ↦
          iteratedPartialDeriv w (fun x ↦ f s x * g s x) 0) (Icc a b) t| ≤
        nodeConv w.length A B j' t := by
  have hU := uniqueDiffOn_Icc hab
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro f g A B hf hg j' hj' t ht
    have hfs : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ f s 0) (Icc a b) t :=
      ((nodeRows_smooth hab hf []) t ht).of_le (by exact_mod_cast le_top)
    have hgs : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ g s 0) (Icc a b) t :=
      ((nodeRows_smooth hab hg []) t ht).of_le (by exact_mod_cast le_top)
    change |iteratedDerivWithin j' (fun s ↦ f s 0 * g s 0) (Icc a b) t| ≤
      ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) * A i 0 t * B (j' - i) 0 t
    rw [show (fun s ↦ f s 0 * g s 0) = (fun s ↦ f s 0) * (fun s ↦ g s 0) from rfl,
      iteratedDerivWithin_mul ht hU hfs hgs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi' : i ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hf.2 [] le_rfl i (hi'.trans hj') t ht
    have h2 := hg.2 [] le_rfl (j' - i) ((Nat.sub_le _ _).trans hj') t ht
    change |iteratedDerivWithin i (fun s ↦ f s 0) (Icc a b) t| ≤ A i 0 t at h1
    change |iteratedDerivWithin (j' - i) (fun s ↦ g s 0) (Icc a b) t| ≤ B (j' - i) 0 t at h2
    rw [abs_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans h1))
  | append_singleton u i ih =>
    intro f g A B hf hg j' hj' t ht
    simp only [List.length_append, List.length_singleton] at hf hg ⊢
    have hg1 : NodeTimeRows (Icc a b) (fun t x ↦ pd i (g t) x) jm u.length
        (fun j k ↦ B j (k + 1)) :=
      nodeRows_pd hab hg i
    have hf1 : NodeTimeRows (Icc a b) (fun t x ↦ pd i (f t) x) jm u.length
        (fun j k ↦ A j (k + 1)) :=
      nodeRows_pd hab hf i
    have hf0 : NodeTimeRows (Icc a b) f jm u.length A :=
      nodeRows_mono hf le_rfl (Nat.le_succ _) (fun _ _ _ _ _ _ ↦ le_rfl)
    have hg0 : NodeTimeRows (Icc a b) g jm u.length B :=
      nodeRows_mono hg le_rfl (Nat.le_succ _) (fun _ _ _ _ _ _ ↦ le_rfl)
    have h1 := ih f (fun t x ↦ pd i (g t) x) A (fun j k ↦ B j (k + 1)) hf0 hg1 j' hj' t ht
    have h2 := ih g (fun t x ↦ pd i (f t) x) B (fun j k ↦ A j (k + 1)) hg0 hf1 j' hj' t ht
    obtain ⟨ρf, hρf, hjf⟩ := hf.1
    obtain ⟨ρg, hρg, hjg⟩ := hg.1
    obtain ⟨hρ, hjf', hjg'⟩ := nodeRows_smooth_aux_min hρf hρg hjf hjg
    have hO : IsOpen (Metric.ball (0 : R2) (min ρf ρg)) := Metric.isOpen_ball
    have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (min ρf ρg) := Metric.mem_ball_self hρ
    have hEq : EqOn (fun s ↦ iteratedPartialDeriv (u ++ [i]) (fun x ↦ f s x * g s x) 0)
        (fun s ↦ iteratedPartialDeriv u (fun x ↦ f s x * pd i (g s) x) 0 +
          iteratedPartialDeriv u (fun x ↦ g s x * pd i (f s) x) 0) (Icc a b) := by
      intro s hs
      have hfs := nodeRows_smooth_aux_xslice hjf' hs
      have hgs := nodeRows_smooth_aux_xslice hjg' hs
      have hfs1 : ContDiffOn ℝ ∞ (∂[i] (f s)) (Metric.ball 0 (min ρf ρg)) :=
        Evolution.cnormOn_add_le_aux_smooth hO hfs [i]
      have hgs1 : ContDiffOn ℝ ∞ (∂[i] (g s)) (Metric.ball 0 (min ρf ρg)) :=
        Evolution.cnormOn_add_le_aux_smooth hO hgs [i]
      change iteratedPartialDeriv (u ++ [i]) (fun x ↦ f s x * g s x) 0 = _
      rw [Analysis.iterPartial_append]
      change iteratedPartialDeriv u (∂[i] (fun x ↦ f s x * g s x)) 0 = _
      rw [Evolution.iterPartial_congr hO (Evolution.cnormOn_mul_le_aux_pd hO hfs hgs i) u h0,
        Evolution.cnormOn_add_le_aux_eq hO (hfs.mul hgs1) (hgs.mul hfs1) u h0]
      rfl
    have hs1 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦
        iteratedPartialDeriv u (fun x ↦ f s x * pd i (g s) x) 0) (Icc a b) t :=
      ((nodeRows_smooth_aux_node hab hρ
        (hjf'.mul (nodeRows_smooth_aux_pd hab hjg' i)) u) t ht).of_le
        (by exact_mod_cast le_top)
    have hs2 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦
        iteratedPartialDeriv u (fun x ↦ g s x * pd i (f s) x) 0) (Icc a b) t :=
      ((nodeRows_smooth_aux_node hab hρ
        (hjg'.mul (nodeRows_smooth_aux_pd hab hjf' i)) u) t ht).of_le
        (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_congr hEq ht, iteratedDerivWithin_fun_add ht hU hs1 hs2]
    change _ ≤ nodeConv u.length A (fun j k ↦ B j (k + 1)) j' t +
        nodeConv u.length B (fun j k ↦ A j (k + 1)) j' t
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Node rows of a product: the bound `nodeConv m A B`. -/
theorem nodeRows_mul {a b : ℝ} (hab : a < b) {f g : ℝ → R2 → ℝ} {jm mt : ℕ} {A B : ℕ → ℕ → ℝ → ℝ}
    (hf : NodeTimeRows (Icc a b) f jm mt A) (hg : NodeTimeRows (Icc a b) g jm mt B) :
    NodeTimeRows (Icc a b) (fun t x ↦ f t x * g t x) jm mt (fun j m t ↦ nodeConv m A B j t) := by
  obtain ⟨ρf, hρf, hjf⟩ := hf.1
  obtain ⟨ρg, hρg, hjg⟩ := hg.1
  obtain ⟨hρ, hjf', hjg'⟩ := nodeRows_smooth_aux_min hρf hρg hjf hjg
  refine ⟨⟨min ρf ρg, hρ, hjf'.mul hjg'⟩, fun w hw j' hj' t ht ↦ ?_⟩
  exact nodeRows_mul_aux_leib hab jm w f g A B
      (nodeRows_mono hf le_rfl hw (fun _ _ _ _ _ _ ↦ le_rfl))
    (nodeRows_mono hg le_rfl hw (fun _ _ _ _ _ _ ↦ le_rfl)) j' hj' t ht

/-- Node rows transfer to a function equal to `f` everywhere. -/
theorem nodeRows_sum_aux_congr {J : Set ℝ} {f g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hf : NodeTimeRows J f jm mt A) (hfg : ∀ t x, f t x = g t x) : NodeTimeRows J g jm mt A := by
  have h : f = g := funext fun t ↦ funext fun x ↦ hfg t x
  exact h ▸ hf

/-- Node rows of `-g` have the same bound. -/
theorem nodeRows_sum_aux_neg {a b : ℝ} (hab : a < b) {g : ℝ → R2 → ℝ} {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows (Icc a b) g jm mt A) :
      NodeTimeRows (Icc a b) (fun t x ↦ -g t x) jm mt A := by
  have h := nodeRows_const_mul hab hg (-1)
  refine nodeRows_mono (nodeRows_sum_aux_congr h fun t x ↦ by ring) le_rfl le_rfl
      fun j _ m _ t _ ↦ ?_
  simp

/-- Node rows of a difference: the sum of the bounds. -/
theorem nodeRows_sum_aux_sub {a b : ℝ} (hab : a < b) {f g : ℝ → R2 → ℝ} {jm mt : ℕ}
    {A B : ℕ → ℕ → ℝ → ℝ}
    (hf : NodeTimeRows (Icc a b) f jm mt A) (hg : NodeTimeRows (Icc a b) g jm mt B) :
    NodeTimeRows (Icc a b) (fun t x ↦ f t x - g t x) jm mt (fun j m t ↦ A j m t + B j m t) :=
  nodeRows_sum_aux_congr (nodeRows_add hab hf (nodeRows_sum_aux_neg hab hg)) fun t x ↦ by ring

/-- The zero function has zero node rows. -/
theorem nodeRows_sum_aux_zero (J : Set ℝ) (jm mt : ℕ) :
    NodeTimeRows J (fun _ _ ↦ (0 : ℝ)) jm mt (fun _ _ _ ↦ 0) := by
  refine ⟨⟨1, one_pos, contDiffOn_const⟩, fun w _ j' _ t _ ↦ ?_⟩
  have h0 : (fun _ : ℝ ↦ iteratedPartialDeriv w (fun _ : R2 ↦ (0 : ℝ)) 0) = fun _ ↦ 0 := by
    funext s; rw [Analysis.iterPartial_zero]
  rw [h0]
  simp

/-- Node rows of a finite sum: the sum of the bounds. -/
theorem nodeRows_sum {a b : ℝ} (hab : a < b) {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → R2 → ℝ} {jm mt : ℕ}
    {A : ι → ℕ → ℕ → ℝ → ℝ} (hf : ∀ k ∈ s, NodeTimeRows (Icc a b) (f k) jm mt (A k)) :
    NodeTimeRows (Icc a b) (fun t x ↦ ∑ k ∈ s, f k t x) jm mt (fun j m t ↦ ∑ k ∈ s, A k j m t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nodeRows_sum_aux_zero (Icc a b) jm mt
  | insert k s hk ih =>
    have h1 := hf k (Finset.mem_insert_self k s)
    have h2 := ih fun k' hk' ↦ hf k' (Finset.mem_insert_of_mem hk')
    have h := nodeRows_add hab h1 h2
    refine nodeRows_mono (nodeRows_sum_aux_congr h fun t x ↦ ?_) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    · rw [Finset.sum_insert hk]
    · rw [Finset.sum_insert hk]

/-- A function of time alone with `FunTimeRows` bounds `γ` has node rows `γ j` in order 0 and zero
in higher space orders. -/
theorem nodeRows_time {a b : ℝ} {c : ℝ → ℝ} {jm : ℕ} {γ : ℕ → ℝ} (hc : FunTimeRows (Icc a b) c jm γ)
    (mt : ℕ) : NodeTimeRows (Icc a b) (fun t _ ↦ c t) jm mt (fun j m _ ↦
      if m = 0 then γ j else 0) := by
  refine ⟨⟨1, one_pos, hc.1.comp contDiffOn_fst fun z hz ↦ hz.1⟩, fun w hw j' hj' t ht ↦ ?_⟩
  rcases w with _ | ⟨i, w⟩
  · change |iteratedDerivWithin j' (fun s ↦ c s) (Icc a b) t| ≤ _
    have h := hc.2 j' hj' t ht
    rw [Real.norm_eq_abs] at h
    simpa using h
  · have h0 : (fun s : ℝ ↦ iteratedPartialDeriv (i :: w) (fun _ : R2 ↦ c s) 0) = fun _ ↦ 0 := by
      funext s; rw [Evolution.cnormOn_const_le_aux (c s) i w]
    rw [h0]
    simp

/-- Where `D` is smooth and nonzero, `∂ᵢ(1/D) = -(1/D)(1/D) ∂ᵢD`. -/
private theorem nodeRows_inv_aux_pd {S : Set R2} (hS : IsOpen S) {D : R2 → ℝ}
    (hD : ContDiffOn ℝ ∞ D S)
    (hne : ∀ x ∈ S, D x ≠ 0) (i : Fin 2) :
    EqOn (∂[i] (fun x ↦ (D x)⁻¹)) (fun x ↦ -((D x)⁻¹ * ((D x)⁻¹ * ∂[i] D x))) S := by
  intro x hx
  have hd : DifferentiableAt ℝ D x :=
    (hD.differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
  have hder : HasFDerivAt (fun z ↦ (D z)⁻¹) ((-(D x ^ 2)⁻¹) • fderiv ℝ D x) x :=
    (hasDerivAt_inv (hne x hx)).comp_hasFDerivAt x hd.hasFDerivAt
  unfold PDE.partialDeriv
  rw [hder.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hx0 := hne x hx
  field_simp

/-- Time derivatives of `1/D₀` for a smooth nonvanishing function of time, bounded recursively by
`R₀ j` from bounds `α` on the derivatives of `D₀`. -/
private theorem nodeRows_inv_aux_base {a b : ℝ} (hab : a < b) {D₀ : ℝ → ℝ}
    (hD : ContDiffOn ℝ ∞ D₀ (Icc a b))
    (hne : ∀ t ∈ Icc a b, D₀ t ≠ 0) {jm : ℕ} {α R₀ : ℕ → ℝ → ℝ}
    (hα : ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j D₀ (Icc a b) t| ≤ α j t)
    (hR0 : ∀ t ∈ Icc a b, |D₀ t|⁻¹ ≤ R₀ 0 t)
    (hRj : ∀ j, 1 ≤ j → j ≤ jm → ∀ t ∈ Icc a b,
      |D₀ t|⁻¹ * ∑ i ∈ Finset.range j, (j.choose i : ℝ) * R₀ i t * α (j - i) t ≤ R₀ j t) :
    ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j (fun s ↦ (D₀ s)⁻¹) (Icc a b) t| ≤ R₀ j t := by
  have hU := uniqueDiffOn_Icc hab
  have hrs : ContDiffOn ℝ ∞ (fun s ↦ (D₀ s)⁻¹) (Icc a b) := hD.inv hne
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj t ht
    have hDt := hne t ht
    rcases Nat.eq_zero_or_pos j with hz | hpos
    · subst hz
      simpa using hR0 t ht
    · have hprod : iteratedDerivWithin j ((fun s ↦ (D₀ s)⁻¹) * D₀) (Icc a b) t = 0 := by
        have h1 : EqOn ((fun s ↦ (D₀ s)⁻¹) * D₀) (fun _ ↦ (1 : ℝ)) (Icc a b) := fun s hs ↦ by cas
        rw [iteratedDerivWithin_congr h1 ht]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp [iteratedDerivWithin_succ']
      rw [iteratedDerivWithin_mul ht hU ((hrs t ht).of_le (by exact_mod_cast le_top))
        ((hD t ht).of_le (by exact_mod_cast le_top)), Finset.sum_range_succ, Nat.choose_self,
          Nat.cast_one, one_mul,
        Nat.sub_self, iteratedDerivWithin_zero] at hprod
      have htop : iteratedDerivWithin j (fun s ↦ (D₀ s)⁻¹) (Icc a b) t =
          -(D₀ t)⁻¹ * ∑ i ∈ Finset.range j, (j.choose i : ℝ) *
            iteratedDerivWithin i (fun s ↦ (D₀ s)⁻¹) (Icc a b) t * iteratedDerivWithin (j - i) D₀
              (Icc a b) t := by
        grind
      rw [htop, abs_mul, abs_neg, abs_inv]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hRj j hpos hj t ht)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi' : i < j := Finset.mem_range.mp hi
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have h1 := ih i hi' (le_of_lt (lt_of_lt_of_le hi' hj)) t ht
      have h2 := hα (j - i) ((Nat.sub_le _ _).trans hj) t ht
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans h1))

/-- Node rows of `1/D` for `D` jointly smooth and nonvanishing near the node, from node rows of `D`
and a recursive bound `R` on the reciprocal. -/
theorem nodeRows_inv {a b : ℝ} (hab : a < b) {D : ℝ → R2 → ℝ} {jm : ℕ} {A R : ℕ → ℕ → ℝ → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ D z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρ))
    (hne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, D t x ≠ 0)
    (hR0 : ∀ t ∈ Icc a b, |D t 0|⁻¹ ≤ R 0 0 t)
    (hRj : ∀ j, 1 ≤ j → j ≤ jm → ∀ t ∈ Icc a b,
      |D t 0|⁻¹ * ∑ i ∈ Finset.range j, (j.choose i : ℝ) * R i 0 t * A (j - i) 0 t ≤ R j 0 t)
    (mt : ℕ) (hRm : ∀ m < mt, ∀ j ≤ jm, ∀ t ∈ Icc a b,
      nodeConv m R (fun j' k ↦ nodeConv k R (fun j'' k' ↦ A j'' (k' + 1)) j') j t ≤ R j (m + 1) t) :
    NodeTimeRows (Icc a b) D jm mt A → NodeTimeRows (Icc a b) (fun t x ↦ (D t x)⁻¹) jm mt R := by
  have hO : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) ρ := Metric.mem_ball_self hρ
  have hsmr : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (D z.1 z.2)⁻¹) (Icc a b ×ˢ Metric.ball 0 ρ) :=
    hsm.inv fun z hz ↦ hne z.1 hz.1 z.2 hz.2
  have hbase : NodeTimeRows (Icc a b) D jm 0 A →
      ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j (fun s ↦ (D s 0)⁻¹) (Icc a b) t| ≤
        R j 0 t := fun hD ↦
    nodeRows_inv_aux_base hab (nodeRows_smooth_aux_node hab hρ hsm []) (fun t ht ↦ hne t ht 0 h0)
      (α := fun j t ↦ A j 0 t) (R₀ := fun j t ↦ R j 0 t) (fun j hj t ht ↦
        hD.2 [] le_rfl j hj t ht) hR0 hRj
  suffices key : ∀ n ≤ mt, NodeTimeRows (Icc a b) D jm n A →
      NodeTimeRows (Icc a b) (fun t x ↦ (D t x)⁻¹) jm n R from
    key mt le_rfl
  intro n
  induction n with
  | zero =>
    intro _ hD
    refine ⟨⟨ρ, hρ, hsmr⟩, fun w hw j' hj' t ht ↦ ?_⟩
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    subst hw0
    exact hbase hD j' hj' t ht
  | succ mt ih =>
    intro hle hD
    have hD' : NodeTimeRows (Icc a b) D jm mt A :=
      nodeRows_mono hD le_rfl (Nat.le_succ _) fun _ _ _ _ _ _ ↦ le_rfl
    have hr := ih (Nat.le_of_succ_le hle) hD'
    refine ⟨⟨ρ, hρ, hsmr⟩, fun w hw j' hj' t ht ↦ ?_⟩
    rcases Nat.lt_or_ge w.length (mt + 1) with hlt | hge
    · exact hr.2 w (Nat.lt_succ_iff.mp hlt) j' hj' t ht
    · have hlen : w.length = mt + 1 := le_antisymm hw hge
      obtain ⟨u, i, rfl⟩ : ∃ u i, w = u ++ [i] := by
        rcases List.eq_nil_or_concat w with h | ⟨u, i, h⟩
        · subst h; simp at hlen
        · exact ⟨u, i, by rw [h, List.concat_eq_append]⟩
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      have hpdD : NodeTimeRows (Icc a b) (fun t x ↦ pd i (D t) x) jm mt (fun j k ↦ A j (k + 1)) :=
        nodeRows_pd hab hD i
      have hq := nodeRows_mul hab hr hpdD
      have hF := nodeRows_sum_aux_neg hab (nodeRows_mul hab hr hq)
      have hEq : EqOn (fun s ↦ iteratedPartialDeriv (u ++ [i]) (fun x ↦ (D s x)⁻¹) 0)
          (fun s ↦ iteratedPartialDeriv u (fun x ↦ -((D s x)⁻¹ * ((D s x)⁻¹ * pd i (D s) x))) 0)
            (Icc a b) := by
        intro s hs
        change iteratedPartialDeriv (u ++ [i]) (fun x ↦ (D s x)⁻¹) 0 = _
        rw [Analysis.iterPartial_append]
        exact Evolution.iterPartial_congr hO
            (nodeRows_inv_aux_pd hO (nodeRows_smooth_aux_xslice hsm hs) (hne s hs) i) u h0
      rw [iteratedDerivWithin_congr hEq ht]
      refine (hF.2 u hlen.le j' hj' t ht).trans ?_
      simp only [List.length_append, List.length_singleton, hlen]
      exact hRm mt hle j' hj' t ht

/-- Node rows transfer to a function that agrees with `f` on a ball around the node at all times. -/
theorem nodeRows_congr {a b : ℝ} {f g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hf : NodeTimeRows (Icc a b) f jm mt A) {ρ' : ℝ} (hρ' : 0 < ρ')
    (hfg : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ', f t x = g t x) :
      NodeTimeRows (Icc a b) g jm mt A := by
  obtain ⟨ρ, hρ, hj⟩ := hf.1
  have hρm : 0 < min ρ ρ' := lt_min hρ hρ'
  have h1 : Metric.ball (0 : R2) (min ρ ρ') ⊆ Metric.ball 0 ρ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have h2 : Metric.ball (0 : R2) (min ρ ρ') ⊆ Metric.ball 0 ρ' :=
    Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨⟨min ρ ρ', hρm, (hj.mono (Set.prod_mono le_rfl h1)).congr fun z hz ↦
      (hfg z.1 hz.1 z.2 (h2 hz.2)).symm⟩,
    fun w hw j' hj' t ht ↦ ?_⟩
  have hEq : EqOn (fun s ↦ iteratedPartialDeriv w (g s) 0) (fun s ↦ iteratedPartialDeriv w (f s) 0)
      (Icc a b) := fun s hs ↦
    Evolution.iterPartial_congr Metric.isOpen_ball (fun x hx ↦ (hfg s hs x hx).symm) w
      (Metric.mem_ball_self hρ')
  rw [iteratedDerivWithin_congr hEq ht]
  exact hf.2 w hw j' hj' t ht

/-- The jet at the origin of a polynomial along a word `w` is its coefficient of the matching multi
index. -/
theorem nodeRows_poly_aux_jet {M : ℕ} (G : Analysis.Poly M) (w : List (Fin 2)) :
    iteratedPartialDeriv w (Analysis.Poly.eval G) 0 =
      ∑ ij : Analysis.Idx M, if w.count 0 = ij.val.1 ∧ w.count 1 = ij.val.2 then G ij else 0 := by
  rw [Analysis.iterPartial_eq_mixedPartial
      ((Analysis.D3_2_equiv_aux2 G).of_le (by exact_mod_cast le_top)) w le_rfl]
  rw [Analysis.D3_2_equiv_aux1, Analysis.mixedPartial_finset_sum _ _ (fun _ _ ↦
      Analysis.const_mul_monom_contDiff _ _ _)]
  simp only [Analysis.mixedPartial_const_mul_monom_zero]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  split_ifs with h
  · obtain ⟨ha, hb⟩ := h
    rw [← ha, ← hb]
    field_simp
  · rfl

/-- Node rows of a polynomial family `Xt t` from bounds on the time derivatives of its coefficients,
the bound of order `m` coming from the coefficients of degree `m`. -/
theorem nodeRows_poly {a b : ℝ} (hab : a < b) {M : ℕ} (Xt : ℝ → Analysis.Poly M)
    (hXt : ContDiffOn ℝ ∞ Xt (Icc a b))
    {jm : ℕ} {A : ℕ → ℕ → ℝ → ℝ} (hA0 : ∀ j m t, 0 ≤ A j m t)
    (hA : ∀ j' ≤ jm, ∀ t ∈ Icc a b, ∀ ij : Analysis.Idx M,
      |iteratedDerivWithin j' Xt (Icc a b) t ij| ≤
        A j' ((ij.val.1 : ℕ) + (ij.val.2 : ℕ)) t) (mt : ℕ) :
    NodeTimeRows (Icc a b) (fun t x ↦ Analysis.Poly.eval (Xt t) x) jm mt A := by
  have hU := uniqueDiffOn_Icc hab
  refine ⟨⟨1, one_pos, ?_⟩, fun w _ j' hj' t ht ↦ ?_⟩
  · have h : (fun z : ℝ × R2 ↦ Analysis.Poly.eval (Xt z.1) z.2) = fun z ↦ ∑ ij : Analysis.Idx M,
        (Xt z.1 ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          Analysis.monom ij.val.1 ij.val.2 z.2 := by
      funext z; rw [Analysis.D3_2_equiv_aux1]
    rw [h]
    refine ContDiffOn.sum fun ij _ ↦
        ContDiffOn.mul ?_ ((Analysis.monom_contDiff _ _).comp_contDiffOn contDiffOn_snd)
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Xt z.1 ij) (Icc a b ×ˢ Metric.ball (0 : R2) 1) :=
      ((ContinuousLinearMap.proj ij : Analysis.Poly M →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hXt.comp contDiffOn_fst fun z hz ↦ hz.1))
    exact hc.div_const _
  · have hEq : (fun s ↦ iteratedPartialDeriv w (Analysis.Poly.eval (Xt s)) 0) = fun s ↦
        ∑ ij : Analysis.Idx M,
          if w.count 0 = ij.val.1 ∧ w.count 1 = ij.val.2 then Xt s ij else 0 := by
      funext s; rw [nodeRows_poly_aux_jet]
    rw [hEq]
    by_cases hdeg : w.count (0 : Fin 2) + w.count (1 : Fin 2) ≤ M
    · let ij0 : Analysis.Idx M := ⟨(⟨w.count 0, by omega⟩, ⟨w.count 1, by omega⟩), hdeg⟩
      have hsel : ∀ s, (∑ ij : Analysis.Idx M, if w.count 0 = ij.val.1 ∧
          w.count 1 = ij.val.2 then Xt s ij else 0) = Xt s ij0 := by
        intro s
        rw [Finset.sum_eq_single ij0]
        · simp [ij0]
        · intro ij _ hne
          rw [ite_eq_right]
          rintro ⟨h0, h1⟩
          apply hne
          apply Subtype.ext
          apply Prod.ext <;> apply Fin.ext <;> simp [ij0, h0, h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsel]
      have hcoord : iteratedDerivWithin j' (fun s ↦ Xt s ij0) (Icc a b) t =
          (iteratedDerivWithin j' Xt (Icc a b) t) ij0 :=
        timeRows_Xt_aux_clm (ContinuousLinearMap.proj ij0 : Analysis.Poly M →L[ℝ] ℝ)
          ((hXt t ht).of_le (by exact_mod_cast le_top)) hU ht
      rw [hcoord]
      have hlen : w.length = (ij0.val.1 : ℕ) + (ij0.val.2 : ℕ) := by
        simp only [ij0]
        have := List.length_eq_countP_add_countP (fun i ↦ i == (0 : Fin 2)) (l := w)
        rw [this, List.count, List.count]
        congr 1
        apply List.countP_congr
        intro i _
        fin_cases i <;> simp
      rw [hlen]
      exact hA j' hj' t ht ij0
    · have hzero : ∀ s, (∑ ij : Analysis.Idx M, if w.count 0 = ij.val.1 ∧
          w.count 1 = ij.val.2 then Xt s ij else 0) = 0 := by
        intro s
        refine Finset.sum_eq_zero fun ij _ ↦ ?_
        rw [ite_eq_right]
        rintro ⟨h0, h1⟩
        apply hdeg
        have := ij.property
        rw [h0, h1]; exact this
      simp_rw [hzero]
      simp only [iteratedDerivWithin_const, ite_self, abs_zero]
      exact hA0 _ _ _

/-- If `α i ≤ α₀ Θ ^ (i + 1)` and `η i ≤ H rowG c i Θ ^ i`, then
`odeBoundInhom α η M i ≤ (M + H) rowG c i ((α₀ + 1) Θ) ^ i`. -/
theorem odeBoundInhom_rowG (α η : ℕ → ℝ) (M H α₀ Θ c : ℝ) (hM : 0 ≤ M) (hH : 0 ≤ H) (hα₀ : 0 ≤ α₀)
    (hΘ : 1 ≤ Θ) (hc : 2 ≤ c)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ α₀ * Θ ^ (i + 1))
    (hη : ∀ i, 0 ≤ η i ∧ η i ≤ H * rowG c i * Θ ^ i) :
    ∀ i, odeBoundInhom α η M i ≤ (M + H) * rowG c i * ((α₀ + 1) * Θ) ^ i := by
  set κ : ℝ := α₀ + 1 with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith
  have hc1 : 1 ≤ c := by linarith
  have hr0 : ∀ n, 0 < rowG c n := fun n ↦ by unfold rowG; positivity
  have hrsucc : ∀ n, rowG c (n + 1) = rowG c n * c ^ (2 * n + 5) := fun n ↦ by
    unfold rowG; rw [← pow_add]; congr 1; ring
  have hrmono : ∀ a n, a ≤ n → rowG c a ≤ rowG c n := fun a n h ↦ by
    unfold rowG; exact pow_le_pow_right₀ hc1 (by nlinarith)
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | n
    · simp [odeBoundInhom, rowG]; nlinarith [hr0 0, show rowG c 0 =
          c ^ 4 from by unfold rowG; norm_num,
        show (1 : ℝ) ≤ c ^ 4 from one_le_pow₀ hc1]
    · rw [ode_timeRows_inhom_aux_succ]
      have hterm : ∀ a ∈ Finset.range (n + 1),
          (n.choose a : ℝ) * α a * odeBoundInhom α η M (n - a) ≤
          (n.choose a : ℝ) * ((M + H) * α₀ * Θ ^ (n + 1) * κ ^ n * rowG c n) := by
        intro a ha
        have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        have hY := ih (n - a) (by omega)
        have hB0 : 0 ≤ odeBoundInhom α η M (n - a) :=
          ode_timeRows_inhom_aux_nonneg α η M (fun i ↦ (hα i).1) (fun i ↦ (hη i).1) hM _
        have h1 : α a * odeBoundInhom α η M (n - a) ≤
            (α₀ * Θ ^ (a + 1)) * ((M + H) * rowG c (n - a) * (κ * Θ) ^ (n - a)) :=
          mul_le_mul (hα a).2 hY hB0 (by positivity)
        have h2 : (α₀ * Θ ^ (a + 1)) * ((M + H) * rowG c (n - a) * (κ * Θ) ^ (n - a)) =
            (M + H) * α₀ * (Θ ^ (a + 1) * Θ ^ (n - a)) * κ ^ (n - a) * rowG c (n - a) := by
              rw [mul_pow]; ring
        have hΘpow : Θ ^ (a + 1) * Θ ^ (n - a) = Θ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
        have h3 : κ ^ (n - a) ≤ κ ^ n := pow_le_pow_right₀ hκ1 (by omega)
        have h4 : rowG c (n - a) ≤ rowG c n := hrmono _ _ (by omega)
        rw [h2, hΘpow] at h1
        have h5 : (M + H) * α₀ * Θ ^ (n + 1) * κ ^ (n - a) * rowG c (n - a) ≤
            (M + H) * α₀ * Θ ^ (n + 1) * κ ^ n * rowG c n := by
          have : 0 ≤ (M + H) * α₀ * Θ ^ (n + 1) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left h3 this) h4 (hr0 _).le (by positivity)
        calc (n.choose a : ℝ) * α a * odeBoundInhom α η M (n - a) =
              (n.choose a : ℝ) * (α a * odeBoundInhom α η M (n - a)) := by ring
          _ ≤ (n.choose a : ℝ) * ((M + H) * α₀ * Θ ^ (n + 1) * κ ^ n * rowG c n) :=
            mul_le_mul_of_nonneg_left (h1.trans h5) (by positivity)
      have hbinom : ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) = 2 ^ n := by
        have := Nat.sum_range_choose n; exact_mod_cast this
      have hhom : ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * α a * odeBoundInhom α η M (n - a) ≤
          2 ^ n * ((M + H) * α₀ * Θ ^ (n + 1) * κ ^ n * rowG c n) := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul, hbinom]
      have hsrc : η n ≤ H * rowG c n * Θ ^ n := (hη n).2
      rw [hrsucc]
      have hΘn : Θ ^ n ≤ Θ ^ (n + 1) := pow_le_pow_right₀ hΘ (by omega)
      have hcpow : (32 : ℝ) * 4 ^ n ≤ c ^ (2 * n + 5) := by
        have : (2 : ℝ) ^ (2 * n + 5) ≤ c ^ (2 * n + 5) := pow_le_pow_left₀ (by norm_num) hc _
        have h2 : (2 : ℝ) ^ (2 * n + 5) = 32 * 4 ^ n := by rw [pow_add, pow_mul]; norm_num; ring
        linarith
      have h4n : (2 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hr := hr0 n
      have hκn : 0 ≤ κ ^ n := by positivity
      have key : 2 ^ n * α₀ * κ ^ n + 1 ≤ c ^ (2 * n + 5) * κ ^ (n + 1) := by
        have h1 : α₀ ≤ κ := by rw [hκ]; linarith
        have h2 : (1 : ℝ) ≤ κ ^ (n + 1) := one_le_pow₀ hκ1
        have h3 : 2 ^ n * α₀ * κ ^ n ≤ 4 ^ n * κ ^ (n + 1) := by
          rw [pow_succ]
          have := mul_le_mul h4n (mul_le_mul_of_nonneg_left h1 hκn) (by positivity) (by positivity)
          nlinarith
        have h4 : 0 ≤ (4 : ℝ) ^ n := pow_nonneg (by norm_num) n
        have hk0 : 0 ≤ κ ^ (n + 1) := by positivity
        have h5 : 32 * 4 ^ n * κ ^ (n + 1) ≤ c ^ (2 * n + 5) * κ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hcpow hk0
        have h41 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        have h6 : 4 ^ n * κ ^ (n + 1) + κ ^ (n + 1) ≤ 32 * 4 ^ n * κ ^ (n + 1) := by nlinarith
        linarith
      calc ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * α a * odeBoundInhom α η M (n - a) + η n
          ≤ 2 ^ n * ((M + H) * α₀ * Θ ^ (n + 1) * κ ^ n * rowG c n) + H * rowG c n * Θ ^ n :=
            add_le_add hhom hsrc
        _ ≤ 2 ^ n * ((M + H) * α₀ * Θ ^ (n + 1) * κ ^ n * rowG c n) + (M + H) * rowG c n *
            Θ ^ (n + 1) := by
            have : H * rowG c n * Θ ^ n ≤ (M + H) * rowG c n * Θ ^ (n + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hr.le) hΘn (by positivity)
                (by positivity)
            linarith
        _ = ((M + H) * rowG c n * Θ ^ (n + 1)) * (2 ^ n * α₀ * κ ^ n + 1) := by ring
        _ ≤ ((M + H) * rowG c n * Θ ^ (n + 1)) * (c ^ (2 * n + 5) * κ ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = (M + H) * (rowG c n * c ^ (2 * n + 5)) * (κ * Θ) ^ (n + 1) := by rw [mul_pow]; ring

/-- The binomial sum of `c ^ ((i + 2)²) c ^ ((n - i + 2)²)` is at most `3c⁶ c ^ ((n + 2)²)` for
`c ≥ 2`. -/
private theorem rowG_conv_aux_core {c : ℝ} (hc : 2 ≤ c) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (c ^ ((i + 2) ^ 2) * c ^ ((n - i + 2) ^ 2)) ≤
      3 * c ^ 6 * c ^ ((n + 2) ^ 2) := by
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  rcases n with _ | k
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
        Nat.cast_one, one_mul,
      Nat.sub_zero]
    rw [← pow_add]
    have : c ^ (2 ^ 2 + 2 ^ 2) ≤ c ^ 6 * c ^ (2 ^ 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hc1 (by norm_num)
    nlinarith [pow_nonneg hc0 6, pow_nonneg hc0 (2 ^ 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.choose_zero_right,
        Nat.sub_zero, Nat.sub_self]
    simp only [Nat.cast_one, one_mul, zero_add]
    have hint : ∀ i ∈ Finset.range k,
        ((k + 1).choose (i + 1) : ℝ) * (c ^ ((i + 1 + 2) ^ 2) * c ^ ((k + 1 - (i + 1) + 2) ^ 2)) ≤
        ((k + 1).choose (i + 1) : ℝ) * c ^ ((k + 1) ^ 2 + 2 * (k + 1) + 10) := by
      intro i hi
      have hi' : i < k := Finset.mem_range.mp hi
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← pow_add]
      refine pow_le_pow_right₀ hc1 ?_
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt hi'
      have hsub : k + 1 - (i + 1) = b + 1 := by omega
      rw [hsub]
      nlinarith [Nat.zero_le (i * b)]
    have hmid : ∑ i ∈ Finset.range k,
        ((k + 1).choose (i + 1) : ℝ) * (c ^ ((i + 1 + 2) ^ 2) * c ^ ((k + 1 - (i + 1) + 2) ^ 2)) ≤
        c ^ 6 * c ^ ((k + 1 + 2) ^ 2) := by
      refine (Finset.sum_le_sum hint).trans ?_
      rw [← Finset.sum_mul]
      have hch : ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) ≤ 2 ^ (k + 1) := by
        have hfull : ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) = 2 ^ (k + 1) := by
          exact_mod_cast Nat.sum_range_choose (k + 1)
        rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hfull
        linarith
      have h2c : (2 : ℝ) ^ (k + 1) ≤ c ^ (2 * (k + 1)) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
      calc (∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ)) * c ^ ((k + 1) ^
          2 + 2 * (k + 1) + 10)
          ≤ c ^ (2 * (k + 1)) * c ^ ((k + 1) ^ 2 + 2 * (k + 1) + 10) :=
            mul_le_mul_of_nonneg_right (hch.trans h2c) (by positivity)
        _ = c ^ 6 * c ^ ((k + 1 + 2) ^ 2) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have hend : c ^ (2 ^ 2) * c ^ ((k + 1 + 2) ^ 2) ≤ c ^ 6 * c ^ ((k + 1 + 2) ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (by norm_num)) (by positivity)
    have hend' : c ^ ((k + 1 + 2) ^ 2) * c ^ (2 ^ 2) ≤ c ^ 6 * c ^ ((k + 1 + 2) ^ 2) := by linarith
    linarith [hmid, hend, hend']

/-- `rowG` is stable under the Leibniz convolution:
`Σ C(n, i) rowG c i R₁ ^ i rowG c (n - i) R₂ ^ (n - i) ≤ 3c⁶ rowG c n R ^ n` when `R₁, R₂ ≤ R`. -/
theorem rowG_conv {c : ℝ} (hc : 2 ≤ c) {R₁ R₂ R : ℝ} (h1 : 0 ≤ R₁) (h1R : R₁ ≤ R)
    (h2 : 0 ≤ R₂) (h2R : R₂ ≤ R)
    (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (rowG c i * R₁ ^ i) *
      (rowG c (n - i) * R₂ ^ (n - i)) ≤
      3 * c ^ 6 * (rowG c n * R ^ n) := by
  have hR : 0 ≤ R := h1.trans h1R
  unfold rowG
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (c ^ ((i + 2) ^ 2) * R₁ ^ i) * (c ^ ((n - i + 2) ^ 2) * R₂ ^ (n - i)) ≤
        (n.choose i : ℝ) * (c ^ ((i + 2) ^ 2) * c ^ ((n - i + 2) ^ 2)) * R ^ n := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp : R₁ ^ i * R₂ ^ (n - i) ≤ R ^ n := by
      calc R₁ ^ i * R₂ ^ (n - i) ≤ R ^ i * R ^ (n - i) :=
            mul_le_mul (pow_le_pow_left₀ h1 h1R i) (pow_le_pow_left₀ h2 h2R _) (by positivity)
              (by positivity)
        _ = R ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi']
    calc (n.choose i : ℝ) * (c ^ ((i + 2) ^ 2) * R₁ ^ i) * (c ^ ((n - i + 2) ^ 2) * R₂ ^ (n - i))
        = (n.choose i : ℝ) * (c ^ ((i + 2) ^ 2) * c ^ ((n - i + 2) ^ 2)) *
          (R₁ ^ i * R₂ ^ (n - i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  calc (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (c ^ ((i + 2) ^ 2) * c ^ ((n - i + 2) ^ 2))) * R ^ n
      ≤ (3 * c ^ 6 * c ^ ((n + 2) ^ 2)) * R ^ n :=
        mul_le_mul_of_nonneg_right (rowG_conv_aux_core hc n) (by positivity)
    _ = _ := by ring

/-- `nodeConv` of two bounds of the shape `a Λ₁ ^ k rowG c j R₁ ^ j` and `b Λ₂ ^ k rowG c j R₂ ^ j`
is at most `3c⁶ 2 ^ m a b Λ ^ m rowG c j R ^ j`. -/
theorem nodeConv_shp {c : ℝ} (hc : 2 ≤ c) {Λ R : ℝ} :
    ∀ (m : ℕ) {Λ₁ Λ₂ R₁ R₂ : ℝ}, 0 ≤ Λ₁ → Λ₁ ≤ Λ → 0 ≤ Λ₂ → Λ₂ ≤ Λ → 0 ≤ R₁ → R₁ ≤ R →
    0 ≤ R₂ → R₂ ≤ R →
      ∀ (a b : ℝ → ℝ), (∀ t, 0 ≤ a t) → (∀ t, 0 ≤ b t) → ∀ (j : ℕ) (t : ℝ),
      nodeConv m (fun j k t ↦ a t * Λ₁ ^ k * (rowG c j * R₁ ^ j)) (fun j k t ↦
        b t * Λ₂ ^ k * (rowG c j * R₂ ^ j)) j t ≤
        3 * c ^ 6 * 2 ^ m * (a t * b t) * Λ ^ m * (rowG c j * R ^ j) := by
  intro m
  induction m with
  | zero =>
    intro Λ₁ Λ₂ R₁ R₂ _ _ _ _ hR1 hR1' hR2 hR2' a b ha hb j t
    change ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (a t * Λ₁ ^ 0 * (rowG c i * R₁ ^ i)) *
        (b t * Λ₂ ^ 0 * (rowG c (j - i) * R₂ ^ (j - i))) ≤ _
    have h := rowG_conv hc hR1 hR1' hR2 hR2' j
    have heq : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (a t * Λ₁ ^ 0 * (rowG c i * R₁ ^ i)) *
        (b t * Λ₂ ^ 0 * (rowG c (j - i) * R₂ ^ (j - i))) =
        (a t * b t) * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (rowG c i * R₁ ^ i) *
          (rowG c (j - i) * R₂ ^ (j - i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    have hab := mul_nonneg (ha t) (hb t)
    calc (a t * b t) * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (rowG c i * R₁ ^ i) *
          (rowG c (j - i) * R₂ ^ (j - i))
        ≤ (a t * b t) * (3 * c ^ 6 * (rowG c j * R ^ j)) := mul_le_mul_of_nonneg_left h hab
      _ = _ := by ring
  | succ m ih =>
    intro Λ₁ Λ₂ R₁ R₂ hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2' a b ha hb j t
    have hΛ : 0 ≤ Λ := hΛ1.trans hΛ1'
    have hR : 0 ≤ R := hR1.trans hR1'
    change nodeConv m (fun j k t ↦ a t * Λ₁ ^ k * (rowG c j * R₁ ^ j)) (fun j k t ↦
        b t * Λ₂ ^ (k + 1) * (rowG c j * R₂ ^ j)) j t +
      nodeConv m (fun j k t ↦ b t * Λ₂ ^ k * (rowG c j * R₂ ^ j)) (fun j k t ↦
        a t * Λ₁ ^ (k + 1) * (rowG c j * R₁ ^ j)) j t ≤ _
    have e1 : (fun j k t ↦ b t * Λ₂ ^ (k + 1) * (rowG c j * R₂ ^ j)) =
        fun j k t ↦ (b t * Λ₂) * Λ₂ ^ k * (rowG c j * R₂ ^ j) := by grind
    have e2 : (fun j k t ↦ a t * Λ₁ ^ (k + 1) * (rowG c j * R₁ ^ j)) =
        fun j k t ↦ (a t * Λ₁) * Λ₁ ^ k * (rowG c j * R₁ ^ j) := by grind
    rw [e1, e2]
    have h1 := ih hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2' a (fun t ↦ b t * Λ₂) ha (fun t ↦
        mul_nonneg (hb t) hΛ2) j t
    have h2 := ih hΛ2 hΛ2' hΛ1 hΛ1' hR2 hR2' hR1 hR1' b (fun t ↦ a t * Λ₁) hb (fun t ↦
        mul_nonneg (ha t) hΛ1) j t
    refine (add_le_add h1 h2).trans ?_
    have hsum : a t * (b t * Λ₂) + b t * (a t * Λ₁) ≤ 2 * (a t * b t) * Λ := by
      have := mul_nonneg (ha t) (hb t); nlinarith
    calc 3 * c ^ 6 * 2 ^ m * (a t * (b t * Λ₂)) * Λ ^ m * (rowG c j * R ^ j) +
          3 * c ^ 6 * 2 ^ m * (b t * (a t * Λ₁)) * Λ ^ m * (rowG c j * R ^ j)
        = (3 * c ^ 6 * 2 ^ m * Λ ^ m * (rowG c j * R ^ j)) *
          (a t * (b t * Λ₂) + b t * (a t * Λ₁)) := by ring
      _ ≤ (3 * c ^ 6 * 2 ^ m * Λ ^ m * (rowG c j * R ^ j)) * (2 * (a t * b t) * Λ) :=
          mul_le_mul_of_nonneg_left hsum (by unfold rowG; positivity)
      _ = _ := by ring

end Layer
end BoussinesqBlowup

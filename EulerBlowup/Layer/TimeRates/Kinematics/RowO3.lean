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
import BoussinesqBlowup.Kit.SmoothODE
import EulerBlowup.Layer.Recipe.RowsO3O11.Advection

public import EulerBlowup.Layer.TimeRates.Weights
import CAS.CEGA

/-!
# Time rows of the kinematics and row O3

Time rows of the kinematic data of a ring stage, the wave vector, the linear flow and the amplitude
generator (`timeRows_kin_ring`), and the time version of row O3 of the source table (`trow_O3`),
for the frozen line source of piece `j` under time-dependent envelope bounds on the pieces.
Function time rows pass to sums, products, multiples, linear functionals and `|f|²`
(`trow_O3_s_unq_1_aux_mul`, `trow_O3_s_unq_1_aux_normSq`), and the node path, `1 / r_c` and the
vorticity gradient at the node have time rows (`trow_O3_s_unq_1_aux_xcRows`,
`trow_O3_s_unq_1_aux_rcInv`, `trow_O3_s_unq_1_aux_Hrows`). The node time rows of the radius and of
the inverse radius after `t₁` (`shearDecomp_node_rows_ring_s_for_3_aux_DRows`,
`shearDecomp_node_rows_ring_s_for_3_aux_weightRows`) start the shear decomposition.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Function time rows of the normalised wave vector: `rowG 18 j' gauge L ^ j'`. -/
theorem timeRows_kin_ring_s_unq_4_aux_xi {g : RingGeom} (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hRH : RecipeHyp p R K Nprev Cg)
    (j : ℕ) (L : ℝ) (hBT : BgTimeDataRing κ p B K j L) :
    Layer.FunTimeRows (Icc B.tIn B.τ) (fun s ↦ R.xiN s) (j + 1) (fun j' ↦
      Layer.rowG 18 j' * p.gauge Cg * L ^ j') := by
  obtain ⟨𝓛, h𝓛, h𝓛n⟩ := Layer.timeRows_xi_aux_adj
  have hτ := hRH.wf.tIn_lt
  have hU := uniqueDiffOn_Icc hτ
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hM : 1 ≤ p.M := by
    change 1 ≤ Nat.ceil (1 / p.β ^ 2)
    exact Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by have := p.β_pos; positivity)))
  set A : ℝ → (R2 →L[ℝ] R2) := fun s ↦ -(𝓛 (B.D s)) with hAdef
  have hξode : ∀ s ∈ Icc B.tIn B.τ,
      HasDerivWithinAt (fun s ↦ R.xiN s) (A s (R.xiN s)) (Icc B.tIn B.τ) s := by
    intro s hs
    have h := hasDerivWithinAt_xiN B hRH.wf p.M hM R.Xt R.phase s hs
    have hval : -(ContinuousLinearMap.adjoint (B.D s) (Layer.xiN R.Xt s)) = A s (R.xiN s) := by
      rw [hAdef]; simp only [neg_apply, h𝓛]; rfl
    rw [← hval]; exact h
  have hAC : ContDiffOn ℝ ∞ A (Icc B.tIn B.τ) := (𝓛.contDiff.comp_contDiffOn hBT.planar.smoothD).neg
  have hαA : ∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ, ‖iteratedDerivWithin a A (Icc B.tIn B.τ) s‖ ≤
      2 * L ^ (a + 1) := by
    intro a ha s hs
    have h1 : iteratedDerivWithin a A (Icc B.tIn B.τ) s =
        -(𝓛 (iteratedDerivWithin a (fun s ↦ B.D s) (Icc B.tIn B.τ) s)) := by
      rw [hAdef, show (fun s ↦ -(𝓛 (B.D s))) = -(fun s ↦ 𝓛 (B.D s)) from rfl,
          iteratedDerivWithin_neg]
      congr 1
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        show (fun s ↦ 𝓛 (B.D s)) = 𝓛 ∘ (fun s ↦ B.D s) from rfl,
        ContinuousLinearMap.iteratedFDerivWithin_comp_left 𝓛
          ((hBT.planar.smoothD s hs).of_le (hle a)) hU hs le_rfl]
      rfl
    rw [h1, norm_neg]
    refine (𝓛.le_opNorm _).trans ?_
    exact mul_le_mul h𝓛n (hBT.planar.dtD a ha s hs) (norm_nonneg _) (by norm_num)
  obtain ⟨hξC, hξrows⟩ := Layer.ode_timeRows hτ (fun s ↦ R.xiN s) A hAC hξode j
      (fun a ↦ 2 * L ^ (a + 1))
    (fun a ↦ by positivity) hαA
  refine ⟨hξC, fun j' hj' t ht ↦ ?_⟩
  have hξgeo := Layer.odeBound_geometric (fun a ↦ 2 * L ^ (a + 1)) ‖R.xiN t‖ 2 L (norm_nonneg _)
      (by norm_num) hL1
    (fun a ↦ ⟨by positivity, le_of_eq rfl⟩) j'
  have hξ1 : ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc B.tIn B.τ) t‖ ≤
      ‖R.xiN t‖ * (j'.factorial : ℝ) * (9 * L) ^ j' := by
    refine ((hξrows j' hj' t ht).trans hξgeo).trans (le_of_eq ?_)
    norm_num
  have hψ0 := hRH.gauge.psi0_pos
  have hξX : ‖R.xiN t‖ ≤ p.gauge Cg := by
    have h1 := (hRH.stretch t ht).2
    have h2 : 6.5 / p.psi0 ≤ p.gammaStar := by
      unfold Layer.LayerParams.gammaStar
      exact div_le_div_of_nonneg_right (by norm_num) hψ0.le
    exact h1.trans (h2.trans hRH.gauge.gammaStar)
  have hfact := Layer.timeRows_xi_aux_fact j'
  have hg0 : 0 ≤ p.gauge Cg := (norm_nonneg _).trans hξX
  calc ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc B.tIn B.τ) t‖
      ≤ p.gauge Cg * (j'.factorial : ℝ) * (9 * L) ^ j' := by
        refine hξ1.trans ?_
        gcongr
    _ = ((j'.factorial : ℝ) * 9 ^ j') * p.gauge Cg * L ^ j' := by rw [mul_pow]; ring
    _ ≤ ((j'.factorial : ℝ) * 9 ^ j' * 2) * p.gauge Cg * L ^ j' := by
        have : (j'.factorial : ℝ) * 9 ^ j' ≤ (j'.factorial : ℝ) * 9 ^ j' * 2 := by
          have : (0 : ℝ) ≤ (j'.factorial : ℝ) * 9 ^ j' := by positivity
          linarith
        gcongr
    _ ≤ Layer.rowG 18 j' * p.gauge Cg * L ^ j' := by gcongr

/-- Time rows of the kinematics of a ring stage: past a threshold in `N`, the wave vector, the
linear flow and the amplitude generator are smooth in time, the `a`-th derivative of the generator
being at most `Cb (log N) ^ Cb L ^ (a + 1)`. -/
theorem timeRows_kin_ring (g : RingGeom) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Cx Cb : ℕ → ℝ, (∀ n, 1 ≤ Cx n ∧ 1 ≤ Cb n) ∧ (∀ n n', n ≤ n' → Cb n ≤ Cb n') ∧ ∃ Nthr : ℝ,
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L →
        Layer.FunTimeRows (Icc B.tIn B.τ) (fun s ↦ R.xiN s) (j + 1) (fun j' ↦
          Cx j' * Real.log p.N ^ Cx j' * L ^ j') ∧
        ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) ∧
        (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
            Cb a * Real.log p.N ^ Cb a * L ^ (a + 1)) := by
  obtain ⟨Pp, hPp⟩ := Layer.timeRows_props_aux_perpL
  obtain ⟨ν, hν1, hνi, hνm, hνp, hνP, hνa, hνb⟩ : ∃ ν : ℝ, 1 ≤ ν ∧
      ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ ≤ ν ∧
      ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ ν ∧
      ‖(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : R2 →L[ℝ] ℝ)‖ ≤ ν ∧ ‖Pp‖ ≤ ν ∧
      ‖ContinuousLinearMap.toSpanSingleton ℝ (Layer.ampGen 1 0)‖ ≤ ν ∧
      ‖ContinuousLinearMap.toSpanSingleton ℝ (Layer.ampGen 0 1)‖ ≤ ν := by
    refine ⟨1 + ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ + ‖ContinuousLinearMap.mul ℝ ℝ‖ +
      ‖(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : R2 →L[ℝ] ℝ)‖ + ‖Pp‖ +
      ‖ContinuousLinearMap.toSpanSingleton ℝ (Layer.ampGen 1 0)‖ +
        ‖ContinuousLinearMap.toSpanSingleton ℝ (Layer.ampGen 0 1)‖,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [norm_nonneg (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ),
        norm_nonneg (ContinuousLinearMap.mul ℝ ℝ),
      norm_nonneg (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : R2 →L[ℝ] ℝ), norm_nonneg Pp,
      norm_nonneg (ContinuousLinearMap.toSpanSingleton ℝ (Layer.ampGen 1 0)),
      norm_nonneg (ContinuousLinearMap.toSpanSingleton ℝ (Layer.ampGen 0 1))]
  have hrg : ∀ (c : ℝ) (i : ℕ), 1 ≤ c → 0 ≤ Layer.rowG c i := fun c i hc ↦ by
    unfold Layer.rowG; positivity
  have hrg1 : ∀ (c : ℝ) (i : ℕ), 1 ≤ c → 1 ≤ Layer.rowG c i := fun c i hc ↦ by
    unfold Layer.rowG; exact one_le_pow₀ hc
  set Kn : ℕ → ℝ := fun a ↦ 4 * ν ^ 4 * 4 ^ a * Layer.rowG 18 a * Layer.rowG 2 a *
    (2 ^ (a + 1) * ν * Layer.rowG 18 a ^ 2) ^ a with hKn
  set Kn' : ℕ → ℝ := fun a ↦ (ν ^ 3 * 2 ^ a + ν ^ 2) * Layer.rowG 18 a with hKn'
  have hKn0 : ∀ a, 0 ≤ Kn a := fun a ↦ by
    have := hrg 18 a (by norm_num); have := hrg 2 a (by norm_num); rw [hKn]; positivity
  have hKn'0 : ∀ a, 0 ≤ Kn' a := fun a ↦ by have := hrg 18 a (by norm_num); rw [hKn']; positivity
  have hsum0 : ∀ a : ℕ, ∀ i ∈ Finset.range (a + 1), 0 ≤ Kn i + Kn' i + Cg * (3 * i + 3) :=
    fun a i _ ↦ add_nonneg (add_nonneg (hKn0 i) (hKn'0 i)) (by positivity)
  refine ⟨fun n ↦ Layer.rowG 18 n + Cg, fun a ↦ 1 + ∑ i ∈ Finset.range (a + 1),
      (Kn i + Kn' i + Cg * (3 * i + 3)),
    fun n ↦ ⟨?_, ?_⟩, fun n n' hnn' ↦ ?_, 0, ?_⟩
  · have := hrg1 18 n (by norm_num); linarith
  · have := Finset.sum_nonneg (hsum0 n); linarith
  · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n + 1 ≤ n' + 1))
      (fun i hi _ ↦ hsum0 n' i hi)
    linarith
  intro p _ _ κ B R K Nprev hRH _ j L hBT
  have hτ := hRH.wf.tIn_lt
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := by linarith
  have hg1 : 1 ≤ p.gauge Cg := hRH.gauge.Aflat.1.trans hRH.gauge.Aflat.2
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hlog : 1 ≤ Real.log p.N := hRH.gauge.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hξ := timeRows_kin_ring_s_unq_4_aux_xi p R K Nprev Cg hRH j L hBT
  refine ⟨?_, ?_⟩
  · refine Layer.timeRows_ampGen_aux_mono hξ le_rfl fun n _ ↦ ?_
    change Layer.rowG 18 n * p.gauge Cg * L ^ n ≤
        (Layer.rowG 18 n + Cg) * Real.log p.N ^ (Layer.rowG 18 n + Cg) * L ^ n
    have h1 : Layer.rowG 18 n ≤ Layer.rowG 18 n + Cg := by linarith
    have h2 : p.gauge Cg ≤ Real.log p.N ^ (Layer.rowG 18 n + Cg) := by
      unfold Layer.LayerParams.gauge
      exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith [hrg1 18 n (by norm_num)])
    have := hrg 18 n (by norm_num)
    gcongr
  obtain ⟨hκ0, -, hκinv⟩ := hRH.gauge.kappa
  have hκne : κ ≠ 0 := hκ0.ne'
  set E₂ : R2 →L[ℝ] R2 := Layer.ampGen 0 1 with hE₂
  set genP : ℝ → (R2 →L[ℝ] R2) :=
    fun s ↦ Layer.ampGen (Layer.aCoef B.toBackground R.Xt s) (Layer.bCoef R.Xt s) with hgenP
  set f : ℝ → ℝ := fun s ↦ κ⁻¹ • (B.kappaC s * Layer.bCoef R.Xt s) +
      (-1 : ℝ) • Layer.bCoef R.Xt s with hf
  set G : ℝ → (R2 →L[ℝ] R2) :=
    fun s ↦ genP s + ContinuousLinearMap.toSpanSingleton ℝ E₂ (f s) with hGdef
  have heq : ∀ s ∈ Icc B.tIn B.τ, Layer.ampGen (R.a s) (R.b s) = G s := by
    intro s hs
    obtain ⟨ha, hb⟩ := hRH.exact s hs
    have hb' : R.b s = κ⁻¹ * (B.kappaC s * R.b0 s) := by
      rw [← hb, ← mul_assoc, inv_mul_cancel₀ hκne, one_mul]
    rw [ha, hb', hGdef, hgenP, hf]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, Layer.ampGen_eq_smul_add_smul (R.a0 s),
      Layer.ampGen_eq_smul_add_smul (Layer.aCoef B.toBackground R.Xt s)]
    change Layer.aCoef B.toBackground R.Xt s • Layer.ampGen 1 0 +
        (κ⁻¹ * (B.kappaC s * Layer.bCoef R.Xt s)) •
        Layer.ampGen 0 1 =
      Layer.aCoef B.toBackground R.Xt s • Layer.ampGen 1 0 + Layer.bCoef R.Xt s • Layer.ampGen 0 1 +
        (κ⁻¹ • (B.kappaC s * Layer.bCoef R.Xt s) + (-1 : ℝ) • Layer.bCoef R.Xt s) • E₂
    rw [hE₂]
    module
  have hXi : ∀ a ≤ j + 1, Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦ Layer.xiN R.Xt t) a
      (fun i ↦ Layer.rowG 18 a * p.gauge Cg * L ^ i) := by
    intro a ha
    refine Layer.timeRows_ampGen_aux_mono hξ ha fun n hn ↦ ?_
    show Layer.rowG 18 n * p.gauge Cg * L ^ n ≤ Layer.rowG 18 a * p.gauge Cg * L ^ n
    have h1 := Layer.timeRows_ampGen_aux_rowG_le (c := (18 : ℝ)) (by norm_num) hn
    have := hrg 18 n (by norm_num)
    gcongr
  have hGr : ∀ a ≤ j, Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦ B.toBackground.G t) a
      (fun i ↦ L * L ^ i) := fun a ha ↦
    ⟨hBT.planar.smoothG, fun i hi t ht ↦
      (hBT.planar.dtG i (hi.trans ha) t ht).trans (le_of_eq (pow_succ' L i))⟩
  have hhalf : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hfloor : ∀ t ∈ Icc B.tIn B.τ, (1 / 2 : ℝ) ≤ ‖Layer.xiN R.Xt t‖ ^ 2 := by
    intro t ht
    have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Layer.xiN R.Xt t‖ := (hRH.stretch t ht).1
    rw [← hhalf]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h1 2
  have hF1 : ∀ a : ℕ, 1 ≤ Layer.rowG 18 a * p.gauge Cg := fun a ↦
    one_le_mul_of_one_le_of_one_le (hrg1 18 a (by norm_num)) hg1
  have hF0 : ∀ a : ℕ, 0 ≤ Layer.rowG 18 a * p.gauge Cg := fun a ↦ zero_le_one.trans (hF1 a)
  have hkc : ∀ a ≤ j, Layer.FunTimeRows (Icc B.tIn B.τ) B.kappaC a (fun i ↦ K.P * L ^ i) :=
    fun a ha ↦
    ⟨hBT.smoothKappaC, fun i hi t ht ↦ by
      rw [Real.norm_eq_abs]; exact hBT.dtKappaC i (hi.trans ha) t ht⟩
  have hGrows : ∀ a ≤ j, Layer.FunTimeRows (Icc B.tIn B.τ) G a
      (fun n ↦ (4 * ν ^ 4 * 4 ^ a * (Layer.rowG 18 a * p.gauge Cg) * Layer.rowG 2 a *
          (2 ^ (a + 1) * B.toBackground.Aflat * ν * (Layer.rowG 18 a * p.gauge Cg) ^ 2) ^
            a * L * L ^ n) +
        ν * (|κ⁻¹| * (ν * 2 ^ a * K.P * (ν * (Layer.rowG 18 a * p.gauge Cg))) +
          |(-1 : ℝ)| * (ν * (Layer.rowG 18 a * p.gauge Cg))) *
          L ^ n) := by
    intro a ha
    have hP := Layer.timeRows_ampGen_aux_build B.toBackground R.Xt hτ Pp hPp ν hνi hνm
        hνp hνP hνa hνb
        hν1 a _ L (hF1 a)
      hL1 hRH.gauge.Aflat.1 (hXi a (by omega)) (hGr a ha) hfloor
    have hb0 : Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦ Layer.bCoef R.Xt t) a
        (fun n ↦ ν * (Layer.rowG 18 a * p.gauge Cg) * L ^ n) :=
      Layer.timeRows_ampGen_aux_clm hτ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : R2 →L[ℝ] ℝ)
        (fun t ↦ Layer.xiN R.Xt t) a _ L ν (hF0 a) hL0 hνp (hXi a (by omega))
    have hprod0 := Layer.timeRows_ampGen_aux_bil hτ (ContinuousLinearMap.mul ℝ ℝ) B.kappaC
        (fun t ↦ Layer.bCoef R.Xt t) a
      K.P (ν * (Layer.rowG 18 a * p.gauge Cg)) L ν (zero_le_one.trans K.P_one)
        (by have := hF0 a; positivity) hL0 hνm (hkc a ha) hb0
    have hprod : Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦ B.kappaC t * Layer.bCoef R.Xt t) a
        (fun n ↦ ν * 2 ^ a * K.P * (ν * (Layer.rowG 18 a * p.gauge Cg)) * L ^ n) := hprod0
    have hfrows := (Layer.funTimeRows_add_smul hτ _ _ a _ _
      (Layer.funTimeRows_add_smul hτ _ _ a _ _ hprod hprod κ⁻¹).2
      (Layer.funTimeRows_add_smul hτ _ _ a _ _ hb0 hb0 (-1 : ℝ)).2 (0 : ℝ)).1
    have hfrows' : Layer.FunTimeRows (Icc B.tIn B.τ) f a
        (fun n ↦ (|κ⁻¹| * (ν * 2 ^ a * K.P * (ν * (Layer.rowG 18 a * p.gauge Cg))) +
          |(-1 : ℝ)| * (ν * (Layer.rowG 18 a * p.gauge Cg))) * L ^ n) := by
      refine Layer.timeRows_ampGen_aux_mono hfrows le_rfl fun n _ ↦ le_of_eq ?_
      ring
    have hspan :=
      Layer.timeRows_ampGen_aux_clm hτ (ContinuousLinearMap.toSpanSingleton ℝ E₂) f a _ L ν
      (by have := hF0 a; have := zero_le_one.trans K.P_one; positivity) hL0 hνb hfrows'
    exact (Layer.funTimeRows_add_smul hτ _ _ a _ _ hP hspan (0 : ℝ)).1
  refine ⟨(hGrows 0 (Nat.zero_le _)).1.congr heq, fun a ha s hs ↦ ?_⟩
  rw [iteratedDerivWithin_congr (fun s hs ↦ heq s hs) hs]
  refine ((hGrows a ha).2 a le_rfl s hs).trans ?_
  set Cb : ℝ := 1 + ∑ i ∈ Finset.range (a + 1), (Kn i + Kn' i + Cg * (3 * i + 3)) with hCb
  have hKnCb : Kn a + Kn' a + Cg * (3 * a + 3) ≤ Cb := by
    have h := Finset.single_le_sum (f := fun i ↦ Kn i + Kn' i + Cg * (3 * i + 3))
        (fun i hi ↦ hsum0 a i hi)
      (Finset.mem_range.2 (Nat.lt_succ_self a))
    rw [hCb]; linarith
  have hA1 := hRH.gauge.Aflat.1
  have hAg := hRH.gauge.Aflat.2
  have hPg := hRH.gauge.P
  have hP1 := K.P_one
  have hκg : |κ⁻¹| ≤ p.gauge Cg := by
    rw [abs_of_pos (inv_pos.2 hκ0)]; exact inv_le_of_inv_le₀ (by linarith) hκinv
  have hr18 := hrg 18 a (by norm_num)
  have hr2 := hrg 2 a (by norm_num)
  set gg := p.gauge Cg with hgg
  have h1 : 4 * ν ^ 4 * 4 ^ a * (Layer.rowG 18 a * gg) * Layer.rowG 2 a *
        (2 ^ (a + 1) * B.toBackground.Aflat * ν * (Layer.rowG 18 a * gg) ^ 2) ^ a * L * L ^ a ≤
      Kn a * gg ^ (3 * a + 1) * L ^ (a + 1) := by
    calc 4 * ν ^ 4 * 4 ^ a * (Layer.rowG 18 a * gg) * Layer.rowG 2 a *
          (2 ^ (a + 1) * B.toBackground.Aflat * ν * (Layer.rowG 18 a * gg) ^ 2) ^ a * L * L ^ a
        ≤ 4 * ν ^ 4 * 4 ^ a * (Layer.rowG 18 a * gg) * Layer.rowG 2 a *
          (2 ^ (a + 1) * gg * ν * (Layer.rowG 18 a * gg) ^ 2) ^ a * L * L ^ a := by gcongr
      _ = Kn a * gg ^ (3 * a + 1) * L ^ (a + 1) := by rw [hKn]; ring
  have h1' : ν * (|κ⁻¹| * (ν * 2 ^ a * K.P * (ν * (Layer.rowG 18 a * gg))) +
      |(-1 : ℝ)| * (ν * (Layer.rowG 18 a * gg))) * L ^ a ≤
      Kn' a * gg ^ 3 * L ^ (a + 1) := by
    rw [abs_neg, abs_one, one_mul]
    have hLa : L ^ a ≤ L ^ (a + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hL0 a) hL1
    have hgg3 : gg ≤ gg ^ 3 := by
      calc gg = gg ^ 1 := (pow_one gg).symm
        _ ≤ gg ^ 3 := pow_le_pow_right₀ hg1 (by norm_num)
    calc ν * (|κ⁻¹| * (ν * 2 ^ a * K.P * (ν * (Layer.rowG 18 a * gg))) +
          ν * (Layer.rowG 18 a * gg)) * L ^ a
        ≤ ν * (gg * (ν * 2 ^ a * gg * (ν * (Layer.rowG 18 a * gg))) +
          ν * (Layer.rowG 18 a * gg ^ 3)) *
          L ^ (a + 1) := by
          gcongr
      _ = Kn' a * gg ^ 3 * L ^ (a + 1) := by rw [hKn']; ring
  have hggpow : ∀ m : ℕ, (m : ℝ) ≤ 3 * a + 3 → gg ^ m ≤ Real.log p.N ^ Cb := by
    intro m hm
    rw [hgg]; unfold Layer.LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    refine Real.rpow_le_rpow_of_exponent_le hlog ?_
    have h3 : Cg * (m : ℝ) ≤ Cg * (3 * a + 3) := mul_le_mul_of_nonneg_left hm hCg
    linarith [hKn0 a, hKn'0 a]
  have h2 : gg ^ (3 * a + 1) ≤ Real.log p.N ^ Cb := hggpow (3 * a + 1) (by push_cast; linarith)
  have h2' : gg ^ 3 ≤ Real.log p.N ^ Cb :=
    hggpow 3 (by have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a; push_cast; linarith)
  have hCg3 : 0 ≤ Cg * (3 * (a : ℝ) + 3) := by positivity
  have h3 : Kn a + Kn' a ≤ Cb := by linarith
  calc _ ≤ Kn a * gg ^ (3 * a + 1) * L ^ (a + 1) + Kn' a * gg ^ 3 * L ^ (a + 1) := add_le_add h1 h1'
    _ ≤ Kn a * Real.log p.N ^ Cb * L ^ (a + 1) + Kn' a * Real.log p.N ^ Cb * L ^ (a + 1) := by
        have := hKn0 a; have := hKn'0 a; gcongr
    _ = (Kn a + Kn' a) * Real.log p.N ^ Cb * L ^ (a + 1) := by ring
    _ ≤ Cb * Real.log p.N ^ Cb * L ^ (a + 1) := by gcongr

/-- Function time rows pass to larger bounds. -/
private theorem trow_O3_s_unq_1_aux_mono {a b : ℝ} {f : ℝ → ℝ} {jm : ℕ} {c c' : ℕ → ℝ}
    (hf : Layer.FunTimeRows (Icc a b) f jm c) (h : ∀ n ≤ jm, c n ≤ c' n) :
      Layer.FunTimeRows (Icc a b) f jm c' :=
  ⟨hf.1, fun n hn t ht ↦ (hf.2 n hn t ht).trans (h n hn)⟩

/-- A product has function time rows `2 ^ jm F₁ F₂ X ^ n`. -/
theorem trow_O3_s_unq_1_aux_mul {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) (jm : ℕ) (F₁ F₂ X : ℝ)
    (hF₁ : 0 ≤ F₁) (hF₂ : 0 ≤ F₂) (hX : 0 ≤ X)
    (hf : Layer.FunTimeRows (Icc a b) f jm (fun n ↦ F₁ * X ^ n))
    (hg : Layer.FunTimeRows (Icc a b) g jm (fun n ↦ F₂ * X ^ n)) :
    Layer.FunTimeRows (Icc a b) (fun t ↦ f t * g t) jm (fun n ↦ 2 ^ jm * F₁ * F₂ * X ^ n) := by
  have h := Layer.funTimeRows_bilinear hab (ContinuousLinearMap.mul ℝ ℝ) f g jm (fun n ↦ F₁ * X ^ n)
      (fun n ↦ F₂ * X ^ n)
    (fun n ↦ by positivity) hf hg
  refine trow_O3_s_unq_1_aux_mono h fun n hn ↦ ?_
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (F₁ * X ^ i) * (F₂ * X ^ (n - i)) =
      2 ^ n * F₁ * F₂ * X ^ n := by
    have : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (F₁ * X ^ i) * (F₂ * X ^ (n - i)) =
        (n.choose i : ℝ) * (F₁ * F₂ * X ^ n) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have : X ^ i * X ^ (n - i) = X ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi']
      calc (n.choose i : ℝ) * (F₁ * X ^ i) * (F₂ * X ^ (n - i)) =
            (n.choose i : ℝ) * (F₁ * F₂ * (X ^ i * X ^ (n - i))) := by ring
        _ = _ := by rw [this]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have h2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [h2]; ring
  have hpos : 0 ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (F₁ * X ^ i) * (F₂ * X ^ (n - i)) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  calc ‖ContinuousLinearMap.mul ℝ ℝ‖ * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (F₁ * X ^ i) * (F₂ * X ^ (n - i))
      ≤ 1 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (F₁ * X ^ i) * (F₂ * X ^ (n - i)) :=
        mul_le_mul_of_nonneg_right hB hpos
    _ = 2 ^ n * F₁ * F₂ * X ^ n := by rw [one_mul, hsum]
    _ ≤ 2 ^ jm * F₁ * F₂ * X ^ n := by
        have : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
        have : 0 ≤ F₁ * F₂ * X ^ n := by positivity
        nlinarith

/-- A sum has function time rows `(F₁ + F₂) X ^ n`. -/
theorem trow_O3_s_unq_1_aux_add {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) (jm : ℕ) (F₁ F₂ X : ℝ)
    (hf : Layer.FunTimeRows (Icc a b) f jm (fun n ↦ F₁ * X ^ n))
    (hg : Layer.FunTimeRows (Icc a b) g jm (fun n ↦ F₂ * X ^ n)) :
    Layer.FunTimeRows (Icc a b) (fun t ↦ f t + g t) jm (fun n ↦ (F₁ + F₂) * X ^ n) := by
  have h := (Layer.funTimeRows_add_smul hab f g jm _ _ hf hg 1).1
  exact trow_O3_s_unq_1_aux_mono h fun n _ ↦ by ring_nf; exact le_rfl

/-- A constant multiple `r f` has function time rows `|r| F X ^ n`. -/
theorem trow_O3_s_unq_1_aux_smul {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (jm : ℕ) (F X r : ℝ)
    (hf : Layer.FunTimeRows (Icc a b) f jm (fun n ↦ F * X ^ n)) :
    Layer.FunTimeRows (Icc a b) (fun t ↦ r * f t) jm (fun n ↦ |r| * F * X ^ n) := by
  have h := (Layer.funTimeRows_add_smul hab f f jm _ _ hf hf r).2
  refine ⟨?_, fun n hn t ht ↦ ?_⟩
  · have : (fun t ↦ r * f t) = fun t ↦ r • f t := rfl
    rw [this]; exact h.1
  · have : (fun t ↦ r * f t) = fun t ↦ r • f t := rfl
    rw [this]; refine (h.2 n hn t ht).trans (le_of_eq ?_); ring

/-- Function time rows pass through a linear functional of norm at most 1. -/
private theorem trow_O3_s_unq_1_aux_clm {a b : ℝ} (hab : a < b) (Lm : R2 →L[ℝ] ℝ) (f : ℝ → R2)
    (jm : ℕ) (F X : ℝ)
    (hF : 0 ≤ F) (hX : 0 ≤ X) (hL : ‖Lm‖ ≤ 1)
    (hf : Layer.FunTimeRows (Icc a b) f jm (fun n ↦ F * X ^ n)) :
    Layer.FunTimeRows (Icc a b) (fun t ↦ Lm (f t)) jm (fun n ↦ F * X ^ n) := by
  have h := Layer.funTimeRows_clm hab Lm f jm _ hf
  refine trow_O3_s_unq_1_aux_mono h fun n _ ↦ ?_
  calc ‖Lm‖ * (F * X ^ n) ≤ 1 * (F * X ^ n) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = F * X ^ n := one_mul _

/-- Function time rows of `|f|²`: `2 ^ (jm + 1) F² X ^ n`. -/
private theorem trow_O3_s_unq_1_aux_normSq {a b : ℝ} (hab : a < b) (f : ℝ → R2) (jm : ℕ) (F X : ℝ)
    (hF : 0 ≤ F) (hX : 0 ≤ X)
    (hf : Layer.FunTimeRows (Icc a b) f jm (fun n ↦ F * X ^ n)) :
    Layer.FunTimeRows (Icc a b) (fun t ↦ ‖f t‖ ^ 2) jm (fun n ↦ 2 ^ (jm + 1) * F * F * X ^ n) := by
  have h0 := trow_O3_s_unq_1_aux_clm hab (EuclideanSpace.proj (0 : Fin 2)) f jm F X hF hX (by
    simpa using (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).opNorm_le_bound zero_le_one
      (fun v ↦ by rw [one_mul]; exact (PiLp.norm_apply_le v 0))) hf
  have h1 := trow_O3_s_unq_1_aux_clm hab (EuclideanSpace.proj (1 : Fin 2)) f jm F X hF hX (by
    simpa using (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).opNorm_le_bound zero_le_one
      (fun v ↦ by rw [one_mul]; exact (PiLp.norm_apply_le v 1))) hf
  have hm0 := trow_O3_s_unq_1_aux_mul hab _ _ jm F F X hF hF hX h0 h0
  have hm1 := trow_O3_s_unq_1_aux_mul hab _ _ jm F F X hF hF hX h1 h1
  have hs := trow_O3_s_unq_1_aux_add hab _ _ jm _ _ X hm0 hm1
  have hfun : (fun t ↦ ‖f t‖ ^ 2) = fun t ↦
      (EuclideanSpace.proj (0 : Fin 2) (f t)) * (EuclideanSpace.proj (0 : Fin 2) (f t)) +
      (EuclideanSpace.proj (1 : Fin 2) (f t)) * (EuclideanSpace.proj (1 : Fin 2) (f t)) := by
    funext t
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq, abs_mul_abs_self]
  rw [hfun]
  exact trow_O3_s_unq_1_aux_mono hs fun n _ ↦ le_of_eq (by ring)

/-- The background vorticity is jointly smooth on the window times the half-plane `x 1 > -3 r₀ / 4`.
-/
private theorem trow_O3_s_unq_1_aux_OmLoc {g : RingGeom} (B : NodeBackground g)
    (hwf : B.WellFormed) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
  have hV : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := Ring3D.s_cyl_4_aux_ce_open _
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Set.mem_prod.1 hz
    refine ⟨hz1, ?_⟩
    have h1 := hwf.node_ok z.1 hz1
    unfold RingGeom.NodeOK at h1
    have h2 : |(B.xc z.1) 1| ≤ ‖B.xc z.1‖ := by
      have := PiLp.norm_apply_le (B.xc z.1) 1; rwa [Real.norm_eq_abs] at this
    have hR := g.R₀_le
    have hr := g.r₀_pos
    change 0 < Ring3D.rr g.r₀ (B.xc z.1 + z.2)
    have hz2' : -(3 * g.r₀ / 4) < z.2 1 := hz2
    simp only [Ring3D.rr, PiLp.add_apply]
    linarith [neg_abs_le ((B.xc z.1) 1)]
  first
  |
    have hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      hwf.smoothU.mono hsub
    have hUc : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      fun c ↦ (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hU
    have hD : ∀ c d : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd d (fun y ↦ B.U z.1 y c) z.2)
        (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
      intro c d
      have h :=
        (Kit.fderiv_slice_contDiffOn_open (fun t y ↦ B.U t y c) B.tIn B.τ hwf.tIn_lt _ hV (hUc c)).2
      exact (ContinuousLinearMap.apply ℝ ℝ (e d)).contDiff.comp_contDiffOn h
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ curl2 (B.U z.1) z.2)
          (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
      have : (fun z : ℝ × R2 ↦ curl2 (B.U z.1) z.2) = fun z : ℝ × R2 ↦
          pd 0 (fun y ↦ B.U z.1 y 1) z.2 - pd 1 (fun y ↦ B.U z.1 y 0) z.2 := by funext z; rfl
      rw [this]; exact (hD 1 0).sub (hD 0 1)
    exact hc.congr fun z hz ↦ hwf.Om_eq z.1 (hsub hz).1 z.2 (hsub hz).2

/-- A jointly smooth field equal to the background vorticity on the ball of radius `r₀ / 4`. -/
private theorem trow_O3_s_unq_1_aux_OmCut {g : RingGeom} (B : NodeBackground g)
    (hwf : B.WellFormed) :
    ∃ Om' : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc B.tIn B.τ) Om' ∧
      ∀ s, EqOn (Om' s) (B.Om s) (Metric.ball (0 : R2) (g.r₀ / 4)) := by
  have hr := g.r₀_pos
  have hOm := trow_O3_s_unq_1_aux_OmLoc B hwf
  have hV : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := Ring3D.s_cyl_4_aux_ce_open _
  let φ : ContDiffBump (0 : R2) := ⟨g.r₀ / 4, g.r₀ / 2, by positivity, by linarith⟩
  refine ⟨fun s x ↦ φ x * B.Om s x, ?_, fun s y hy ↦ ?_⟩
  · have hprod : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ φ z.2 * B.Om z.1 z.2)
        (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      (φ.contDiff.comp_contDiffOn contDiffOn_snd).mul hOm
    have hsupp : ∀ s ∈ Icc B.tIn B.τ, tsupport (fun x ↦ φ x * B.Om s x) ⊆
        Metric.closedBall (0 : R2) (g.r₀ / 2) := by
      intro s _
      refine (tsupport_mul_subset_left).trans ?_
      rw [φ.tsupport_eq]
    have hKV : Metric.closedBall (0 : R2) (g.r₀ / 2) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
      change -(3 * g.r₀ / 4) < x 1
      linarith [neg_abs_le (x 1)]
    intro z hz
    obtain ⟨hz1, -⟩ := Set.mem_prod.1 hz
    by_cases hx : z.2 ∈ Ring3D.halfPlane (3 * g.r₀ / 4)
    · have hmem : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ∈
          𝓝[Icc B.tIn B.τ ×ˢ univ] z := by
        refine mem_nhdsWithin.mpr ⟨univ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4), isOpen_univ.prod hV,
            ⟨mem_univ _, hx⟩, ?_⟩
        rintro w ⟨⟨-, hw2⟩, hw3, -⟩
        exact ⟨hw3, hw2⟩
      exact (hprod z ⟨hz1, hx⟩).mono_of_mem_nhdsWithin hmem
    · have hz2 : z.2 ∈ (Metric.closedBall (0 : R2) (g.r₀ / 2))ᶜ := fun h ↦ hx (hKV h)
      have hzero : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∈ (Metric.closedBall (0 : R2) (g.r₀ / 2))ᶜ,
          φ x * B.Om s x = 0 :=
        fun s hs x hx' ↦ image_eq_zero_of_notMem_tsupport (f := fun x ↦ φ x * B.Om s x) fun h ↦
          hx' (hsupp s hs h)
      have hev : (fun w : ℝ × R2 ↦ φ w.2 * B.Om w.1 w.2) =ᶠ[𝓝[Icc B.tIn B.τ ×ˢ univ] z] fun _ ↦
          (0 : ℝ) := by
        have h1 : {w : ℝ × R2 | w.2 ∈ (Metric.closedBall (0 : R2) (g.r₀ / 2))ᶜ} ∈ 𝓝 z :=
          (Metric.isClosed_closedBall.isOpen_compl.preimage continuous_snd).mem_nhds hz2
        filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with w hw hwS
        exact hzero w.1 (Set.mem_prod.1 hwS).1 w.2 hw
      exact contDiffWithinAt_const.congr_of_eventuallyEq hev (hzero z.1 hz1 z.2 hz2)
  · change φ y * B.Om s y = B.Om s y
    rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]

/-- Function time rows of the vorticity gradient `H` at the node, `P² L ^ i`, and of the vorticity
`Ω_c` at the node, `P L ^ i`. -/
theorem trow_O3_s_unq_1_aux_Hrows {g : RingGeom} (p : Layer.LayerParams) {κ : ℝ}
    (B : NodeBackground g)
    (K : Layer.S4Const)
    (jt : ℕ) (L : ℝ) (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K jt L)
    (mcomp : Fin 2) :
    Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦ B.H t mcomp) jt (fun i ↦ K.P ^ 2 * L ^ i) ∧
    Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦ B.OmC t) jt (fun i ↦ K.P * L ^ i) := by
  have hwin : 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by omega
  have hτ := hwf.tIn_lt
  obtain ⟨Om', hOm, hEq⟩ := trow_O3_s_unq_1_aux_OmCut B hwf
  have hsl := Kit.iterPartial_slice_contDiffOn Om' B.tIn B.τ hOm
  have hP1 : 1 ≤ K.P := K.P_one
  have hball : IsOpen (Metric.ball (0 : R2) (g.r₀ / 4)) := Metric.isOpen_ball
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (g.r₀ / 4) :=
    Metric.mem_ball_self (by have := g.r₀_pos; positivity)
  have hsw : ∀ (w : List (Fin 2)) (t : ℝ), iteratedPartialDeriv w (B.Om t) 0 =
      iteratedPartialDeriv w (Om' t) 0 := fun w t ↦
    (BoussinesqBlowup.Evolution.iterPartial_congr hball (hEq t) w h0).symm
  have hsw' : ∀ (w : List (Fin 2)) (i : ℕ) (t : ℝ),
      iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin i (fun s ↦ Om' s y) (Icc B.tIn B.τ) t) 0 =
        iteratedPartialDeriv w (fun y ↦
          iteratedDerivWithin i (fun s ↦ B.Om s y) (Icc B.tIn B.τ) t) 0 := by
    intro w i t
    refine BoussinesqBlowup.Evolution.iterPartial_congr hball (fun y hy ↦ ?_) w h0
    show iteratedDerivWithin i (fun s ↦ Om' s y) (Icc B.tIn B.τ) t =
        iteratedDerivWithin i (fun s ↦ B.Om s y) (Icc B.tIn B.τ) t
    have : (fun s ↦ Om' s y) = fun s ↦ B.Om s y := funext fun s ↦ hEq s hy
    rw [this]
  have hHfun : (fun t ↦ B.H t mcomp) = fun t ↦ iteratedPartialDeriv [mcomp] (Om' t) 0 := by
    funext t
    rw [← hsw]
    fin_cases mcomp <;> simp [NodeBackground.H, e] <;> rfl
  have hL : 0 ≤ L := (zero_le_one.trans hP1).trans hBT.planar.P_le
  constructor
  · rw [hHfun]
    refine ⟨?_, fun i hi t ht ↦ ?_⟩
    · fin_cases mcomp
      · exact (hsl [0]).2 1 0
      · exact (hsl [1]).2 0 1
    · rw [Layer.timeRows_Xt_aux_comm hτ [mcomp] Om' hOm i t ht 0, Real.norm_eq_abs, hsw']
      have hb := hBT.dtOmG i hi t ht 1 hwin
      have : K.P ^ (1 + 1) * L ^ i = K.P ^ 2 * L ^ i := by norm_num
      rw [this] at hb
      exact Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hb [mcomp] (by simp) 0
  · have hfun : (fun t ↦ B.OmC t) = fun t ↦ iteratedPartialDeriv [] (Om' t) 0 := by
      funext t; rw [← hsw]; rfl
    refine ⟨?_, fun i hi t ht ↦ ?_⟩
    · have : (fun t ↦ B.OmC t) = fun t ↦ Analysis.mixedPartial 0 0 (Om' t) 0 := by cas
      rw [this]; exact hsl [] |>.2 0 0
    · rw [hfun, Layer.timeRows_Xt_aux_comm hτ [] Om' hOm i t ht 0, Real.norm_eq_abs, hsw']
      have hb := hBT.dtOmG i hi t ht 0 (by omega)
      have : K.P ^ (0 + 1) * L ^ i = K.P * L ^ i := by norm_num
      rw [this] at hb
      exact Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hb [] (by simp) 0

/-- A constant `c` has function time rows `|c| X ^ i` for `X ≥ 1`. -/
private theorem trow_O3_s_unq_1_aux_const {a b : ℝ} (c X : ℝ) (hX : 1 ≤ X) (jm : ℕ) :
    Layer.FunTimeRows (Icc a b) (fun _ ↦ c) jm (fun i ↦ |c| * X ^ i) := by
  refine ⟨contDiffOn_const, fun i hi t _ ↦ ?_⟩
  rw [iteratedDerivWithin_const]
  split_ifs with h
  · subst h; simp
  · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans hX) _)

/-- Function time rows of the node path: `(r₀ / 8 + 1) L ^ i`. -/
private theorem trow_O3_s_unq_1_aux_xcRows {g : RingGeom} (p : Layer.LayerParams) {κ : ℝ}
    (B : NodeBackground g) (K : Layer.S4Const)
    (jt : ℕ) (L : ℝ) (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K jt L) :
    Layer.FunTimeRows (Icc B.tIn B.τ) B.xc jt (fun i ↦ (g.r₀ / 8 + 1) * L ^ i) := by
  have hr0 : 0 < g.r₀ := g.r₀_pos
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ L := hBT.planar.P_le
  refine ⟨hBT.smoothXc, fun i hi t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    change ‖iteratedDerivWithin 0 B.xc (Icc B.tIn B.τ) t‖ ≤ (g.r₀ / 8 + 1) * L ^ 0
    rw [iteratedDerivWithin_zero, pow_zero, mul_one]
    have h1 := hwf.node_ok t ht
    unfold RingGeom.NodeOK at h1
    linarith [g.R₀_le]
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    change ‖iteratedDerivWithin (i' + 1) B.xc (Icc B.tIn B.τ) t‖ ≤ (g.r₀ / 8 + 1) * L ^ (i' + 1)
    refine (hBT.dtXc i' (by omega) t ht).trans ?_
    calc K.P * L ^ i' ≤ L * L ^ i' := mul_le_mul_of_nonneg_right hPL (pow_nonneg (by linarith) _)
      _ = 1 * L ^ (i' + 1) := by ring
      _ ≤ (g.r₀ / 8 + 1) * L ^ (i' + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)

/-- Function time rows of `1 / r_c`. -/
theorem trow_O3_s_unq_1_aux_rcInv {g : RingGeom} (p : Layer.LayerParams) {κ : ℝ}
    (B : NodeBackground g)
    (K : Layer.S4Const)
    (jt : ℕ) (L : ℝ) (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K jt L) :
    Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦ (B.rc t)⁻¹) jt
      (fun i ↦
        ((7 * g.r₀ / 8)⁻¹ * ((|g.r₀| + (g.r₀ / 8 + 1)) / (7 * g.r₀ / 8)) ^
          jt * Layer.rowG 2 jt) * L ^
        i) := by
  have hτ := hwf.tIn_lt
  have hr0 : 0 < g.r₀ := g.r₀_pos
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hxc := trow_O3_s_unq_1_aux_xcRows p B K jt L hwf hBT
  have hproj : ‖(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)‖ ≤ 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).opNorm_le_bound zero_le_one
      (fun v ↦ by rw [one_mul]; simpa using (PiLp.norm_apply_le v 1))
  have hx1 := trow_O3_s_unq_1_aux_clm hτ (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) B.xc jt _ L
    (by positivity) (by linarith) hproj hxc
  have hrc := trow_O3_s_unq_1_aux_add hτ _ _ jt _ _ L (trow_O3_s_unq_1_aux_const g.r₀ L hL1 jt) hx1
  have hrcfun : (fun t ↦ B.rc t) = fun t ↦
      g.r₀ + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (B.xc t) := by
    rfl
  have hrc' : Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦ B.rc t) jt (fun i ↦
      (|g.r₀| + (g.r₀ / 8 + 1)) * L ^ i) := by
    grind
  have hδ : ∀ t ∈ Icc B.tIn B.τ, 7 * g.r₀ / 8 ≤ B.rc t := by
    intro t ht
    have h1 := hwf.node_ok t ht
    unfold RingGeom.NodeOK at h1
    have h2 : |B.xc t 1| ≤ ‖B.xc t‖ := by
      have := PiLp.norm_apply_le (B.xc t) 1; rwa [Real.norm_eq_abs] at this
    change 7 * g.r₀ / 8 ≤ Ring3D.rr g.r₀ (B.xc t)
    unfold Ring3D.rr
    linarith [neg_abs_le (B.xc t 1), g.R₀_le]
  exact Layer.timeRows_ampGen_aux_inv hτ _ jt _ L _ (by positivity) (by linarith) hδ hrc'

/-- Function time rows of `perp(ξ)_m / |ξ|²` for a wave vector of size at least `2 ^ (-1/2)`. -/
theorem trow_O3_s_unq_1_aux_coef {a b : ℝ} (hab : a < b) (ξ : ℝ → R2) (jm : ℕ) (F X : ℝ)
    (hF : 0 ≤ F) (hX : 0 ≤ X)
    (hξ : Layer.FunTimeRows (Icc a b) ξ jm (fun n ↦ F * X ^ n))
    (hlow : ∀ t ∈ Icc a b, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖ξ t‖)
    (mcomp : Fin 2) :
    Layer.FunTimeRows (Icc a b) (fun t ↦ Layer.perp (ξ t) mcomp * (‖ξ t‖ ^ 2)⁻¹) jm
      (fun n ↦
        2 ^ jm * F * ((1 / 2 : ℝ)⁻¹ *
          (2 ^ (jm + 1) * F * F / (1 / 2)) ^ jm * Layer.rowG 2 jm) * X ^ n) := by
  have hperp : ∃ Lm : R2 →L[ℝ] ℝ, ‖Lm‖ ≤ 1 ∧ ∀ v, Layer.perp v mcomp = Lm v := by
    fin_cases mcomp
    · refine ⟨-(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ), ?_, fun v ↦ ?_⟩
      · rw [norm_neg]
        exact (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).opNorm_le_bound zero_le_one
          (fun v ↦ by rw [one_mul]; simpa using (PiLp.norm_apply_le v 1))
      · simp [Layer.perp, e]
    · refine ⟨(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ), ?_, fun v ↦ ?_⟩
      · exact (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).opNorm_le_bound zero_le_one
          (fun v ↦ by rw [one_mul]; simpa using (PiLp.norm_apply_le v 0))
      · simp [Layer.perp, e]
  obtain ⟨Lm, hLm, hLmv⟩ := hperp
  have h1 : Layer.FunTimeRows (Icc a b) (fun t ↦ Layer.perp (ξ t) mcomp) jm
      (fun n ↦ F * X ^ n) := by
    have := trow_O3_s_unq_1_aux_clm hab Lm ξ jm F X hF hX hLm hξ
    have hfun : (fun t ↦ Layer.perp (ξ t) mcomp) = fun t ↦ Lm (ξ t) := funext fun t ↦ hLmv (ξ t)
    rw [hfun]; exact this
  have h2 := trow_O3_s_unq_1_aux_normSq hab ξ jm F X hF hX hξ
  have hδ : ∀ t ∈ Icc a b, (1 / 2 : ℝ) ≤ ‖ξ t‖ ^ 2 := by
    intro t ht
    have h := hlow t ht
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by cas
    rw [← hsq]; exact pow_le_pow_left₀ h0 h 2
  have h3 := Layer.timeRows_ampGen_aux_inv hab (fun t ↦ ‖ξ t‖ ^ 2) jm
      (2 ^ (jm + 1) * F * F) X (1 / 2)
      (by norm_num) hX hδ h2
  have h4 := trow_O3_s_unq_1_aux_mul hab _ _ jm F _ X hF (by unfold Layer.rowG; positivity) hX h1 h3
  exact h4

/-- Each `Cx j' Λ ^ Cx j'` is at most the same expression with the total `∑ Cx i`. -/
private theorem trow_O3_s_unq_1_aux_sumdom (Cx : ℕ → ℝ) (hCx : ∀ n, 1 ≤ Cx n) (Λ : ℝ)
    (hΛ : 1 ≤ Λ) (jm : ℕ) :
    ∀ j' ≤ jm, Cx j' * Λ ^ Cx j' ≤
      (∑ i ∈ Finset.range (jm + 1), Cx i) * Λ ^ (∑ i ∈ Finset.range (jm + 1), Cx i) := by
  intro j' hj'
  have hle : Cx j' ≤ ∑ i ∈ Finset.range (jm + 1), Cx i :=
    Finset.single_le_sum (f := Cx) (fun i _ ↦ zero_le_one.trans (hCx i))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj'))
  exact mul_le_mul hle (Real.rpow_le_rpow_of_exponent_le hΛ hle)
      (Real.rpow_nonneg (zero_le_one.trans hΛ) _)
    ((zero_le_one.trans (hCx j')).trans hle)

/-- Leibniz rule for time rows of a scalar function times a field: `∑ binom(n, i) AK i Ag (n - i)`.
-/
private theorem trow_O3_s_unq_1_aux_leib {a b : ℝ} (hab : a < b) (Kf : ℝ → ℝ) (g : ℝ → R2 → ℝ)
    (hK : ContDiffOn ℝ ∞ Kf (Icc a b))
    (hg : Layer.EnvSmooth (Icc a b) g) (n m : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (AK Ag : ℕ → ℝ)
    (hAK0 : ∀ i, 0 ≤ AK i) (hAg0 : ∀ i, 0 ≤ Ag i)
    (hKb : ∀ i ≤ n, |iteratedDerivWithin i Kf (Icc a b) t| ≤ AK i)
    (hgb : ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) ≤
      ENNReal.ofReal (Ag i)) :
    Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ Kf s * g s x) (Icc a b) t) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * AK i * Ag (n - i)) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hLeib : (fun x ↦ iteratedDerivWithin n (fun s ↦ Kf s * g s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * iteratedDerivWithin i Kf (Icc a b) t) *
        iteratedDerivWithin (n - i) (fun s ↦ g s x) (Icc a b) t := by
    funext x
    have hKx : ContDiffWithinAt ℝ (n : ℕ) Kf (Icc a b) t :=
      (hK t ht).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ g s x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab g hg x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hU hKx hgx
    have hfg : (fun s ↦ Kf s * g s x) = (fun s ↦ Kf s) * (fun s ↦ g s x) := rfl
    rw [hfg, hmul]
  rw [hLeib]
  have hGs : ∀ i, ContDiff ℝ m (fun x ↦
      iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) := fun i ↦
    (Layer.timeRows_mul_fun_aux_xsmooth hab g hg i t ht).of_le (by exact_mod_cast le_top)
  have hterm : ∀ i ∈ Finset.range (n + 1),
      Analysis.cnorm m (fun x ↦ ((n.choose i : ℝ) * iteratedDerivWithin i Kf (Icc a b) t) *
        iteratedDerivWithin (n - i) (fun s ↦ g s x) (Icc a b) t) ≤
        ENNReal.ofReal ((n.choose i : ℝ) * AK i * Ag (n - i)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine (Layer.cnorm_const_mul_le_of_le (hAg0 _) (hgb (n - i) (by omega)) _).trans
        (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hKb i hi') (by positivity)) (hAg0 _)
  calc Analysis.cnorm m (fun x ↦ ∑ i ∈ Finset.range (n + 1),
      ((n.choose i : ℝ) * iteratedDerivWithin i Kf (Icc a b) t) *
        iteratedDerivWithin (n - i) (fun s ↦ g s x) (Icc a b) t)
      ≤ ∑ i ∈ Finset.range (n + 1),
        Analysis.cnorm m (fun x ↦ ((n.choose i : ℝ) * iteratedDerivWithin i Kf (Icc a b) t) *
          iteratedDerivWithin (n - i) (fun s ↦ g s x) (Icc a b) t) :=
        Analysis.cnorm_finset_sum_le m _ (n + 1) (fun i _ ↦ contDiff_const.mul (hGs _))
    _ ≤ ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal ((n.choose i : ℝ) * AK i * Ag (n - i)) :=
      Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * AK i * Ag (n - i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
          have := hAK0 i; have := hAg0 (n - i); positivity]

/-- `perp(c v)_m = c perp(v)_m`. -/
private theorem trow_O3_s_unq_1_aux_perpSmul (c : ℝ) (v : R2) (mcomp : Fin 2) :
    Layer.perp (c • v) mcomp =
    c * Layer.perp v mcomp := by
  fin_cases mcomp <;> simp [Layer.perp, e]

/-- `perp(c v)_m / |c v|² = c⁻¹ perp(v)_m / |v|²` for `c > 0`. -/
theorem trow_O3_s_unq_1_aux_coefScale (c : ℝ) (hc : 0 < c) (v : R2) (mcomp : Fin 2) :
    Layer.perp (c • v) mcomp / ‖c • v‖ ^ 2 = c⁻¹ * (Layer.perp v mcomp * (‖v‖ ^ 2)⁻¹) := by
  rw [trow_O3_s_unq_1_aux_perpSmul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow,
      div_eq_mul_inv, mul_inv]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp

set_option maxHeartbeats 400000 in
-- 216325 heartbeats: 28 `positivity`, 12 `linarith`; 326-line proof, 14-line statement

/-- Time row O3: given time-dependent envelope bounds on the pieces, the `n`-th time derivative of
the frozen line source of piece `j` satisfies the vorticity time row with exponent `-1`. -/
theorem trow_O3 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O3 (-1) := by
  obtain ⟨Cx, Cb, hCxb1, _, Nk, hkin⟩ := timeRows_kin_ring g β Cg hCg
  refine ⟨Nk, fun m n j hj C₀ ↦ ?_⟩
  obtain ⟨Cxs, hCxs⟩ : ∃ c : ℝ, c = ∑ i ∈ Finset.range (n + 1), Cx i := ⟨_, rfl⟩
  obtain ⟨Fr, hFr⟩ : ∃ c : ℝ, c = (7 * g.r₀ / 8)⁻¹ * ((|g.r₀| + (g.r₀ / 8 + 1)) / (7 * g.r₀ / 8)) ^
      n * Layer.rowG 2 n := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ c : ℝ, c = 2 ^ n * (2 * (2 ^ (n + 2)) ^ n * Layer.rowG 2 n) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ c : ℝ, c = 2 ^ n * cF * Cxs ^ (2 * n + 1) * (2 ^ (n + 1) + 4 ^ n * Fr) *
      (|C₀| + 1) := ⟨_, rfl⟩
  have hr0 : 0 < g.r₀ := g.r₀_pos
  have hCxs1 : 1 ≤ Cxs := by
    rw [hCxs]
    have : Cx 0 ≤ ∑ i ∈ Finset.range (n + 1), Cx i :=
      Finset.single_le_sum (f := Cx) (fun i _ ↦ zero_le_one.trans (hCxb1 i).1)
        (Finset.mem_range.2 (Nat.succ_pos n))
    linarith [(hCxb1 0).1]
  have hFr0 : 0 ≤ Fr := by rw [hFr]; unfold Layer.rowG; positivity
  have hcF0 : 0 ≤ cF := by rw [hcF]; unfold Layer.rowG; positivity
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  refine ⟨A + Cxs * (2 * n + 1) + 3 * |Cg| + |C₀| + 1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT _ hnjt bbar hbbar0 _ hjM hUp l q
  have hGg := hH.gauge
  have hτ := hH.wf.tIn_lt
  have hNe : Real.exp 1 ≤ p.N := hGg.N_ge
  have hN0 : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hLog1 : 1 ≤ Real.log p.N := hGg.one_le_log_N
  have hP1 : 1 ≤ K.P := K.P_one
  have hPG : K.P ≤ (p.gauge Cg) := hGg.P
  have hG1 : 1 ≤ (p.gauge Cg) := hP1.trans hPG
  have hGpow : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := by
    show 0 ≤ Layer.Background.sigma B.toBackground κ; unfold Layer.Background.sigma;
        exact Real.sqrt_nonneg _
  have hν0 : 0 ≤ B.nu κ p.N := by
    show 0 ≤ Layer.Background.nu B.toBackground κ p.N; unfold Layer.Background.nu;
        exact mul_nonneg hN0.le
        (Real.sqrt_nonneg _)
  have hσG : (p.gauge Cg)⁻¹ ≤ B.sigma κ := by
    have hG0 : 0 < (p.gauge Cg) := by linarith
    obtain ⟨hk0, _, hPk⟩ := hGg.kappa
    obtain ⟨hA1, _⟩ := hGg.Aflat
    change (p.gauge Cg)⁻¹ ≤ Layer.Background.sigma B.toBackground κ
    unfold Layer.Background.sigma
    rw [Real.le_sqrt (inv_pos.mpr hG0).le (mul_nonneg hk0.le (by linarith))]
    calc (p.gauge Cg)⁻¹ ^ 2 = (p.gauge Cg)⁻¹ * (p.gauge Cg)⁻¹ := sq _
      _ ≤ (p.gauge Cg)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hG1) (inv_pos.mpr hG0).le
      _ ≤ κ * B.Aflat := by rw [mul_one]; exact hPk.trans (le_mul_of_one_le_right hk0.le hA1)
  have hLLtot : L ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar0 hσ0; linarith
  have hLtot0 : 0 ≤ (L + bbar * B.sigma κ) := hL0.trans hLLtot
  have hBTn : BgTimeDataRing κ p B K n L := bgTimeDataRing_mono hBT hnjt
  have hwin : 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
  obtain ⟨hξ', -, -⟩ := hkin p hpβ hpN R K Nprev hH hA n L hBTn
  have hξ : Layer.FunTimeRows (Icc B.tIn B.τ) (fun s ↦ R.xiN s) n (fun i ↦
      (Cxs * (Real.log p.N) ^ Cxs) * L ^ i) := by
    refine ⟨hξ'.1, fun i hi t ht ↦ (hξ'.2 i (hi.trans (Nat.le_succ n)) t ht).trans ?_⟩
    have := trow_O3_s_unq_1_aux_sumdom Cx (fun k ↦ (hCxb1 k).1) (Real.log p.N) hLog1 n i hi
    rw [hCxs]
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hL0 _)
  have hF0 : 0 ≤ Cxs * (Real.log p.N) ^ Cxs := by positivity
  have hlow : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ :=
    fun t ht ↦ (hH.stretch t ht).1
  have hc := fun mcomp ↦ trow_O3_s_unq_1_aux_coef hτ (fun s ↦ R.xiN s) n
      (Cxs * (Real.log p.N) ^ Cxs) L hF0 hL0 hξ hlow mcomp
  obtain ⟨Fc, hFc⟩ : ∃ cc : ℝ, cc =
      2 ^ n * (Cxs * (Real.log p.N) ^ Cxs) *
      ((1 / 2 : ℝ)⁻¹ * (2 ^ (n + 1) * (Cxs * (Real.log p.N) ^ Cxs) *
        (Cxs * (Real.log p.N) ^ Cxs) / (1 / 2)) ^ n *
    Layer.rowG 2 n) := ⟨_, rfl⟩
  have hFc0 : 0 ≤ Fc := by rw [hFc]; unfold Layer.rowG; positivity
  have hc' : ∀ mcomp : Fin 2, Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦
      Layer.perp (R.xiN t) mcomp * (‖R.xiN t‖ ^ 2)⁻¹) n
      (fun i ↦ Fc * L ^ i) := by intro mcomp; rw [hFc]; exact hc mcomp
  have hFcEq : Fc = cF * (Cxs * (Real.log p.N) ^ Cxs) ^ (2 * n + 1) := by
    rw [hFc, hcF]
    have h2 :
        (2 ^ (n + 1) * (Cxs * (Real.log p.N) ^ Cxs) * (Cxs * (Real.log p.N) ^ Cxs) / (1 / 2 : ℝ)) =
        2 ^ (n + 2) * (Cxs * (Real.log p.N) ^ Cxs) ^ 2 := by ring
    rw [h2, mul_pow, ← pow_mul]
    norm_num
    ring
  obtain ⟨hH0, hOm⟩ := trow_O3_s_unq_1_aux_Hrows p B K n L hH.wf hBTn 0
  obtain ⟨hH1, -⟩ := trow_O3_s_unq_1_aux_Hrows p B K n L hH.wf hBTn 1
  have hrc := trow_O3_s_unq_1_aux_rcInv p B K n L hH.wf hBTn
  rw [← hFr] at hrc
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have h1 := trow_O3_s_unq_1_aux_mul hτ _ _ n (K.P ^ 2) Fc L (by positivity) hFc0 hL0 hH0 (hc' 0)
  have h2 := trow_O3_s_unq_1_aux_mul hτ _ _ n (K.P ^ 2) Fc L (by positivity) hFc0 hL0 hH1 (hc' 1)
  have h3a := trow_O3_s_unq_1_aux_mul hτ _ _ n K.P Fr L hP0 hFr0 hL0 hOm hrc
  have h3b := trow_O3_s_unq_1_aux_mul hτ _ _ n _ Fc L (by positivity) hFc0 hL0 h3a (hc' 1)
  have h3 := trow_O3_s_unq_1_aux_smul hτ _ n _ L (-1) h3b
  have h12 := trow_O3_s_unq_1_aux_add hτ _ _ n _ _ L h1 h2
  have hK' := trow_O3_s_unq_1_aux_add hτ _ _ n _ _ L h12 h3
  obtain ⟨FK, hFKdef⟩ : ∃ cc : ℝ, cc = 2 ^ n * K.P ^ 2 * Fc + 2 ^ n * K.P ^ 2 * Fc +
      |(-1 : ℝ)| * (2 ^ n * (2 ^ n * K.P * Fr) * Fc) := ⟨_, rfl⟩
  have hFK0 : 0 ≤ FK := by rw [hFKdef]; positivity
  obtain ⟨K', hK'def⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      B.H s 0 * (Layer.perp (R.xiN s) 0 * (‖R.xiN s‖ ^ 2)⁻¹) +
      B.H s 1 * (Layer.perp (R.xiN s) 1 * (‖R.xiN s‖ ^ 2)⁻¹) +
      (-1) * (B.OmC s * (B.rc s)⁻¹ * (Layer.perp (R.xiN s) 1 * (‖R.xiN s‖ ^ 2)⁻¹)) := ⟨_, rfl⟩
  have hK'rows : Layer.FunTimeRows (Icc B.tIn B.τ) K' n (fun i ↦ FK * L ^ i) := by
    rw [hK'def, hFKdef]; exact hK'
  obtain ⟨c, hcdef⟩ : ∃ cc : ℝ, cc = ((l : ℝ) * p.N)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hcle : c ≤ p.N⁻¹ := by
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · rw [hcdef, hl0]; simp only [CharP.cast_eq_zero, zero_mul, inv_zero, inv_nonneg]; positivity
    · rw [hcdef, mul_inv]
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
      calc (l : ℝ)⁻¹ * p.N⁻¹ ≤ 1 * p.N⁻¹ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hl1)
            (by positivity)
        _ = p.N⁻¹ := one_mul _
  obtain ⟨Kf, hKfdef⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      if l ≤ (piece Pr p R Nprev j).om.L then c * K' s else 0 := ⟨_, rfl⟩
  have hrow : (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O3).g l q =
      fun s x ↦ Kf s * (piece Pr p R Nprev j).om.g l q s x := by
    funext s x
    change (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q s x = _
    rw [row_O3_s_unq_1_aux_Hline, hKfdef]
    have hpc : (pieceFam Pr p R Nprev j j) = piece Pr p R Nprev j := rfl
    rw [hpc]
    split_ifs with hl
    · rcases Nat.eq_zero_or_pos l with hl0 | hlpos
      · subst hl0
        have hz := (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.2.1 q s
        rw [hz]; simp
      · have hcpos : 0 < (l : ℝ) * p.N := by positivity
        have hxi : R.xi p.N s = p.N • R.xiN s := rfl
        have hsm : ((l : ℝ) • R.xi p.N s) = ((l : ℝ) * p.N) • R.xiN s := by rw [hxi, smul_smul]
        rw [hsm, trow_O3_s_unq_1_aux_coefScale _ hcpos,
            trow_O3_s_unq_1_aux_coefScale _ hcpos, hK'def, hcdef]
        simp only [div_eq_mul_inv]
        ring
    · simp
  have hKfs : ContDiffOn ℝ ∞ Kf (Icc B.tIn B.τ) := by
    rw [hKfdef]; split_ifs
    · exact contDiffOn_const.mul hK'rows.1
    · exact contDiffOn_const
  have hKfrows : ∀ i ≤ n, ∀ t ∈ Icc B.tIn B.τ, |iteratedDerivWithin i Kf (Icc B.tIn B.τ) t| ≤
      FK * p.N⁻¹ * (L + bbar * B.sigma κ) ^ i := by
    intro i hi t ht
    rw [hKfdef]
    split_ifs with hl
    · have h := (trow_O3_s_unq_1_aux_smul hτ K' n FK L c hK'rows).2 i hi t ht
      rw [Real.norm_eq_abs] at h
      refine h.trans ?_
      rw [abs_of_nonneg hc0]
      calc c * FK * L ^ i ≤ p.N⁻¹ * FK * (L + bbar * B.sigma κ) ^ i := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hcle hFK0) (pow_le_pow_left₀ hL0 hLLtot i)
              (pow_nonneg hL0 _) (by positivity)
        _ = FK * p.N⁻¹ * (L + bbar * B.sigma κ) ^ i := by ring
    · rw [iteratedDerivWithin_const]
      split_ifs <;> simp only [abs_zero] <;> positivity
  have hsm := (piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH j hj l q).2.1
  constructor
  · rw [hrow]
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Kf z.1 * (piece Pr p R Nprev j).om.g l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ)
    exact (hKfs.comp contDiffOn_fst fun z hz ↦ (Set.mem_prod.1 hz).1).mul hsm
  intro t ht
  rw [hrow]
  have henv0 : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 (by positivity))
        (Real.rpow_nonneg hN0.le _)
  have hlam : ∀ i ≤ n, Layer.lamPow p (m + i) ≤ Layer.lamPow p (m + n) := by
    intro i hi
    unfold Layer.lamPow
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : (((m + i : ℕ) : ℝ)) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left hi m
    have hβ0 := p.β_pos
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hC₀ : C₀ * (Real.log p.N) ^ C₀ ≤ |C₀| * (Real.log p.N) ^ |C₀| := by
    have hLog0 : 0 ≤ (Real.log p.N) := zero_le_one.trans hLog1
    calc C₀ * (Real.log p.N) ^ C₀ ≤
          |C₀| * (Real.log p.N) ^ C₀ := mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg hLog0 _)
      _ ≤ |C₀| * (Real.log p.N) ^ |C₀| :=
        mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hLog1 (le_abs_self _)) (abs_nonneg _)
  have hlam0 : 0 ≤ Layer.lamPow p (m + n) := by unfold Layer.lamPow; positivity
  have hX0 : 0 ≤ |C₀| * (Real.log p.N) ^ |C₀| * envScale p R j t * Layer.lamPow p (m + n) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hLog1) _)) henv0)
      hlam0
  have hgb : ∀ i ≤ n, Analysis.cnorm m (fun x ↦
      iteratedDerivWithin i (fun s ↦ (piece Pr p R Nprev j).om.g l q s x)
      (Icc B.tIn B.τ) t) ≤ ENNReal.ofReal (B.nu κ p.N * l *
        (|C₀| * (Real.log p.N) ^ |C₀| * envScale p R j t * Layer.lamPow p (m + n)) *
        (L + bbar * B.sigma κ) ^ i) := by
    intro i hi
    have h := (hUp j hj le_rfl i hi m (by omega) t ht l q).2
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν0 (Nat.cast_nonneg l)
    have hlam' := hlam i hi
    have hlam0 : 0 ≤ Layer.lamPow p (m + i) := by unfold Layer.lamPow; positivity
    calc B.nu κ p.N * l * (C₀ * (Real.log p.N) ^ C₀ * (L + bbar * B.sigma κ) ^ i *
        envScale p R j t * Layer.lamPow p (m + i))
        ≤ B.nu κ p.N * l * (|C₀| * (Real.log p.N) ^ |C₀| * (L + bbar * B.sigma κ) ^ i *
          envScale p R j t * Layer.lamPow p (m + n)) := by
          apply mul_le_mul_of_nonneg_left _ hνl
          apply mul_le_mul _ hlam' hlam0 (by positivity)
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC₀ (pow_nonneg hLtot0 _)) henv0
      _ = _ := by ring
  have hleib := trow_O3_s_unq_1_aux_leib hτ Kf (fun s x ↦ (piece Pr p R Nprev j).om.g l q s x)
      hKfs hsm n m t ht
    (fun i ↦ FK * p.N⁻¹ * (L + bbar * B.sigma κ) ^ i)
    (fun i ↦ B.nu κ p.N * l *
      (|C₀| * (Real.log p.N) ^ |C₀| * envScale p R j t * Layer.lamPow p (m + n)) *
      (L + bbar * B.sigma κ) ^ i)
    (fun i ↦ mul_nonneg (mul_nonneg hFK0 (inv_pos.mpr hN0).le) (pow_nonneg hLtot0 _))
    (fun i ↦ mul_nonneg (mul_nonneg (mul_nonneg hν0 (Nat.cast_nonneg l)) hX0) (pow_nonneg hLtot0 _))
      (fun i hi ↦ hKfrows i hi t ht) hgb
  refine hleib.trans ?_
  have hsum : ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (FK * p.N⁻¹ * (L + bbar * B.sigma κ) ^ i) *
      (B.nu κ p.N * l * (|C₀| * (Real.log p.N) ^ |C₀| * envScale p R j t * Layer.lamPow p (m + n)) *
        (L + bbar * B.sigma κ) ^ (n - i)) =
      2 ^ n * (FK * p.N⁻¹) * (B.nu κ p.N * l *
        (|C₀| * (Real.log p.N) ^ |C₀| * envScale p R j t * Layer.lamPow p (m + n))) *
        (L + bbar * B.sigma κ) ^ n := by
    have : ∀ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (FK * p.N⁻¹ * (L + bbar * B.sigma κ) ^ i) *
        (B.nu κ p.N * l * (|C₀| * (Real.log p.N) ^ |C₀| * envScale p R j t *
          Layer.lamPow p (m + n)) *
          (L + bbar * B.sigma κ) ^ (n - i)) =
        (n.choose i : ℝ) * ((FK * p.N⁻¹) *
          (B.nu κ p.N * l * (|C₀| * (Real.log p.N) ^ |C₀| * envScale p R j t *
          Layer.lamPow p (m + n))) * (L + bbar * B.sigma κ) ^ n) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have : (L + bbar * B.sigma κ) ^ i * (L + bbar * B.sigma κ) ^ (n - i) =
          (L + bbar * B.sigma κ) ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi']
      calc _ = (n.choose i : ℝ) * ((FK * p.N⁻¹) *
          (B.nu κ p.N * l * (|C₀| * (Real.log p.N) ^ |C₀| * envScale p R j t *
          Layer.lamPow p (m + n))) * ((L + bbar * B.sigma κ) ^ i * (L + bbar * B.sigma κ) ^ (n -
            i))) := by ring
        _ = _ := by rw [this]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have h2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [h2]; ring
  rw [hsum]
  unfold trowRhsOm
  refine ENNReal.ofReal_le_ofReal ?_
  have hFKle : FK ≤ Fc * (p.gauge Cg) ^ 2 * (2 ^ (n + 1) + 4 ^ n * Fr) := by
    rw [hFKdef, abs_neg, abs_one, one_mul]
    have hP2 : K.P ^ 2 ≤ (p.gauge Cg) ^ 2 := pow_le_pow_left₀ hP0 hPG 2
    have hPG2 : K.P ≤ (p.gauge Cg) ^ 2 := hPG.trans (by nlinarith)
    have e4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    calc 2 ^ n * K.P ^ 2 * Fc + 2 ^ n * K.P ^ 2 * Fc + 2 ^ n * (2 ^ n * K.P * Fr) * Fc
        = 2 ^ (n + 1) * (K.P ^ 2 * Fc) + 4 ^ n * (K.P * (Fr * Fc)) := by rw [e4]; ring
      _ ≤ 2 ^ (n + 1) * ((p.gauge Cg) ^ 2 * Fc) + 4 ^ n * ((p.gauge Cg) ^ 2 * (Fr * Fc)) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hP2 hFc0) (by positivity))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hPG2 (mul_nonneg hFr0 hFc0)) (by positivity))
      _ = Fc * (p.gauge Cg) ^ 2 * (2 ^ (n + 1) + 4 ^ n * Fr) := by ring
  have hLog0 : 0 ≤ (Real.log p.N) := zero_le_one.trans hLog1
  have hFpow : (Cxs * (Real.log p.N) ^ Cxs) ^ (2 * n + 1) =
      Cxs ^ (2 * n + 1) * (Real.log p.N) ^ (Cxs * (2 * n + 1)) := by
    rw [mul_pow, ← Real.rpow_natCast ((Real.log p.N) ^ Cxs), ← Real.rpow_mul hLog0]; push_cast; ring
  have hG3 : (p.gauge Cg) ^ 3 = (Real.log p.N) ^ (3 * Cg) := by
    rw [hGpow, ← Real.rpow_natCast, ← Real.rpow_mul hLog0]; push_cast; ring_nf
  have hexp : (Real.log p.N) ^ (Cxs * (2 * n + 1)) * (Real.log p.N) ^ (3 * Cg) * (Real.log p.N) ^
      |C₀| ≤ (Real.log p.N) ^ (A + Cxs * (2 * n + 1) + 3 * |Cg| + |C₀| + 1) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hLog1
    linarith only [le_abs_self Cg, hA0]
  have hcoef : 2 ^ n * (cF * Cxs ^ (2 * n + 1)) * (2 ^ (n + 1) + 4 ^ n * Fr) * |C₀| ≤
      A + Cxs * (2 * n + 1) + 3 * |Cg| + |C₀| + 1 := by
    rw [hAdef]
    have hpre : 0 ≤ 2 ^ n * cF * Cxs ^ (2 * n + 1) * (2 ^ (n + 1) + 4 ^ n * Fr) := by positivity
    have h1 : 2 ^ n * (cF * Cxs ^ (2 * n + 1)) * (2 ^ (n + 1) + 4 ^ n * Fr) * |C₀| =
        (2 ^ n * cF * Cxs ^ (2 * n + 1) * (2 ^ (n + 1) + 4 ^ n * Fr)) * |C₀| := by ring
    have h2 : (2 ^ n * cF * Cxs ^ (2 * n + 1) * (2 ^ (n + 1) + 4 ^ n * Fr)) * |C₀| ≤
        (2 ^ n * cF * Cxs ^ (2 * n + 1) * (2 ^ (n + 1) + 4 ^ n * Fr)) * (|C₀| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only) hpre
    have h3 : 0 ≤ Cxs * (2 * n + 1) := by positivity
    rw [h1]
    linarith only [h2, h3, abs_nonneg Cg, abs_nonneg C₀]
  have hGσ : 1 ≤ (p.gauge Cg) * B.sigma κ := by
    have hG0 : 0 < (p.gauge Cg) := by linarith
    calc (1 : ℝ) = (p.gauge Cg) * (p.gauge Cg)⁻¹ := by field_simp
      _ ≤ (p.gauge Cg) * B.sigma κ := mul_le_mul_of_nonneg_left hσG hG0.le
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν0 (Nat.cast_nonneg l)
  have key : 2 ^ n * FK * (|C₀| * (Real.log p.N) ^ |C₀|) ≤
      (A + Cxs * (2 * n + 1) + 3 * |Cg| + |C₀| + 1) * (Real.log p.N) ^
        (A + Cxs * (2 * n + 1) + 3 * |Cg| + |C₀| + 1) * B.sigma κ := by
    calc 2 ^ n * FK * (|C₀| * (Real.log p.N) ^ |C₀|)
        ≤ 2 ^ n * (Fc * (p.gauge Cg) ^ 2 * (2 ^ (n + 1) + 4 ^ n * Fr)) *
          (|C₀| * (Real.log p.N) ^ |C₀|) * ((p.gauge Cg) * B.sigma κ) := by
          have h0 : 0 ≤ 2 ^ n * (Fc * (p.gauge Cg) ^ 2 * (2 ^ (n + 1) + 4 ^ n * Fr)) *
              (|C₀| * (Real.log p.N) ^ |C₀|) := by positivity
          calc 2 ^ n * FK * (|C₀| * (Real.log p.N) ^ |C₀|) ≤
                2 ^ n * (Fc * (p.gauge Cg) ^ 2 * (2 ^ (n + 1) + 4 ^ n * Fr)) *
                (|C₀| * (Real.log p.N) ^ |C₀|) := by
                gcongr
            _ = _ * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hGσ h0
      _ = (2 ^ n * (cF * Cxs ^ (2 * n + 1)) * (2 ^ (n + 1) + 4 ^ n * Fr) * |C₀|) *
          ((Real.log p.N) ^ (Cxs * (2 * n + 1)) * (Real.log p.N) ^ (3 * Cg) *
            (Real.log p.N) ^ |C₀|) * B.sigma κ := by
          rw [hFcEq, hFpow, ← hG3]; ring
      _ ≤ (A + Cxs * (2 * n + 1) + 3 * |Cg| + |C₀| + 1) * (Real.log p.N) ^
          (A + Cxs * (2 * n + 1) + 3 * |Cg| + |C₀| + 1) * B.sigma κ := by
          apply mul_le_mul_of_nonneg_right _ hσ0
          exact mul_le_mul hcoef hexp (by positivity) (by positivity)
  calc 2 ^ n * (FK * p.N⁻¹) *
        (B.nu κ p.N * l * (|C₀| * (Real.log p.N) ^ |C₀| * envScale p R j t *
          Layer.lamPow p (m + n))) *
        (L + bbar * B.sigma κ) ^ n
      = B.nu κ p.N * l * ((2 ^ n * FK * (|C₀| * (Real.log p.N) ^ |C₀|)) *
        ((L + bbar * B.sigma κ) ^ n * (envScale p R j t * Layer.lamPow p (m + n)) * p.N⁻¹)) := by
        linarith
    _ ≤ B.nu κ p.N * l * (((A + Cxs * (2 * n + 1) + 3 * |Cg| + |C₀| + 1) *
          (Real.log p.N) ^ (A + Cxs * (2 * n + 1) + 3 * |Cg| + |C₀| + 1) * B.sigma κ) *
          ((L + bbar * B.sigma κ) ^ n * (envScale p R j t * Layer.lamPow p (m + n)) * p.N⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ hνl
        exact mul_le_mul_of_nonneg_right key (by positivity)
    _ = _ := by rw [Real.rpow_neg_one]; ring

/-- Node time rows of the radius `r` at offsets after `t₁`. -/
theorem shearDecomp_node_rows_ring_s_for_3_aux_DRows {g : RingGeom} {κ : ℝ} {p : Layer.LayerParams}
    {B : NodeBackground g} {K' : Layer.S4Const} {i : ℕ} {L : ℝ}
    (hbg : BgTimeDataRing κ p B K' i L) (hwf : B.WellFormed)
    (hPL : K'.P ≤ L) {c : ℝ} (hc : 2 ≤ c) {t₁ : ℝ} (ht₁ : B.tIn ≤ t₁) (ht₁τ : t₁ < B.τ) (mt : ℕ) :
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ g.radN (B.xc t) x) (i + 1) mt
      (fun j m _ ↦ (9 * g.r₀ / 8 + 1) * (1 : ℝ) ^ m * (Layer.rowG c j * L ^ j)) := by
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁
  have hU := uniqueDiffOn_Icc ht₁τ
  have hUe := uniqueDiffOn_Icc hwf.tIn_lt
  have hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hbg.smoothXc
  have hrow1 : ∀ j, 1 ≤ Layer.rowG c j := fun j ↦ one_le_pow₀ (by linarith)
  have hjet0 : ∀ t, iteratedPartialDeriv [] (fun x ↦ g.radN (B.xc t) x) 0 = g.r₀ + B.xc t 1 := by
    intro t; change g.r₀ + (B.xc t + 0) 1 = _; simp
  have hfd : ∀ t, fderiv ℝ (fun x : R2 ↦ g.radN (B.xc t) x) = fun _ ↦
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) := by
    intro t; funext x
    have h : (fun x : R2 ↦ g.radN (B.xc t) x) = fun x ↦
        (g.r₀ + B.xc t 1) + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x := by
      cas
    rw [h, fderiv_const_add]; exact (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).fderiv
  have hjet1 : ∀ t (d : Fin 2), iteratedPartialDeriv [d] (fun x ↦ g.radN (B.xc t) x) = fun _ ↦
      if d = 1 then 1 else 0 := by
    intro t d; funext x
    change fderiv ℝ (fun x : R2 ↦ g.radN (B.xc t) x) x (EuclideanSpace.single d (1 : ℝ)) = _
    rw [hfd t]
    fin_cases d <;> simp
  have hjet2 : ∀ t (d d' : Fin 2) (w : List (Fin 2)),
      iteratedPartialDeriv (d' :: d :: w) (fun x ↦ g.radN (B.xc t) x) = fun _ ↦ 0 := by
    intro t d d' w
    induction w generalizing d d' with
    | nil =>
        change ∂[d'] (iteratedPartialDeriv [d] (fun x ↦ g.radN (B.xc t) x)) = _
        rw [hjet1 t d]; funext x; simp [PDE.partialDeriv]
    | cons d'' w ih =>
        change ∂[d'] (iteratedPartialDeriv (d :: d'' :: w) (fun x ↦ g.radN (B.xc t) x)) = _
        rw [ih d'' d]; funext x; simp [PDE.partialDeriv]
  have hxc1 : ∀ j', 1 ≤ j' → j' ≤ i + 1 → ∀ t ∈ Icc t₁ B.τ,
      |iteratedDerivWithin j' (fun s ↦ g.r₀ + B.xc s 1) (Icc t₁ B.τ) t| ≤ L ^ j' := by
    intro j' hj1 hji t ht
    have hproj : (fun s ↦ B.xc s 1) = (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) ∘ B.xc := rfl
    rw [iteratedDerivWithin_const_add hj1, iteratedDerivWithin_eq_iteratedFDerivWithin, hproj,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left _ ((hxc.mono hera) t ht) hU ht
        (by exact_mod_cast le_top),
      iteratedFDerivWithin_subset hera hU hUe (hxc.of_le (by exact_mod_cast le_top)) ht]
    have hb := hbg.dtXc (j' - 1) (by omega) t (hera ht)
    rw [show j' - 1 + 1 = j' by omega] at hb
    calc |((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ j' B.xc (Icc B.tIn B.τ) t)) fun _ ↦ 1|
        = |(iteratedDerivWithin j' B.xc (Icc B.tIn B.τ) t) 1| := rfl
      _ ≤ ‖iteratedDerivWithin j' B.xc (Icc B.tIn B.τ) t‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 1
      _ ≤ K'.P * L ^ (j' - 1) := hb
      _ ≤ L * L ^ (j' - 1) := mul_le_mul_of_nonneg_right hPL (pow_nonneg (by linarith) _)
      _ = L ^ j' := by rw [← pow_succ', show j' - 1 + 1 = j' by omega]
  refine ⟨⟨1, one_pos, ?_⟩, ?_⟩
  · have h : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g.r₀ + (B.xc z.1 + z.2) 1)
        (Icc t₁ B.τ ×ˢ Metric.ball 0 1) :=
      contDiffOn_const.add ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (((hxc.mono hera).comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1).add contDiffOn_snd))
    exact h
  · intro w hw j' hj' t ht
    have hL0 : 0 ≤ L ^ j' := pow_nonneg (by linarith) _
    have hbig : (1 : ℝ) ≤ (9 * g.r₀ / 8 + 1) * (1 : ℝ) ^ w.length * (Layer.rowG c j' * L ^ j') := by
      have h1 : (1 : ℝ) ≤ Layer.rowG c j' * L ^ j' :=
        one_le_mul_of_one_le_of_one_le (hrow1 j') (one_le_pow₀ hL1)
      have h2 : (1 : ℝ) ≤ 9 * g.r₀ / 8 + 1 := by linarith [g.r₀_pos]
      rw [one_pow, mul_one]; exact one_le_mul_of_one_le_of_one_le h2 h1
    match w, hw with
    | [], _ =>
        simp only [hjet0, List.length_nil]
        rcases Nat.eq_zero_or_pos j' with hj0 | hjpos
        · subst hj0
          rw [iteratedDerivWithin_zero]
          have hnode : ‖B.xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t (hera ht)
          have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
            rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (B.xc t) 1
          have h3 := g.R₀_le
          have h4 := g.r₀_pos
          have h5 := abs_le.1 (h1.trans hnode)
          rw [abs_le]
          have : (9 * g.r₀ / 8 + 1) * (1 : ℝ) ^ 0 * (Layer.rowG c 0 * L ^ 0) ≥ 9 * g.r₀ / 8 := by
            rw [pow_zero, pow_zero, mul_one, mul_one]
            have := hrow1 0; nlinarith [g.r₀_pos]
          constructor <;> nlinarith
        · calc |iteratedDerivWithin j' (fun s ↦ g.r₀ + B.xc s 1) (Icc t₁ B.τ) t| ≤
                L ^ j' := hxc1 j' hjpos hj' t ht
            _ ≤ (9 * g.r₀ / 8 + 1) * (1 : ℝ) ^ 0 * (Layer.rowG c j' * L ^ j') := by
                rw [pow_zero, mul_one]
                have h2 : (1 : ℝ) ≤ 9 * g.r₀ / 8 + 1 := by linarith [g.r₀_pos]
                calc L ^ j' = 1 * (1 * L ^ j') := by ring
                  _ ≤ (9 * g.r₀ / 8 + 1) * (Layer.rowG c j' * L ^ j') :=
                    mul_le_mul h2 (mul_le_mul_of_nonneg_right (hrow1 j') hL0)
                      (by positivity) (by linarith)
    | [d], _ =>
        simp only [hjet1, List.length_singleton]
        have hle1 : |(if j' = 0 then (if d = 1 then (1 : ℝ) else 0) else 0)| ≤ 1 := by grind
        have h0 : (0 : ℝ) ≤ (9 * g.r₀ / 8 + 1) * (1 : ℝ) ^ 1 * (Layer.rowG c j' * L ^ j') := by
          exact zero_le_one.trans hbig
        rw [iteratedDerivWithin_const]
        exact hle1.trans (by simpa using hbig)
    | d' :: d :: w', _ =>
        simp only [hjet2]
        have h0 : (0 : ℝ) ≤ (9 * g.r₀ / 8 + 1) * (1 : ℝ) ^ (d' :: d :: w').length *
            (Layer.rowG c j' * L ^ j') := by
          positivity
        rw [iteratedDerivWithin_const]
        split_ifs <;> simpa using h0

/-- Node time rows of the inverse radius after `t₁`. -/
theorem shearDecomp_node_rows_ring_s_for_3_aux_weightRows {g : RingGeom} {κ : ℝ}
    {p : Layer.LayerParams}
    {B : NodeBackground g} {K' : Layer.S4Const} {i : ℕ} {L : ℝ}
    (hbg : BgTimeDataRing κ p B K' i L) (hwf : B.WellFormed)
    (hPL : K'.P ≤ L) {c : ℝ} (hc : 2 ≤ c) {t₁ : ℝ} (ht₁ : B.tIn ≤ t₁) (ht₁τ : t₁ < B.τ) (mt : ℕ) :
    Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (g.radN (B.xc t) x)⁻¹) (i + 1) mt
      (fun j m _ ↦ (g.r₀ / 2)⁻¹ *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ mt * 1) ^ m *
        (Layer.rowG c j * (3 * c ^ 6 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * L) ^ j)) := by
  have hD := shearDecomp_node_rows_ring_s_for_3_aux_DRows hbg hwf hPL hc ht₁ ht₁τ mt
  have hr := g.r₀_pos
  have hL0 : 0 ≤ L := le_trans (le_trans zero_le_one K'.P_one) hPL
  have hκ : 1 ≤ 2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1) := by
    rw [show 2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1) = 9 / 4 + 2 * g.r₀⁻¹ by field_simp; ring]
    have : 0 ≤ 2 * g.r₀⁻¹ := by positivity
    linarith
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g.radN (B.xc z.1) z.2)
      (Icc t₁ B.τ ×ˢ Metric.ball 0 (g.r₀ / 4)) := by
    have hxc : ContDiffOn ℝ ∞ B.xc (Icc t₁ B.τ) := hbg.smoothXc.mono (Icc_subset_Icc_left ht₁)
    have h : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g.r₀ + (B.xc z.1 + z.2) 1)
        (Icc t₁ B.τ ×ˢ Metric.ball 0 (g.r₀ / 4)) :=
      contDiffOn_const.add ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        ((hxc.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1).add contDiffOn_snd))
    exact h
  have hnode1 : ∀ t ∈ Icc t₁ B.τ, |B.xc t 1| ≤ g.r₀ / 8 := by
    intro t ht
    have hnode : ‖B.xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t (Icc_subset_Icc_left ht₁ ht)
    have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (B.xc t) 1
    linarith [g.R₀_le]
  have hne : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 4), g.radN (B.xc t) x ≠ 0 := by
    intro t ht x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x 1
    have h2 := abs_le.1 (hnode1 t ht); have h3 := abs_le.1 h1
    change g.r₀ + (B.xc t + x) 1 ≠ 0
    rw [PiLp.add_apply]; linarith
  have hδ : ∀ t ∈ Icc t₁ B.τ, 0 < g.r₀ / 2 ∧ g.r₀ / 2 ≤ |g.radN (B.xc t) 0| := by
    intro t ht
    refine ⟨by positivity, ?_⟩
    have h2 := abs_le.1 (hnode1 t ht)
    change g.r₀ / 2 ≤ |g.r₀ + (B.xc t + 0) 1|
    rw [add_zero]
    exact le_trans (by linarith) (le_abs_self _)
  exact Layer.nodeRows_inv_shp ht₁τ hc (le_refl (1 : ℝ)) hL0 hκ hD (by positivity) hsm hne hδ
    (fun t _ ↦ le_of_eq (by field_simp))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)

/-- `1 ≤ 4 8 ^ k Λ` and `Λ ≤ 4 8 ^ k Λ` for `Λ ≥ 1`. -/
theorem shearDecomp_node_rows_ring_s_for_3_aux_grade_one {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    1 ≤ 4 * 8 ^ k * Λ ∧ Λ ≤ 4 * 8 ^ k * Λ := by
  have h8 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
  constructor <;> nlinarith

end Layer
end Ring
end EulerBlowup

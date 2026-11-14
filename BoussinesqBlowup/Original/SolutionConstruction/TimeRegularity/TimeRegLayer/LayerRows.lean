/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanStep
import BoussinesqBlowup.Original.Lit.PotentialTheory
public import BoussinesqBlowup.Original.Layer.TimeRates.Shear.StructuredShear

/-!
# The time rows of a layer from the fan bounds

Defines the reduced structure `ReducedStruct` of order `n`, the time regularity of the reduced
data, and `TimeReg`, everything known about the time derivatives of the fields at order `j`. The
fan bounds give the reduced structure (`reduced_of_fan`), and `timeReg_layer` bounds the time
derivatives of each layer at order `n` from the fan bounds, with rates bounded by the structured
gauge. On the way the recipe's coefficients, amplitudes and site readings are identified with those
of the tower (`timeReg_layer_aux_genDict`, `timeReg_layer_aux_eqOn`), and the generator rows bound
the amplitude generators (`timeReg_layer_aux_genRowsT`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

variable {κ : ℝ} {Pr : Profiles}

open Reg

/-- The time regularity of the reduced data at order `n`: bounded derivatives of `Strue` up to `n`,
of the child tilt in slow time up to `n + 1`, of the dressing errors below `n`, and smoothness of
both. -/
structure ReducedStruct (T : TowerData κ Pr) (n : ℕ) : Prop where
  /-- Bounded derivatives of `Strue`. -/
  strue : ∃ Cpi : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ t ∈ Ico (T.t k) (T.t (k + 1)), t < T.Tstar →
    |iteratedDerivWithin i (T.Strue k) (Ici 0) t| ≤ Cpi
  /-- Bounded slow time derivatives of the child tilt. -/
  childC : ∃ Cpi : ℝ, ∀ i ≤ n + 1, ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
    |iteratedDerivWithin i (fun s' ↦ T.childC k (T.ofSlow k s'))
        (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi
  /-- Bounded slow time derivatives of the dressing errors. -/
  dress : ∃ Cpi : ℝ, ∀ i, i + 1 ≤ n → ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
        T.ofSlow k s < T.Tstar →
    |iteratedDerivWithin i (T.realEps1 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi ∧
    |iteratedDerivWithin i (T.realEps2 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi ∧
    |iteratedDerivWithin i (T.realEps3 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi ∧
    |iteratedDerivWithin i (T.realLam k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi ∧
    |iteratedDerivWithin i (T.realEta k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ Cpi
  /-- `Strue` is smooth on each stage. -/
  strue_smooth : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (T.Strue k) (Icc (T.t k) (T.t (k + 1)))
  /-- The child tilt is smooth in slow time. -/
  childC_smooth : ∀ k, ContDiffOn ℝ ∞ (fun s ↦ T.childC k (T.ofSlow k s))
        (Icc 0 (T.slow k (T.t (k + 1))))

/-- The stage constants of a layer can be raised so that `K.P` is the gauge, keeping the other
constants and all three hypotheses, with `Nprev ≤ K.P`. -/
theorem kinConst_raise {M : ℕ} {B : Background} (p : LayerParams) (R : RecipeKin κ M B)
    (K : S4Const) (Nprev C : ℝ)
    (hS4 : S4Hyp R p K) (hG : GaugeHyp κ p B K Nprev C) (hGl : Layer.S4GlobalHyp B p K) :
    ∃ K' : S4Const, K'.P = p.gauge C ∧ K'.CR' = K.CR' ∧ K'.Tera = K.Tera ∧ K'.CX = K.CX ∧
      S4Hyp R p K' ∧ GaugeHyp κ p B K' Nprev C ∧ Layer.S4GlobalHyp B p K' ∧ Nprev ≤ K'.P := by
  have hP1 : 1 ≤ K.P := K.P_one
  have hPg : K.P ≤ p.gauge C := hG.P
  have hg1 : 1 ≤ p.gauge C := hP1.trans hPg
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  refine ⟨⟨K.CR', p.gauge C, K.Tera, K.CX, K.CR'_pos, hg1, K.Tera_pos, K.CX_pos⟩, rfl, rfl, rfl,
      rfl, ?_, ?_, ?_, hG.Nprev.2⟩
  · exact
      { wf := hS4.wf
        propagator := hS4.propagator
        deform := hS4.deform
        stretch := hS4.stretch
        phaseHX := hS4.phaseHX
        taylorU := fun t ht i k hk ↦ (hS4.taylorU t ht i k hk).trans
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hP0 hPg _))
        taylorTh := fun t ht k hk ↦ (hS4.taylorTh t ht k hk).trans
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hP0 hPg _))
        eraLength := hS4.eraLength }
  · exact
      { N_ge := hG.N_ge
        psi0_le := hG.psi0_le
        CR' := hG.CR'
        P := le_rfl
        Tera := hG.Tera
        CX := hG.CX
        gammaStar := hG.gammaStar
        psi0_pos := hG.psi0_pos
        Aflat := hG.Aflat
        kappa := hG.kappa
        Nprev := hG.Nprev }
  · exact
      { thSupp := fun t ht ↦ (hGl.thSupp t ht).trans (Metric.closedBall_subset_closedBall hPg)
        omSupp := fun t ht ↦ (hGl.omSupp t ht).trans (Metric.closedBall_subset_closedBall hPg)
        thGlobal := fun t ht k hk ↦ (hGl.thGlobal t ht k hk).trans
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hP0 hPg _))
        omGlobal := fun t ht k hk ↦ (hGl.omGlobal t ht k hk).trans
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hP0 hPg _))
        uGlobal := fun t ht i k hk ↦ (hGl.uGlobal t ht i k hk).trans
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hP0 hPg _)) }

/-- The fan bounds of order `n` give the reduced structure of order `n`. -/
theorem reduced_of_fan (T : TowerData κ Pr) (n : ℕ) (hfan : FanBounds T n) : ReducedStruct T n := by
  obtain ⟨C1, h1⟩ := hfan.strue
  obtain ⟨C2, h2⟩ := hfan.leverSlow
  obtain ⟨C3, h3⟩ := hfan.slots
  refine ⟨⟨C1, h1⟩, ⟨C2, fun i hi k s hs ↦ ?_⟩, ⟨C3, fun i hi k s hs _ ↦ ?_⟩,
      hfan.strue_smooth, hfan.childC_smooth⟩
  · have hz : (fun s' ↦ T.childC k (T.ofSlow k s')) = fun s' ↦ T.zOf k s' 0 := by rfl
    rw [hz]; exact h2 i hi k s hs 0 (Or.inl rfl)
  · exact h3 i (by omega) k s hs

/-- Everything known about time derivatives at order `j`: the stirrer's derivatives up to `j + 1`,
`C^k` bounds on the time derivatives up to `j` of the base and of every layer, the structured rate
gauge, and the reduced structure at `j + 1`. -/
structure TimeReg (Cg : ℝ → ℝ) (T : TowerData κ Pr) (j : ℕ) : Prop where
  /-- Bounded derivatives of the stirrer angle up to `j + 1`. -/
  control : ∀ j' ≤ j + 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.Tstar,
    |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ ψbar
  /-- Time derivatives of the base layer in `C^k`. -/
  base : ∀ j' ≤ j, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.Tstar,
    Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.θL 0 τ y else 0) t) ≤
      ENNReal.ofReal C ∧
    Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.omL 0 τ y else 0) t) ≤
      ENNReal.ofReal C ∧
    ∀ i : Fin 2,
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.uL 0 τ y i else 0) t) ≤
        ENNReal.ofReal C
  /-- Time derivatives of every other layer in `C^k`, each with its own constant. -/
  layers_plain : ∀ m, 1 ≤ m → ∀ j' ≤ j, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.Tstar,
    Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) t) ≤
      ENNReal.ofReal C ∧
    Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0) t) ≤
      ENNReal.ofReal C ∧
    ∀ i : Fin 2,
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.uL m τ y i else 0) t) ≤
        ENNReal.ofReal C
  /-- The structured rate gauge at order `j`. -/
  layers_struct : LayersStructGauge Cg T j
  /-- The reduced structure at order `j + 1`. -/
  reduced : ReducedStruct T (j + 1)

/-- The dictionary between a recipe's coefficients and the tower's `aGen`, `bGen` and wave vector.
-/
private theorem timeReg_layer_aux_genDict (T : TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hKin : T.IsKinOn m τ' R) (t : ℝ)
    (ht : t ∈ Icc (T.tIn m) τ') :
    Layer.xiN R.Xt t = T.xiN m t ∧
    Layer.aCoef (T.bg m τ') R.Xt t = T.aGen m t ∧
    Layer.bCoef R.Xt t = T.xiN m t 0 ∧
    Layer.bCoef R.Xt t = ‖T.xiN m t‖ * T.bGen m t := by
  have hm0 : m ≠ 0 := by omega
  have hX : Analysis.Poly.eval (R.Xt t) = T.X m t := funext fun x ↦ hKin.X_eq t ht x
  have hxiN : Layer.xiN R.Xt t = T.xiN m t := by
    unfold Layer.xiN
    rw [TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
    simp only [TowerData.xiN, ite_eq_right hm0]
  have hG : (T.bg m τ').G t = T.Glt m t := by
    simp only [TowerData.Glt, Background.G, TowerData.bg, min_self, min_eq_left ht.2]
  have hA : (T.bg m τ').Aflat = T.Aflat4 m :=
    parked_node_vorticity_aux_aflat T m τ' (ht.1.trans ht.2)
  refine ⟨hxiN, ?_, ?_, ?_⟩
  · unfold Layer.aCoef TowerData.aGen
    rw [hxiN, hG, hA]
  · unfold Layer.bCoef; rw [hxiN]
  · unfold Layer.bCoef TowerData.bGen unitVec
    rw [hxiN]
    by_cases h0 : T.xiN m t = 0
    · simp [h0]
    · rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, one_div,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]

/-- Derivatives of `f P + g Q` from bounds on those of `f` and `g`. -/
private theorem timeReg_layer_aux_genCore {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f g : ℝ → ℝ) (P Q : F')
    (t₁ b A B L : ℝ) (ht : t₁ < b) (n : ℕ)
    (hf : ContDiffOn ℝ ∞ f (Icc t₁ b)) (hg : ContDiffOn ℝ ∞ g (Icc t₁ b))
    (hfr : ∀ a ≤ n, ∀ s ∈ Icc t₁ b, |iteratedDerivWithin a f (Icc t₁ b) s| ≤ A * L ^ a)
    (hgr : ∀ a ≤ n, ∀ s ∈ Icc t₁ b, |iteratedDerivWithin a g (Icc t₁ b) s| ≤ B * L ^ a) :
    ∀ a ≤ n, ∀ s ∈ Icc t₁ b,
      ‖iteratedDerivWithin a (fun s ↦ f s • P + g s • Q) (Icc t₁ b) s‖ ≤
        (A * ‖P‖ + B * ‖Q‖) * L ^ a := by
  intro a ha s hs
  have hu : UniqueDiffOn ℝ (Icc t₁ b) := uniqueDiffOn_Icc ht
  have hf' : ContDiffWithinAt ℝ a f (Icc t₁ b) s := (hf s hs).of_le (by exact_mod_cast le_top)
  have hg' : ContDiffWithinAt ℝ a g (Icc t₁ b) s := (hg s hs).of_le (by exact_mod_cast le_top)
  have h1 : iteratedDerivWithin a (fun s ↦ f s • P + g s • Q) (Icc t₁ b) s =
      iteratedDerivWithin a f (Icc t₁ b) s • P + iteratedDerivWithin a g (Icc t₁ b) s • Q := by
    have e := iteratedDerivWithin_add (h := hu) (hx := hs) (hf'.smul contDiffWithinAt_const)
      (hg'.smul contDiffWithinAt_const) (f := fun s ↦ f s • P) (g := fun s ↦ g s • Q)
    rw [show (fun s ↦ f s • P + g s • Q) = (fun s ↦ f s • P) + (fun s ↦ g s • Q) from rfl, e,
      iteratedDerivWithin_smul_const (h := hu) (hx := hs) hf',
        iteratedDerivWithin_smul_const (h := hu) (hx := hs) hg']
  rw [h1]
  calc ‖iteratedDerivWithin a f (Icc t₁ b) s • P + iteratedDerivWithin a g (Icc t₁ b) s • Q‖
      ≤ ‖iteratedDerivWithin a f (Icc t₁ b) s • P‖ + ‖iteratedDerivWithin a g (Icc t₁ b) s • Q‖ :=
        norm_add_le _ _
    _ = |iteratedDerivWithin a f (Icc t₁ b) s| * ‖P‖ +
        |iteratedDerivWithin a g (Icc t₁ b) s| * ‖Q‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ A * L ^ a * ‖P‖ + B * L ^ a * ‖Q‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hfr a ha s hs) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hgr a ha s hs) (norm_nonneg _))
    _ = (A * ‖P‖ + B * ‖Q‖) * L ^ a := by ring

/-- The amplitude generator is affine in its two coefficients. -/
theorem timeReg_layer_aux_ampGen_affine (a b : ℝ) :
    Layer.ampGen a b = a • (EuclideanSpace.proj (1 : Fin 2)).smulRight (e 0) +
      b • (EuclideanSpace.proj (0 : Fin 2)).smulRight (e 1) := by
  unfold Layer.ampGen
  congr 1 <;> (ext x i; simp [ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm])

/-- Iterated derivatives within `[0, ∞)` agree with those within an interior subinterval. -/
private theorem timeReg_layer_aux_genTransfer {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (f : ℝ → F')
    (a t₁ b b' t : ℝ) (ha : 0 ≤ a) (h1 : a < t₁) (ht1b : t₁ < b) (hbb : b < b') (ht : t ∈ Icc t₁ b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b')) (j : ℕ) :
    iteratedDerivWithin j f (Ici 0) t = iteratedDerivWithin j f (Icc t₁ b) t := by
  have hta : a < t := h1.trans_le ht.1
  have htb : t < b' := ht.2.trans_lt hbb
  have hset : (Ici (0 : ℝ) : Set ℝ) =ᶠ[𝓝 t] (Icc a b' : Set ℝ) := by
    filter_upwards [Ioo_mem_nhds hta htb] with u hu
    apply propext
    exact ⟨fun _ ↦ ⟨hu.1.le, hu.2.le⟩, fun _ ↦ (ha.trans hu.1.le : (0 : ℝ) ≤ u)⟩
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set hset,
      ← iteratedFDerivWithin_subset (Icc_subset_Icc h1.le hbb.le) (uniqueDiffOn_Icc ht1b)
    (uniqueDiffOn_Icc (h1.trans (ht1b.trans hbb))) (hf.of_le (by exact_mod_cast le_top)) ht]

/-- Bounds on the derivatives of the amplitude generator of a layer from the rows of `aGen` and
`bGen`. -/
private theorem timeReg_layer_aux_genRows (T : TowerData κ Pr) (n m : ℕ) (hm : 1 ≤ m)
    (a₀ t₁ b b' Cgen cξ L : ℝ) (ha₀ : 0 ≤ a₀) (ha₁ : a₀ < t₁) (ht₁b : t₁ < b) (hbb : b < b')
    (hgenA : ∀ a ≤ n, ∀ s ∈ Icc t₁ b, |iteratedDerivWithin a (T.aGen m) (Ici 0) s| ≤ Cgen)
    (hCgen : 0 ≤ Cgen)
    (haGen : ContDiffOn ℝ ∞ (T.aGen m) (Icc a₀ b'))
    (hξs : ContDiffOn ℝ ∞ (T.xiN m) (Icc t₁ b))
    (hξ : ∀ a ≤ n, ∀ s ∈ Icc t₁ b, ‖iteratedDerivWithin a (T.xiN m) (Icc t₁ b) s‖ ≤ cξ * L ^ a)
    (hL : 1 ≤ L)
    (R : RecipeKin κ (T.P m).M (T.bg m b)) (hKin : T.IsKinOn m b R) (htIn : T.tIn m ≤ t₁) :
    ∀ a ≤ n, ∀ s ∈ Icc t₁ b,
      ‖iteratedDerivWithin a (fun s ↦
        Layer.ampGen (Layer.aCoef (T.bg m b) R.Xt s) (Layer.bCoef R.Xt s))
        (Icc t₁ b) s‖ ≤
        (Cgen * ‖(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0)‖ +
          cξ * ‖(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ)‖ *
            ‖(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1)‖) * L ^ a := by
  set P : R2 →L[ℝ] R2 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0)
  set Q : R2 →L[ℝ] R2 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) with hQ
  set π₀ : R2 →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ)
  intro a ha s hs
  have hEq : EqOn (fun s ↦ Layer.ampGen (Layer.aCoef (T.bg m b) R.Xt s) (Layer.bCoef R.Xt s))
      (fun s ↦ T.aGen m s • P + π₀ (T.xiN m s) • Q) (Icc t₁ b) := by
    intro u hu
    obtain ⟨-, ha', hb', -⟩ := timeReg_layer_aux_genDict T m hm b R hKin u ⟨htIn.trans hu.1, hu.2⟩
    change Layer.ampGen (Layer.aCoef (T.bg m b) R.Xt u) (Layer.bCoef R.Xt u) =
        T.aGen m u • P + π₀ (T.xiN m u) • Q
    rw [timeReg_layer_aux_ampGen_affine, ha', hb']
    rfl
  rw [iteratedDerivWithin_congr hEq hs]
  have hu : UniqueDiffOn ℝ (Icc t₁ b) := uniqueDiffOn_Icc ht₁b
  have hf : ContDiffOn ℝ ∞ (T.aGen m) (Icc t₁ b) := haGen.mono (Icc_subset_Icc ha₁.le hbb.le)
  have hg : ContDiffOn ℝ ∞ (fun s ↦ π₀ (T.xiN m s)) (Icc t₁ b) := π₀.contDiff.comp_contDiffOn hξs
  have hfr : ∀ a ≤ n, ∀ s ∈ Icc t₁ b, |iteratedDerivWithin a (T.aGen m) (Icc t₁ b) s| ≤
      Cgen * L ^ a := by
    intro a' ha' u hu'
    rw [← timeReg_layer_aux_genTransfer (T.aGen m) a₀ t₁ b b' u ha₀ ha₁ ht₁b hbb hu' haGen a']
    have h1 : (1 : ℝ) ≤ L ^ a' := one_le_pow₀ hL
    calc |iteratedDerivWithin a' (T.aGen m) (Ici 0) u| ≤ Cgen := hgenA a' ha' u hu'
      _ = Cgen * 1 := (mul_one _).symm
      _ ≤ Cgen * L ^ a' := mul_le_mul_of_nonneg_left h1 hCgen
  have hgr : ∀ a ≤ n, ∀ s ∈ Icc t₁ b,
      |iteratedDerivWithin a (fun s ↦ π₀ (T.xiN m s)) (Icc t₁ b) s| ≤ cξ * ‖π₀‖ * L ^ a := by
    intro a' ha' u hu'
    have hcd : ContDiffWithinAt ℝ a' (T.xiN m) (Icc t₁ b) u :=
      (hξs u hu').of_le (by exact_mod_cast le_top)
    rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      show (fun s ↦ π₀ (T.xiN m s)) = π₀ ∘ T.xiN m from rfl]
    calc ‖iteratedFDerivWithin ℝ a' (π₀ ∘ T.xiN m) (Icc t₁ b) u‖
        ≤ ‖π₀‖ * ‖iteratedFDerivWithin ℝ a' (T.xiN m) (Icc t₁ b) u‖ :=
          π₀.norm_iteratedFDerivWithin_comp_left hcd hu hu' le_rfl
      _ = ‖π₀‖ * ‖iteratedDerivWithin a' (T.xiN m) (Icc t₁ b) u‖ := by
          rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      _ ≤ ‖π₀‖ * (cξ * L ^ a') := mul_le_mul_of_nonneg_left (hξ a' ha' u hu') (norm_nonneg _)
      _ = cξ * ‖π₀‖ * L ^ a' := by ring
  have := timeReg_layer_aux_genCore (T.aGen m) (fun s ↦ π₀ (T.xiN m s)) P Q t₁ b Cgen
      (cξ * ‖π₀‖) L ht₁b n hf hg
    hfr hgr a ha s hs
  exact this

/-- `aGen` is smooth when the amplitude generator is. -/
private theorem timeReg_layer_aux_aGen_smooth (T : TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (b' : ℝ)
    (R' : RecipeKin κ (T.P m).M (T.bg m b')) (hKin' : T.IsKinOn m b' R')
    (hsm : ContDiffOn ℝ ∞ (fun s ↦
      Layer.ampGen (Layer.aCoef (T.bg m b') R'.Xt s) (Layer.bCoef R'.Xt s)) (Icc (T.tIn m) b')) :
    ContDiffOn ℝ ∞ (T.aGen m) (Icc (T.tIn m) b') := by
  set ρ : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ R2 (e 1)) with hρ
  have hread : ∀ a b : ℝ, ρ (Layer.ampGen a b) = a := by
    intro a b
    simp [hρ, Layer.ampGen, ContinuousLinearMap.smulRight_apply, e]
  have hEq : EqOn (T.aGen m) (fun s ↦
      ρ (Layer.ampGen (Layer.aCoef (T.bg m b') R'.Xt s) (Layer.bCoef R'.Xt s))) (Icc
        (T.tIn m) b') := by
    intro s hs
    obtain ⟨-, ha', -, -⟩ := timeReg_layer_aux_genDict T m hm b' R' hKin' s hs
    change T.aGen m s = ρ (Layer.ampGen (Layer.aCoef (T.bg m b') R'.Xt s) (Layer.bCoef R'.Xt s))
    rw [hread, ha']
  exact (ρ.contDiff.comp_contDiffOn hsm).congr hEq

/-- The generator rows of a planar tower bound the amplitude generators uniformly after the
manoeuvre starts: up to order `n` by one constant `C`, the constant of the generator rows times
the sum over the orders up to `n` of the bounds on the fan sums. -/
theorem timeReg_layer_genRowsT_of_core {NStar : ℝ → ℝ} {T : TowerData κ Pr}
    (hT : TowerSpecCore NStar T)
    (hSF : StaircaseFacts T) (n : ℕ) (hgen : T.GenRows n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, 1 ≤ m → ∀ k', m ≤ k' → ∀ a ≤ n,
      ∀ s ∈ Icc (T.manStart (m + 1)) (T.t (k' + 1)),
        |iteratedDerivWithin a (T.aGen m) (Ici 0) s| ≤ C := by
  obtain ⟨Cgen, hC⟩ := hgen
  have hFS := fan_sched NStar T hT
  choose Ξf hΞf using hFS.xi_sum
  have hΞf0 : ∀ a, 0 ≤ Ξf a := fun a ↦ by simpa using hΞf a 0
  set Ξ : ℝ := ∑ a ∈ Finset.range (n + 1), Ξf a
  have hΞa : ∀ a ≤ n, Ξf a ≤ Ξ := fun a ha ↦
    Finset.single_le_sum (f := Ξf) (fun i _ ↦ hΞf0 i) (Finset.mem_range.2 (by omega))
  have hterm0 : ∀ m' a, 0 ≤ T.psi0 (m' + 1) * T.varpiS m' ^ a := fun m' a ↦
    mul_nonneg (hFS.pos m').1.le (pow_nonneg (hFS.pos m').2.le _)
  have hpart : ∀ a l k, ∑ m' ∈ Finset.Icc l k, T.psi0 (m' + 1) * T.varpiS m' ^ a ≤ Ξf a := by
    intro a l k
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ hterm0 x a)
        (hΞf a (k + 1))
    rw [Finset.mem_Icc] at hx; exact Finset.mem_range.2 (by omega)
  refine ⟨max Cgen 0 * Ξ, mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun a _ ↦ hΞf0 a), ?_⟩
  intro m hm k' _ a ha s hs
  have htm : T.t m < T.manStart (m + 1) := by
    have := ((hT.state (m + 1) (by omega)).man_mem (m + 1) (by omega) le_rfl).1
    simpa using this
  obtain ⟨k, hmk, _, hsk⟩ : ∃ k, m ≤ k ∧ k ≤ k' + 1 ∧ s ∈ Ico (T.t k) (T.t (k + 1)) := by
    classical
    have hlt2 : s < T.t (k' + 2) := hs.2.trans_lt (hSF.t_strictMono (by omega))
    have hex : ∃ j, s < T.t j := ⟨k' + 2, hlt2⟩
    have hj₀s : s < T.t (Nat.find hex) := Nat.find_spec hex
    have hj₀le : Nat.find hex ≤ k' + 2 := Nat.find_le hlt2
    have hmj : m + 1 ≤ Nat.find hex := by
      by_contra h
      push Not at h
      have : T.t (Nat.find hex) ≤ T.t m := hSF.t_strictMono.monotone (by omega)
      linarith [hs.1]
    refine ⟨Nat.find hex - 1, by omega, by omega, ?_, ?_⟩
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at hmin; exact hmin
    · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hj₀s
  have hk1 : 1 ≤ k := hm.trans hmk
  have hsT : s < T.Tstar := hsk.2.trans (hSF.t_lt (k + 1))
  have hrow := (hC a ha k hk1 m hm hmk s hsk hsT).2
  calc |iteratedDerivWithin a (T.aGen m) (Ici 0) s|
      ≤ Cgen * ∑ m' ∈ Finset.Icc (m - 1) k, T.psi0 (m' + 1) * T.varpiS m' ^ a := hrow
    _ ≤ max Cgen 0 * ∑ m' ∈ Finset.Icc (m - 1) k, T.psi0 (m' + 1) * T.varpiS m' ^ a :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun x _ ↦ hterm0 x a)
    _ ≤ max Cgen 0 * Ξ := mul_le_mul_of_nonneg_left ((hpart a _ _).trans (hΞa a ha))
        (le_max_right _ _)

/-- The generator rows of `GenRows` give uniform bounds on the derivatives of `aGen` after each
manoeuvre start. -/
private theorem timeReg_layer_aux_genRowsT (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (n : ℕ)
    (hgen : T.GenRows n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, 1 ≤ m → ∀ k', m ≤ k' → ∀ a ≤ n,
      ∀ s ∈ Icc (T.manStart (m + 1)) (T.t (k' + 1)),
        |iteratedDerivWithin a (T.aGen m) (Ici 0) s| ≤ C :=
  timeReg_layer_genRowsT_of_core hT.toCore (staircase_facts NStar Cg T hT) n hgen

/-- The ramp, growth, `whatD`, wave vector and `ν` of a matching recipe are those of the tower. -/
private theorem timeReg_layer_aux_ident (T : TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hKin : T.IsKinOn m τ' R) (t : ℝ)
    (ht : t ∈ Icc (T.tIn m) τ') :
    Layer.ramp Pr (T.bg m τ') (T.N (m - 1)) t = T.ramp m t ∧ R.growth t = T.growth m t ∧
    R.whatD t = T.whatD m t ∧
      R.xi (T.P m).N t = T.xi m t ∧ (T.bg m τ').nu κ (T.P m).N = T.nu m := by
  obtain ⟨hramp, hgr, hwh, hxi⟩ := parked_site_grad_aux_ident T m hm τ' R hKin t ht
  exact ⟨congrFun hramp t, hgr, hwh, hxi,
      (parked_node_vorticity_aux_ident T m hm τ' R hKin t ht).2.2.2⟩

/-- The recipe's amplitudes and rate agree with the tower's after parking. -/
private theorem timeReg_layer_aux_amps (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ) (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hKin : T.IsKinOn m τ' R)
    (hAmp : AmpBound (T.P m) R) (t : ℝ) (ht : t ∈ Icc (T.tIn m) τ') (htm : T.t m ≤ t) :
    R.growth t * (T.P m).thetaSeed * ‖R.xi (T.P m).N t‖ = T.Agrad m t ∧
    |R.Omega (T.P m).N (Layer.ramp Pr (T.bg m τ') (T.N (m - 1))) (T.P m).thetaSeed t| =
        |T.Omega m t| ∧
    (T.bg m τ').sigma κ = Real.sqrt (κ * T.Aflat4 m) ∧ R.xi (T.P m).N t = T.xi m t := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨hramp, hgr, hwh, hxi, hnu⟩ := timeReg_layer_aux_ident T m hm τ' R hKin t ht
  have hramp1 : T.ramp m t = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := (hT.state m hm).1.ramp_end m hm le_rfl
    have hNprev : 0 < T.N (m - 1) := by
      unfold TowerData.N
      split
      · have h1 := hT.base.N0_ge
        have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
        rw [h2] at h1
        have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
        linarith
      · exact Real.exp_pos _
    have hdt : (T.N (m - 1))⁻¹ ≤ t - T.tIn m := by linarith
    calc (1 : ℝ) = T.N (m - 1) * (T.N (m - 1))⁻¹ := by field_simp
      _ ≤ T.N (m - 1) * (t - T.tIn m) := mul_le_mul_of_nonneg_left hdt hNprev.le
  have hera : t ∈ Icc (T.bg m τ').tIn (T.bg m τ').τ := ht
  have hgr0 : 0 ≤ R.growth t := (hAmp t hera).1
  have hRO : R.Omega (T.P m).N (Layer.ramp Pr (T.bg m τ') (T.N (m - 1))) (T.P m).thetaSeed t =
      T.nu m * ((T.P m).thetaSeed * R.whatD t) := by
    simp only [RecipeKin.Omega]; rw [hnu, hramp, hramp1]; ring
  have hTT : |T.Theta m t| = (T.P m).thetaSeed * R.growth t := by
    simp only [TowerData.Theta, ite_eq_right hm0, TowerData.sgnAmp, hramp1, ← hgr]
    rw [show (-1 : ℝ) * (1 * (T.P m).thetaSeed * R.growth t) =
        -((T.P m).thetaSeed * R.growth t) by ring,
      abs_neg,
        abs_of_nonneg
        (by have : 0 < (T.P m).thetaSeed := Real.rpow_pos_of_pos (Real.exp_pos _ : 0 < (T.P m).N)
             (-(1 : ℝ) - (T.P m).m0); positivity)]
  have hTO : |T.Omega m t| =
      |R.Omega (T.P m).N (Layer.ramp Pr (T.bg m τ') (T.N (m - 1))) (T.P m).thetaSeed t| := by
    rw [hRO]
    simp only [TowerData.Omega, ite_eq_right hm0, TowerData.sgnAmp, hramp1, ← hwh]
    rw [show (-1 : ℝ) * (T.nu m * (1 * (T.P m).thetaSeed * R.whatD t)) =
      -(T.nu m * ((T.P m).thetaSeed * R.whatD t)) by ring, abs_neg]
  refine ⟨?_, hTO.symm, ?_, hxi⟩
  · rw [hxi]; unfold TowerData.Agrad; rw [hTT]; ring
  · unfold Background.sigma; rw [parked_node_vorticity_aux_aflat T m τ' (ht.1.trans ht.2)]

/-- Iterated derivatives within `[0, ∞)` at interior points equal those of any function agreeing on
the interval. -/
theorem timeReg_layer_aux_transfer_open {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (f g : ℝ → F')
    (a b t : ℝ) (ha : 0 ≤ a) (ht : t ∈ Ioo a b) (hfg : EqOn f g (Icc a b)) (j : ℕ) :
    iteratedDerivWithin j f (Ici 0) t = iteratedDerivWithin j g (Icc a b) t := by
  have hset : (Ici (0 : ℝ) : Set ℝ) =ᶠ[𝓝 t] (Icc a b : Set ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    apply propext
    exact ⟨fun _ ↦ ⟨hu.1.le, hu.2.le⟩, fun _ ↦ (ha.trans hu.1.le : (0 : ℝ) ≤ u)⟩
  have h1 : iteratedDerivWithin j f (Ici 0) t = iteratedDerivWithin j f (Icc a b) t := by
    unfold iteratedDerivWithin; rw [iteratedFDerivWithin_congr_set hset]
  rw [h1]
  exact iteratedDerivWithin_congr hfg ⟨ht.1.le, ht.2.le⟩

/-- The same transfer to a subinterval. -/
theorem timeReg_layer_aux_transfer_sub {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (f g : ℝ → F')
    (a t₁ b t : ℝ) (ha : 0 ≤ a) (h1 : a < t₁) (ht : t ∈ Icc t₁ b) (htb : t < b)
    (hfg : EqOn f g (Icc a b))
    (hg : ContDiffOn ℝ ∞ g (Icc a b)) (j : ℕ) :
    iteratedDerivWithin j f (Ici 0) t = iteratedDerivWithin j g (Icc t₁ b) t := by
  rw [timeReg_layer_aux_transfer_open f g a b t ha ⟨h1.trans_le ht.1, htb⟩ hfg j]
  have ht1b : t₁ < b := lt_of_le_of_lt ht.1 htb
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_subset (Icc_subset_Icc h1.le le_rfl) (uniqueDiffOn_Icc ht1b)
      (uniqueDiffOn_Icc (h1.trans ht1b))
    (hg.of_le (by exact_mod_cast le_top)) ht]

/-- The tower's amplitudes are the negatives of the recipe's. -/
private theorem timeReg_layer_aux_ident2 (T : TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (t' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m t'))
    (hKin : T.IsKinOn m t' R)
    (hreal : ∀ s ∈ Icc (T.tIn m) t', ∀ x, T.θL m s x = thetaLayer Pr (T.P m) R (T.N (m - 1)) s x ∧
      T.omL m s x = omegaLayer Pr (T.P m) R (T.N (m - 1)) s x ∧
      T.uL m s x = uLayer Pr (T.P m) R (T.N (m - 1)) s x) :
    ∀ s ∈ Icc (T.tIn m) t',
      Reg.siteG T m s = siteGrad (thetaLayer Pr (T.P m) R (T.N (m - 1)) s) ∧
      Reg.siteD T m s = fderiv ℝ (uLayer Pr (T.P m) R (T.N (m - 1)) s) 0 ∧
      T.xi m s = R.xi (T.P m).N s ∧
      T.Theta m s = -R.Theta (Layer.ramp Pr (T.bg m t') (T.N (m - 1))) (T.P m).thetaSeed s ∧
      T.Omega m s = -R.Omega (T.P m).N (Layer.ramp Pr (T.bg m t') (T.N (m - 1)))
        (T.P m).thetaSeed s := by
  intro s hs
  have hm0 : m ≠ 0 := by omega
  obtain ⟨hramp, hgr, hwh, hxi, hnu⟩ := timeReg_layer_aux_ident T m hm t' R hKin s hs
  have hθ : T.θL m s = thetaLayer Pr (T.P m) R (T.N (m - 1)) s := funext fun x ↦ (hreal s hs x).1
  have hu : T.uL m s = uLayer Pr (T.P m) R (T.N (m - 1)) s := funext fun x ↦ (hreal s hs x).2.2
  refine ⟨by unfold Reg.siteG; rw [hθ], by unfold Reg.siteD; rw [hu], hxi.symm, ?_, ?_⟩
  · simp only [TowerData.Theta, ite_eq_right hm0, TowerData.sgnAmp,
        RecipeKin.Theta, hramp, hgr]; ring
  · simp only [TowerData.Omega, ite_eq_right hm0, TowerData.sgnAmp,
        RecipeKin.Omega, hramp, hwh, hnu]; ring

/-- The tower's site readings agree with the recipe's on the stage. -/
private theorem timeReg_layer_aux_eqOn (T : TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (t' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m t'))
    (hKin : T.IsKinOn m t' R)
    (hreal : ∀ s ∈ Icc (T.tIn m) t', ∀ x, T.θL m s x = thetaLayer Pr (T.P m) R (T.N (m - 1)) s x ∧
      T.omL m s x = omegaLayer Pr (T.P m) R (T.N (m - 1)) s x ∧
      T.uL m s x = uLayer Pr (T.P m) R (T.N (m - 1)) s x) :
    EqOn (Reg.siteG T m) (fun s ↦ siteGrad (thetaLayer Pr (T.P m) R (T.N (m - 1)) s))
      (Icc (T.tIn m) t') ∧
    EqOn (Reg.siteD T m) (fun s ↦ fderiv ℝ (uLayer Pr (T.P m) R (T.N (m - 1)) s) 0)
      (Icc (T.tIn m) t') ∧
    EqOn (fun s ↦ Reg.siteG T m s - T.Theta m s • T.xi m s)
      (fun s ↦ siteGrad (thetaLayer Pr (T.P m) R (T.N (m - 1)) s) +
        R.Theta (Layer.ramp Pr (T.bg m t') (T.N (m - 1))) (T.P m).thetaSeed s •
          R.xi (T.P m).N s) (Icc
          (T.tIn m) t') ∧
    EqOn (fun s ↦ Reg.siteD T m s - T.Omega m s • Layer.shearCLM (T.xi m s))
      (fun s ↦ fderiv ℝ (uLayer Pr (T.P m) R (T.N (m - 1)) s) 0 +
        R.Omega (T.P m).N (Layer.ramp Pr (T.bg m t') (T.N (m - 1))) (T.P m).thetaSeed s •
          Layer.shearCLM (R.xi (T.P m).N s))
      (Icc (T.tIn m) t') ∧
    EqOn (fun s ↦ inner ℝ (‖T.xi m s‖⁻¹ • T.xi m s)
      (Reg.siteD T m s (perp (‖T.xi m s‖⁻¹ • T.xi m s))))
      (fun s ↦ inner ℝ (‖R.xi (T.P m).N s‖⁻¹ • R.xi (T.P m).N s)
        ((fderiv ℝ (uLayer Pr (T.P m) R (T.N (m - 1)) s) 0)
          (perp (‖R.xi (T.P m).N s‖⁻¹ • R.xi (T.P m).N s))))
      (Icc (T.tIn m) t') := by
  have hid := timeReg_layer_aux_ident2 T m hm t' R hKin hreal
  refine ⟨fun s hs ↦ (hid s hs).1, fun s hs ↦ (hid s hs).2.1, fun s hs ↦
      ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨h1, -, h3, h4, -⟩ := hid s hs
    change Reg.siteG T m s - T.Theta m s • T.xi m s = _
    rw [h1, h3, h4, neg_smul, sub_neg_eq_add]
  · obtain ⟨-, h2, h3, -, h5⟩ := hid s hs
    change Reg.siteD T m s - T.Omega m s • Layer.shearCLM (T.xi m s) = _
    rw [h2, h3, h5]
    ext v
    simp [sub_neg_eq_add]
  · obtain ⟨-, h2, h3, -, -⟩ := hid s hs
    change inner ℝ (‖T.xi m s‖⁻¹ • T.xi m s) (Reg.siteD T m s (perp (‖T.xi m s‖⁻¹ • T.xi m s))) = _
    rw [h2, h3]

/-- A layer's site temperature gradient and site velocity gradient are smooth in time. -/
private theorem timeReg_layer_aux_smooth_fields (Cg : ℝ → ℝ) (p : LayerParams)
    (hN : Layer.NthrUniform Pr p.β (Cg p.β) ≤ p.N)
    {B : Background} (R : RecipeKin κ p.M B) (K' : S4Const) (Nprev : ℝ)
    (hG : GaugeHyp κ p B K' Nprev (Cg p.β)) (hS4 : S4Hyp R p K') (hA : AmpBound p R) :
    ContDiffOn ℝ ∞ (fun s ↦ siteGrad (thetaLayer Pr p R Nprev s)) (Icc B.tIn B.τ) ∧
    ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0) (Icc B.tIn B.τ) := by
  obtain ⟨-, hθc, -, huc⟩ := Layer.nthrUniform_spec Pr p.β (Cg p.β) p rfl hN R K' Nprev hG hS4 hA
  obtain ⟨gθ, hgθ⟩ : ∃ g : ℝ → R2 → ℝ, g = thetaLayer Pr p R Nprev := ⟨_, rfl⟩
  obtain ⟨gu, hgu⟩ : ∃ g : ℝ → R2 → R2, g = uLayer Pr p R Nprev := ⟨_, rfl⟩
  have hsub : Icc B.tIn B.τ ×ˢ (univ : Set R2) ⊆ Iic B.τ ×ˢ univ :=
    prod_mono (fun s hs ↦ hs.2) le_rfl
  have hθJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gθ z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    rw [hgθ]; exact (hθc.mono hsub).congr fun z hz ↦ by
      simp only [ite_eq_left (show B.tIn ≤ z.1 from hz.1.1)]
  have huJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gu z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    rw [hgu, contDiffOn_euclidean]
    intro c
    exact ((huc c).mono hsub).congr fun z hz ↦ by
      simp only [ite_eq_left (show B.tIn ≤ z.1 from hz.1.1)]
  have hline : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc B.tIn B.τ) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hlineM : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc B.tIn B.τ)
      (Icc B.tIn B.τ ×ˢ univ) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  have hDθ : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gθ s) 0) (Icc B.tIn B.τ) :=
    (Kit.fderiv_slice_contDiffOn gθ B.tIn B.τ hθJ).2.comp hline hlineM
  have hDu : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gu s) 0) (Icc B.tIn B.τ) :=
    (Kit.fderiv_slice_contDiffOn gu B.tIn B.τ huJ).2.comp hline hlineM
  have hsite : ContDiffOn ℝ ∞ (fun s ↦ siteGrad (gθ s)) (Icc B.tIn B.τ) := by
    change ContDiffOn ℝ ∞ (fun s ↦ (fderiv ℝ (gθ s) 0 (e 0)) • (e 0 : R2) +
        (fderiv ℝ (gθ s) 0 (e 1)) • (e 1 : R2)) (Icc B.tIn B.τ)
    exact ((hDθ.clm_apply contDiffOn_const).smul contDiffOn_const).add
        ((hDθ.clm_apply contDiffOn_const).smul contDiffOn_const)
  rw [← hgθ, ← hgu]
  exact ⟨hsite, hDu⟩

/-- A layer's amplitudes and wave vector are smooth in time, with the wave vector nonzero. -/
private theorem timeReg_layer_aux_smooth_kin (p : LayerParams) {B : Background}
    (R : RecipeKin κ p.M B)
    (K' : S4Const) (Nprev : ℝ)
    (hAfl : 1 ≤ B.Aflat) (hS4 : S4Hyp R p K') :
    ContDiffOn ℝ ∞ (R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed) (Icc B.tIn B.τ) ∧
    ContDiffOn ℝ ∞ (R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed) (Icc B.tIn B.τ) ∧
    ContDiffOn ℝ ∞ (fun s ↦ R.xi p.N s) (Icc B.tIn B.τ) ∧
    (∀ s ∈ Icc B.tIn B.τ, R.xi p.N s ≠ 0) := by
  have hwf := hS4.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hξlo : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ :=
    fun t ht ↦ (hS4.stretch t ht).1
  obtain ⟨-, hRhat⟩ := Layer.piece_jointSmooth_auxProps R hwf hAfl hξlo
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hRh : ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s B.tIn) (Icc B.tIn B.τ) :=
    hRhat.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, htIn⟩)
  have hRhv : ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc B.tIn B.τ) :=
    hRh.clm_apply contDiffOn_const
  have hgrowth : ContDiffOn ℝ ∞ R.growth (Icc B.tIn B.τ) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hRhv
  have hwhatD : ContDiffOn ℝ ∞ R.whatD (Icc B.tIn B.τ) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hRhv
  have hramp : ContDiffOn ℝ ∞ (Layer.ramp Pr B Nprev) (Icc B.tIn B.τ) := by
    have h : ContDiff ℝ ∞ (fun t : ℝ ↦ Pr.wb (Nprev * (t - B.tIn))) :=
      Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact h.contDiffOn
  have hTh : ContDiffOn ℝ ∞ (R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed) (Icc B.tIn B.τ) := by
    change ContDiffOn ℝ ∞ (fun t ↦ Layer.ramp Pr B Nprev t * p.thetaSeed * R.growth t)
        (Icc B.tIn B.τ)
    exact (hramp.mul contDiffOn_const).mul hgrowth
  have hOm : ContDiffOn ℝ ∞ (R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed) (Icc B.tIn B.τ) := by
    change ContDiffOn ℝ ∞ (fun t ↦ B.nu κ p.N * (Layer.ramp Pr B Nprev t * p.thetaSeed * R.whatD t))
        (Icc B.tIn B.τ)
    exact contDiffOn_const.mul ((hramp.mul contDiffOn_const).mul hwhatD)
  have hxiN : ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc B.tIn B.τ) :=
    (Layer.piece_jointSmooth_auxxiN R hwf).2
  have hxi : ContDiffOn ℝ ∞ (fun s ↦ R.xi p.N s) (Icc B.tIn B.τ) := hxiN.const_smul p.N
  have hNpos : 0 < p.N := Real.exp_pos _
  refine ⟨hTh, hOm, hxi, fun s hs h0 ↦ ?_⟩
  have h1 := hξlo s hs
  have h2 : R.xiN s = 0 := (smul_eq_zero.1 (show p.N • R.xiN s = 0 from h0)).resolve_left hNpos.ne'
  rw [h2, norm_zero] at h1
  exact absurd h1 (not_le.2 (Real.rpow_pos_of_pos (by norm_num) _))

/-- The unit shear, the unit vector and the perpendicular of a smooth nonvanishing path are smooth.
-/
theorem timeReg_layer_aux_smooth_shear {a b : ℝ} (ξ : ℝ → R2) (hξ : ContDiffOn ℝ ∞ ξ (Icc a b))
    (hne : ∀ s ∈ Icc a b, ξ s ≠ 0) :
    ContDiffOn ℝ ∞ (fun s ↦ Layer.shearCLM (ξ s)) (Icc a b) ∧
    ContDiffOn ℝ ∞ (fun s ↦ ‖ξ s‖⁻¹ • ξ s) (Icc a b) ∧
    ∀ {v : ℝ → R2}, ContDiffOn ℝ ∞ v (Icc a b) → ContDiffOn ℝ ∞ (fun s ↦ perp (v s)) (Icc a b) := by
  have hnorm : ContDiffOn ℝ ∞ (fun s ↦ ‖ξ s‖) (Icc a b) := hξ.norm ℝ hne
  have hnorm0 : ∀ s ∈ Icc a b, ‖ξ s‖ ≠ 0 := fun s hs ↦ norm_ne_zero_iff.2 (hne s hs)
  obtain ⟨Lp, hLp⟩ := timeRows_props_aux_perpL
  have hperp : ∀ {v : ℝ → R2}, ContDiffOn ℝ ∞ v (Icc a b) →
      ContDiffOn ℝ ∞ (fun s ↦ perp (v s)) (Icc a b) := by
    intro v hv
    exact (Lp.contDiff.comp_contDiffOn hv).congr fun s _ ↦ (hLp (v s)).symm
  refine ⟨?_, (hnorm.inv hnorm0).smul hξ, hperp⟩
  have hfun : (fun s ↦ Layer.shearCLM (ξ s)) = fun s ↦ ∑ i : Fin 2, ∑ k : Fin 2,
      ((‖ξ s‖ ^ 2)⁻¹ * (ξ s k * perp (ξ s) i)) • (innerSL ℝ (e k : R2)).smulRight (e i : R2) := by
    funext s; exact Layer.xiShear_timeRows_aux_entries _
  rw [hfun]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun k _ ↦ ?_
  have hk : ContDiffOn ℝ ∞ (fun s ↦ ξ s k) (Icc a b) :=
    (EuclideanSpace.proj k : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hξ
  have hi : ContDiffOn ℝ ∞ (fun s ↦ perp (ξ s) i) (Icc a b) :=
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hperp hξ)
  have hc : ContDiffOn ℝ ∞ (fun s ↦ (‖ξ s‖ ^ 2)⁻¹ * (ξ s k * perp (ξ s) i)) (Icc a b) :=
    ((hnorm.pow 2).inv fun s hs ↦ pow_ne_zero 2 (hnorm0 s hs)).mul (hk.mul hi)
  exact hc.smul contDiffOn_const

/-- The site readings and the cross shear of a layer are smooth in time. -/
private theorem timeReg_layer_aux_smooth_site (Cg : ℝ → ℝ) (p : LayerParams)
    (hN : Layer.NthrUniform Pr p.β (Cg p.β) ≤ p.N)
    {B : Background} (R : RecipeKin κ p.M B) (K' : S4Const) (Nprev : ℝ)
    (hG : GaugeHyp κ p B K' Nprev (Cg p.β)) (hS4 : S4Hyp R p K') (hA : AmpBound p R) :
    ContDiffOn ℝ ∞ (fun s ↦ siteGrad (thetaLayer Pr p R Nprev s) +
        R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc B.tIn B.τ) ∧
    ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 +
        R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s))
          (Icc B.tIn B.τ) ∧
    ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
        ((fderiv ℝ (uLayer Pr p R Nprev s) 0) (perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s)))) (Icc
          B.tIn B.τ) := by
  obtain ⟨hsite, hDu⟩ := timeReg_layer_aux_smooth_fields Cg p hN R K' Nprev hG hS4 hA
  obtain ⟨hTh, hOm, hxi, hxine⟩ :=
    timeReg_layer_aux_smooth_kin (Pr := Pr) p R K' Nprev hG.Aflat.1 hS4
  obtain ⟨hshear, hunit, hperp⟩ := timeReg_layer_aux_smooth_shear (fun s ↦ R.xi p.N s) hxi hxine
  exact ⟨hsite.add (hTh.smul hxi), hDu.add (hOm.smul hshear),
      hunit.inner ℝ (hDu.clm_apply (hperp hunit))⟩

/-- Every layer has a positive tilt. -/
private theorem timeReg_layer_aux_psi0_pos (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (m : ℕ) (hm : 1 ≤ m) :
    0 < (T.P m).psi0 := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hI : T.t m ∈ T.I m := ⟨le_rfl, hmono (Nat.le_succ _)⟩
  obtain ⟨-, -, ⟨R, -, -, K, -, hG, -⟩, -⟩ := hT.older m hm (T.t m) hI m hm le_rfl
  exact hG.psi0_pos

/-- The rate `sqrt (κ Aflat4)` is at most the time rate of the layer. -/
private theorem timeReg_layer_aux_sigma_le_rate (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ T.gaugeJ Cg m ∧ Real.sqrt (κ * T.Aflat4 m) ≤ rate T Cg m := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hI : T.t m ∈ T.I m := ⟨le_rfl, hmono (Nat.le_succ _)⟩
  obtain ⟨-, -, ⟨R, -, -, K, -, hG, -⟩, -⟩ := hT.older m hm (T.t m) hI m hm le_rfl
  have hN : (T.P m).N = T.N m := by unfold TowerData.N; rw [ite_eq_right (by omega)]
  have hNe : Real.exp 1 ≤ T.N m := hN ▸ hG.N_ge
  have hlog : 0 ≤ Real.log (T.N m) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hNe)]
    exact le_trans (Real.exp_le_exp.2 (by norm_num)) hNe
  have hg : 0 ≤ T.gaugeJ Cg m := by unfold TowerData.gaugeJ; exact Real.rpow_nonneg hlog _
  refine ⟨hg, ?_⟩
  unfold rate
  linarith

/-- The constants of the layer rows absorbed into `K₃ Kreg (log N)^E N_{m-1}^3`. -/
private theorem timeReg_layer_aux_bbar_absorb (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (n : ℕ)
    (A C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₀1 : C₀ ≤ 1) :
    ∃ K₃ : ℝ, 1 ≤ K₃ ∧ ∀ m, 1 ≤ m →
      A ≤ K₃ * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
        EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) ∧
      (∑ j ∈ Finset.range (n + 2),
        CxAt Cg (T.P m).β j * Real.log (T.N m) ^ CxAt Cg (T.P m).β j) * C₀ *
          Real.sqrt (κ * T.Aflat4 m) ≤
        K₃ * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
          EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) := by
  obtain ⟨h100, -, hone, hlmono, -, -⟩ := junkRatio_eventually_aux_ladder NStar Cg T hT
  refine ⟨max 1 A, le_max_left _ _, fun m hm ↦ ?_⟩
  obtain ⟨-, hκg, hA1, hAg, -, -, _, hcg⟩ := timeReg_bgTimeData_aux_A2iii_gauge NStar Cg T hT m hm
  obtain ⟨-, -, -, -, -, hCxE⟩ := timeReg_bgTimeData_aux_A2iii_E NStar Cg T hT n m m hm le_rfl
  have hCx : ∀ j, 1 ≤ CxAt Cg (T.P m).β j ∧ 1 ≤ CbKinAt Cg (T.P m).β j := fun j ↦ by
    unfold CxAt CbKinAt
    exact (Classical.choose_spec
        (Classical.choose_spec (Layer.nthrRates_kin (T.P m).β (Cg (T.P m).β)))).1 j
  have hΛ100 : 100 ≤ Real.log (T.N m) := by have := hlmono 1 m le_rfl hm; linarith
  have hΛ1 : 1 ≤ Real.log (T.N m) := by linarith
  have hNM1 : 1 ≤ T.N (m - 1) := hone _
  have hE'0 : 0 ≤ EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β := by
    have h1 := hCxE 0 (by omega); have h2 := hCx 0; linarith
  have hE0 : 0 ≤ EregS7 Pr Cg n (T.P m).β := by linarith
  have hKreg : (n : ℝ) + 2 ≤ Layer.Kreg n (T.P m).β := by
    unfold Layer.Kreg
    have := le_self_pow₀ (show (1 : ℝ) ≤ (n : ℝ) + (Layer.kmaxβ (T.P m).β : ℝ) + 2 by linarith)
        (show (4 : ℕ) ≠ 0 by norm_num)
    linarith
  have hKreg1 : 1 ≤ Layer.Kreg n (T.P m).β := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hΛE1 : 1 ≤ Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β := Real.one_le_rpow hΛ1 hE0
  have hU1 : 1 ≤ Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β *
      T.N (m - 1) ^ 3 := by
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hKreg1 hΛE1 (by norm_num) (by linarith))
          (one_le_pow₀ hNM1) (by norm_num)
          (mul_nonneg (by linarith) (by linarith))
  refine ⟨?_, ?_⟩
  · calc A ≤ max 1 A * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hU1 (le_trans zero_le_one (le_max_left _ _))
  · have hterm : ∀ j ∈ Finset.range (n + 2), CxAt Cg (T.P m).β j * Real.log (T.N m) ^
        CxAt Cg (T.P m).β j ≤
        Real.log (T.N m) ^ (EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β) := by
      intro j hj
      have hc1 := (hCx j).1
      have hc0 : 0 ≤ CxAt Cg (T.P m).β j := by linarith
      obtain ⟨-, hself⟩ := timeReg_bgTimeData_aux_A2iii_selfpow _ hc0
      have h2c : 2 * CxAt Cg (T.P m).β j ≤ EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β := by
        grind
      calc CxAt Cg (T.P m).β j * Real.log (T.N m) ^ CxAt Cg (T.P m).β j
          ≤ Real.log (T.N m) ^ CxAt Cg (T.P m).β j * Real.log (T.N m) ^ CxAt Cg (T.P m).β j :=
            mul_le_mul_of_nonneg_right (hself _ hΛ100) (Real.rpow_nonneg (by linarith) _)
        _ = Real.log (T.N m) ^ (2 * CxAt Cg (T.P m).β j) := by
          rw [← Real.rpow_add (by linarith)]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hΛ1 h2c
    have hsum : ∑ j ∈ Finset.range (n + 2), CxAt Cg (T.P m).β j * Real.log (T.N m) ^
        CxAt Cg (T.P m).β j ≤
        ((n : ℝ) + 2) * Real.log (T.N m) ^ (EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; exact le_rfl
    have hg0 : 0 ≤ Real.log (T.N m) ^ Cg (T.P m).β := by linarith
    have hsq : Real.sqrt (κ * T.Aflat4 m) ≤ Real.log (T.N m) ^ Cg (T.P m).β := by
      rw [show Real.log (T.N m) ^ Cg (T.P m).β =
          Real.sqrt ((Real.log (T.N m) ^ Cg (T.P m).β) ^ 2) from
        (Real.sqrt_sq hg0).symm]
      refine Real.sqrt_le_sqrt ?_
      rw [sq]; exact mul_le_mul hκg hAg (by linarith) hg0
    have hgE : Real.log (T.N m) ^ (EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β) *
        Real.log (T.N m) ^ Cg (T.P m).β ≤
        Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith)
    calc (∑ j ∈ Finset.range (n + 2),
          CxAt Cg (T.P m).β j * Real.log (T.N m) ^ CxAt Cg (T.P m).β j) * C₀ *
          Real.sqrt (κ * T.Aflat4 m)
        ≤ ((n : ℝ) + 2) * Real.log (T.N m) ^ (EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β) * 1 *
          Real.log (T.N m) ^ Cg (T.P m).β :=
          mul_le_mul (mul_le_mul hsum hC₀1 hC₀ (by positivity)) hsq (Real.sqrt_nonneg _)
            (by positivity)
      _ = ((n : ℝ) + 2) * (Real.log (T.N m) ^ (EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β) *
          Real.log (T.N m) ^ Cg (T.P m).β) * 1 := by ring
      _ ≤ Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3 :=
          mul_le_mul (mul_le_mul hKreg hgE (by positivity) (by linarith))
            (one_le_pow₀ hNM1) (by norm_num)
            (mul_nonneg (by linarith) (by linarith))
      _ ≤ _ := by
          have : (1 : ℝ) ≤ max 1 A := le_max_left _ _
          nlinarith

/-- The field rows and crude site rows of a layer at order `n`. -/
private theorem timeReg_layer_aux_fields (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrate : ∀ β : ℝ, 0 < β → Layer.NthrRates Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n m : ℕ) (hm : 1 ≤ m) (L : ℝ)
    (hBG : ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.I k₁,
      ∀ (R : RecipeKin κ (T.P m).M (T.bg m t')) (K₄ : S4Const), T.IsKinOn m t' R →
      S4Hyp R (T.P m) K₄ →
        GaugeHyp κ (T.P m) (T.bg m t') K₄ (T.N (m - 1)) (Cg (T.P m).β) →
        Layer.S4GlobalHyp (T.bg m t') (T.P m) K₄ →
        T.N (m - 1) ≤ K₄.P → Layer.BgTimeData κ (T.P m) (T.bg m t') K₄ n L) :
    (∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.Tstar, T.tIn m < t →
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) t) ≤
        ENNReal.ofReal (Cf T Cg m (j' + k) * Real.log (T.N m) ^ Cf T Cg m (j' + k) * L ^ j' *
          (T.P m).thetaPark * T.N m ^ ((j' + k : ℕ) : ℝ))) ∧
    (∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.Tstar, T.tIn m < t →
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0) t) ≤
        ENNReal.ofReal (Cf T Cg m (j' + k) * Real.log (T.N m) ^ Cf T Cg m (j' + k) *
          L ^ j' * T.nu m *
          (T.P m).thetaPark * T.N m ^ ((j' + k : ℕ) : ℝ))) ∧
    (∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.Tstar, T.tIn m < t →
      ‖iteratedDerivWithin j' (Reg.siteG T m) (Ici 0) t‖ ≤ C ∧
      ‖iteratedDerivWithin j' (Reg.siteD T m) (Ici 0) t‖ ≤ C) := by
  have hP := Lit.potential_theory_R2
  classical
  have hm0 : m ≠ 0 := by omega
  have hNm : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hβ : 0 < (T.P m).β := (T.P m).β_pos
  have hthr : NStar (T.P m).β ≤ (T.P m).N := by rw [← hNm]; exact hT.thresholds m hm
  have hNrate' : Layer.NthrRates Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := (hNrate _ hβ).trans hthr
  have hred : ∀ k, 1 ≤ k → T.StateRed k := fun k hk ↦ (hT.state k hk).1
  have hsm : StrictMono T.t := fun a b hab ↦
    (hred (b + 1) (by omega)).t_mono (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) hab
  have hmono : Monotone T.t := hsm.monotone
  have ht0 : T.t 0 = 0 := (hred 1 le_rfl).t_zero
  have htIn0 : 0 ≤ T.tIn m := by unfold TowerData.tIn; rw [← ht0]; exact hmono (Nat.zero_le _)
  obtain ⟨hbdd, -, _, -⟩ := Tstar_le NStar Cg T hT
  have horizon : ∀ t ∈ Ico 0 T.Tstar, ∃ k' : ℕ, 1 ≤ k' ∧ m ≤ k' ∧ t < T.t (k' + 1) ∧
      T.t (k' + 1) ∈ T.I (k' + 1) := by
    intro t ht
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
      have := ht.2; unfold TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
    refine ⟨max k₀ m, le_trans hm (le_max_right _ _), le_max_right _ _,
        lt_of_lt_of_le hk₀ (hmono (by omega)), ?_⟩
    exact ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨_, hRates⟩ := Classical.choose_spec (Layer.nthrRates_spec Pr (T.P m).β (Cg (T.P m).β))
  have hCf : ∀ i, Cf T Cg m i = Classical.choose (Layer.nthrRates_spec Pr (T.P m).β (Cg (T.P m).β))
      i := fun i ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j' hj' k t ht htin
    obtain ⟨k', hk'1, hmk', htlt, hI⟩ := horizon t ht
    obtain ⟨-, -, ⟨R, hKin, hAmp, K₄, hS4, hG, hGl⟩, -⟩ :=
      hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega)
    obtain ⟨K₅, _, -, -, -, hS4', hG', hGl', hKP⟩ :=
      kinConst_raise (T.P m) R K₄ (T.N (m - 1)) (Cg (T.P m).β) hS4 hG hGl
    have hBT := hBG (k' + 1) (by omega) (T.t (k' + 1)) hI R K₅ hKin hS4' hG' hGl' hKP
    have hNL : T.N (m - 1) ≤ L := hKP.trans hBT.P_le
    obtain ⟨hD, hrun⟩ := hT.run k' hk'1
    have hreal := hrun.realised m hm (by omega) R hKin
    have hrow := (hRates (T.P m) rfl hNrate' R K₅ (T.N (m - 1)) hG' hS4' hAmp n L hBT hNL).1 j' hj'
        k t ⟨htin.le, htlt.le⟩
    have hcut := fun x ↦ timeReg_bgTimeData_aux_A2ii_cut NStar Cg hNuni T hT m hm (k' + 2)
        (by omega) (by omega)
      (T.tIn m) (T.t (k' + 1)) htIn0 le_rfl (lt_of_le_of_lt htin.le htlt) (hsm (by omega)) t
        ⟨htin.le, htlt.le⟩ x j'
    have hfun : Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) t =
        fun x ↦ iteratedDerivWithin j' (fun s ↦ Layer.thetaLayer Pr (T.P m) R (T.N (m - 1)) s x)
          (Icc (T.bg m (T.t (k' + 1))).tIn (T.bg m (T.t (k' + 1))).τ) t := by
      funext x
      rw [← (hcut x).1]
      exact iteratedDerivWithin_congr (f := fun s ↦ T.θL m s x) (fun s hs ↦ (hreal s hs x).1)
          ⟨htin.le, htlt.le⟩
    rw [hfun, hCf, hNm]
    exact hrow.1
  · intro j' hj' k t ht htin
    obtain ⟨k', hk'1, hmk', htlt, hI⟩ := horizon t ht
    obtain ⟨-, -, ⟨R, hKin, hAmp, K₄, hS4, hG, hGl⟩, -⟩ :=
      hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega)
    obtain ⟨K₅, _, -, -, -, hS4', hG', hGl', hKP⟩ :=
      kinConst_raise (T.P m) R K₄ (T.N (m - 1)) (Cg (T.P m).β) hS4 hG hGl
    have hBT := hBG (k' + 1) (by omega) (T.t (k' + 1)) hI R K₅ hKin hS4' hG' hGl' hKP
    have hNL : T.N (m - 1) ≤ L := hKP.trans hBT.P_le
    obtain ⟨hD, hrun⟩ := hT.run k' hk'1
    have hreal := hrun.realised m hm (by omega) R hKin
    have hrow := (hRates (T.P m) rfl hNrate' R K₅ (T.N (m - 1)) hG' hS4' hAmp n L hBT hNL).1 j' hj'
        k t ⟨htin.le, htlt.le⟩
    have hcut := fun x ↦ timeReg_bgTimeData_aux_A2ii_cut NStar Cg hNuni T hT m hm (k' + 2)
        (by omega) (by omega)
      (T.tIn m) (T.t (k' + 1)) htIn0 le_rfl (lt_of_le_of_lt htin.le htlt) (hsm (by omega)) t
        ⟨htin.le, htlt.le⟩ x j'
    have hfun : Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0) t =
        fun x ↦ iteratedDerivWithin j' (fun s ↦ Layer.omegaLayer Pr (T.P m) R (T.N (m - 1)) s x)
          (Icc (T.bg m (T.t (k' + 1))).tIn (T.bg m (T.t (k' + 1))).τ) t := by
      funext x
      rw [← (hcut x).2.1]
      exact iteratedDerivWithin_congr (f := fun s ↦ T.omL m s x) (fun s hs ↦ (hreal s hs x).2.1)
          ⟨htin.le, htlt.le⟩
    have hnu := (timeReg_layer_aux_ident T m hm (T.t (k' + 1)) R hKin t ⟨htin.le, htlt.le⟩).2.2.2.2
    rw [hfun, hCf, hNm, ← hnu]
    exact hrow.2
  · intro j' hj'
    obtain ⟨Ccr, _, hcr⟩ := Layer.nthrCrude_of_rates Pr (T.P m).β (Cg (T.P m).β)
    set X : ℝ := Ccr j' * Real.log (T.P m).N ^ Ccr j' * L ^ j' * (T.P m).thetaPark * (T.P m).N ^
        ((j' + 1 : ℕ) : ℝ)
    refine ⟨max X (Ccr j' * Real.log (T.P m).N ^ Ccr j' * L ^ j' * T.nu m * (T.P m).thetaPark *
        (T.P m).N ^ ((j' + 1 : ℕ) : ℝ)),
      fun t ht htin ↦ ?_⟩
    obtain ⟨k', hk'1, hmk', htlt, hI⟩ := horizon t ht
    obtain ⟨-, -, ⟨R, hKin, hAmp, K₄, hS4, hG, hGl⟩, -⟩ :=
      hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega)
    obtain ⟨K₅, _, -, -, -, hS4', hG', hGl', hKP⟩ :=
      kinConst_raise (T.P m) R K₄ (T.N (m - 1)) (Cg (T.P m).β) hS4 hG hGl
    have hBT := hBG (k' + 1) (by omega) (T.t (k' + 1)) hI R K₅ hKin hS4' hG' hGl' hKP
    have hNL : T.N (m - 1) ≤ L := hKP.trans hBT.P_le
    obtain ⟨hD, hrun⟩ := hT.run k' hk'1
    have hreal := hrun.realised m hm (by omega) R hKin
    have hnu := (timeReg_layer_aux_ident T m hm (T.t (k' + 1)) R hKin t ⟨htin.le, htlt.le⟩).2.2.2.2
    have hrow := hcr (T.P m) rfl hNrate' R K₅ (T.N (m - 1)) hG' hS4' hAmp hP n L hBT hNL j' hj' t
        ⟨htin.le, htlt.le⟩
    have e1 : iteratedDerivWithin j' (Reg.siteG T m) (Ici 0) t =
        iteratedDerivWithin j' (fun s ↦ siteGrad (Layer.thetaLayer Pr (T.P m) R (T.N (m - 1)) s))
          (Icc (T.bg m (T.t (k' + 1))).tIn (T.bg m (T.t (k' + 1))).τ) t := by
      refine timeReg_layer_aux_transfer_open (Reg.siteG T m) (fun s ↦
          siteGrad (Layer.thetaLayer Pr (T.P m) R (T.N (m - 1)) s)) (T.tIn m) (T.t (k' + 1)) t htIn0
          ⟨htin, htlt⟩ (fun s hs ↦ ?_) j'
      change siteGrad (T.θL m s) = siteGrad (Layer.thetaLayer Pr (T.P m) R (T.N (m - 1)) s)
      rw [show T.θL m s = Layer.thetaLayer Pr (T.P m) R (T.N (m - 1)) s from funext fun x ↦
          (hreal s hs x).1]
    have e2 : iteratedDerivWithin j' (Reg.siteD T m) (Ici 0) t =
        iteratedDerivWithin j' (fun s ↦ fderiv ℝ (Layer.uLayer Pr (T.P m) R (T.N (m - 1)) s) 0)
          (Icc (T.bg m (T.t (k' + 1))).tIn (T.bg m (T.t (k' + 1))).τ) t := by
      refine timeReg_layer_aux_transfer_open (Reg.siteD T m) (fun s ↦
          fderiv ℝ (Layer.uLayer Pr (T.P m) R (T.N (m - 1)) s) 0) (T.tIn m) (T.t (k' + 1)) t htIn0
          ⟨htin, htlt⟩ (fun s hs ↦ ?_) j'
      change fderiv ℝ (T.uL m s) 0 = fderiv ℝ (Layer.uLayer Pr (T.P m) R (T.N (m - 1)) s) 0
      rw [show T.uL m s = Layer.uLayer Pr (T.P m) R (T.N (m - 1)) s from funext fun x ↦
          (hreal s hs x).2.2]
    rw [e1, e2]
    refine ⟨hrow.1.trans (le_max_left _ _), hrow.2.trans ?_⟩
    rw [hnu]
    exact le_max_right _ _

/-- The structured site rows of a layer after its manoeuvre, with rate `Ls`. -/
private theorem timeReg_layer_aux_sites (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrate : ∀ β : ℝ, 0 < β → Layer.NthrRates Pr β (Cg β) ≤ NStar β)
    (hSS : Layer.StructuredShearTimeRows Pr)
    (hNss : ∀ β : ℝ, 0 < β → Layer.NthrSS Pr hSS β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n m : ℕ) (hm : 1 ≤ m) (L : ℝ)
    (hBG : ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.I k₁,
      ∀ (R : RecipeKin κ (T.P m).M (T.bg m t')) (K₄ : S4Const), T.IsKinOn m t' R →
      S4Hyp R (T.P m) K₄ →
        GaugeHyp κ (T.P m) (T.bg m t') K₄ (T.N (m - 1)) (Cg (T.P m).β) →
        Layer.S4GlobalHyp (T.bg m t') (T.P m) K₄ →
        T.N (m - 1) ≤ K₄.P → Layer.BgTimeData κ (T.P m) (T.bg m t') K₄ n L) (hL1 : 1 ≤ L)
    (Cgen : ℝ) (hCgen0 : 0 ≤ Cgen)
    (hgenA : ∀ m', 1 ≤ m' → ∀ k', m' ≤ k' → ∀ a ≤ n,
      ∀ s ∈ Icc (T.manStart (m' + 1)) (T.t (k' + 1)),
        |iteratedDerivWithin a (T.aGen m') (Ici 0) s| ≤ Cgen)
    (cξ : ℝ) (hcξ0 : 0 ≤ cξ) (hcξj : ∀ j ≤ n + 1,
      Classical.choose (Layer.nthrRates_kin (T.P m).β (Cg (T.P m).β)) j *
        Real.log (T.N m) ^ Classical.choose (Layer.nthrRates_kin (T.P m).β (Cg (T.P m).β)) j ≤ cξ)
    (bbar : ℝ) (hbbar : bbar =
      Cgen * ‖(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0)‖ +
      cξ * ‖(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ)‖ *
        ‖(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1)‖)
    (Ls : ℝ) (hrateLs : L + bbar * Real.sqrt (κ * T.Aflat4 m) ≤ Ls) (hncap : n ≤ (T.P m).m0) :
    ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.Tstar, T.manStart (m + 1) ≤ t →
      ‖iteratedDerivWithin j' (fun s ↦ Reg.siteG T m s - T.Theta m s • T.xi m s) (Ici 0) t‖ ≤
        Ls ^ j' * (T.N m ^ (-(13 / 8 * (T.P m).β)) * T.Agrad m t) ∧
      ‖iteratedDerivWithin j' (fun s ↦
        Reg.siteD T m s - T.Omega m s • Layer.shearCLM (T.xi m s)) (Ici 0) t‖ ≤
        Ls ^ j' * (T.N m ^ (-(13 / 8 * (T.P m).β)) * (T.nu m * |T.Theta m t|)) ∧
      |iteratedDerivWithin j'
          (fun s ↦ inner ℝ (‖T.xi m s‖⁻¹ • T.xi m s)
            ((Reg.siteD T m s) (perp (‖T.xi m s‖⁻¹ • T.xi m s)))) (Ici 0) t| ≤
        Ls ^ j' * (T.N m ^ (-(29 / 8 * (T.P m).β)) * (T.nu m * |T.Theta m t|)) := by
  have hP := Lit.potential_theory_R2
  classical
  have hm0 : m ≠ 0 := by omega
  have hNm : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hβ : 0 < (T.P m).β := (T.P m).β_pos
  have hthr : NStar (T.P m).β ≤ (T.P m).N := by rw [← hNm]; exact hT.thresholds m hm
  have hNrate' : Layer.NthrRates Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := (hNrate _ hβ).trans hthr
  have hred : ∀ k, 1 ≤ k → T.StateRed k := fun k hk ↦ (hT.state k hk).1
  have hsm : StrictMono T.t := fun a b hab ↦
    (hred (b + 1) (by omega)).t_mono (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) hab
  have hmono : Monotone T.t := hsm.monotone
  have ht0 : T.t 0 = 0 := (hred 1 le_rfl).t_zero
  have htIn0 : 0 ≤ T.tIn m := by unfold TowerData.tIn; rw [← ht0]; exact hmono (Nat.zero_le _)
  obtain ⟨hbdd, -, _, -⟩ := Tstar_le NStar Cg T hT
  have horizon : ∀ t ∈ Ico 0 T.Tstar, ∃ k' : ℕ, 1 ≤ k' ∧ m ≤ k' ∧ t < T.t (k' + 1) ∧
      T.t (k' + 1) ∈ T.I (k' + 1) := by
    intro t ht
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
      have := ht.2; unfold TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
    refine ⟨max k₀ m, le_trans hm (le_max_right _ _), le_max_right _ _,
        lt_of_lt_of_le hk₀ (hmono (by omega)), ?_⟩
    exact ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨_, hRates⟩ := Classical.choose_spec (Layer.nthrRates_spec Pr (T.P m).β (Cg (T.P m).β))
  have hNuni' : Layer.NthrUniform Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := (hNuni _ hβ).trans hthr
  have hNss' : Layer.NthrSS Pr hSS (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := (hNss _ hβ).trans hthr
  have hNkin' : Layer.NthrKin (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N :=
    le_trans (by unfold Layer.NthrRates; exact le_max_right _ _) hNrate'
  have hkinSpec := Classical.choose_spec (Layer.nthrRates_kin (T.P m).β (Cg (T.P m).β))
  obtain ⟨Cx, hCxdef⟩ : ∃ Cx : ℕ → ℝ, Cx =
      Classical.choose (Layer.nthrRates_kin (T.P m).β (Cg (T.P m).β)) := ⟨_, rfl⟩
  rw [← hCxdef] at hkinSpec hcξj
  obtain ⟨Cb, _, -, hkin⟩ := hkinSpec
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; positivity
  intro j' hj' t ht hman
  have htin : T.tIn m < t := by
    have h1 := ((hred (m + 1) (by omega)).man_mem (m + 1) (by omega) le_rfl).1
    have h2 : T.tIn m ≤ T.t m := by unfold TowerData.tIn; exact hmono (Nat.sub_le m 1)
    simp only [Nat.add_sub_cancel] at h1
    linarith
  obtain ⟨k', hk'1, hmk', htlt, hI⟩ := horizon t ht
  obtain ⟨-, -, ⟨R, hKin, hAmp, K₄, hS4, hG, hGl⟩, -⟩ :=
    hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega)
  obtain ⟨K₅, _, -, -, -, hS4', hG', hGl', hKP⟩ :=
    kinConst_raise (T.P m) R K₄ (T.N (m - 1)) (Cg (T.P m).β) hS4 hG hGl
  have hBT := hBG (k' + 1) (by omega) (T.t (k' + 1)) hI R K₅ hKin hS4' hG' hGl' hKP
  have hNL : T.N (m - 1) ≤ L := hKP.trans hBT.P_le
  obtain ⟨hD, hrun⟩ := hT.run k' hk'1
  have hreal := hrun.realised m hm (by omega) R hKin
  obtain ⟨-, -, hEqθ, hEqD, hEqX⟩ := timeReg_layer_aux_eqOn T m hm (T.t (k' + 1)) R hKin hreal
  obtain ⟨hsmθ, hsmD, hsmX⟩ :=
    timeReg_layer_aux_smooth_site (κ := κ) Cg (T.P m) hNuni' R K₅ (T.N (m - 1)) hG' hS4' hAmp
  have hman' := (hred (k' + 1) (by omega)).man_mem (m + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hman'
  have htm : T.t m < (T.manStart (m + 1)) := hman'.1
  have hrampend := (hred m hm).ramp_end m hm le_rfl
  have ht₁ : (T.bg m (T.t (k' + 1))).tIn + (T.N (m - 1))⁻¹ ≤ (T.manStart (m + 1)) := by
    change T.tIn m + (T.N (m - 1))⁻¹ ≤ (T.manStart (m + 1)); linarith
  have htIn₁ : T.tIn m < (T.manStart (m + 1)) :=
    lt_of_le_of_lt (by unfold TowerData.tIn; exact hmono (Nat.sub_le m 1)) htm
  have ht₁τ : (T.manStart (m + 1)) < (T.bg m (T.t (k' + 1))).τ := lt_of_le_of_lt hman htlt
  have htmem : t ∈ Icc (T.manStart (m + 1)) (T.t (k' + 1)) := ⟨hman, htlt.le⟩
  obtain ⟨hξF, _, -⟩ := hkin (T.P m) rfl hNkin' R K₅ (T.N (m - 1)) hG' hS4' hAmp n L hBT
  have hdict := fun s (hs : s ∈ Icc (T.tIn m) (T.t (k' + 1))) ↦
      timeReg_layer_aux_genDict T m hm (T.t (k' + 1)) R hKin s hs
  have hsub₁ : Icc (T.manStart (m + 1)) (T.t (k' + 1)) ⊆ Icc (T.tIn m) (T.t (k' + 1)) :=
    Icc_subset_Icc htIn₁.le le_rfl
  have hξs : ContDiffOn ℝ ∞ (T.xiN m) (Icc (T.manStart (m + 1)) (T.t (k' + 1))) :=
    (hξF.1.mono hsub₁).congr fun s hs ↦ ((hdict s (hsub₁ hs)).1).symm
  have hξ : ∀ a ≤ n, ∀ s ∈ Icc (T.manStart (m + 1)) (T.t (k' + 1)),
      ‖iteratedDerivWithin a (T.xiN m) (Icc (T.manStart (m + 1)) (T.t (k' + 1))) s‖ ≤
      cξ * L ^ a := by
    intro a ha s hs
    have e1 : iteratedDerivWithin a (T.xiN m) (Icc (T.manStart (m + 1)) (T.t (k' + 1))) s =
        iteratedDerivWithin a (fun s ↦ Layer.xiN R.Xt s)
          (Icc (T.manStart (m + 1)) (T.t (k' + 1))) s :=
      iteratedDerivWithin_congr (f := T.xiN m) (fun s hs ↦ ((hdict s (hsub₁ hs)).1).symm) hs
    have e2 :=
      (Layer.funTimeRows_restrict (lt_of_le_of_lt hman htlt) htIn₁.le le_rfl
          (fun s ↦ Layer.xiN R.Xt s) hξF.1).2.1 a s hs
    rw [e1, e2]
    refine (hξF.2 a (by omega) s (hsub₁ hs)).trans ?_
    rw [← hNm]
    exact mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by ring)) (hcξj a (by omega)))
        (pow_nonneg (zero_le_one.trans hL1) _)
  have hI2 : T.t (k' + 2) ∈ T.I (k' + 2) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R', hKin', hAmp', K₄', hS4b, hGb, hGlb⟩, -⟩ :=
    hT.older (k' + 2) (by omega) (T.t (k' + 2)) hI2 m hm (by omega)
  obtain ⟨K₅', -, -, -, -, hS4b', hGb', hGlb', hKPb⟩ :=
    kinConst_raise (T.P m) R' K₄' (T.N (m - 1)) (Cg (T.P m).β) hS4b hGb hGlb
  have hBT' := hBG (k' + 2) (by omega) (T.t (k' + 2)) hI2 R' K₅' hKin' hS4b' hGb' hGlb' hKPb
  obtain ⟨-, hBsm', -⟩ := hkin (T.P m) rfl hNkin' R' K₅' (T.N (m - 1)) hGb' hS4b' hAmp' n L hBT'
  have haGen := timeReg_layer_aux_aGen_smooth T m hm (T.t (k' + 2)) R' hKin' hBsm'
  have ht0m : 0 ≤ T.t m := by rw [← ht0]; exact hmono (Nat.zero_le m)
  have htInm : T.tIn m ≤ T.t m := by unfold TowerData.tIn; exact hmono (Nat.sub_le m 1)
  have hampR := timeReg_layer_aux_genRows T n m hm (T.t m) (T.manStart (m + 1)) (T.t (k' + 1))
      (T.t (k' + 2)) Cgen cξ L
    ht0m htm (lt_of_le_of_lt hman htlt) (hsm (by omega)) (fun a ha s hs ↦
      hgenA m hm k' hmk' a ha s hs) hCgen0
    (haGen.mono (Icc_subset_Icc htInm le_rfl)) hξs hξ hL1 R hKin htIn₁.le
  have hbb : (Cgen * ‖(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0)‖ +
      cξ * ‖(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ)‖ *
        ‖(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1)‖) = bbar := hbbar.symm
  rw [hbb] at hampR
  obtain ⟨hAgrad, _, hσ, hxi⟩ :=
    timeReg_layer_aux_amps NStar Cg T hT m hm (T.t (k' + 1)) R hKin hAmp t ⟨htin.le, htlt.le⟩
        (htm.le.trans hman)
  have hrate_pow : (L + bbar * (T.bg m (T.t (k' + 1))).sigma κ) ^ j' ≤ Ls ^ j' := by
    rw [hσ]; exact pow_le_pow_left₀ (by positivity) hrateLs j'
  refine ⟨?_, ?_, ?_⟩
  · have hrow := (hRates (T.P m) rfl hNrate' R K₅ (T.N (m - 1)) hG' hS4' hAmp n L hBT hNL).2 hP
        hncap (T.manStart (m + 1)) bbar ht₁ ht₁τ hampR
      j' hj' t htmem
    rw [timeReg_layer_aux_transfer_sub _ _ (T.tIn m) (T.manStart (m + 1)) (T.t (k' + 1)) t htIn0
        htIn₁ htmem htlt hEqθ hsmθ j']
    have hX0 : 0 ≤ R.growth t * (T.P m).thetaSeed * ‖R.xi (T.P m).N t‖ :=
      mul_nonneg (mul_nonneg (hAmp t ⟨htin.le, htlt.le⟩).1
        (Real.rpow_pos_of_pos (Real.exp_pos _) _).le) (norm_nonneg _)
    rw [← hAgrad, hNm]
    refine hrow.trans ?_
    calc (L + bbar * (T.bg m (T.t (k' + 1))).sigma κ) ^ j' * (T.P m).N ^ (-(13 / 8 * (T.P m).β)) *
          (R.growth t * (T.P m).thetaSeed * ‖R.xi (T.P m).N t‖)
        ≤ Ls ^ j' * (T.P m).N ^ (-(13 / 8 * (T.P m).β)) *
          (R.growth t * (T.P m).thetaSeed * ‖R.xi (T.P m).N t‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrate_pow (Real.rpow_nonneg (Real.exp_pos _).le _)) hX0
      _ = _ := by ring
  · have hrow := (Layer.nthrSS_spec Pr hSS (T.P m).β (Cg (T.P m).β) (T.P m) rfl hNss' R K₅
        (T.N (m - 1)) hG' hS4' hAmp hP n L hBT hncap hNL
      (T.manStart (m + 1)) bbar ht₁ ht₁τ hampR j' hj' t htmem).1
    rw [timeReg_layer_aux_transfer_sub _ _ (T.tIn m) (T.manStart (m + 1)) (T.t (k' + 1)) t htIn0
        htIn₁ htmem htlt hEqD hsmD j']
    have hν := (timeReg_layer_aux_ident T m hm (T.t (k' + 1)) R hKin t ⟨htin.le, htlt.le⟩).2.2.2.2
    have hxi0 : 0 < ‖T.xi m t‖ := by
      rw [← hxi]; exact norm_pos_iff.2
          (Layer.timeRows_siteShear_aux_xi_ne R K₅ hS4' t ⟨htin.le, htlt.le⟩)
    have hGT : R.growth t * (T.P m).thetaSeed = |T.Theta m t| := by
      have h : R.growth t * (T.P m).thetaSeed * ‖R.xi (T.P m).N t‖ =
          |T.Theta m t| * ‖T.xi m t‖ := hAgrad
      rw [hxi] at h
      exact mul_right_cancel₀ hxi0.ne' h
    have hX0 : 0 ≤ (T.bg m (T.t (k' + 1))).nu κ (T.P m).N * (R.growth t * (T.P m).thetaSeed) := by
      refine mul_nonneg ?_ (mul_nonneg (hAmp t ⟨htin.le, htlt.le⟩).1
          (Real.rpow_pos_of_pos (Real.exp_pos _) _).le)
      unfold Background.nu; exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    rw [← hGT, ← hν, hNm]
    refine hrow.trans ?_
    calc (L + bbar * (T.bg m (T.t (k' + 1))).sigma κ) ^ j' * (T.P m).N ^ (-(13 / 8 * (T.P m).β)) *
          ((T.bg m (T.t (k' + 1))).nu κ (T.P m).N * (R.growth t * (T.P m).thetaSeed))
        ≤ Ls ^ j' * (T.P m).N ^ (-(13 / 8 * (T.P m).β)) *
          ((T.bg m (T.t (k' + 1))).nu κ (T.P m).N * (R.growth t * (T.P m).thetaSeed)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrate_pow (Real.rpow_nonneg (Real.exp_pos _).le _)) hX0
      _ = _ := by ring
  · have hrow := (Layer.nthrSS_spec Pr hSS (T.P m).β (Cg (T.P m).β) (T.P m) rfl hNss' R K₅
        (T.N (m - 1)) hG' hS4' hAmp hP n L hBT hncap hNL
      (T.manStart (m + 1)) bbar ht₁ ht₁τ hampR j' hj' t htmem).2
    rw [timeReg_layer_aux_transfer_sub _ _ (T.tIn m) (T.manStart (m + 1)) (T.t (k' + 1)) t htIn0
        htIn₁ htmem htlt hEqX hsmX j']
    have hν := (timeReg_layer_aux_ident T m hm (T.t (k' + 1)) R hKin t ⟨htin.le, htlt.le⟩).2.2.2.2
    have hxi0 : 0 < ‖T.xi m t‖ := by
      rw [← hxi]; exact norm_pos_iff.2
          (Layer.timeRows_siteShear_aux_xi_ne R K₅ hS4' t ⟨htin.le, htlt.le⟩)
    have hGT : R.growth t * (T.P m).thetaSeed = |T.Theta m t| := by
      have h : R.growth t * (T.P m).thetaSeed * ‖R.xi (T.P m).N t‖ =
          |T.Theta m t| * ‖T.xi m t‖ := hAgrad
      rw [hxi] at h
      exact mul_right_cancel₀ hxi0.ne' h
    have hX0 : 0 ≤ (T.bg m (T.t (k' + 1))).nu κ (T.P m).N * (R.growth t * (T.P m).thetaSeed) := by
      refine mul_nonneg ?_ (mul_nonneg (hAmp t ⟨htin.le, htlt.le⟩).1
          (Real.rpow_pos_of_pos (Real.exp_pos _) _).le)
      unfold Background.nu; exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    rw [← hGT, ← hν, hNm]
    refine hrow.trans ?_
    calc (L + bbar * (T.bg m (T.t (k' + 1))).sigma κ) ^ j' * (T.P m).N ^ (-(29 / 8 * (T.P m).β)) *
          ((T.bg m (T.t (k' + 1))).nu κ (T.P m).N * (R.growth t * (T.P m).thetaSeed))
        ≤ Ls ^ j' * (T.P m).N ^ (-(29 / 8 * (T.P m).β)) *
          ((T.bg m (T.t (k' + 1))).nu κ (T.P m).N * (R.growth t * (T.P m).thetaSeed)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrate_pow (Real.rpow_nonneg (Real.exp_pos _).le _)) hX0
      _ = _ := by ring

/-- The time rows of every layer at order `n`, with rates bounded by the structured gauge, from the
fan bounds. -/
theorem timeReg_layer (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrate : ∀ β : ℝ, 0 < β → Layer.NthrRates Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (hSS : Layer.StructuredShearTimeRows Pr)
    (hNss : ∀ β : ℝ, 0 < β → Layer.NthrSS Pr hSS β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n : ℕ) (Ψ : ℝ) (hΨ1 : 1 ≤ Ψ)
    (hctrl : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ Ψ)
    (hgen : T.GenRows n) :
    ∃ K' K'' : ℝ, 1 ≤ K'' ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (K : ℝ), 1 ≤ K →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls : ℝ, rate T Cg l ≤ L ∧
        L ≤ K * (Layer.Kreg n (T.P l).β * Real.log (T.N l) ^
          EregS7 Pr Cg n (T.P l).β * T.N (l - 1) ^ 3) ∧ LayerTimeRows Cg T n l L Ls) →
      ∃ L Ls : ℝ, rate T Cg m ≤ L ∧
        L ≤ (1 / 2) * max K K' * ((1 + JunkRatio Cg T n m) *
          (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ∧
        Ls ≤
          K'' *
          (max K K' * ((1 + JunkRatio Cg T n m) *
            (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
              EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) +
          T.psi0 (m + 1) * T.sigmaFlat m) ∧
        LayerTimeRows Cg T n m L Ls := by
  classical
  obtain ⟨K', hK'⟩ := timeReg_bgTimeData NStar Cg hNuni hNreg T hT n Ψ hΨ1 hctrl
  obtain ⟨Cgen, hCgen0, hgenA⟩ := timeReg_layer_aux_genRowsT NStar Cg T hT n hgen
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ℝ, P₁ =
      ‖(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0 : R2)‖ := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = ‖(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ)‖ *
    ‖(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1 : R2)‖ := ⟨_, rfl⟩
  have hproj : ∀ i : Fin 2, ‖(EuclideanSpace.proj i : R2 →L[ℝ] ℝ)‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]; exact (Real.norm_eq_abs _).le.trans (abs_apply_le_norm v i)
  have he1 : ∀ i : Fin 2, ‖(e i : R2)‖ = 1 := fun i ↦ by simp [e]
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  have hC₀1 : C₀ ≤ 1 := by
    rw [hC₀, ContinuousLinearMap.norm_smulRight_apply, he1, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hproj 0)).trans (hproj 0)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Cgen * P₁ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef, hP₁]; exact mul_nonneg hCgen0 (norm_nonneg _)
  obtain ⟨K₃, hK₃1, hK₃⟩ := timeReg_layer_aux_bbar_absorb NStar Cg T hT n A C₀ hC₀0 hC₀1
  refine ⟨K', 1 + A + K₃, by linarith, fun m hm K hK holder ↦ ?_⟩
  obtain ⟨L, hrate, hLle, hBG⟩ := hK' m hm K hK holder
  have hm0 : m ≠ 0 := by omega
  have hNm : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hβ : 0 < (T.P m).β := (T.P m).β_pos
  have hthr : NStar (T.P m).β ≤ (T.P m).N := by rw [← hNm]; exact hT.thresholds m hm
  have hNrate' : Layer.NthrRates Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := (hNrate _ hβ).trans hthr
  have hred : ∀ k, 1 ≤ k → T.StateRed k := fun k hk ↦ (hT.state k hk).1
  have hsm : StrictMono T.t := fun a b hab ↦
    (hred (b + 1) (by omega)).t_mono (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) hab
  have hmono : Monotone T.t := hsm.monotone
  obtain ⟨_, -, _, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
      EregS7 Pr Cg n (T.P m).β *
      T.N (m - 1) ^ 3 := ⟨_, rfl⟩
  rw [← hU] at hLle
  have hK1 : 1 ≤ max K K' := hK.trans (le_max_left _ _)
  have hNprev : 0 < T.N (m - 1) := by
    unfold TowerData.N
    split
    · have h1 := hT.base.N0_ge
      have h2 : κ * T.base.A0 = 1e5 := hT.base.normalisation
      rw [h2] at h1
      have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
      linarith
    · exact Real.exp_pos _
  have hI0 : T.t m ∈ T.I m := ⟨le_rfl, hmono (Nat.le_succ m)⟩
  obtain ⟨-, -, ⟨R₀, hKin₀, -, K₀, hS4₀, hG₀, hGl₀⟩, -⟩ := hT.older m hm (T.t m) hI0 m hm le_rfl
  have hlog1 : 1 ≤ Real.log (T.N m) := by
    rw [hNm]; have := Real.log_le_log (Real.exp_pos 1) hG₀.N_ge; rwa [Real.log_exp] at this
  have hlogN : 0 ≤ Real.log (T.N m) := zero_le_one.trans hlog1
  have hL1 : 1 ≤ L := by
    obtain ⟨K₅₀, -, -, -, -, hS4₀', hG₀', hGl₀', hKP₀⟩ :=
      kinConst_raise (T.P m) R₀ K₀ (T.N (m - 1)) (Cg (T.P m).β) hS4₀ hG₀ hGl₀
    exact K₅₀.P_one.trans (hBG m le_rfl (T.t m) hI0 R₀ K₅₀ hKin₀ hS4₀' hG₀' hGl₀' hKP₀).P_le
  have hU0 : 0 ≤ U := by
    have hK0 : 0 ≤ Layer.Kreg n (T.P m).β := by unfold Layer.Kreg; positivity
    rw [hU]; exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg hlogN _)) (pow_nonneg hNprev.le 3)
  have hJ0 : 0 ≤ JunkRatio Cg T n m := by
    unfold JunkRatio
    refine div_nonneg (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
        (Real.rpow_nonneg hNprev.le _)
    have hCf0 := (Classical.choose_spec (Layer.nthrRates_spec Pr (T.P l).β (Cg (T.P l).β))).1 j
    have hl1 : 1 ≤ T.N l := (junkRatio_eventually_aux_ladder NStar Cg T hT).2.2.1 l
    exact mul_nonneg hCf0 (Real.rpow_nonneg (Real.log_nonneg hl1) _)
  obtain ⟨U', hU'⟩ : ∃ U' : ℝ, U' = (1 + JunkRatio Cg T n m) * U := ⟨_, rfl⟩
  have hU'0 : 0 ≤ U' := by rw [hU']; exact mul_nonneg (by linarith) hU0
  have hψσ0 : 0 ≤ T.psi0 (m + 1) * T.sigmaFlat m := by
    have := timeReg_layer_aux_psi0_pos NStar Cg T hT (m + 1) (by omega)
    unfold TowerData.psi0 TowerData.sigmaFlat; exact mul_nonneg this.le (Real.sqrt_nonneg _)
  obtain ⟨Ls, hLs⟩ : ∃ Ls : ℝ, Ls =
      (1 + A + K₃) * (max K K' * U' + T.psi0 (m + 1) * T.sigmaFlat m) := ⟨_, rfl⟩
  have hLU : L ≤ max K K' * U' := by
    refine hLle.trans ?_
    rw [hU']
    have : 0 ≤ max K K' * ((1 + JunkRatio Cg T n m) * U) :=
      mul_nonneg (zero_le_one.trans hK1) (hU' ▸ hU'0)
    nlinarith
  have hLLs : (1 + A + K₃) * L ≤ Ls := by
    rw [hLs]; exact mul_le_mul_of_nonneg_left
        (hLU.trans (le_add_of_nonneg_right hψσ0)) (by linarith)
  have hNuni' : Layer.NthrUniform Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := (hNuni _ hβ).trans hthr
  have hNss' : Layer.NthrSS Pr hSS (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := (hNss _ hβ).trans hthr
  have hNkin' : Layer.NthrKin (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N :=
    le_trans (by unfold Layer.NthrRates; exact le_max_right _ _) hNrate'
  have hkinSpec := Classical.choose_spec (Layer.nthrRates_kin (T.P m).β (Cg (T.P m).β))
  obtain ⟨Cx, hCxdef⟩ : ∃ Cx : ℕ → ℝ, Cx =
      Classical.choose (Layer.nthrRates_kin (T.P m).β (Cg (T.P m).β)) := ⟨_, rfl⟩
  rw [← hCxdef] at hkinSpec
  obtain ⟨Cb, hCxb1, -, hkin⟩ := hkinSpec
  obtain ⟨cξ, hcξ⟩ : ∃ cξ : ℝ, cξ = ∑ j ∈ Finset.range (n + 2), Cx j * Real.log (T.N m) ^ Cx j :=
    ⟨_, rfl⟩
  have hcξ0 : 0 ≤ cξ := hcξ ▸ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (zero_le_one.trans (hCxb1 j).1) (Real.rpow_nonneg hlogN _)
  have hcξj : ∀ j ≤ n + 1, Cx j * Real.log (T.N m) ^ Cx j ≤ cξ := fun j hj ↦
    hcξ ▸ Finset.single_le_sum (f := fun j ↦ Cx j * Real.log (T.N m) ^ Cx j)
      (fun j _ ↦ mul_nonneg (zero_le_one.trans (hCxb1 j).1) (Real.rpow_nonneg hlogN _))
      (Finset.mem_range.2 (by omega))
  obtain ⟨bbar, hbbar⟩ : ∃ bbar : ℝ, bbar = A + cξ * C₀ := ⟨_, rfl⟩
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; positivity
  obtain ⟨hgJ0, hσrate⟩ := timeReg_layer_aux_sigma_le_rate NStar Cg T hT m hm
  have hσL : Real.sqrt (κ * T.Aflat4 m) ≤ L := hσrate.trans hrate
  have hrateLs : L + bbar * Real.sqrt (κ * T.Aflat4 m) ≤ Ls := by
    have h1 : A * Real.sqrt (κ * T.Aflat4 m) ≤ A * L := mul_le_mul_of_nonneg_left hσL hA0
    have h2 : cξ * C₀ * Real.sqrt (κ * T.Aflat4 m) ≤ K₃ * U := by
      rw [hcξ, hCxdef, hU]; exact (hK₃ m hm).2
    have h3 : U ≤ max K K' * U' := by
      rw [hU']
      have : U ≤ (1 + JunkRatio Cg T n m) * U := by nlinarith
      exact this.trans (le_mul_of_one_le_left (hU' ▸ hU'0) hK1)
    calc L + bbar * Real.sqrt (κ * T.Aflat4 m)
        = L + A * Real.sqrt (κ * T.Aflat4 m) + cξ * C₀ * Real.sqrt (κ * T.Aflat4 m) := by
          rw [hbbar]; ring
      _ ≤ max K K' * U' + A * (max K K' * U') + K₃ * (max K K' * U') :=
          add_le_add (add_le_add hLU (h1.trans (mul_le_mul_of_nonneg_left hLU hA0)))
            (h2.trans (mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hK₃1)))
      _ = (1 + A + K₃) * (max K K' * U') := by ring
      _ ≤ Ls := by
        rw [hLs]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hψσ0) (by linarith)
  have hLs0 : 0 ≤ Ls := le_trans (by positivity) hrateLs
  refine ⟨L, Ls, hrate, by rw [hU] at hLle; exact hLle, by rw [hLs, hU', hU], ?_⟩
  have hF := timeReg_layer_aux_fields NStar Cg hNuni hNrate T hT n m hm L hBG
  have hS := timeReg_layer_aux_sites NStar Cg hNuni hNrate hSS hNss T hT n m hm L hBG hL1 Cgen
      hCgen0 hgenA cξ hcξ0
    (fun j hj ↦ by rw [← hCxdef]; exact hcξj j hj) bbar
      (by rw [hbbar, hAdef, hP₁, hC₀]; ring) Ls hrateLs
  exact
    { fieldTh := hF.1
      fieldOm := hF.2.1
      siteCrude := hF.2.2
      siteG := fun hcap j' hj' t ht hman ↦ (hS hcap j' hj' t ht hman).1
      siteD := fun hcap j' hj' t ht hman ↦ (hS hcap j' hj' t ht hman).2.1
      cross := fun hcap j' hj' t ht hman ↦ (hS hcap j' hj' t ht hman).2.2 }

end SolutionConstruction
end BoussinesqBlowup

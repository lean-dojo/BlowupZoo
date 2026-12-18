/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus
import BoussinesqBlowup.Basic
import PDE.FDeriv.PartialDeriv.WithinExtension

public import BoussinesqBlowup.Layer.Iteration.PieceSmooth

/-!
# Envelope scales and the Taylor row of the temperature error

Defines the envelope scale `envScale` of piece `j`, the cost `lamPow` of derivatives and the
envelope bounds `EnvBoundAt` and `EnvBoundUpTo`, and proves the bound for the main piece
`LayerKin.mainPiece` (`exists_envBoundAt_main_piece`). Above a threshold the gauge hypotheses give
`PhaseHyp`, and the envelope bounds give the envelope hypotheses `EnvHyp` (`phaseHyp_of_gaugeHyp`,
`envHyp_of_envBoundUpTo`), from which `exists_cnorm_uMpres_coef_le` bounds the coefficients of the
local velocity `uMpres`. The Taylor row of the temperature error is bounded by
`cnorm_ftTh_taylor_le`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The envelope scale of piece `j` at time `t`, `growth(t) θ_seed N ^ (-2β(j - 1))`. Piece `j + 1`
is `N ^ (-2β)` smaller than piece `j`. -/
@[expose] def envScale (p : LayerParams) (R : RecipeKin κ M B) (j : ℕ) (t : ℝ) : ℝ :=
  R.growth t * p.thetaSeed * p.N ^ (-(2 * p.β * ((j : ℝ) - 1)))

/-- Natural powers of the gauge `log N ^ C` are at most `log N ^ (|C| * k)` once `1 ≤ log N`. -/
theorem LayerParams.gauge_pow_le (p : LayerParams) {C : ℝ} (hlog1 : 1 ≤ Real.log p.N) (k : ℕ) :
    p.gauge C ^ k ≤ Real.log p.N ^ (|C| * k) := by
  unfold LayerParams.gauge
  rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hlog1)]
  exact Real.rpow_le_rpow_of_exponent_le hlog1
      (by nlinarith [le_abs_self C, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

/-- The cost `N ^ (2βm)` of `m` derivatives of a coefficient, which varies on the scale
`ℓ = N ^ (-2β)`. -/
@[expose] def lamPow (p : LayerParams) (m : ℕ) : ℝ := p.N ^ (2 * p.β * m)

/-- The cost of `m` derivatives is positive. -/
theorem lamPow_pos (p : LayerParams) (m : ℕ) : 0 < lamPow p m := by
  unfold lamPow; exact Real.rpow_pos_of_pos p.N_pos _

open Lean Meta Qq Mathlib.Meta.Positivity in
/-- The `positivity` extension for the frequency `p.N`, the envelope radius `p.ell`, the seed and
parked amplitudes `p.thetaSeed` and `p.thetaPark` of a layer, and the cost `lamPow p m` of `m`
derivatives: all five are positive. Powers `p.N ^ x` then follow from Mathlib's extension for
`Real.rpow`. -/
@[positivity LayerParams.N _, LayerParams.ell _, LayerParams.thetaSeed _, LayerParams.thetaPark _,
  lamPow _ _]
public meta def evalLayerParams : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(LayerParams.N $p) =>
    assertInstancesCommute
    pure (.positive q(LayerParams.N_pos $p))
  | 0, ~q(ℝ), ~q(LayerParams.ell $p) =>
    assertInstancesCommute
    pure (.positive q(LayerParams.ell_pos $p))
  | 0, ~q(ℝ), ~q(LayerParams.thetaSeed $p) =>
    assertInstancesCommute
    pure (.positive q(LayerParams.thetaSeed_pos $p))
  | 0, ~q(ℝ), ~q(LayerParams.thetaPark $p) =>
    assertInstancesCommute
    pure (.positive q(LayerParams.thetaPark_pos $p))
  | 0, ~q(ℝ), ~q(lamPow $p $m) =>
    assertInstancesCommute
    pure (.positive q(lamPow_pos $p $m))
  | _, _, _ => throwError "not N, ell, thetaSeed, thetaPark or lamPow"

example (p : LayerParams) : 0 < p.N := by positivity
example (p : LayerParams) : 0 < p.ell := by positivity
example (p : LayerParams) : 0 < p.thetaSeed := by positivity
example (p : LayerParams) : 0 ≤ p.thetaSeed := by positivity
example (p : LayerParams) : 0 < p.thetaPark := by positivity
example (p : LayerParams) (m : ℕ) : 0 < lamPow p m := by positivity
example (p : LayerParams) (e : ℝ) : 0 < p.N ^ e := by positivity
example (p : LayerParams) (m : ℕ) {C : ℝ} (hC : 0 < C) : 0 < C * lamPow p m + p.thetaSeed := by
  positivity

/-- The amplitude hypothesis of a layer: on the stage the growth is nonnegative and
`growth θ_seed ≤ 2 θ_park`. -/
@[expose] def AmpBound (p : LayerParams) (R : RecipeKin κ M B) : Prop :=
  ∀ t ∈ Icc B.tIn B.τ, 0 ≤ R.growth t ∧ R.growth t * p.thetaSeed ≤ 2 * p.thetaPark

/-- The envelope bound of Lemma 4.7 for piece `i` at time `t` in order `m`: each temperature
coefficient is at most `C (log N) ^ C envScale_i(t) N ^ (2βm)` in `C^m`, and each vorticity
coefficient of harmonic `l` at most `ν l` times that. -/
@[expose] def EnvBoundAt (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (C : ℝ)
    (i m : ℕ) (t : ℝ) : Prop :=
  ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm m ((piece Pr p R Nprev i).th.g l q t) ≤
      ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R i t * lamPow p m) ∧
    Analysis.cnorm m ((piece Pr p R Nprev i).om.g l q t) ≤
      ENNReal.ofReal (B.nu κ p.N * l * (C * Real.log p.N ^ C * envScale p R i t * lamPow p m))

/-- `EnvBoundAt` with one constant `C₀` for all pieces `1 ≤ i ≤ j`, all orders up to `mtop` and all
times of the stage. -/
@[expose]
def EnvBoundUpTo (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (C₀ : ℝ)
    (j mtop : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ j → ∀ m' ≤ mtop, ∀ s ∈ Icc B.tIn B.τ, EnvBoundAt Pr p R Nprev C₀ i m' s

/-- The first piece of a layer: the seed mode carried from the start of the layer and switched on by
the ramp. -/
@[expose]
def LayerKin.mainPiece (K : LayerKin) (Pr : Profiles) (p : LayerParams) (Nprev : ℝ) : Pres2 :=
  Pres2.smulTime (ramp Pr K.B Nprev) (K.solOp p.N K.B.tIn (seedMode Pr p))

/-- A piece equal to the carried seed mode scaled in time by `w` has the single mode `(1, 0)`, given
by the propagator. -/
theorem LayerKin.smulTime_solOp_seedMode_coef (K : LayerKin) (Pr : Profiles)
    (p : LayerParams) (w : ℝ → ℝ)
    {P : Pres2} (hP : P = Pres2.smulTime w (K.solOp p.N K.B.tIn (seedMode Pr p))) (t : ℝ) (x : R2) :
    P.th.g 1 0 t x =
      -(w t * (p.thetaSeed * Pr.f (p.ell⁻¹ • K.backLabel t K.B.tIn x) * K.growth t)) ∧
    P.om.g 1 0 t x =
        -(w t * (K.B.nu K.κ p.N * 1 *
          (p.thetaSeed * Pr.f (p.ell⁻¹ • K.backLabel t K.B.tIn x) * K.whatD t))) ∧
    (∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) → P.th.g l q t x = 0 ∧ P.om.g l q t x = 0) ∧
    P.th.L = 1 ∧ P.om.L = 1 := by
  subst hP
  refine ⟨?_, ?_, fun l q hne ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [Pres2.smulTime, Analysis.Pres.smulFun, LayerKin.solOp, LayerKin.solOpPair, seedMode,
        Analysis.Pres.coef,
      Analysis.Pres.zero, LayerKin.growth, PiLp.smul_apply]
  · simp [Pres2.smulTime, Analysis.Pres.smulFun, LayerKin.solOp, LayerKin.solOpPair, seedMode,
        Analysis.Pres.coef,
      Analysis.Pres.zero, LayerKin.whatD, PiLp.smul_apply]
  · have hne' : ¬(l = 1 ∧ q = 0) := fun h ↦ hne (by rw [h.1, h.2])
    simp [Pres2.smulTime, Analysis.Pres.smulFun, LayerKin.solOp, LayerKin.solOpPair, seedMode,
        Analysis.Pres.coef,
      Analysis.Pres.zero, hne']
  · have hne' : ¬(l = 1 ∧ q = 0) := fun h ↦ hne (by rw [h.1, h.2])
    simp [Pres2.smulTime, Analysis.Pres.smulFun, LayerKin.solOp, LayerKin.solOpPair, seedMode,
        Analysis.Pres.coef,
      Analysis.Pres.zero, hne']
  · change max 1 0 = 1; norm_num
  · change max 1 0 = 1; norm_num

/-- The coefficients of the main piece (piece 1): on harmonic 1, slot 0, minus the ramp times the
evolved seed, `θ_seed f(Φ(t_in, t) x/ℓ)` times the growth for the temperature and `ν` times `whatD`
for the vorticity. All other coefficients vanish. -/
theorem mainPiece_coef (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ)
    (t : ℝ) (x : R2) :
    (piece Pr p R Nprev 1).th.g 1 0 t x =
        -(ramp Pr B Nprev t * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t)) ∧
    (piece Pr p R Nprev 1).om.g 1 0 t x =
        -(ramp Pr B Nprev t *
          (B.nu κ p.N * 1 * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.whatD t))) ∧
    (∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
        (piece Pr p R Nprev 1).th.g l q t x = 0 ∧ (piece Pr p R Nprev 1).om.g l q t x = 0) := by
  have hp : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by rfl
  rw [hp]
  obtain ⟨h1, h2, h3, -⟩ := R.layerKin.smulTime_solOp_seedMode_coef Pr p (ramp Pr B Nprev)
      (P := mainPiece Pr p R Nprev) rfl t x
  exact ⟨h1, h2, h3⟩

/-- The ramp profile takes values in `[0, 1]`. -/
theorem wb_mem_Icc (Pr : Profiles) (s : ℝ) : 0 ≤ Pr.wb s ∧ Pr.wb s ≤ 1 := by
  have hmono : Monotone Pr.wb :=
    monotone_of_deriv_nonneg (Pr.hw.smooth.differentiable (by simp)) fun s ↦ (Pr.hw.deriv_range s).1
  constructor
  · rw [← Pr.hw.zero (min s 0) (min_le_right _ _)]; exact hmono (min_le_left _ _)
  · rw [← Pr.hw.one (max s 1) (le_max_right _ _)]; exact hmono (le_max_left _ _)

/-- The zero function has `C^m` norm below anything. -/
theorem cnorm_zero_fun_le (m : ℕ) (X : ℝ≥0∞) : Analysis.cnorm m (fun _ : R2 ↦ (0 : ℝ)) ≤ X := by
  have h : Analysis.cnorm m (fun _ : R2 ↦ (0 : ℝ)) ≤ ENNReal.ofReal 0 :=
    Analysis.cnorm_le_of_forall_le fun w _ x ↦ by
      rcases eq_or_ne w [] with rfl | hw
      · simp [iteratedPartialDeriv_word]
      · rw [Analysis.iterPartial_const 0 w hw]; simp
  rw [ENNReal.ofReal_zero] at h
  exact h.trans (by simp)

/-- Composition with a dilated linear map: `‖c f(λ A x)‖_(C^m) ≤ |c| (2K) ^ m λ ^ m cn m f` when
`‖A‖ ≤ K`, `2K ≥ 1` and `λ ≥ 1`. -/
theorem cnorm_const_mul_comp_dilate_le {f : R2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f)
    (m : ℕ) (A : R2 →L[ℝ] R2) {K : ℝ} (hK1 : 1 ≤ 2 * K) (hK : ‖A‖ ≤ K) {lam : ℝ}
    (hlam : 1 ≤ lam) (c : ℝ) :
    Analysis.cnorm m (fun x ↦ c * f (lam • A x)) ≤
      ENNReal.ofReal (|c| * ((2 * K) ^ m * (lam ^ m * Analysis.cn m f))) := by
  have hK0 : 0 ≤ K := by linarith
  have hFs : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 ↦ f (lam • y)) := hf.comp (contDiff_const_smul _)
  have hcf : Analysis.cnorm m f ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hf.of_le (by exact_mod_cast le_top)) hfc).ne
  have hCf0 : 0 ≤ Analysis.cn m f := ENNReal.toReal_nonneg
  have hFb : ∀ v : List (Fin 2), v.length ≤ m → ∀ y,
      |iteratedPartialDeriv v (fun y : R2 ↦ f (lam • y)) y| ≤ lam ^ m * Analysis.cn m f := by
    intro v hv y
    rw [Analysis.iteratedPartialDeriv_comp_smul hf lam v]
    simp only [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans hlam)]
    have h1 : |iteratedPartialDeriv v f (lam • y)| ≤ Analysis.cn m f :=
      Analysis.abs_iterPartial_le_cn hcf v hv _
    have h2 : lam ^ v.length ≤ lam ^ m := pow_le_pow_right₀ hlam hv
    exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
  have hAK : ∀ i j : Fin 2, |A (EuclideanSpace.single i (1 : ℝ)) j| ≤ K := by
    intro i j
    have h1 : |A (EuclideanSpace.single i (1 : ℝ)) j| ≤ ‖A (EuclideanSpace.single i (1 : ℝ))‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (A (EuclideanSpace.single i (1 : ℝ))) j
    have h2 : ‖A (EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖A‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
      A.le_opNorm _
    have h3 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    rw [h3, mul_one] at h2
    linarith
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_const_mul c (fun x ↦ f (lam • A x)) w, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hB := Analysis.abs_iteratedPartialDeriv_comp_clm_le A K hAK hK0 w (fun y : R2 ↦ f (lam • y))
      (lam ^ m * Analysis.cn m f)
    (by positivity) (hFs.of_le (by exact_mod_cast le_top)) (fun v hv y ↦ hFb v (hv.trans hw) y) x
  refine hB.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_right₀ hK1 hw

/-- Lemma 4.7 for the first piece of a layer: its coefficients obey the envelope bound of index one.
-/
theorem LayerKin.mainPiece_env (Pr : Profiles) (Cg : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ (p : LayerParams) (K : LayerKin) (Kc : S4Const) (Nprev : ℝ),
      K.RecipeBounds p Kc Nprev Cg →
      (∀ t ∈ Icc K.B.tIn K.B.τ, 0 ≤ K.growth t) → ∀ t ∈ Icc K.B.tIn K.B.τ, ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm m ((K.mainPiece Pr p Nprev).th.g l q t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * (K.growth t * p.thetaSeed) * lamPow p m) ∧
        Analysis.cnorm m ((K.mainPiece Pr p Nprev).om.g l q t) ≤
          ENNReal.ofReal (K.B.nu K.κ p.N * l *
            (C * Real.log p.N ^ C * (K.growth t * p.thetaSeed) * lamPow p m)) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) Pr.f := Pr.hf.smooth.smooth
  have hfc : HasCompactSupport Pr.f := Pr.hf.smooth.compact
  have hCf0 : 0 ≤ Analysis.cn m Pr.f := ENNReal.toReal_nonneg
  refine ⟨max (Analysis.cn m Pr.f * 2 ^ m) (max (|Cg| * (m + 1)) 1), ?_⟩
  intro p K Kc Nprev hK hgr0 t ht
  have hG := hK.gauge
  have hc := fun x ↦ K.smulTime_solOp_seedMode_coef Pr p (ramp Pr K.B Nprev)
      (P := K.mainPiece Pr p Nprev) rfl t x
  set C : ℝ := max (Analysis.cn m Pr.f * 2 ^ m) (max (|Cg| * (m + 1)) 1)
  have hCf : Analysis.cn m Pr.f * 2 ^ m ≤ C := le_max_left _ _
  have hCg : |Cg| * (m + 1) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have htIn : K.B.tIn ∈ Icc K.B.tIn K.B.τ := left_mem_Icc.2 hK.tIn_lt.le
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hK.deform K.B.tIn htIn K.B.tIn htIn
    rwa [K.flow.init K.B.tIn htIn, ContinuousLinearMap.norm_id] at h1
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have hγL : p.gammaStar ≤ Real.log p.N ^ Cg := hG.gammaStar
  have hgr : 0 ≤ K.growth t := hgr0 t ht
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hramp : 0 ≤ ramp Pr K.B Nprev t ∧ ramp Pr K.B Nprev t ≤ 1 := wb_mem_Icc Pr _
  have hlam : p.ell⁻¹ = p.N ^ (2 * p.β) := by
    unfold LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
  have hlam1 : 1 ≤ p.ell⁻¹ := by
    rw [hlam]; exact Real.one_le_rpow (by linarith [Real.add_one_le_exp (1 : ℝ)])
        (by linarith [p.β_pos])
  have hlamm : (p.ell⁻¹) ^ m = lamPow p m := by
    rw [hlam, lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hpowlog : ∀ a : ℝ, a ≤ C → Real.log p.N ^ a ≤ Real.log p.N ^ C := fun a ha ↦
    Real.rpow_le_rpow_of_exponent_le hlog1 ha
  have hγm : p.gammaStar ^ m ≤ Real.log p.N ^ (Cg * m) := by
    calc p.gammaStar ^ m ≤ (Real.log p.N ^ Cg) ^ m := pow_le_pow_left₀ hγ0 hγL m
      _ = Real.log p.N ^ (Cg * m) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
  have hCgm : Cg * m ≤ C := by
    have : Cg * m ≤ |Cg| * (m + 1) := by
      have h1 : Cg * m ≤ |Cg| * m := mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
      have h2 : |Cg| * m ≤ |Cg| * (m + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      linarith
    linarith
  have hCgm1 : Cg + Cg * m ≤ C := by grind
  have h2K : (2 * p.gammaStar) ^ m ≤ 2 ^ m * Real.log p.N ^ C := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hγm.trans (hpowlog _ hCgm)) (by positivity)
  have hAΦ : ‖K.Phi K.B.tIn t‖ ≤ p.gammaStar := hK.deform t ht K.B.tIn htIn
  have hramp0 : 0 ≤ ramp Pr K.B Nprev t := hramp.1
  have hcore := fun c : ℝ ↦
      cnorm_const_mul_comp_dilate_le hf hfc m (K.Phi K.B.tIn t) (by linarith) hAΦ hlam1 c
  intro l q
  by_cases h10 : (l, q) = (1, (0 : Fin 2))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
    constructor
    · have e : (K.mainPiece Pr p Nprev).th.g 1 0 t =
          fun x ↦ (-(ramp Pr K.B Nprev t * p.thetaSeed * K.growth t)) *
            Pr.f (p.ell⁻¹ • K.Phi K.B.tIn t x) := by
        funext x
        rw [(hc x).1]
        change _ = -(ramp Pr K.B Nprev t * p.thetaSeed * K.growth t) *
            Pr.f (p.ell⁻¹ • K.backLabel t K.B.tIn x)
        ring
      rw [e]
      refine (hcore _).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : |(-(ramp Pr K.B Nprev t * p.thetaSeed * K.growth t))| ≤
          p.thetaSeed * K.growth t := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
        calc ramp Pr K.B Nprev t * p.thetaSeed * K.growth t ≤ 1 * p.thetaSeed * K.growth t := by
              gcongr; exact hramp.2
          _ = p.thetaSeed * K.growth t := by ring
      calc |(-(ramp Pr K.B Nprev t * p.thetaSeed * K.growth t))| * ((2 * p.gammaStar) ^ m *
          ((p.ell⁻¹) ^ m * Analysis.cn m Pr.f))
          ≤ (p.thetaSeed * K.growth t) *
            ((2 ^ m * Real.log p.N ^ C) * ((p.ell⁻¹) ^ m * Analysis.cn m Pr.f)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2K (by positivity)) (by positivity)
              (by positivity)
        _ = (Analysis.cn m Pr.f * 2 ^ m) * Real.log p.N ^ C * (K.growth t * p.thetaSeed) *
            (p.ell⁻¹) ^ m := by ring
        _ ≤ C * Real.log p.N ^ C * (K.growth t * p.thetaSeed) * (p.ell⁻¹) ^ m := by
            gcongr
        _ = C * Real.log p.N ^ C * (K.growth t * p.thetaSeed) * lamPow p m := by rw [hlamm]
    · have hg1 : K.growth K.B.tIn = 1 := by
        change (K.Rhat K.B.tIn K.B.tIn (e 0)) 0 = 1
        rw [K.prop.init K.B.tIn htIn]; simp [e]
      have hRh : ‖K.Rhat t K.B.tIn‖ ≤ Kc.CR' * K.growth t := by
        have h := hK.propagator K.B.tIn htIn t ht ht.1
        rwa [hg1, mul_one] at h
      have hW : |K.whatD t| ≤ Kc.CR' * K.growth t := by
        have h1 : |K.whatD t| ≤ ‖K.Rhat t K.B.tIn (e 0)‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (K.Rhat t K.B.tIn (e 0)) 1
        have h2 : ‖K.Rhat t K.B.tIn (e 0)‖ ≤ ‖K.Rhat t K.B.tIn‖ := by
          have := (K.Rhat t K.B.tIn).le_opNorm (e 0)
          rwa [show ‖e 0‖ = 1 by simp [e], mul_one] at this
        linarith
      have hν : 0 ≤ K.B.nu K.κ p.N := by unfold Background.nu; positivity
      have hCR : Kc.CR' ≤ Real.log p.N ^ Cg := hG.CR'
      have hCRm : Kc.CR' * (2 * p.gammaStar) ^ m ≤ 2 ^ m * Real.log p.N ^ C := by
        calc Kc.CR' * (2 * p.gammaStar) ^ m ≤
              Real.log p.N ^ Cg * (2 ^ m * Real.log p.N ^ (Cg * m)) := by
              rw [mul_pow]
              exact mul_le_mul hCR (mul_le_mul_of_nonneg_left hγm (by positivity)) (by positivity)
                  (Real.rpow_nonneg hlog0 _)
          _ = 2 ^ m * Real.log p.N ^ (Cg + Cg * m) := by rw [Real.rpow_add (by linarith)]; ring
          _ ≤ 2 ^ m * Real.log p.N ^ C :=
            mul_le_mul_of_nonneg_left (hpowlog _ hCgm1) (by positivity)
      have e : (K.mainPiece Pr p Nprev).om.g 1 0 t =
          fun x ↦ (-(ramp Pr K.B Nprev t * K.B.nu K.κ p.N * p.thetaSeed * K.whatD t)) *
            Pr.f (p.ell⁻¹ • K.Phi K.B.tIn t x) := by
        funext x
        rw [(hc x).2.1]
        change _ = -(ramp Pr K.B Nprev t * K.B.nu K.κ p.N * p.thetaSeed * K.whatD t) *
            Pr.f (p.ell⁻¹ • K.backLabel t K.B.tIn x)
        ring
      rw [e]
      refine (hcore _).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : |(-(ramp Pr K.B Nprev t * K.B.nu K.κ p.N * p.thetaSeed * K.whatD t))| ≤
          K.B.nu K.κ p.N * p.thetaSeed * (Kc.CR' * K.growth t) := by
        rw [abs_neg, abs_mul, abs_of_nonneg
            (by positivity : 0 ≤ ramp Pr K.B Nprev t * K.B.nu K.κ p.N * p.thetaSeed)]
        calc ramp Pr K.B Nprev t * K.B.nu K.κ p.N * p.thetaSeed * |K.whatD t|
            ≤ 1 * K.B.nu K.κ p.N * p.thetaSeed * (Kc.CR' * K.growth t) := by gcongr; exact hramp.2
          _ = _ := by ring
      calc |(-(ramp Pr K.B Nprev t * K.B.nu K.κ p.N * p.thetaSeed * K.whatD t))| *
            ((2 * p.gammaStar) ^ m * ((p.ell⁻¹) ^ m * Analysis.cn m Pr.f))
          ≤ (K.B.nu K.κ p.N * p.thetaSeed * (Kc.CR' * K.growth t)) *
            ((2 * p.gammaStar) ^ m * ((p.ell⁻¹) ^ m * Analysis.cn m Pr.f)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = K.B.nu K.κ p.N * (p.thetaSeed * K.growth t) * (Kc.CR' * (2 * p.gammaStar) ^ m) *
            ((p.ell⁻¹) ^ m * Analysis.cn m Pr.f) := by ring
        _ ≤ K.B.nu K.κ p.N * (p.thetaSeed * K.growth t) * (2 ^ m * Real.log p.N ^ C) *
            ((p.ell⁻¹) ^ m * Analysis.cn m Pr.f) := by
            gcongr
        _ = K.B.nu K.κ p.N * 1 * ((Analysis.cn m Pr.f * 2 ^ m) * Real.log p.N ^ C *
            (K.growth t * p.thetaSeed) * (p.ell⁻¹) ^ m) := by
            linarith
        _ ≤ K.B.nu K.κ p.N * 1 * (C * Real.log p.N ^ C *
            (K.growth t * p.thetaSeed) * (p.ell⁻¹) ^ m) := by
            gcongr
        _ = K.B.nu K.κ p.N * (1 : ℕ) *
            (C * Real.log p.N ^ C * (K.growth t * p.thetaSeed) * lamPow p m) := by
            grind
  · obtain ⟨h1, h2⟩ : (∀ x, (K.mainPiece Pr p Nprev).th.g l q t x = 0) ∧
        (∀ x, (K.mainPiece Pr p Nprev).om.g l q t x = 0) :=
      ⟨fun x ↦ ((hc x).2.2.1 l q h10).1, fun x ↦ ((hc x).2.2.1 l q h10).2⟩
    rw [show (K.mainPiece Pr p Nprev).th.g l q t = fun _ ↦ 0 from funext h1,
      show (K.mainPiece Pr p Nprev).om.g l q t = fun _ ↦ 0 from funext h2]
    exact ⟨cnorm_zero_fun_le m _, cnorm_zero_fun_le m _⟩

/-- The envelope bound for the main piece. Above a threshold, for each order `m` there is `C` with
`EnvBoundAt` for piece 1 at every time of the stage. This starts the induction of Lemma 4.7. -/
theorem exists_envBoundAt_main_piece (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ m : ℕ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt Pr p R Nprev C 1 m t := by
  refine ⟨0, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := LayerKin.mainPiece_env Pr Cg m
  refine ⟨C, fun p _ _ κ B R K Nprev hG hH hA t ht l q ↦ ?_⟩
  have henv : envScale p R 1 t = R.growth t * p.thetaSeed := by simp [envScale]
  rw [henv, show piece Pr p R Nprev 1 = mainPiece Pr p R Nprev by simp [piece, pieceFam]]
  exact hC p R.layerKin K Nprev (hH.recipeBounds hG) (fun s hs ↦ (hA s hs).1) t ht l q

/-- Above a threshold, the phase of a layer satisfies `PhaseHyp` on the ball of radius `γ* ℓ` with
constants `γ*` and `K.CX`, at every time of the stage. -/
theorem phaseHyp_of_gaugeHyp (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ t ∈ Icc B.tIn B.τ, PhaseHyp (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Nthr, hThr⟩ := piece_smooth_auxThr β Cg hβ
  refine ⟨Nthr, fun p hpβ hpN κ B R K Nprev hG hH t ht ↦ ?_⟩
  have hwf := hH.wf
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hH.deform B.tIn htIn B.tIn htIn
    rwa [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
  have hell : 0 < p.ell := p.ell_pos
  have hellE : p.ell = p.N ^ (-(2 * β)) := by rw [← hpβ]; rfl
  have hL : 0 ≤ p.gauge Cg := Real.rpow_nonneg hlog0 _
  have hCX : K.CX ≤ p.gauge Cg := hG.CX
  have hγ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have h1 := hThr p.N hpN hNe
  have hsmall : K.CX * (p.gammaStar * p.ell) ^ 2 ≤ 1 / 8 := by
    calc K.CX * (p.gammaStar * p.ell) ^ 2 ≤ p.gauge Cg * (p.gauge Cg * p.ell) ^ 2 := by
          have : (p.gammaStar * p.ell) ^ 2 ≤ (p.gauge Cg * p.ell) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hγ hell.le) 2
          exact mul_le_mul hCX this (by positivity) hL
      _ ≤ 1 / 8 := by rw [hellE]; exact h1
  have hy : p.gammaStar * p.ell ≤ p.gauge Cg * p.ell := mul_le_mul_of_nonneg_right hγ hell.le
  have hone : p.gammaStar * p.ell ≤ 1 := by
    rcases le_or_gt 0 Cg with hc | hc
    · have hL1 : 1 ≤ p.gauge Cg := Real.one_le_rpow hlog1 hc
      have h2 : (p.gauge Cg * p.ell) ^ 2 ≤ 1 / 8 := by
        have : (p.gauge Cg * p.ell) ^ 2 ≤ p.gauge Cg * (p.gauge Cg * p.ell) ^ 2 :=
          le_mul_of_one_le_left (by positivity) hL1
        rw [hellE] at this ⊢
        exact this.trans h1
      nlinarith [hy, mul_nonneg hL hell.le]
    · have hL1 : p.gauge Cg ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog1 hc.le
      have hℓ1 : p.ell ≤ 1 := by
        rw [hellE]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
      calc p.gammaStar * p.ell ≤ p.gauge Cg * p.ell := hy
        _ ≤ 1 * 1 := mul_le_mul hL1 hℓ1 hell.le zero_le_one
        _ = 1 := one_mul 1
  refine ⟨hH.phaseHX t ht, hγ1, K.CX_pos, by positivity, ?_⟩
  refine le_min hone ?_
  have hc : (1 : ℝ) / 8 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3 := by cega
  refine (Real.le_sqrt (by positivity) (div_nonneg (by linarith [hc]) K.CX_pos.le)).mpr ?_
  rw [le_div_iff₀ K.CX_pos]
  nlinarith [hsmall, hc]

/-- Above a threshold, the envelope bounds `EnvBoundUpTo` give the envelope hypotheses `EnvHyp` of
Lemma 4.2 for every coefficient of harmonic `l ≥ 1` of pieces `1 ≤ i ≤ j`, with radius `γ* ℓ`, scale
`λ = N ^ (2β)` and frequency `N l`. -/
theorem envHyp_of_envBoundUpTo (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ (C₀ : ℝ) (j mtop : ℕ), EnvBoundUpTo Pr p R Nprev C₀ j mtop →
      ∀ i, 1 ≤ i → i ≤ j → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
        EnvHyp ((piece Pr p R Nprev i).th.g l q s) (p.gammaStar * p.ell)
          (max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R i s)) (p.N ^ (2 * p.β)) (p.N * l) mtop ∧
        EnvHyp ((piece Pr p R Nprev i).om.g l q s) (p.gammaStar * p.ell)
          (max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i s))) (p.N ^ (2 * p.β))
            (p.N * l) mtop := by
  obtain ⟨Nthr, hsm⟩ := piece_smooth Pr β Cg
  refine ⟨Nthr, fun p hpβ hpN κ B R K Nprev hG hH C₀ j mtop hE i hi hij s hs l hl q ↦ ?_⟩
  have hwf := hH.wf
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hH.deform B.tIn htIn B.tIn htIn
    rwa [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
  have hβ1 : 2 * p.β ≤ 1 := by linarith [p.β_le]
  have hβ0 : 0 ≤ 2 * p.β := by linarith [p.β_pos]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 hβ0
  have hlamle : p.N ^ (2 * p.β) ≤ p.N * l := by
    calc p.N ^ (2 * p.β) ≤ p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hβ1
      _ = p.N * 1 := by rw [Real.rpow_one, mul_one]
      _ ≤ p.N * l := mul_le_mul_of_nonneg_left hl1 hNpos.le
  have hlamell : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by
    have : p.N ^ (2 * p.β) * p.ell = 1 := by
      unfold LayerParams.ell
      rw [← Real.rpow_add hNpos]; simp
    calc (1 : ℝ) ≤ p.gammaStar := hγ1
      _ = p.N ^ (2 * p.β) * p.ell * p.gammaStar := by rw [this, one_mul]
      _ = p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by ring
  have hlamPow : ∀ i' : ℕ, lamPow p i' = (p.N ^ (2 * p.β)) ^ i' := fun i' ↦ by
    rw [lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  obtain ⟨⟨hs1, -⟩, ⟨hs2, -⟩, -, -⟩ := hsm p hpβ hpN R K Nprev hG hH i hi s hs l q
  obtain ⟨hsub, -⟩ := (layer_tsupport_subset_seedSupp Pr p R K Nprev hH s hs)
  have hball := (layer_tsupport_subset_seedSupp Pr p R K Nprev hH s hs).2
  obtain ⟨u1, u2, -, -⟩ := hsub i hi l q
  constructor
  · refine ⟨hs1, u1.trans hball, le_max_left _ _, hlam1, hlamle, hlamell, fun i' hi' ↦ ?_⟩
    have hb := ((hE i hi hij i' hi' s hs) l q).1
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hlamPow]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · refine ⟨hs2, u2.trans hball, le_max_left _ _, hlam1, hlamle, hlamell, fun i' hi' ↦ ?_⟩
    have hb := ((hE i hi hij i' hi' s hs) l q).2
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hlamPow]
    calc B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i s * (p.N ^ (2 * p.β)) ^ i')
        = (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i s)) *
          (p.N ^ (2 * p.β)) ^ i' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Negation does not change the `C^i` norm bound. -/
theorem cnorm_neg_le {i : ℕ} {f : R2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h1 : Analysis.cnorm i f ≤ ENNReal.ofReal r) :
    Analysis.cnorm i (fun x ↦ -f x) ≤ ENNReal.ofReal r := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [show (fun x ↦ -f x) = fun x ↦ (-1 : ℝ) * f x by funext x; ring,
      Analysis.iterPartial_const_mul, abs_mul]
  simpa using Analysis.abs_iterPartial_le_of_cnorm_le hr h1 w hw x

/-- The four parts `vParS`, `vParC`, `vPerpS`, `vPerpC` of the local velocity of a packet are
smooth, and the two entries of `uMpacket` are the sine part `vParS + vPerpS` and the cosine part
`vParC + vPerpC`. -/
theorem uMpacket_eq_vParts (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (hP : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') :
    (∀ k : Fin 2, ContDiff ℝ ∞ (fun x ↦ vParS N l X g M x k) ∧
      ContDiff ℝ ∞ (fun x ↦ vParC N l X g M x k) ∧
      ContDiff ℝ ∞ (fun x ↦ vPerpS N l X g M x k) ∧ ContDiff ℝ ∞ (fun x ↦ vPerpC N l X g M x k)) ∧
    ∀ (k : Fin 2) (x : R2),
      (uMpacket M N (phiL l X) g k x).1 = vParS N l X g M x k + vPerpS N l X g M x k ∧
      (uMpacket M N (phiL l X) g k x).2 = vParC N l X g M x k + vPerpC N l X g M x k := by
  have hXs : ContDiff ℝ (⊤ : ℕ∞) X := (abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' hP).1
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have hAK : ContDiff ℝ ∞ (fun x ↦ (parAK N (phiL l X) g M x).re) ∧
      ContDiff ℝ ∞ (fun x ↦ (parAK N (phiL l X) g M x).im) :=
    let h := contDiff_parAK_re_im X M γ CX ℓ' hP N hN l hl g hg hsupp M
    ⟨h.1, h.2.1⟩
  have hAd : ∀ x : R2, DifferentiableAt ℝ (parAK N (phiL l X) g M) x := fun x ↦
    ((contDiff_of_re_im hAK.1 hAK.2).differentiable (by simp)).differentiableAt
  have hpX : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j X) := fun j ↦ contDiff_top_iteratedPartialDeriv hXs [j]
  have hpR : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j (fun x ↦ (parAK N (phiL l X) g M x).re)) :=
    fun j ↦ contDiff_top_iteratedPartialDeriv hAK.1 [j]
  have hpI : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j (fun x ↦ (parAK N (phiL l X) g M x).im)) :=
    fun j ↦ contDiff_top_iteratedPartialDeriv hAK.2 [j]
  have hpd : ∀ (j : Fin 2) (x : R2), pd j (phiL l X) x = (l : ℝ) * pd j X x := by
    intro j x
    change fderiv ℝ (fun y ↦ (l : ℝ) * X y) x (e j) = (l : ℝ) * fderiv ℝ X x (e j)
    rw [((hXd x).hasFDerivAt.const_mul (l : ℝ)).fderiv]
    simp [smul_eq_mul]
  constructor
  · intro k
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have e : (fun x ↦ vParS N l X g M x 0) = fun x ↦
            (-(N * l * (parAK N (phiL l X) g M x).re)) * (-pd 1 X x) := by
          funext x; simp only [vParS, PiLp.smul_apply, smul_eq_mul];
              rw [(perpGrad_apply X x).1]
        rw [e]; exact (contDiff_const.mul hAK.1).neg.mul (hpX 1).neg
      · have e : (fun x ↦ vParC N l X g M x 0) = fun x ↦
            (-(N * l * (parAK N (phiL l X) g M x).im)) * (-pd 1 X x) := by
          funext x; simp only [vParC, PiLp.smul_apply, smul_eq_mul];
              rw [(perpGrad_apply X x).1]
        rw [e]; exact (contDiff_const.mul hAK.2).neg.mul (hpX 1).neg
      · have e : (fun x ↦ vPerpS N l X g M x 0) = fun x ↦
            -(-pd 1 (fun y ↦ (parAK N (phiL l X) g M y).im) x) := by
          funext x; simp only [vPerpS, PiLp.neg_apply]; rw [(perpGrad_apply _ x).1]
        rw [e]; exact (hpI 1).neg.neg
      · have e : (fun x ↦ vPerpC N l X g M x 0) = fun x ↦
            -pd 1 (fun y ↦ (parAK N (phiL l X) g M y).re) x := by
          funext x; simp only [vPerpC]; rw [(perpGrad_apply _ x).1]
        rw [e]; exact (hpR 1).neg
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have e : (fun x ↦ vParS N l X g M x 1) = fun x ↦
            (-(N * l * (parAK N (phiL l X) g M x).re)) * (pd 0 X x) := by
          funext x; simp only [vParS, PiLp.smul_apply, smul_eq_mul];
              rw [(perpGrad_apply X x).2]
        rw [e]; exact (contDiff_const.mul hAK.1).neg.mul (hpX 0)
      · have e : (fun x ↦ vParC N l X g M x 1) = fun x ↦
            (-(N * l * (parAK N (phiL l X) g M x).im)) * (pd 0 X x) := by
          funext x; simp only [vParC, PiLp.smul_apply, smul_eq_mul];
              rw [(perpGrad_apply X x).2]
        rw [e]; exact (contDiff_const.mul hAK.2).neg.mul (hpX 0)
      · have e : (fun x ↦ vPerpS N l X g M x 1) = fun x ↦
            -(pd 0 (fun y ↦ (parAK N (phiL l X) g M y).im) x) := by
          funext x; simp only [vPerpS, PiLp.neg_apply]; rw [(perpGrad_apply _ x).2]
        rw [e]; exact (hpI 0).neg
      · have e : (fun x ↦ vPerpC N l X g M x 1) = fun x ↦
            pd 0 (fun y ↦ (parAK N (phiL l X) g M y).re) x := by
          funext x; simp only [vPerpC]; rw [(perpGrad_apply _ x).2]
        rw [e]; exact hpR 0
  · intro k x
    have hRI := fun j ↦ piece_smooth_auxReIm (hAd x) j
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · constructor
      · change (uMenvC M N (phiL l X) g 1 x).im = _
        unfold uMenvC
        rw [Complex.add_im, (hRI 1).2, hpd 1 x]
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im,
          vParS, vPerpS, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        rw [(perpGrad_apply X x).1,
            (perpGrad_apply (fun y ↦ (parAK N (phiL l X) g M y).im) x).1]
        ring
      · change -(uMenvC M N (phiL l X) g 1 x).re = _
        unfold uMenvC
        rw [Complex.add_re, (hRI 1).1, hpd 1 x]
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im,
          vParC, vPerpC, PiLp.smul_apply, smul_eq_mul]
        rw [(perpGrad_apply X x).1,
            (perpGrad_apply (fun y ↦ (parAK N (phiL l X) g M y).re) x).1]
        ring
    · constructor
      · change -(uMenvC M N (phiL l X) g 0 x).im = _
        unfold uMenvC
        rw [Complex.add_im, (hRI 0).2, hpd 0 x]
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im,
          vParS, vPerpS, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        rw [(perpGrad_apply X x).2,
            (perpGrad_apply (fun y ↦ (parAK N (phiL l X) g M y).im) x).2]
        ring
      · change (uMenvC M N (phiL l X) g 0 x).re = _
        unfold uMenvC
        rw [Complex.add_re, (hRI 0).1, hpd 0 x]
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im,
          vParC, vPerpC, PiLp.smul_apply, smul_eq_mul]
        rw [(perpGrad_apply X x).2,
            (perpGrad_apply (fun y ↦ (parAK N (phiL l X) g M y).re) x).2]
        ring

/-- Coefficient bound for the local velocity `uMpres` of a presentation: under `PhaseHyp` and
envelope hypotheses of size `G0` on harmonic `l`, the coefficients of the local velocity are at most
`C (γ + CX) ^ e G0/(N l) λ ^ i` in `C^i` for `i + 2M + 2 ≤ imax`. -/
theorem exists_cnorm_uMpres_coef_le : ∀ imax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : ℝ → R2 → ℝ) (t : ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp (X t) M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (P : Analysis.Pres) (G0 lam : ℝ),
      (∀ q : Fin 2, EnvHyp (P.g l q t) ℓ' G0 lam (N * l) imax) →
      ∀ i : ℕ, i + 2 * M + 2 ≤ imax → ∀ (m s : Fin 2),
        Analysis.cnorm i ((uMpres M X N P m).g l s t) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * (G0 / (N * l) * lam ^ i)) := by
  intro imax
  obtain ⟨C42, hC42, ee, h42⟩ := exists_cnormV_vParts_le imax
  refine ⟨4 * C42, by positivity, ee, ?_⟩
  intro X t M γ CX ℓ' hP N hN l hl P G0 lam hE i hi m s
  have hXs : ContDiff ℝ (⊤ : ℕ∞) (X t) := (abs_iteratedPartialDeriv_phase_le (X t) M γ CX ℓ' hP).1
  have hXd : Differentiable ℝ (X t) := hXs.differentiable (by simp)
  have hN0 : 0 < N := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hNl : 0 < N * l := mul_pos hN0 hl0
  have hγ := hP.one_le_γ
  have hCX := hP.CX_pos
  have hG0 := (hE 0).G0_nonneg
  have hlam1 := (hE 0).one_le_lam
  have hlamle := (hE 0).lam_le
  set Bd : ℝ := C42 * (γ + CX) ^ ee * (G0 / (N * l) * lam ^ i) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hB2 : C42 * (γ + CX) ^ ee * (G0 / (N * l) * (lam / (N * l)) * lam ^ i) ≤ Bd := by
    have h1 : lam / (N * l) ≤ 1 := (div_le_one hNl).mpr hlamle
    have : G0 / (N * l) * (lam / (N * l)) * lam ^ i ≤ G0 / (N * l) * 1 * lam ^ i := by
      gcongr
    calc _ ≤ C42 * (γ + CX) ^ ee * (G0 / (N * l) * 1 * lam ^ i) := mul_le_mul_of_nonneg_left this
          (by positivity)
      _ = Bd := by rw [mul_one]
  have hvb : ∀ (q : Fin 2) (k : Fin 2),
      Analysis.cnorm i (fun x ↦ vParS N l (X t) (P.g l q t) M x k) ≤ ENNReal.ofReal Bd ∧
      Analysis.cnorm i (fun x ↦ vParC N l (X t) (P.g l q t) M x k) ≤ ENNReal.ofReal Bd ∧
      Analysis.cnorm i (fun x ↦ vPerpS N l (X t) (P.g l q t) M x k) ≤ ENNReal.ofReal Bd ∧
      Analysis.cnorm i (fun x ↦ vPerpC N l (X t) (P.g l q t) M x k) ≤ ENNReal.ofReal Bd := by
    intro q k
    obtain ⟨h1, h2, h3, h4⟩ := h42 (X t) M γ CX ℓ' hP N hN l hl (P.g l q t) G0 lam (hE q) i M hi
    have pick : ∀ (v : R2 → R2) {b : ℝ≥0∞}, cnormV i v ≤ b →
        Analysis.cnorm i (fun x ↦ v x k) ≤ b := by
      intro v b hv
      fin_cases k
      · exact (le_max_left _ _).trans hv
      · exact (le_max_right _ _).trans hv
    exact ⟨pick _ h1, pick _ h2, pick _ (h3.trans (ENNReal.ofReal_le_ofReal hB2)),
      pick _ (h4.trans (ENNReal.ofReal_le_ofReal hB2))⟩
  have hAK : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ (parAK N (phiL l (X t)) (P.g l q t) M x).re) ∧
      ContDiff ℝ ∞ (fun x ↦ (parAK N (phiL l (X t)) (P.g l q t) M x).im) := fun q ↦
    let h := contDiff_parAK_re_im (X t) M γ CX ℓ' hP N hN l hl (P.g l q t)
      (hE q).smooth (hE q).supp M
    ⟨h.1, h.2.1⟩
  have hAd : ∀ (q : Fin 2) (x : R2), DifferentiableAt ℝ (parAK N (phiL l (X t)) (P.g l q t) M) x :=
    fun q x ↦
    ((contDiff_of_re_im (hAK q).1 (hAK q).2).differentiable (by simp)).differentiableAt
  have hpX : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j (X t)) :=
    fun j ↦ contDiff_top_iteratedPartialDeriv hXs [j]
  have hpR : ∀ (q : Fin 2) (j : Fin 2),
      ContDiff ℝ ∞ (pd j (fun x ↦ (parAK N (phiL l (X t)) (P.g l q t) M x).re)) :=
    fun q j ↦ contDiff_top_iteratedPartialDeriv (hAK q).1 [j]
  have hpI : ∀ (q : Fin 2) (j : Fin 2),
      ContDiff ℝ ∞ (pd j (fun x ↦ (parAK N (phiL l (X t)) (P.g l q t) M x).im)) :=
    fun q j ↦ contDiff_top_iteratedPartialDeriv (hAK q).2 [j]
  have sPS : ∀ (q : Fin 2) (k : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ vParS N l (X t) (P.g l q t) M x k) := by
    intro q k
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · have e : (fun x ↦ vParS N l (X t) (P.g l q t) M x 0) =
          fun x ↦ (-(N * l * (parAK N (phiL l (X t)) (P.g l q t) M x).re)) * (-pd 1 (X t) x) := by
        funext x; simp only [vParS, PiLp.smul_apply, smul_eq_mul];
            rw [(perpGrad_apply (X t) x).1]
      rw [e]; exact (contDiff_const.mul (hAK q).1).neg.mul (hpX 1).neg
    · have e : (fun x ↦ vParS N l (X t) (P.g l q t) M x 1) =
          fun x ↦ (-(N * l * (parAK N (phiL l (X t)) (P.g l q t) M x).re)) * (pd 0 (X t) x) := by
        funext x; simp only [vParS, PiLp.smul_apply, smul_eq_mul];
            rw [(perpGrad_apply (X t) x).2]
      rw [e]; exact (contDiff_const.mul (hAK q).1).neg.mul (hpX 0)
  have sPC : ∀ (q : Fin 2) (k : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ vParC N l (X t) (P.g l q t) M x k) := by
    intro q k
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · have e : (fun x ↦ vParC N l (X t) (P.g l q t) M x 0) =
          fun x ↦ (-(N * l * (parAK N (phiL l (X t)) (P.g l q t) M x).im)) * (-pd 1 (X t) x) := by
        funext x; simp only [vParC, PiLp.smul_apply, smul_eq_mul];
            rw [(perpGrad_apply (X t) x).1]
      rw [e]; exact (contDiff_const.mul (hAK q).2).neg.mul (hpX 1).neg
    · have e : (fun x ↦ vParC N l (X t) (P.g l q t) M x 1) =
          fun x ↦ (-(N * l * (parAK N (phiL l (X t)) (P.g l q t) M x).im)) * (pd 0 (X t) x) := by
        funext x; simp only [vParC, PiLp.smul_apply, smul_eq_mul];
            rw [(perpGrad_apply (X t) x).2]
      rw [e]; exact (contDiff_const.mul (hAK q).2).neg.mul (hpX 0)
  have sQS : ∀ (q : Fin 2) (k : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ vPerpS N l (X t) (P.g l q t) M x k) := by
    intro q k
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · have e : (fun x ↦ vPerpS N l (X t) (P.g l q t) M x 0) =
          fun x ↦ -(-pd 1 (fun y ↦ (parAK N (phiL l (X t)) (P.g l q t) M y).im) x) := by
        funext x; simp only [vPerpS, PiLp.neg_apply]; rw [(perpGrad_apply _ x).1]
      rw [e]; exact (hpI q 1).neg.neg
    · have e : (fun x ↦ vPerpS N l (X t) (P.g l q t) M x 1) =
          fun x ↦ -(pd 0 (fun y ↦ (parAK N (phiL l (X t)) (P.g l q t) M y).im) x) := by
        funext x; simp only [vPerpS, PiLp.neg_apply]; rw [(perpGrad_apply _ x).2]
      rw [e]; exact (hpI q 0).neg
  have sQC : ∀ (q : Fin 2) (k : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ vPerpC N l (X t) (P.g l q t) M x k) := by
    intro q k
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · have e : (fun x ↦ vPerpC N l (X t) (P.g l q t) M x 0) =
          fun x ↦ -pd 1 (fun y ↦ (parAK N (phiL l (X t)) (P.g l q t) M y).re) x := by
        funext x; simp only [vPerpC]; rw [(perpGrad_apply _ x).1]
      rw [e]; exact (hpR q 1).neg
    · have e : (fun x ↦ vPerpC N l (X t) (P.g l q t) M x 1) =
          fun x ↦ pd 0 (fun y ↦ (parAK N (phiL l (X t)) (P.g l q t) M y).re) x := by
        funext x; simp only [vPerpC]; rw [(perpGrad_apply _ x).2]
      rw [e]; exact hpR q 0
  have hpd : ∀ (j : Fin 2) (x : R2), pd j (phiL l (X t)) x = (l : ℝ) * pd j (X t) x := by
    intro j x
    change fderiv ℝ (fun y ↦ (l : ℝ) * X t y) x (e j) = (l : ℝ) * fderiv ℝ (X t) x (e j)
    rw [((hXd x).hasFDerivAt.const_mul (l : ℝ)).fderiv]
    simp [smul_eq_mul]
  have hpk : ∀ (q : Fin 2) (k : Fin 2) (x : R2),
      (uMpacket M N (phiL l (X t)) (P.g l q t) k x).1 =
        vParS N l (X t) (P.g l q t) M x k + vPerpS N l (X t) (P.g l q t) M x k ∧
      (uMpacket M N (phiL l (X t)) (P.g l q t) k x).2 =
        vParC N l (X t) (P.g l q t) M x k + vPerpC N l (X t) (P.g l q t) M x k := by
    intro q k x
    have hRI := fun j ↦ piece_smooth_auxReIm (hAd q x) j
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · constructor
      · change (uMenvC M N (phiL l (X t)) (P.g l q t) 1 x).im = _
        unfold uMenvC
        rw [Complex.add_im, (hRI 1).2, hpd 1 x]
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im,
          vParS, vPerpS, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        rw [(perpGrad_apply (X t) x).1,
            (perpGrad_apply (fun y ↦ (parAK N (phiL l (X t)) (P.g l q t) M y).im) x).1]
        ring
      · change -(uMenvC M N (phiL l (X t)) (P.g l q t) 1 x).re = _
        unfold uMenvC
        rw [Complex.add_re, (hRI 1).1, hpd 1 x]
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im,
          vParC, vPerpC, PiLp.smul_apply, smul_eq_mul]
        rw [(perpGrad_apply (X t) x).1,
            (perpGrad_apply (fun y ↦ (parAK N (phiL l (X t)) (P.g l q t) M y).re) x).1]
        ring
    · constructor
      · change -(uMenvC M N (phiL l (X t)) (P.g l q t) 0 x).im = _
        unfold uMenvC
        rw [Complex.add_im, (hRI 0).2, hpd 0 x]
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im,
          vParS, vPerpS, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        rw [(perpGrad_apply (X t) x).2,
            (perpGrad_apply (fun y ↦ (parAK N (phiL l (X t)) (P.g l q t) M y).im) x).2]
        ring
      · change (uMenvC M N (phiL l (X t)) (P.g l q t) 0 x).re = _
        unfold uMenvC
        rw [Complex.add_re, (hRI 0).1, hpd 0 x]
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im,
          vParC, vPerpC, PiLp.smul_apply, smul_eq_mul]
        rw [(perpGrad_apply (X t) x).2,
            (perpGrad_apply (fun y ↦ (parAK N (phiL l (X t)) (P.g l q t) M y).re) x).2]
        ring
  have hfin : (4 : ℝ) * C42 * (γ + CX) ^ ee * (G0 / (N * l) * lam ^ i) = Bd + Bd + (Bd + Bd) := by
    rw [hBd]; ring
  rw [hfin]
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · have e : (uMpres M X N P m).g l 0 t = fun x ↦
        (vParS N l (X t) (P.g l 0 t) M x m + vPerpS N l (X t) (P.g l 0 t) M x m) +
        (-(vParC N l (X t) (P.g l 1 t) M x m) + -(vPerpC N l (X t) (P.g l 1 t) M x m)) := by
      funext x
      change (∑ q : Fin 2, requad q (uMpacket M N (phiL l (X t)) (P.g l q t) m x).1
        (uMpacket M N (phiL l (X t)) (P.g l q t) m x).2 0) = _
      rw [Fin.sum_univ_two]
      simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [(hpk 0 m x).1, (hpk 1 m x).2]
      ring
    rw [e]
    exact cnorm_add_le_ofReal ((sPS 0 m).add (sQS 0 m)) ((sPC 1 m).neg.add (sQC 1 m).neg)
        (by positivity) (by positivity)
      (cnorm_add_le_ofReal (sPS 0 m) (sQS 0 m) hBd0 hBd0 (hvb 0 m).1 (hvb 0 m).2.2.1)
      (cnorm_add_le_ofReal (sPC 1 m).neg (sQC 1 m).neg hBd0 hBd0
        (cnorm_neg_le hBd0 (hvb 1 m).2.1)
        (cnorm_neg_le hBd0 (hvb 1 m).2.2.2))
  · have e : (uMpres M X N P m).g l 1 t = fun x ↦
        (vParC N l (X t) (P.g l 0 t) M x m + vPerpC N l (X t) (P.g l 0 t) M x m) +
        (vParS N l (X t) (P.g l 1 t) M x m + vPerpS N l (X t) (P.g l 1 t) M x m) := by
      funext x
      change (∑ q : Fin 2, requad q (uMpacket M N (phiL l (X t)) (P.g l q t) m x).1
        (uMpacket M N (phiL l (X t)) (P.g l q t) m x).2 1) = _
      rw [Fin.sum_univ_two]
      simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [(hpk 0 m x).2, (hpk 1 m x).1]
    rw [e]
    exact cnorm_add_le_ofReal ((sPC 0 m).add (sQC 0 m)) ((sPS 1 m).add (sQS 1 m))
        (by positivity) (by positivity)
      (cnorm_add_le_ofReal (sPC 0 m) (sQC 0 m) hBd0 hBd0 (hvb 0 m).2.1 (hvb 0 m).2.2.2)
      (cnorm_add_le_ofReal (sPS 1 m) (sQS 1 m) hBd0 hBd0 (hvb 1 m).1 (hvb 1 m).2.2.1)

/-- A polynomial minus its linear part is smooth and its derivatives of order above the degree
vanish. -/
theorem poly_sub_linear_high_deriv_eq_zero {M : ℕ} (G : Analysis.Poly M) :
    (ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      Analysis.Poly.eval G x - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) x)) ∧
    ∀ w : List (Fin 2), M < w.length → ∀ x,
      iteratedPartialDeriv w (fun x ↦
        Analysis.Poly.eval G x - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) x) x = 0 := by
  set c : Analysis.Idx M → ℝ := fun ij ↦ if (ij.val.1 : ℕ) + ij.val.2 ≤ 1 then 0 else
      G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))
  have hRf : (fun x ↦ Analysis.Poly.eval G x - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) x) =
      fun x ↦ ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 x := by
    funext x; exact poly_eval_sub_taylorTrunc_one G x
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 x) :=
    ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  rw [hRf]
  refine ⟨hsmooth, fun w hw x ↦ ?_⟩
  rw [Analysis.iterPartial_eq_mixedPartial (hsmooth.of_le (by exact_mod_cast le_top)) w le_rfl,
    mixedPartial_sum_monom c (fun ij ↦ (ij.val.1 : ℕ)) (fun ij ↦ (ij.val.2 : ℕ))]
  refine Finset.sum_eq_zero fun ij _ ↦ ?_
  have hcnt := PDE.count_zero_add_count_one w
  rcases Nat.lt_or_ge (ij.val.1 : ℕ) (w.count 0) with h1 | h1
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h1]; simp
  · have h2 : (ij.val.2 : ℕ) < w.count 1 := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr h2]; simp

/-- The degree 1 Taylor polynomial of a degree `M ≥ 1` Taylor polynomial is the degree 1 Taylor
polynomial of the function. -/
theorem taylorTrunc_one_taylorTrunc (M : ℕ) (hM : 1 ≤ M) (g : R2 → ℝ) :
    Analysis.taylorTrunc 1 (Analysis.taylorTrunc M g) = Analysis.taylorTrunc 1 g := by
  funext x
  unfold Analysis.taylorTrunc
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hi' : i ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have := Analysis.D3_1_jet M g j (i - j)
  unfold Analysis.taylorTrunc at this
  rw [this, ite_eq_left (by omega)]

/-- For an odd `g` with `C^k` bounds `Pb ^ (k + 1) E` on the ball of radius 2, the part
`jet_M g - jet_1 g` of its Taylor polynomial between degrees 2 and `M` is smooth with derivatives on
the ball of radius `2ℓ'` bounded by an explicit constant times `E` and a power of `ℓ'`. The oddness
removes the quadratic terms. -/
theorem timeRows_rowOm_transport_aux_taylorE (M : ℕ) (hM : 1 ≤ M) (g : R2 → ℝ) (Pb E : ℝ)
    (hP1 : 1 ≤ Pb) (hE : 0 ≤ E)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hodd : Analysis.IsOdd g)
    (hb : ∀ k ≤ M, Analysis.cnormOn (Metric.ball (0 : R2) 2) k g ≤
      ENNReal.ofReal (Pb ^ (k + 1) * E))
    (ℓ' : ℝ) (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) ∧
    ∀ (w : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 * ℓ' →
      |iteratedPartialDeriv w (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) x| ≤
        ((M : ℝ) + 1) ^ 2 * (Pb ^ (M + 1) * E * ((M : ℝ) + 1) ^ (M + 2) *
          ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) *
          ℓ' ^ (max (3 - w.length) 0) := by
  set G := Analysis.jet M g with hGdef
  have hfun : (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) =
      fun x ↦ Analysis.Poly.eval G x - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) x := by
    funext x
    rw [hGdef, Analysis.D3_1_eval_jet, taylorTrunc_one_taylorTrunc M hM g]
  rw [hfun]
  obtain ⟨hs, hvan⟩ := poly_sub_linear_high_deriv_eq_zero G
  refine ⟨hs, fun w x hx ↦ ?_⟩
  have hA0 : 0 ≤ Pb ^ (M + 1) * E := by positivity
  have hK0 : 0 ≤ ((M : ℝ) + 1) ^ 2 * (Pb ^ (M + 1) * E * ((M : ℝ) + 1) ^ (M + 2) *
      ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) * ℓ' ^ (max (3 - w.length) 0) := by positivity
  rcases Nat.lt_or_ge (M + 2) w.length with hbig | hsmall
  · rw [hvan w (by omega) x, abs_zero]; exact hK0
  have hG : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ Pb ^ (M + 1) * E := by
    intro ij _
    have hk : (ij.val.1 : ℕ) + ij.val.2 ≤ M := ij.property
    have h1 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) (hb _ hk)
      (List.replicate ij.val.1 0 ++ List.replicate ij.val.2 1) (by simp) 0
      (Metric.mem_ball_self (by norm_num))
    have hmono : Pb ^ ((ij.val.1 : ℕ) + ij.val.2 + 1) * E ≤ Pb ^ (M + 1) * E :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) hE
    refine le_trans ?_ (h1.trans hmono)
    rfl
  have hGe : ∀ ij : Analysis.Idx M, Even ((ij.val.1 : ℕ) + ij.val.2) → G ij = 0 := by
    intro ij he
    exact Analysis.mixedPartial_zero_of_isOdd (hg.of_le (by exact_mod_cast le_top)) hodd _ _
      ij.property he
  rw [Analysis.iterPartial_eq_mixedPartial (hs.of_le (by exact_mod_cast le_top)) w le_rfl]
  have hcnt := PDE.count_zero_add_count_one w
  have := abs_mixedPartial_nonlin_part_le G (Pb ^ (M + 1) * E) ℓ' hA0 hℓ hℓ1 hG hGe (w.count 0)
      (w.count 1) x hx
  simpa only [poly_eval_sub_taylorTrunc_one, hcnt] using this

/-- `timeRows_rowOm_transport_aux_taylorE` with `E = 1`. -/
theorem abs_deriv_taylorTrunc_sub_one_le (M : ℕ) (hM : 1 ≤ M) (g : R2 → ℝ) (Pb : ℝ) (hP1 : 1 ≤ Pb)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hodd : Analysis.IsOdd g)
    (hb : ∀ k ≤ M, Analysis.cnormOn (Metric.ball (0 : R2) 2) k g ≤ ENNReal.ofReal (Pb ^ (k + 1)))
    (ℓ' : ℝ) (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) ∧
    ∀ (w : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 * ℓ' →
      |iteratedPartialDeriv w (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) x| ≤
        ((M : ℝ) + 1) ^ 2 * (Pb ^ (M + 1) * ((M : ℝ) + 1) ^ (M + 2) *
          ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) *
          ℓ' ^ (max (3 - w.length) 0) := by
  have h := timeRows_rowOm_transport_aux_taylorE M hM g Pb 1 hP1 zero_le_one hg hodd
    (fun k hk ↦ by rw [mul_one]; exact hb k hk) ℓ' hℓ hℓ1
  simpa only [mul_one] using h

/-- `∂^v (∂ᵢ F) = ∂^(v ++ [i]) F`. -/
theorem iteratedPartialDeriv_pd (i : Fin 2) (F : R2 → ℝ) :
    ∀ v : List (Fin 2), iteratedPartialDeriv v (pd i F) = iteratedPartialDeriv (v ++ [i]) F
  | [] => rfl
  | d :: v => by
      change ∂[d] (iteratedPartialDeriv v (pd i F)) = ∂[d] (iteratedPartialDeriv (v ++ [i]) F)
      rw [iteratedPartialDeriv_pd i F v]

/-- The gradient of `jet_M g - jet_1 g` for an odd `g` with Taylor bounds: smooth on the ball of
radius `2ℓ'` with derivatives at most an explicit constant times `ℓ'²` and a power of `ℓ'`. -/
theorem abs_deriv_pd_taylorTrunc_sub_one_le (M : ℕ) (hM : 1 ≤ M) (g : R2 → ℝ)
    (Pb : ℝ) (hP1 : 1 ≤ Pb)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hodd : Analysis.IsOdd g)
    (hb : ∀ k ≤ M, Analysis.cnormOn (Metric.ball (0 : R2) 2) k g ≤ ENNReal.ofReal (Pb ^ (k + 1)))
    (ℓ' : ℝ) (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      pd i (Analysis.taylorTrunc M g) x - pd i (Analysis.taylorTrunc 1 g) x) ∧
    ∀ (v : List (Fin 2)) (x : R2), x ∈ Metric.ball (0 : R2) (2 * ℓ') →
      |iteratedPartialDeriv v (fun x ↦
          pd i (Analysis.taylorTrunc M g) x - pd i (Analysis.taylorTrunc 1 g) x) x| ≤
        (((M : ℝ) + 1) ^ 2 * (Pb ^ (M + 1) * ((M : ℝ) + 1) ^ (M + 2) *
          ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) * ℓ' ^ 2) *
          (ℓ'⁻¹) ^ v.length := by
  obtain ⟨hs, hbound⟩ := abs_deriv_taylorTrunc_sub_one_le M hM g Pb hP1 hg hodd hb ℓ' hℓ hℓ1
  have hdM : Differentiable ℝ (Analysis.taylorTrunc M g) := by
    rw [← Analysis.D3_1_eval_jet]; exact Analysis.R10_propagator_aux1 _
  have hd1 : Differentiable ℝ (Analysis.taylorTrunc 1 g) := by
    rw [← Analysis.D3_1_eval_jet]; exact Analysis.R10_propagator_aux1 _
  have hT : (fun x ↦ pd i (Analysis.taylorTrunc M g) x - pd i (Analysis.taylorTrunc 1 g) x) =
      pd i (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) := by
    funext x
    change fderiv ℝ (Analysis.taylorTrunc M g) x (e i) -
        fderiv ℝ (Analysis.taylorTrunc 1 g) x (e i) =
      fderiv ℝ (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) x (e i)
    rw [fderiv_fun_sub (hdM x) (hd1 x)]
    rfl
  rw [hT]
  refine ⟨contDiff_top_iteratedPartialDeriv hs [i], fun v x hx ↦ ?_⟩
  rw [iteratedPartialDeriv_pd i _ v]
  have hx' : ‖x‖ ≤ 2 * ℓ' := by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
  refine (hbound (v ++ [i]) x hx').trans ?_
  set KK : ℝ := ((M : ℝ) + 1) ^ 2 *
      (Pb ^ (M + 1) * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M)
  have hKK : 0 ≤ KK := by positivity
  have hlen : (v ++ [i]).length = v.length + 1 := by simp
  rw [hlen]
  have hpow : ℓ' ^ (max (3 - (v.length + 1)) 0) ≤ ℓ' ^ 2 * (ℓ'⁻¹) ^ v.length := by
    have hinv : 1 ≤ ℓ'⁻¹ := (one_le_inv₀ hℓ).mpr hℓ1
    rcases le_or_gt v.length 2 with hv | hv
    · have : max (3 - (v.length + 1)) 0 = 2 - v.length := by omega
      rw [this, pow_sub₀ _ hℓ.ne' hv, inv_pow]
    · have : max (3 - (v.length + 1)) 0 = 0 := by omega
      rw [this, pow_zero]
      obtain ⟨k, hk⟩ : ∃ k, v.length = 2 + k := ⟨v.length - 2, by omega⟩
      rw [hk, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hℓ.ne', one_pow, one_mul]
      exact one_le_pow₀ hinv
  calc KK * ℓ' ^ (max (3 - (v.length + 1)) 0) ≤ KK * (ℓ' ^ 2 * (ℓ'⁻¹) ^ v.length) :=
        mul_le_mul_of_nonneg_left hpow hKK
    _ = KK * ℓ' ^ 2 * (ℓ'⁻¹) ^ v.length := by ring

/-- `(γ ℓ)⁻¹ ≤ N ^ (2β)` when `1 ≤ γ`, since `ℓ⁻¹ = N ^ (2β)`. -/
private theorem inv_gammaStar_mul_ell_le (p : LayerParams) (hNpos : 0 < p.N)
    (hγ1 : 1 ≤ p.gammaStar) : (p.gammaStar * p.ell)⁻¹ ≤ p.N ^ (2 * p.β) := by
  rw [mul_inv]
  have h1 : p.ell⁻¹ = p.N ^ (2 * p.β) := by
    unfold LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
  rw [h1]
  have h2 : p.gammaStar⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ1
  calc p.gammaStar⁻¹ * p.N ^ (2 * p.β) ≤ 1 * p.N ^ (2 * p.β) := by gcongr
    _ = _ := one_mul _

/-- The coefficients of `FtTh_taylor`, written out: on each harmonic `l ≤ L` of piece `j`, the
velocity components against the background temperature gradient beyond its linear part. -/
private theorem ftTh_taylor_g_apply (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j l : ℕ)
    (s : Fin 2) (t : ℝ) (x : R2) :
    (Def46.FtTh_taylor R N Z j).g l s t x =
      (if l ≤ (Z j).om.L then
          (pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x) * (uMpres M R.X N (Z j).om 0).g l s t x
        else 0) +
      (if l ≤ (Z j).om.L then
          (pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x) * (uMpres M R.X N (Z j).om 1).g l s t x
        else 0) :=
  rfl

/-- Under the gauge hypotheses the viscous scale `ν N / N = √(κ / A_flat)` is at most the gauge
`(log N) ^ Cg`. -/
theorem GaugeHyp.nu_div_le_gauge {p : LayerParams} {K : S4Const} {Nprev Cg : ℝ}
    (hG : GaugeHyp κ p B K Nprev Cg) : B.nu κ p.N / p.N ≤ p.gauge Cg := by
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have eν : B.nu κ p.N / p.N = Real.sqrt (κ / B.Aflat) := by unfold Background.nu; field_simp
  rw [eν]
  obtain ⟨hk0, hk1, -⟩ := hG.kappa
  have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hk0.le hG.Aflat.1).trans hk1
  calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
    _ ≤ p.gauge Cg := (Real.sqrt_le_left (by linarith)).mpr (le_self_pow₀ hg1 two_ne_zero)

/-- A signed exponent is dominated by its absolute value: `c L ^ c ≤ |c| L ^ |c|` for `L ≥ 0`. -/
theorem mul_rpow_le_abs_mul_rpow_abs {L : ℝ} (hL : 0 ≤ L) (c : ℝ) :
    c * L ^ c ≤ |c| * L ^ |c| := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]
  · have h1 : c * L ^ c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hL _)
    have h2 : 0 ≤ |c| * L ^ |c| := by positivity
    linarith

/-- The envelope amplitude `max 0 (ν l C₀ (log N) ^ C₀ e)` of the harmonic `l`, divided by `N l`,
is at most `gauge |C₀| (log N) ^ |C₀| e`, since `ν / N ≤ gauge` under the gauge hypotheses. -/
theorem envAmp_div_le {p : LayerParams} {K : S4Const} {Nprev Cg : ℝ}
    (hG : GaugeHyp κ p B K Nprev Cg) {l : ℕ} (hl1 : 0 < l) (C₀ : ℝ) {e : ℝ} (henv0 : 0 ≤ e) :
    max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * e)) / (p.N * l) ≤
      p.gauge Cg * |C₀| * Real.log p.N ^ |C₀| * e := by
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hlog0 : 0 ≤ Real.log p.N := by
    linarith [(Real.le_log_iff_exp_le hNpos).2 hNe]
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have hC := mul_rpow_le_abs_mul_rpow_abs hlog0 C₀
  have h1 : max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * e)) ≤
      B.nu κ p.N * l * (|C₀| * Real.log p.N ^ |C₀| * e) := by
    refine max_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC henv0) (by positivity)
  calc max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * e)) / (p.N * l) ≤ B.nu κ p.N * l *
        (|C₀| * Real.log p.N ^ |C₀| * e) / (p.N * l) :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = (B.nu κ p.N / p.N) * (|C₀| * Real.log p.N ^ |C₀| * e) := by
        field_simp
    _ ≤ p.gauge Cg * (|C₀| * Real.log p.N ^ |C₀| * e) :=
        mul_le_mul_of_nonneg_right hG.nu_div_le_gauge (by positivity)
    _ = _ := by ring

/-- The last step of the error rows: once a bound reads `A₀ g ^ n L ^ c X` with `g ^ n` at most
`L ^ (|Cg| n)`, it is at most `C L ^ C X` with `C = max A₀ a₀` and `a₀ = c + |Cg| n`, for `L ≥ 1`
and `A₀, g, X ≥ 0`. -/
theorem mul_pow_mul_rpow_le_max {A₀ a₀ c Cg g L X : ℝ} {n : ℕ} (hlog1 : 1 ≤ L) (hA₀ : 0 ≤ A₀)
    (hg0 : 0 ≤ g) (hX : 0 ≤ X) (hgp : g ^ n ≤ L ^ (|Cg| * (n : ℝ)))
    (ha₀ : a₀ = c + |Cg| * (n : ℝ)) :
    A₀ * g ^ n * L ^ c * X ≤ max A₀ a₀ * L ^ max A₀ a₀ * X := by
  have hL0 : 0 ≤ L := by linarith
  have hLa : g ^ n * L ^ c ≤ L ^ a₀ := by
    calc g ^ n * L ^ c ≤ L ^ (|Cg| * (n : ℝ)) * L ^ c :=
          mul_le_mul_of_nonneg_right hgp (Real.rpow_nonneg hL0 _)
      _ = L ^ a₀ := by rw [← Real.rpow_add (by linarith), ha₀, add_comm]
  calc A₀ * g ^ n * L ^ c * X = A₀ * (g ^ n * L ^ c) * X := by ring
    _ ≤ max A₀ a₀ * L ^ max A₀ a₀ * X := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        exact mul_le_mul (le_max_left _ _)
          (hLa.trans (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)))
          (by positivity) (hA₀.trans (le_max_left _ _))

/-- The arithmetic that closes `cnorm_ftTh_taylor_le`. Twice the product bound
`2 ^ m Kc ((m + 1) Bsum)` is at most `C L ^ C e lp N4` with `C = max A₀ a₀`, once the Taylor
constant `Kc`, the phase factor `ge` and the amplitude `G0l` are bounded by powers of the gauge `g`
and `g ^ k ≤ L ^ (|Cg| k)`. -/
private theorem ftTh_taylor_arith {m Mβ e4 : ℕ}
    {C4 KT Kc Bsum ge G0l lam lp g L e N4 C₀ Cg A₀ a₀ : ℝ}
    (hC4 : 0 ≤ C4) (hKT0 : 0 ≤ KT) (hg0 : 0 ≤ g) (hge : 0 ≤ ge) (hG0l : 0 ≤ G0l)
    (henv0 : 0 ≤ e) (hlp : 0 ≤ lp) (hN4 : 0 ≤ N4) (hlog1 : 1 ≤ L)
    (hBsum : Bsum = C4 * ge * (G0l * lam ^ m)) (hlamPow : lam ^ m = lp)
    (hA₀ : A₀ = 2 ^ (m + 1) * ((m : ℝ) + 1) * KT * C4 * 2 ^ e4 * |C₀|)
    (ha₀ : a₀ = |C₀| + |Cg| * ((Mβ : ℝ) + e4 + 4))
    (hF1 : Kc ≤ KT * g ^ (Mβ + 1) * (g ^ 2 * N4)) (hF2 : ge ≤ 2 ^ e4 * g ^ e4)
    (hG0le : G0l ≤ g * |C₀| * L ^ |C₀| * e)
    (hgp : g ^ (Mβ + e4 + 4) ≤ L ^ (|Cg| * ((Mβ + e4 + 4 : ℕ) : ℝ))) :
    2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) + 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) ≤
      max A₀ a₀ * L ^ max A₀ a₀ * e * lp * N4 := by
  have hlog0 : 0 ≤ L := by linarith
  have step1 : 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) + 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) ≤
      A₀ * g ^ (Mβ + e4 + 4) * L ^ |C₀| * (e * lp * N4) := by
    have eq : 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) + 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) =
        (2 ^ (m + 1) * ((m : ℝ) + 1) * C4) * Kc * ge * G0l * lam ^ m := by
      rw [hBsum]; ring
    rw [eq, hlamPow]
    have ha0 : 0 ≤ 2 ^ (m + 1) * ((m : ℝ) + 1) * C4 := by positivity
    calc (2 ^ (m + 1) * ((m : ℝ) + 1) * C4) * Kc * ge * G0l * lp
        ≤ (2 ^ (m + 1) * ((m : ℝ) + 1) * C4) * (KT * g ^ (Mβ + 1) * (g ^ 2 * N4)) *
            (2 ^ e4 * g ^ e4) * (g * |C₀| * L ^ |C₀| * e) * lp := by
          apply mul_le_mul_of_nonneg_right _ hlp
          apply mul_le_mul _ hG0le hG0l (by positivity)
          apply mul_le_mul _ hF2 hge (by positivity)
          exact mul_le_mul_of_nonneg_left hF1 ha0
      _ = A₀ * g ^ (Mβ + e4 + 4) * L ^ |C₀| * (e * lp * N4) := by
          rw [hA₀]; ring
  refine step1.trans ((mul_pow_mul_rpow_le_max (a₀ := a₀) hlog1 (by rw [hA₀]; positivity) hg0
    (by positivity) hgp (by rw [ha₀]; push_cast; ring)).trans_eq (by ring))

/-- Taylor row of the temperature error. Above a threshold, under the envelope bounds of the first
`j` pieces, the coefficients of `FtTh_taylor`, the local velocity of piece `j` against the
background temperature gradient beyond its linear part, are at most
`C (log N) ^ C envScale_j N ^ (2βm) N ^ (-4β)` in `C^m`. -/
theorem cnorm_ftTh_taylor_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (s : Fin 2),
        Analysis.cnorm m ((Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R j t *
            lamPow p m * p.N ^ (-(4 * p.β))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N2, hN2⟩ := envHyp_of_envBoundUpTo Pr β Cg
  obtain ⟨N3, hN3⟩ := piece_smooth_auxMain Pr β Cg
  refine ⟨max N1 (max N2 N3), fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C4, hC4, e4, h4⟩ := exists_cnorm_uMpres_coef_le (m + 2 * Mβ + 3)
  set KT : ℝ := ((Mβ : ℝ) + 1) ^ 2 *
      (((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) with hKT
  set A₀ : ℝ := 2 ^ (m + 1) * ((m : ℝ) + 1) * KT * C4 * 2 ^ e4 * |C₀| with hA₀
  set a₀ : ℝ := |C₀| + |Cg| * ((Mβ : ℝ) + e4 + 4) with ha₀
  clear_value KT A₀ a₀
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA hE t ht l s
  have hpN1 : N1 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN2 : N2 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpN3 : N3 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [LayerParams.M, hpβ, hMβ]
  have hwf := hH.wf
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := p.gauge_pow_le hlog1
  have hP : PhaseHyp (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    hN1 p hpβ hpN1 R K Nprev hG hH t ht
  obtain ⟨hr, hpos, _, hFs, hFam⟩ := hN3 p hpβ hpN3 R K Nprev hG hH
  have hγ1 := hP.one_le_γ
  have hCX0 := hP.CX_pos
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := hP.ℓ'_le.trans (min_le_left _ _)
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  have hU0 : ∀ (i : Fin 2), (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g 0 s t =
      fun _ ↦ 0 :=
    fun i ↦ piece_smooth_auxUM0 p.M R.X p.N _ i s t
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have e : (Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev j) j).g 0 s t = fun _ ↦ 0 := by
      funext x
      rw [ftTh_taylor_g_apply, hU0 0, hU0 1]; simp
    rw [e]; exact cnorm_zero_fun_le m _
  by_cases hlL : l ≤ (pieceFam Pr p R Nprev j j).om.L
  swap
  · have e : (Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev j) j).g l s t = fun _ ↦ 0 := by
      funext x
      rw [ftTh_taylor_g_apply, ite_eq_right hlL, ite_eq_right hlL, add_zero]
    rw [e]; exact cnorm_zero_fun_le m _
  set U : Fin 2 → R2 → ℝ :=
    fun i ↦ (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g l s t with hU
  set T : Fin 2 → R2 → ℝ := fun i x ↦ pd i (B.PMTh p.M t) x - pd i (B.PMTh 1 t) x with hT
  have e : (Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev j) j).g l s t = fun x ↦
      U 0 x * T 0 x + U 1 x * T 1 x := by
    funext x
    rw [ftTh_taylor_g_apply, ite_eq_left hlL, ite_eq_left hlL]
    simp only [hU, hT]
    ring
  set G0 : ℝ := max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t)) with hG0
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  clear_value G0 lam
  have hEnv : ∀ q : Fin 2, EnvHyp ((pieceFam Pr p R Nprev j j).om.g l q t) (p.gammaStar * p.ell)
      G0 lam (p.N * l)
      (m + 2 * Mβ + 3) := by
    intro q
    rw [hZj, ← hpM, hG0, hlam]
    exact (hN2 p hpβ hpN2 R K Nprev hG hH C₀ j (m + 2 * p.M + 3) hE j hj le_rfl t ht l hl1 q).2
  have hG00 : 0 ≤ G0 := by rw [hG0]; exact le_max_left _ _
  have hlam1 : 1 ≤ lam := (hEnv 0).one_le_lam
  have hUb : ∀ (i : Fin 2) (k : ℕ), k ≤ m →
      Analysis.cnorm k (U i) ≤ ENNReal.ofReal
        (C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k)) :=
    fun i k hk ↦ h4 R.X t p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP p.N hN1' l hl1
      _ G0 lam hEnv k
      (by rw [hpM]; omega) i s
  have hZP : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((pieceFam Pr p R Nprev j j).om).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((((pieceFam Pr p R Nprev j j).om).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := fun l' sl ↦ (hFam j j l' sl).2
  have hUs : ∀ i, ContDiff ℝ ∞ (U i) := fun i ↦
    ((piece_smooth_auxUMp R p.N hN0 hr hpos p.M hZP (hFs j j).2 i) l s).1 t ht
  have hKc : IsClosed (seedSupp Pr p R t) := by
    change IsClosed ((fun x ↦ R.backLabel t B.tIn x) ⁻¹' tsupport (fun y ↦ Pr.f (p.ell⁻¹ • y)))
    exact (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hVan : ∀ (l' : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (pieceFam Pr p R Nprev j j).om.g l' sl t x = 0 := by
    intro l' sl x hx
    rw [hZj]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (((layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).1 j hj l' sl).2.1 hm)
  have hUsupp : ∀ i, tsupport (U i) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro i
    have hv := uMpres_eq_zero_off (X := R.X) (N := p.N) hKc p.M hVan i l s
    exact (closure_minimal (fun x hx ↦ by_contra fun hx' ↦
        Function.mem_support.mp hx (hv x hx')) hKc).trans
      (layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).2
  have hThs : ContDiff ℝ (⊤ : ℕ∞) (B.Th t) := (piece_smooth_auxBg hwf).1.1 t ht
  have hThodd : Analysis.IsOdd (B.Th t) := hwf.oddTh t ht
  have hThb : ∀ k ≤ p.M, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (B.Th t) ≤
      ENNReal.ofReal (K.P ^ (k + 1)) :=
    fun k hk ↦ hH.taylorTh t ht k (by nlinarith)
  have hM1 : 1 ≤ p.M := by
    unfold LayerParams.M
    exact Nat.lt_ceil.mpr (by have := p.β_pos; push_cast; positivity)
  have hTT := fun i : Fin 2 ↦
      abs_deriv_pd_taylorTrunc_sub_one_le p.M hM1 (B.Th t) K.P K.P_one hThs hThodd hThb
    (p.gammaStar * p.ell) hr hℓ1 i
  set Kc : ℝ := ((p.M : ℝ) + 1) ^ 2 *
      (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) * ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) *
    (p.gammaStar * p.ell) ^ 2 with hKc'
  clear_value Kc
  have hKc0 : 0 ≤ Kc := by rw [hKc']; have := K.P_one; positivity
  have hLc1 : 1 ≤ (p.gammaStar * p.ell)⁻¹ := (one_le_inv₀ hr).mpr hℓ1
  have hLclam : (p.gammaStar * p.ell)⁻¹ ≤ lam := by
    rw [hlam]; exact inv_gammaStar_mul_ell_le p hNpos hγ1
  set Bsum : ℝ := C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ m) with hBsum
  clear_value Bsum
  have hBsum0 : 0 ≤ Bsum := by rw [hBsum]; have := hγ1; have := hCX0; positivity
  have hprod : ∀ i, Analysis.cnorm m (fun x ↦ U i x * T i x) ≤
      ENNReal.ofReal (2 ^ m * Kc * (((m : ℝ) + 1) * Bsum)) := by
    intro i
    have h := cnorm_mul_le_of_deriv_bound m (U i) (T i) (p.gammaStar * p.ell) Kc
        (p.gammaStar * p.ell)⁻¹
        (hUs i) (hUsupp i)
      (hTT i).1 hKc0 hLc1 (fun v _ y hy ↦ (hTT i).2 v y hy)
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have hterm : ∀ k ∈ Finset.range (m + 1), Analysis.cn k (U i) * (p.gammaStar * p.ell)⁻¹ ^
        (m - k) ≤ Bsum := by
      intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : Analysis.cn k (U i) ≤ C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hUb i k hk')
      have h2 : (p.gammaStar * p.ell)⁻¹ ^ (m - k) ≤ lam ^ (m - k) :=
        pow_le_pow_left₀ (by positivity) hLclam _
      calc Analysis.cn k (U i) * (p.gammaStar * p.ell)⁻¹ ^ (m - k)
          ≤ (C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k)) * lam ^ (m - k) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Bsum := by
            rw [hBsum]
            have : lam ^ k * lam ^ (m - k) = lam ^ m := by rw [← pow_add, Nat.add_sub_cancel' hk']
            rw [← this]; ring
    calc ∑ k ∈ Finset.range (m + 1), Analysis.cn k (U i) * (p.gammaStar * p.ell)⁻¹ ^ (m - k)
        ≤ ∑ _ ∈ Finset.range (m + 1), Bsum := Finset.sum_le_sum hterm
      _ = ((m : ℝ) + 1) * Bsum := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [e]
  have hTs : ∀ i, ContDiff ℝ ∞ (T i) := fun i ↦ (hTT i).1
  refine (cnorm_add_le_ofReal ((hUs 0).mul (hTs 0)) ((hUs 1).mul (hTs 1)) (by positivity)
      (by positivity)
    (hprod 0) (hprod 1)).trans (ENNReal.ofReal_le_ofReal ?_)
  have henv0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have := (hA t ht).1
    have : 0 < p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
    positivity
  have hG0le : G0 / (p.N * l) ≤ p.gauge Cg * |C₀| * Real.log p.N ^ |C₀| * envScale p R j t := by
    rw [hG0]; exact envAmp_div_le hG hl1 C₀ henv0
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXg : K.CX ≤ p.gauge Cg := hG.CX
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hP0 : 0 ≤ K.P := le_trans zero_le_one K.P_one
  have hF2 : (p.gammaStar + K.CX) ^ e4 ≤ 2 ^ e4 * p.gauge Cg ^ e4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hell2 : p.ell ^ 2 = p.N ^ (-(4 * p.β)) := by
    unfold LayerParams.ell
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
  have hF1 : Kc ≤ KT * p.gauge Cg ^ (Mβ + 1) * (p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β))) := by
    rw [hKc', hpM, mul_pow, hell2]
    have h1 : K.P ^ (Mβ + 1) ≤ p.gauge Cg ^ (Mβ + 1) := pow_le_pow_left₀ hP0 hPg _
    have h2 : p.gammaStar ^ 2 ≤ p.gauge Cg ^ 2 := pow_le_pow_left₀ (by linarith) hγg _
    have hN4 : 0 ≤ p.N ^ (-(4 * p.β)) := Real.rpow_nonneg hNpos.le _
    calc ((Mβ : ℝ) + 1) ^ 2 *
          (K.P ^ (Mβ + 1) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) *
          (p.gammaStar ^ 2 * p.N ^ (-(4 * p.β)))
        = KT * K.P ^ (Mβ + 1) * (p.gammaStar ^ 2 * p.N ^ (-(4 * p.β))) := by rw [hKT]; ring
      _ ≤ KT * p.gauge Cg ^ (Mβ + 1) * (p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_right h2 hN4)
            (by positivity) (by positivity)
  have hlamPow : lam ^ m = lamPow p m := by
    rw [hlam, lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  exact ftTh_taylor_arith hC4 hKT0 hg0 (by have := hγ1; have := hCX0; positivity)
    (by positivity) henv0 (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
    hlog1 hBsum hlamPow hA₀ ha₀ hF1 hF2 hG0le (hgpow (Mβ + e4 + 4))

/-- `‖c f‖_(C^m) ≤ |c| r` when `‖f‖_(C^m) ≤ r`. -/
theorem cnorm_const_mul_le_of_le {m : ℕ} {f : R2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : Analysis.cnorm m f ≤ ENNReal.ofReal r) (c : ℝ) :
    Analysis.cnorm m (fun x ↦ c * f x) ≤ ENNReal.ofReal (|c| * r) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
      (Analysis.abs_iterPartial_le_of_cnorm_le hr h w hw x) (abs_nonneg _)

/-- For `M ≥ 1` the wave vector `R.xi N t` is `N ∇X(t)(0)`. -/
theorem xi_eq_smul_gradV (R : RecipeKin κ M B) (hM : 1 ≤ M) (N : ℝ) (t : ℝ) :
    R.xi N t = N • gradV (R.X t) 0 := by
  have hc : ∀ a b : ℕ, a + b ≤ M → (R.Xt t).coeff a b = Analysis.mixedPartial a b (R.X t) 0 := by
    intro a b hab
    have h := Analysis.D3_1_jet_eval M (R.Xt t)
    conv_lhs => rw [← h]
    simp [Analysis.Poly.coeff, Analysis.jet, hab]
    rfl
  have h10 : (R.Xt t).coeff 1 0 = pd 0 (R.X t) 0 := hc 1 0 (by omega)
  have h01 : (R.Xt t).coeff 0 1 = pd 1 (R.X t) 0 := hc 0 1 (by omega)
  unfold RecipeKin.xi
  congr 1
  ext i
  fin_cases i <;> simp [RecipeKin.xiN, Layer.xiN, Analysis.Poly.linVec, gradV, e, h10, h01]

/-- The components of `wS`: the sine part of the local velocity minus the frozen plane wave velocity
`g (l N ∇X(0))^⊥/|l N ∇X(0)|²`. -/
theorem wS_apply (N : ℝ) (l : ℕ) (X g : R2 → ℝ) (K : ℕ) (x : R2) (k : Fin 2) :
    wS N l X g K x k = vS N l X g K x k -
      g x * (perp ((l : ℝ) • (N • gradV X 0)) k / ‖(l : ℝ) • (N • gradV X 0)‖ ^ 2) := by
  simp only [wS, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end Layer
end BoussinesqBlowup

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Hypotheses
public import AffineCore.Cascade.Construction.LevelDataOfAux
import AffineCore.Cascade.Construction.LevelZeroClass
import AffineCore.Cascade.Construction.SeparatedProduct
public import AffineCore.Cascade.Construction.UniversalOfAux
import AffineCore.Cascade.Proofs.PropagatorBound

/-!
# The inputs of level zero

Level zero of layer `m` is `ramp(t) Θ(t) F(s) f(a / ℓ)` for the temperature and
`ramp(t) OmegaHat(t) F(s) f(a / ℓ)` for the vorticity. `lz_core`, `lz_at` and `lz_unitWt` prove the
facts `LevelZeroInputs` about this pair: class bounds with amplitudes `Eseq r Ystar`, vanishing slow
derivatives on the flat core, periodicity, oddness in `s` and evenness in `a`. They differ in how
the weight and the derivatives of the amplitude vector are given. `aoConst` turns all order bounds
of the ramp into gauge control.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.LevelZeroInputsAux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.LevelDataOfAux

/-- The derivatives within `s` of a coordinate of a smooth vector function are the coordinates of
its derivatives. -/
theorem iteratedDerivWithin_apply_lz {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {Y : ℝ → R2}
    (hY : ContDiffOn ℝ ∞ Y s) (i : Fin 2) (b : ℕ) {t : ℝ} (ht : t ∈ s) :
    iteratedDerivWithin b (fun τ ↦ (Y τ) i) s t = (iteratedDerivWithin b Y s t) i := by
  have hcomp : (fun τ ↦ (Y τ) i) = (EuclideanSpace.proj (𝕜 := ℝ) i : R2 →L[ℝ] ℝ) ∘ Y := by rfl
  rw [hcomp, iteratedDerivWithin_eq_iteratedFDerivWithin,
    ContinuousLinearMap.iteratedFDerivWithin_comp_left _ (hY t ht) hs ht
      (by exact_mod_cast le_top),
    iteratedDerivWithin_eq_iteratedFDerivWithin]
  simp

/-- For a function smooth on the time domain, derivatives within the window equal plain derivatives.
-/
theorem iteratedDerivWithin_I_eq_lz (D : Frame) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} (hg : ContDiffOn ℝ ∞ g D.cdom) (k : ℕ) {t : ℝ} (ht : t ∈ D.I) :
    iteratedDerivWithin k g D.I t = iteratedDeriv k g t := by
  have hct : ContDiffAt ℝ (k : ℕ) g t :=
    (hg.contDiffAt (D.isOpen_cdom.mem_nhds (D.I_subset_cdom ht))).of_le (by exact_mod_cast le_top)
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico D.tin D.Tstar) hct ht

/-- The level zero inputs of layer `m` up to order `R`, for a weight given through the bound
`|∂_t^b Ytop| ≤ Cp b Π^b Ystar wt` and profile norms dominated by the universal data. -/
private theorem lz_core (P : DesignParams) (B : ProfileBounds) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (R : ℕ) (η Cp : ℕ → ℝ) (Sc : Scales) (U : UniversalData)
    (ht0 : Sc.t0 = 0) (htin : Sc.tin = S.tIn m) (hT : Sc.Tstar = S.Tstar)
    (hpi : Sc.piL = gaugePi P N1 m)
    (hEta : ∀ b, η b ≤ U.prof.eta b) (hFN : ∀ b, B.FN b ≤ U.prof.F b)
    (hfN : ∀ b, B.fN b ≤ U.prof.f b) (hCb : ∀ b, b ≤ R → Cp b ≤ U.Cbarp b)
    (hB : B.Holds P) (hF : ContDiff ℝ ∞ P.F) (hFodd : ∀ s : ℝ, P.F (-s) = -P.F s)
    (hFper : Function.Periodic P.F (2 * π)) (hf : ContDiff ℝ ∞ P.fBump)
    (hfev : ∀ a : R2, P.fBump (-a) = P.fBump a) (hf1 : ∀ a : R2, ‖a‖ < 1 / 2 → P.fBump a = 1)
    (hf0 : ∀ a : R2, 1 < ‖a‖ → P.fBump a = 0)
    (hramp : Ladders.IsPiControlled η R (S.tIn m) S.Tstar (S.ramp P N1 k m) 1
      (gaugePi P N1 m))
    (hrampS : ContDiff ℝ ∞ (S.ramp P N1 k m))
    (hramp0 : ∀ t : ℝ, t ≤ S.tIn m → S.ramp P N1 k m t = 0)
    (hPΘ : ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.Theta m t) (Ioo 0 S.Tstar))
    (hPΩ : ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) (Ioo 0 S.Tstar))
    (hYsm : ContDiffOn ℝ ∞ (S.Ytop P N1 m) (S.Iwin m))
    (hYb : ∀ b : ℕ, b ≤ R → ∀ t ∈ S.Iwin m,
      ‖iteratedDerivWithin b (S.Ytop P N1 m) (S.Iwin m) t‖
        ≤ Cp b * gaugePi P N1 m ^ b * (Sc.Ystar * Sc.wt t)) :
    LevelZeroInputs Sc.toFrame Sc.wt U.Eseq Sc.Ystar R
      (fun z ↦ S.ramp P N1 k m z.1 * S.Theta m z.1 * P.F z.2.1 * P.fBump (Sc.ell⁻¹ • z.2.2))
      (fun z ↦ S.ramp P N1 k m z.1 * S.OmegaHat P N1 m z.1 * P.F z.2.1
        * P.fBump (Sc.ell⁻¹ • z.2.2)) := by
  have hI : Sc.toFrame.I = S.Iwin m := by
    change Ico Sc.tin Sc.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  have hcdom : Sc.toFrame.cdom = Ioo 0 S.Tstar := by
    change Ioo Sc.t0 Sc.Tstar = Ioo 0 S.Tstar; rw [ht0, hT]
  have hYs := Sc.Ystar_pos
  have hU : UniqueDiffOn ℝ (S.Iwin m) := uniqueDiffOn_Ico _ _
  obtain ⟨-, -, hBF, hBf, -, -, -, -, hmF, hmf, -, -, -⟩ := hB
  set g : R2 → ℝ := fun a ↦ P.fBump (Sc.ell⁻¹ • a)
  have hg_even : ∀ a, g (-a) = g a := SeparatedProduct.envelope_even' P.fBump Sc.ell hfev
  have hg_const : ∀ a, ‖a‖ < Sc.toFrame.ell / 2 → g a = g 0 :=
    SeparatedProduct.envelope_const P.fBump Sc.ell_pos hf1
  have amp : ∀ (i : Fin 2) (c : ℝ → ℝ), (∀ t, c t = S.ramp P N1 k m t * (S.Ytop P N1 m t) i) →
      ContDiffOn ℝ ∞ c (Ioo 0 S.Tstar) →
      ∀ r, r + 1 ≤ R → ∀ b, b ≤ r → ∀ t ∈ Sc.toFrame.I,
        |iteratedDeriv b c t| ≤ 2 ^ b * U.prof.eta r * U.Cbarp r * Sc.toFrame.piL ^ b * Sc.Ystar
          * Sc.toFrame.wt t := by
    intro i c hc hcs r hr b hb t ht
    have hrr : r ≤ R := by omega
    have hΘs : ContDiffOn ℝ ∞ (fun τ ↦ (S.Ytop P N1 m τ) i) (S.Iwin m) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hYsm)
    have hstep := LevelZeroClass.amp_step hU (r := r) (A := U.prof.eta r) (C := U.Cbarp r)
      (piL := gaugePi P N1 m) (Ystar := Sc.Ystar) (wt := Sc.wt) hrampS.contDiffOn hΘs
      (fun b' hb' τ hτ ↦ by
        have h1 := hramp.2 b' (hb'.trans hrr) τ hτ
        rw [Real.norm_eq_abs, mul_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right ((hEta b').trans (U.prof.eta_mono hb'))
          (pow_nonneg (by rw [← hpi]; exact Sc.piL_pos.le) _)))
      (fun b' hb' τ hτ ↦ by
        rw [iteratedDerivWithin_apply_lz hU hYsm i b' hτ]
        refine (BoussinesqBlowup.abs_apply_le_norm _ _).trans
            ((hYb b' (hb'.trans hrr) τ hτ).trans ?_)
        have hC : Cp b' ≤ U.Cbarp r :=
          (hCb b' (hb'.trans hrr)).trans (U.Cbarp_mono hb')
        have : 0 ≤ gaugePi P N1 m ^ b' * (Sc.Ystar * Sc.wt τ) :=
          mul_nonneg (pow_nonneg (by rw [← hpi]; exact Sc.piL_pos.le) _)
            (mul_nonneg hYs.le (Sc.toFrame.wt_nonneg (hI ▸ hτ)))
        nlinarith)
      b hb t (hI ▸ ht)
    have hceq : (fun τ ↦ S.ramp P N1 k m τ * (S.Ytop P N1 m τ) i) = c := (funext hc).symm
    rw [hceq, ← hI, iteratedDerivWithin_I_eq_lz Sc.toFrame (hcdom ▸ hcs) b ht, ← hpi]
      at hstep
    exact hstep
  have mem : ∀ (i : Fin 2) (c : ℝ → ℝ), (∀ t, c t = S.ramp P N1 k m t * (S.Ytop P N1 m t) i) →
      ContDiffOn ℝ ∞ c (Ioo 0 S.Tstar) →
      ∀ r, r + 1 ≤ R → Y0Mem Sc.toFrame Sc.wt (U.Eseq r * Sc.Ystar) r
        (fun z ↦ c z.1 * P.F z.2.1 * P.fBump (Sc.ell⁻¹ • z.2.2)) := by
    intro i c hc hcs r hr
    have hc0 : ∀ t, t ≤ Sc.toFrame.tin → c t = 0 := fun t ht ↦ by
      rw [hc t, hramp0 t (by rw [← htin]; exact ht), zero_mul]
    have hmem := LevelZeroClass.levelZero_mem_YMem Sc.toFrame (r := r) (etaN := U.prof.eta r)
      (Cbarp := U.Cbarp r) (FN := U.prof.F r) (fN := U.prof.f r) (Ystar := Sc.Ystar)
      (hcdom ▸ hcs) hc0 (amp i c hc hcs r hr) hF hFper
      (fun j hj s ↦ by
        have := hBF j s; rw [Real.norm_eq_abs] at this
        exact this.trans ((hmF hj).trans (hFN r)))
      hf hf0 (fun j hj a ↦ (hBf j a).trans ((hmf hj).trans (hfN r)))
    refine ⟨hmem, fun x _ ↦ ?_⟩
    exact congrFun (SeparatedProduct.smean_sepProd0_eq_zero c P.F g hFodd hFper) x
  have hV := mem 0 (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
    (fun t ↦ by rw [AffineCore.Cascade.PropagatorBoundStatement.p51c_Ytop_apply0]) hPΘ
  have hW := mem 1 (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t)
    (fun t ↦ by rw [AffineCore.Cascade.PropagatorBoundStatement.p51c_Ytop_apply1]) hPΩ
  set cV : ℝ → ℝ := fun t ↦ S.ramp P N1 k m t * S.Theta m t
  set cW : ℝ → ℝ := fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t
  exact ⟨hV, hW,
    SeparatedProduct.sepProd0_flatCore Sc.toFrame cV P.F g hg_const,
    SeparatedProduct.sepProd0_flatCore Sc.toFrame cW P.F g hg_const,
    SeparatedProduct.sepProd0_periodic cV P.F g hFper,
      SeparatedProduct.sepProd0_periodic cW P.F g hFper,
    SeparatedProduct.sepProd0_sOdd cV P.F g hFodd, SeparatedProduct.sepProd0_sOdd cW P.F g hFodd,
    SeparatedProduct.sepProd0_aEven cV P.F g hg_even,
      SeparatedProduct.sepProd0_aEven cW P.F g hg_even⟩

/-- The level zero inputs of layer `m` for the weight `wt = |Ytop| / Ystar` of the layer frame,
under the derivative bound `|∂_t^b Ytop| ≤ Cp b Π^b |Ytop|` of hypothesis `H4`. -/
theorem lz_at (P : DesignParams) (B : ProfileBounds) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (R : ℕ) (η Cp : ℕ → ℝ) (Sc : Scales) (U : UniversalData)
    (ht0 : Sc.t0 = 0) (htin : Sc.tin = S.tIn m) (hT : Sc.Tstar = S.Tstar)
    (hpi : Sc.piL = gaugePi P N1 m) (hwt : ∀ t : ℝ, Sc.wt t = ‖S.Ytop P N1 m t‖ / Sc.Ystar)
    (hEta : ∀ b, η b ≤ U.prof.eta b) (hFN : ∀ b, B.FN b ≤ U.prof.F b)
    (hfN : ∀ b, B.fN b ≤ U.prof.f b) (hCb : ∀ b, b ≤ R → Cp b ≤ U.Cbarp b)
    (hB : B.Holds P) (hF : ContDiff ℝ ∞ P.F) (hFodd : ∀ s : ℝ, P.F (-s) = -P.F s)
    (hFper : Function.Periodic P.F (2 * π)) (hf : ContDiff ℝ ∞ P.fBump)
    (hfev : ∀ a : R2, P.fBump (-a) = P.fBump a) (hf1 : ∀ a : R2, ‖a‖ < 1 / 2 → P.fBump a = 1)
    (hf0 : ∀ a : R2, 1 < ‖a‖ → P.fBump a = 0)
    (hramp : Ladders.IsPiControlled η R (S.tIn m) S.Tstar (S.ramp P N1 k m) 1
      (gaugePi P N1 m))
    (hrampS : ContDiff ℝ ∞ (S.ramp P N1 k m))
    (hramp0 : ∀ t : ℝ, t ≤ S.tIn m → S.ramp P N1 k m t = 0)
    (hPΘ : ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.Theta m t) (Ioo 0 S.Tstar))
    (hPΩ : ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) (Ioo 0 S.Tstar))
    (hYsm : ContDiffOn ℝ ∞ (S.Ytop P N1 m) (S.Iwin m))
    (hYb : ∀ b : ℕ, b ≤ R → ∀ t ∈ S.Iwin m,
      ‖iteratedDerivWithin b (S.Ytop P N1 m) (S.Iwin m) t‖ ≤
        Cp b * gaugePi P N1 m ^ b * ‖S.Ytop P N1 m t‖) :
    LevelZeroInputs Sc.toFrame Sc.wt U.Eseq Sc.Ystar R
      (fun z ↦ S.ramp P N1 k m z.1 * S.Theta m z.1 * P.F z.2.1 * P.fBump (Sc.ell⁻¹ • z.2.2))
      (fun z ↦ S.ramp P N1 k m z.1 * S.OmegaHat P N1 m z.1 * P.F z.2.1
        * P.fBump (Sc.ell⁻¹ • z.2.2)) := by
  have hnormY : ∀ t, ‖S.Ytop P N1 m t‖ = Sc.Ystar * Sc.wt t := fun t ↦ by
    rw [hwt t]; have := Sc.Ystar_pos; field_simp
  exact lz_core P B N1 k S m R η Cp Sc U ht0 htin hT hpi hEta hFN hfN hCb hB hF hFodd hFper hf hfev
    hf1 hf0 hramp hrampS hramp0 hPΘ hPΩ hYsm (fun b hb t ht ↦ by
      rw [← hnormY t]; exact hYb b hb t ht)

/-- Constants that turn a sequence of derivative bounds `bnd n` into the form `aoConst b piL^b σ`.
-/
def aoConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℝ} {f : ℝ → E}
    (h : ∀ n : ℕ, ∃ bnd : ℝ, ∀ t ∈ s, ‖iteratedDerivWithin n f s t‖ ≤ bnd) (piL σ : ℝ) : ℕ → ℝ :=
  fun b ↦ max 0 (Classical.choose (h b)) / (piL ^ b * σ)

/-- The derivatives of `f` within `s` are at most `aoConst b piL^b σ`. -/
private theorem aoConst_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℝ}
    {f : ℝ → E} (h : ∀ n : ℕ, ∃ bnd : ℝ, ∀ t ∈ s, ‖iteratedDerivWithin n f s t‖ ≤ bnd) {piL σ : ℝ}
    (hpi : 0 < piL) (hσ : 0 < σ) (b : ℕ) {t : ℝ} (ht : t ∈ s) :
    ‖iteratedDerivWithin b f s t‖ ≤ aoConst h piL σ b * piL ^ b * σ := by
  have hK := Classical.choose_spec (h b) t ht
  have hden : 0 < piL ^ b * σ := mul_pos (pow_pos hpi _) hσ
  unfold aoConst
  rw [mul_assoc, div_mul_cancel₀ _ hden.ne']
  exact hK.trans (le_max_right _ _)

/-- A ramp that is smooth and bounded with all derivatives on the window is gauge controlled at
every order, with size 1. -/
private theorem ramp_piControlled_allOrders {S : SkeletonReadout} {m : ℕ} {w : ℝ → ℝ}
    (h : Cascade.SmoothBoundedOn S m w) {piL : ℝ} (hpi : 0 < piL) (R : ℕ) :
    Ladders.IsPiControlled (aoConst h.2 piL 1) R (S.tIn m) S.Tstar w 1 piL :=
  ⟨h.1, fun b _ _ ht ↦ aoConst_bound h.2 hpi zero_lt_one b ht⟩

/-- The level zero inputs of layer `m` for the unit weight, from an admissible profile `F`, an even
bump `f` and all order bounds on the ramp and the amplitude vector. -/
theorem lz_unitWt (P : DesignParams) (B : ProfileBounds) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Sc : Scales)
    (ht0 : Sc.t0 = 0) (htin : Sc.tin = S.tIn m) (hT : Sc.Tstar = S.Tstar)
    (hpi : Sc.piL = gaugePi P N1 m) (hwt1 : ∀ t : ℝ, Sc.wt t = 1)
    (hB : B.Holds P) (hF : ContDiff ℝ ∞ P.F) (hFodd : ∀ s : ℝ, P.F (-s) = -P.F s)
    (hFper : Function.Periodic P.F (2 * π)) (hf : ContDiff ℝ ∞ P.fBump)
    (hfev : ∀ a : R2, P.fBump (-a) = P.fBump a) (hf1 : ∀ a : R2, ‖a‖ < 1 / 2 → P.fBump a = 1)
    (hf0 : ∀ a : R2, 1 < ‖a‖ → P.fBump a = 0)
    (hrampAO : Cascade.SmoothBoundedOn S m (S.ramp P N1 k m))
    (hrampS : ContDiff ℝ ∞ (S.ramp P N1 k m))
    (hramp0 : ∀ t : ℝ, t ≤ S.tIn m → S.ramp P N1 k m t = 0)
    (hPΘ : ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.Theta m t) (Ioo 0 S.Tstar))
    (hPΩ : ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) (Ioo 0 S.Tstar))
    (hYAO : Cascade.SmoothBoundedOn S m (S.Ytop P N1 m))
    (Cb cj : ℕ → ℝ) (CR : ℝ) (hCR : 0 ≤ CR) (CRc : ℕ → ℝ) (kap0 : ℝ) (hkap0 : 0 < kap0) (Ybr : ℝ)
    (hYbr : 1 ≤ Ybr) (R : ℕ) :
    LevelZeroInputs Sc.toFrame Sc.wt
      (UniversalOfAux.universalOfAO P B hB (aoConst hrampAO.2 (gaugePi P N1 m) 1) Cb
        (aoConst hYAO.2 (gaugePi P N1 m) Sc.Ystar) cj CR hCR CRc kap0 hkap0 Ybr
          hYbr).Eseq Sc.Ystar R
      (fun z ↦ S.ramp P N1 k m z.1 * S.Theta m z.1 * P.F z.2.1 * P.fBump (Sc.ell⁻¹ • z.2.2))
      (fun z ↦ S.ramp P N1 k m z.1 * S.OmegaHat P N1 m z.1 * P.F z.2.1
        * P.fBump (Sc.ell⁻¹ • z.2.2)) := by
  have hpi0 : 0 < gaugePi P N1 m := by rw [← hpi]; exact Sc.piL_pos
  exact lz_core P B N1 k S m R (aoConst hrampAO.2 (gaugePi P N1 m) 1)
    (aoConst hYAO.2 (gaugePi P N1 m) Sc.Ystar) Sc _ ht0 htin hT hpi
    (UniversalOfAux.universalOfAO_eta hB _ Cb _ cj hCR CRc hkap0 hYbr)
    (UniversalOfAux.universalOfAO_F hB _ Cb _ cj hCR CRc hkap0 hYbr)
    (UniversalOfAux.universalOfAO_f hB _ Cb _ cj hCR CRc hkap0 hYbr)
    (fun b _ ↦ UniversalOfAux.universalOfAO_Cbarp hB _ Cb _ cj hCR CRc hkap0 hYbr le_rfl)
    hB hF hFodd hFper hf hfev hf1 hf0 (ramp_piControlled_allOrders hrampAO hpi0 R) hrampS hramp0
    hPΘ hPΩ hYAO.1 (fun b _ t ht ↦ by
      rw [hwt1 t, mul_one]; exact aoConst_bound hYAO.2 hpi0 Sc.Ystar_pos b ht)

end AffineCore.Construction.Cascade.LevelZeroInputsAux

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.ParamConvolution
import BoussinesqBlowup.Kit.SmoothODE

public import BoussinesqBlowup.Original.Layer.Iteration.PieceSmooth.JointSmooth

/-!
# Joint smoothness and harmonic counts of the pieces

Each piece of the layer has coefficients jointly smooth in time and space (`piece_jointSmooth`).
The good part of the force of every piece is jointly smooth (`Fgood_jointSmooth`), and piece `j`
and its error use at most `2 ^ j` and `2 ^ (j + 1)` harmonics, none of them on harmonic 0
(`piece_bands`). The slicewise building blocks are in
`BoussinesqBlowup.Layer.Iteration.PieceSmooth.SliceJets`, and the smoothness in space
`piece_smooth` and the calculus of joint smoothness are in
`BoussinesqBlowup.Layer.Iteration.PieceSmooth.JointSmooth`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The Duhamel piece of a source with jointly smooth coefficients is jointly smooth on the
stage. -/
private theorem piece_jointSmooth_auxDuh (R : RecipeKin κ M B) (N : ℝ) (hwf : B.WellFormed)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    {H : Pres2}
    (hth : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((H.th).g l sl)) (Icc B.tIn B.τ ×ˢ univ))))
    (hom : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((H.om).g l sl)) (Icc B.tIn B.τ ×ˢ univ))))
    (l : ℕ) (q : Fin 2) :
    (ContDiffOn ℝ ∞ (Function.uncurry (((duhamel R N H).th.g l q))) (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (((duhamel R N H).om.g l q))) (Icc B.tIn B.τ ×ˢ univ)) := by
  obtain ⟨hKθ, hKω⟩ := piece_jointSmooth_auxSol R N hΦ hRh hth hom l q
  have hre : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × R2 ↦ (((z.1, z.2.1) : ℝ × ℝ), z.2.2))
      (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ ×ˢ univ) :=
    ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hmaps : MapsTo (fun z : ℝ × ℝ × R2 ↦ (((z.1, z.2.1) : ℝ × ℝ), z.2.2))
      (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ ×ˢ univ)
      ((Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ×ˢ univ) :=
    fun z hz ↦ ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩
  constructor
  · have h := Kit.parametricPrimitive_contDiffOn (X := R2) (E := ℝ) B.tIn B.τ hwf.tIn_lt.le
      (fun t s x ↦ (solOp R N s H).th.g l q t x) (hKθ.comp hre hmaps)
    exact h
  · have h := Kit.parametricPrimitive_contDiffOn (X := R2) (E := ℝ) B.tIn B.τ hwf.tIn_lt.le
      (fun t s x ↦ (solOp R N s H).om.g l q t x) (hKω.comp hre hmaps)
    exact h

/-- For a jointly smooth envelope supported in the closed ball of radius `r` where the phase
gradient does not vanish, the amplitudes and the velocity envelope of harmonic `l ≥ 1` are jointly
smooth. -/
private theorem piece_jointSmooth_auxPar (R : RecipeKin κ M B) (hwf : B.WellFormed)
    (N : ℝ) (hN : N ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    {g : ℝ → R2 → ℝ} (hg : (ContDiffOn ℝ ∞ (Function.uncurry (g)) (Icc B.tIn B.τ ×ˢ univ)))
    (hgs : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r, g t x = 0)
    (l : ℕ) (hl : 1 ≤ l) (K : ℕ) :
    (∀ k,
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        (parA N (fun y ↦ (l : ℝ) * R.X t y) (g t) k x).re)) (Icc B.tIn B.τ ×ˢ univ)) ∧
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        (parA N (fun y ↦ (l : ℝ) * R.X t y) (g t) k x).im)) (Icc B.tIn B.τ ×ˢ univ)) ∧
      ∀ t ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (parA N (fun y ↦ (l : ℝ) * R.X t y) (g t) k)) ∧
    (∀ i : Fin 2,
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        (uMenvC K N (fun y ↦ (l : ℝ) * R.X t y) (g t) i x).re)) (Icc B.tIn B.τ ×ˢ univ)) ∧
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        (uMenvC K N (fun y ↦ (l : ℝ) * R.X t y) (g t) i x).im)) (Icc B.tIn B.τ ×ˢ univ))) := by
  exact parA_uMenvC_of_closed (Icc B.tIn B.τ) (fun F ↦
      ContDiffOn ℝ ∞ (Function.uncurry F) (Icc B.tIn B.τ ×ˢ univ))
    piece_jointSmooth_auxJ_congr piece_jointSmooth_auxJ_slice piece_jointSmooth_auxJ_xonly
    (piece_jointSmooth_auxJ_zero2 _) piece_jointSmooth_auxJ_add piece_jointSmooth_auxJ_sub
      piece_jointSmooth_auxJ_mul
    piece_jointSmooth_auxJ_neg (fun _ _ h ↦ piece_jointSmooth_auxJ_smul contDiffOn_const h)
      piece_jointSmooth_auxJ_div
    (fun i _ h ↦ piece_jointSmooth_auxJ_pderiv (uniqueDiffOn_Icc hwf.tIn_lt) i h)
    (fun s _ h ↦ piece_jointSmooth_auxJ_sum s h) R.X (piece_jointSmooth_auxX R hwf) N hN hr
      hpos hg hgs l hl K

/-- `omToTrig` keeps jointly smooth coefficients. -/
theorem piece_jointSmooth_auxOT {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))) :
    (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((omToTrig P).g l sl)) (Icc B.tIn B.τ ×ˢ univ))) := by
  intro l sl
  fin_cases sl
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [omToTrig])
        (piece_jointSmooth_auxJ_neg (h l 1))
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [omToTrig]) (h l 0)

/-- `trigToOm` keeps jointly smooth coefficients. -/
theorem piece_jointSmooth_auxTO {Q : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Q).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))) :
    (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((trigToOm Q).g l sl)) (Icc B.tIn B.τ ×ˢ univ))) := by
  intro l sl
  fin_cases sl
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [trigToOm]) (h l 1)
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [trigToOm])
        (piece_jointSmooth_auxJ_neg (h l 0))

/-- `presGradCoeff i` keeps jointly smooth coefficients. -/
theorem piece_jointSmooth_auxPGC (hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ)) {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))) (i : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry ((presGradCoeff i P).g l sl))
      (Icc B.tIn B.τ ×ˢ univ))) :=
  fun l sl ↦ piece_jointSmooth_auxJ_pderiv hAU i (h l sl)

/-- `presGrad R.X N i` keeps jointly smooth coefficients. -/
theorem piece_jointSmooth_auxPG (R : RecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ)
    {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))) (i : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry ((presGrad R.X N i P).g l sl))
      (Icc B.tIn B.τ ×ˢ univ))) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  have hX := piece_jointSmooth_auxX R hwf
  intro l sl
  have hc := piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ)))
      (piece_jointSmooth_auxJ_pderiv hAU i hX)
  fin_cases sl
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [presGrad]; rfl)
      (piece_jointSmooth_auxJ_sub (piece_jointSmooth_auxJ_pderiv hAU i (h l 0))
        (piece_jointSmooth_auxJ_mul (h l 1) hc))
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [presGrad]; rfl)
      (piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_pderiv hAU i (h l 1))
        (piece_jointSmooth_auxJ_mul (h l 0) hc))

/-- The local velocity `uMpres` of a jointly smooth presentation supported in the ball where the
phase gradient does not vanish is jointly smooth. -/
theorem piece_jointSmooth_auxUMp (R : RecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ) (hN : N ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    (K : ℕ) {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P).g l sl)) (Icc B.tIn B.τ ×ˢ univ))))
    (hs : (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) r, (P).g l sl t x = 0)) (m : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry ((uMpres K R.X N P m).g l sl))
      (Icc B.tIn B.τ ×ˢ univ))) := by
  intro l sl
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ piece_smooth_auxUM0 K R.X N P m sl t)
        (piece_jointSmooth_auxJ_zero2 _)
  · have hW0 := (piece_jointSmooth_auxPar R hwf N hN hr hpos (h l 0)
        (fun t ht x hx ↦ hs t ht l 0 x hx) l hl K).2
    have hW1 :=
      (piece_jointSmooth_auxPar R hwf N hN hr hpos (h l 1)
          (fun t ht x hx ↦ hs t ht l 1 x hx) l hl K).2
    fin_cases m <;> fin_cases sl
    · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by
      funext x; simp [uMpres, uMpacket, requad, Fin.sum_univ_two])
        (piece_jointSmooth_auxJ_add (hW0 1).2 (hW1 1).1)
    · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by
      funext x; simp [uMpres, uMpacket, requad, Fin.sum_univ_two])
        (piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_neg (hW0 1).1) (hW1 1).2)
    · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by
      funext x; simp [uMpres, uMpacket, requad, Fin.sum_univ_two]; try ring)
        (piece_jointSmooth_auxJ_sub (piece_jointSmooth_auxJ_neg (hW0 0).2) (hW1 0).1)
    · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by
      funext x; simp [uMpres, uMpacket, requad, Fin.sum_univ_two]; try ring)
        (piece_jointSmooth_auxJ_sub (hW0 0).1 (hW1 0).2)

/-- When the wave vector stays away from zero, the frozen velocity `uFrPres` keeps jointly smooth
coefficients. -/
private theorem piece_jointSmooth_auxUFr (R : RecipeKin κ M B) (hwf : B.WellFormed)
    (N : ℝ) (hN : N ≠ 0)
    (hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖)
    {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))) (m : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry ((uFrPres (R.xi N) P m).g l sl))
      (Icc B.tIn B.τ ×ˢ univ))) := by
  have hperp : ContDiff ℝ ∞ (perp : R2 → R2) := by
    unfold perp
    exact ((((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff (n := ∞)).neg.smul
        contDiff_const)).add
      ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff (n := ∞))).smul contDiff_const)
  have hxi := (piece_jointSmooth_auxxiN R hwf).2
  intro l sl
  have hc : ContDiffOn ℝ ∞ (fun t ↦ perp ((l : ℝ) • R.xi N t) m / ‖(l : ℝ) • R.xi N t‖ ^ 2)
      (Icc B.tIn B.τ) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · refine (contDiffOn_const (c := (0 : ℝ))).congr fun t _ ↦ ?_
      simp
    · have hv : ContDiffOn ℝ ∞ (fun t ↦ (l : ℝ) • R.xi N t) (Icc B.tIn B.τ) := by
        unfold RecipeKin.xi
        exact (hxi.const_smul N).const_smul (l : ℝ)
      refine ((((EuclideanSpace.proj m).contDiff.comp hperp).comp_contDiffOn hv)).div
        (hv.norm_sq ℝ) fun t ht ↦ ?_
      have h1 : 0 < ‖R.xiN t‖ := lt_of_lt_of_le (by positivity) (hξ t ht)
      have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
      unfold RecipeKin.xi
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0]
      exact pow_ne_zero _ (mul_ne_zero hl0.ne' (mul_ne_zero (abs_ne_zero.mpr hN) h1.ne'))
  have hk := piece_jointSmooth_auxJ_smul hc (h l sl)
  refine piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) hk
  funext x
  change (∑ q : Fin 2, requad q (P.g l q t x * perp ((l : ℝ) • R.xi N t) m /
      ‖(l : ℝ) • R.xi N t‖ ^ 2) 0 sl) =
    perp ((l : ℝ) • R.xi N t) m / ‖(l : ℝ) • R.xi N t‖ ^ 2 * P.g l sl t x
  rw [Fin.sum_univ_two]
  fin_cases sl <;> simp only [requad, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, one_ne_zero] <;> ring

/-- The curvature torque `FtOm_torqueCurv` keeps jointly smooth coefficients. -/
private theorem piece_jointSmooth_auxTqC (R : RecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ)
    {Z : ℕ → Pres2} {j : ℕ}
    (h : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry (((Z j).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))) :
    (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.FtOm_torqueCurv R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  have hX := piece_jointSmooth_auxX R hwf
  have hp0 : ContDiffOn ℝ ∞ (fun t ↦ iteratedPartialDeriv [0] (fun x ↦ R.X t x) 0)
      (Icc B.tIn B.τ) :=
    (Kit.iterPartial_slice_contDiffOn (fun t x ↦ R.X t x) B.tIn B.τ hX [0]).1.comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ mk_mem_prod ht (mem_univ (0 : R2)))
  have hpe : ∀ t, iteratedPartialDeriv [0] (fun x ↦ R.X t x) 0 = pd 0 (R.X t) 0 := fun t ↦ rfl
  have hpe2 : ∀ t x, ∂[0] (fun x ↦ R.X t x) x = pd 0 (R.X t) x := fun t x ↦ rfl
  have hfac := fun l : ℕ ↦
    piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ)))
      (piece_jointSmooth_auxJ_sub (piece_jointSmooth_auxJ_pderiv hAU 0 hX)
        (piece_jointSmooth_auxJ_const hp0))
  intro l sl
  fin_cases sl
  · refine piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
      (piece_jointSmooth_auxJ_smul (contDiffOn_const (c := κ))
        (piece_jointSmooth_auxJ_mul (h l 1) (hfac l)))
    beta_reduce
    funext x
    change (∑ q : Fin 2, requad q 0
      (-(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) 0) = _
    rw [Fin.sum_univ_two, hpe t, hpe2 t x]
    simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  · refine piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
      (piece_jointSmooth_auxJ_neg
        (piece_jointSmooth_auxJ_smul (contDiffOn_const (c := κ))
          (piece_jointSmooth_auxJ_mul (h l 0) (hfac l))))
    beta_reduce
    funext x
    change (∑ q : Fin 2, requad q 0
      (-(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) 1) = _
    rw [Fin.sum_univ_two, hpe t, hpe2 t x]
    simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring

/-- The envelope torque `FtOm_torqueEnv` keeps jointly smooth coefficients. -/
theorem piece_jointSmooth_auxTqE (R : RecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ)
    {Z : ℕ → Pres2} {j : ℕ}
    (h : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry (((Z j).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))) :
    (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.FtOm_torqueEnv R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  intro l sl
  fin_cases sl
  · refine piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
      (piece_jointSmooth_auxJ_neg
        (piece_jointSmooth_auxJ_smul (contDiffOn_const (c := κ))
          (piece_jointSmooth_auxJ_pderiv hAU 0 (h l 0))))
    funext x
    change (∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) x)) 0 0) =
        -(κ * pd 0 ((Z j).th.g l 0 t) x)
    rw [Fin.sum_univ_two]
    simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  · refine piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_)
      (piece_jointSmooth_auxJ_neg
        (piece_jointSmooth_auxJ_smul (contDiffOn_const (c := κ))
          (piece_jointSmooth_auxJ_pderiv hAU 0 (h l 1))))
    funext x
    change (∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) x)) 0 1) =
        -(κ * pd 0 ((Z j).th.g l 1 t) x)
    rw [Fin.sum_univ_two]
    simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring

/-- The forcing pieces stay jointly smooth when both quadratic terms pass through a map that
preserves joint smoothness. -/
theorem piece_jointSmooth_of_quad_map (R : RecipeKin κ M B) (N : ℝ) (hN : N ≠ 0)
    (hwf : B.WellFormed)
    {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    (hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖)
    (F : Analysis.Pres → Analysis.Pres)
    (hF : ∀ P : Analysis.Pres, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (P.g l sl)) (Icc B.tIn B.τ ×ˢ univ)) →
      ∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((F P).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))
    {Z : ℕ → Pres2} (hZ : ∀ i,
      ((∀ (l : ℕ) (sl : Fin 2),
        ContDiffOn ℝ ∞ (Function.uncurry ((Z i).th.g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Z i).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ))))
    (hZs : ∀ i, (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
      ((Z i).th).g l sl t x = 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
        ((Z i).om).g l sl t x = 0)) (j : ℕ) :
    ((∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry
        (((⟨Analysis.Pres.add (Analysis.Pres.add
          (Analysis.Pres.add (F (Def46.FtTh_quad R N Z j)) (Def46.FtTh_taylor R N Z j))
          (Def46.FtTh_frozen R N Z j)) (Def46.FtTh_transport R N Z j),
      trigToOm
      (Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add (F (Def46.FtOm_quad R N Z j))
          (Def46.FtOm_taylor R N Z j))
          (Def46.FtOm_transport R N Z j)) (Def46.FtOm_torqueCurv R N Z j))
      (Def46.FtOm_torqueEnv R N Z j))⟩ : Pres2)).th.g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
        (Function.uncurry
          (((⟨Analysis.Pres.add (Analysis.Pres.add
            (Analysis.Pres.add (F (Def46.FtTh_quad R N Z j)) (Def46.FtTh_taylor R N Z j))
            (Def46.FtTh_frozen R N Z j)) (Def46.FtTh_transport R N Z j),
      trigToOm
      (Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add (F (Def46.FtOm_quad R N Z j))
          (Def46.FtOm_taylor R N Z j))
          (Def46.FtOm_transport R N Z j)) (Def46.FtOm_torqueCurv R N Z j))
      (Def46.FtOm_torqueEnv R N Z j))⟩ : Pres2)).om.g l sl)) (Icc B.tIn B.τ ×ˢ univ))) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  obtain ⟨-, -, -, hPMTh, hPMU, hPMOm, hG⟩ := piece_jointSmooth_auxBg hwf
  have hS :
      ∀ n,
      ((∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry (((Def46.sumTo Z n).th).g l sl))
          (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry (((Def46.sumTo Z n).om).g l sl))
        (Icc B.tIn B.τ ×ˢ univ)))) ∧
      ((∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
        ((Def46.sumTo Z n).th).g l sl t x = 0) ∧
        (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
          ((Def46.sumTo Z n).om).g l sl t x = 0)) := by
    intro n
    induction n with
    | zero =>
        exact ⟨⟨fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _, fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _⟩,
          fun t _ l sl x _ ↦ rfl, fun t _ l sl x _ ↦ rfl⟩
    | succ n ih =>
        refine ⟨⟨piece_jointSmooth_auxJ_P_add ih.1.1 (hZ (n + 1)).1,
            piece_jointSmooth_auxJ_P_add ih.1.2 (hZ (n + 1)).2⟩,
          fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · exact pres_add_eq_zero_off (fun l sl x hx ↦ ih.2.1 t ht l sl x hx) (fun l sl x hx ↦
              (hZs (n + 1)).1 t ht l sl x hx)
        · exact pres_add_eq_zero_off (fun l sl x hx ↦ ih.2.2 t ht l sl x hx) (fun l sl x hx ↦
              (hZs (n + 1)).2 t ht l sl x hx)
  have hUMj : ∀ m, (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((uMpres M R.X N (Z j).om m).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) := fun m ↦
    piece_jointSmooth_auxUMp R hwf N hN hr hpos M (hZ j).2 (hZs j).2 m
  have hUMs : ∀ m, (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((uMpres M R.X N (Def46.sumTo Z (j - 1)).om m).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) := fun m ↦
    piece_jointSmooth_auxUMp R hwf N hN hr hpos M (hS (j - 1)).1.2 (hS (j - 1)).2.2 m
  have ha1 :
      ∀ i : Fin 2,
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ pd i (B.PMTh M t) x - pd i (B.PMTh 1 t) x))
        (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦
    piece_jointSmooth_auxJ_sub (piece_jointSmooth_auxJ_pderiv hAU i (hPMTh M))
      (piece_jointSmooth_auxJ_pderiv hAU i (hPMTh 1))
  have ha2 :
      ∀ i : Fin 2, (ContDiffOn ℝ ∞ (Function.uncurry (fun t (_ : R2) ↦ B.G t i))
        (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦ piece_jointSmooth_auxJ_const (hG i)
  have ha3 :
      ∀ i : Fin 2, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMU M t x i - B.PMU 1 t x i))
        (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦
    piece_jointSmooth_auxJ_sub (hPMU M i) (hPMU 1 i)
  have ha4 : ∀ i : Fin 2, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ pd i (B.PMOm M t) x))
      (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦ piece_jointSmooth_auxJ_pderiv hAU i (hPMOm M)
  have hq : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.quadTh R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) :=
    piece_jointSmooth_auxJ_P_add (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMj m) (fun m ↦
      piece_jointSmooth_auxPG R hwf N (hS j).1.1 m))
      (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMs m) (fun m ↦
        piece_jointSmooth_auxPG R hwf N (hZ j).1 m))
  have hT1 := hF _ (piece_jointSmooth_auxJ_P_Ppos hq)
  have hT2 : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.FtTh_taylor R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) :=
    piece_jointSmooth_auxJ_P_add (piece_jointSmooth_auxJ_P_smulFun (ha1 0) (hUMj 0))
      (piece_jointSmooth_auxJ_P_smulFun (ha1 1) (hUMj 1))
  have hT3 : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.FtTh_frozen R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) :=
    piece_jointSmooth_auxJ_P_add
      (piece_jointSmooth_auxJ_P_smulFun (ha2 0) (piece_jointSmooth_auxJ_P_add (hUMj 0)
        (piece_jointSmooth_auxJ_P_neg (piece_jointSmooth_auxUFr R hwf N hN hξ (hZ j).2 0))))
      (piece_jointSmooth_auxJ_P_smulFun (ha2 1) (piece_jointSmooth_auxJ_P_add (hUMj 1)
        (piece_jointSmooth_auxJ_P_neg (piece_jointSmooth_auxUFr R hwf N hN hξ (hZ j).2 1))))
  have hT4 : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.FtTh_transport R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) :=
    piece_jointSmooth_auxJ_P_add
      (piece_jointSmooth_auxJ_P_smulFun (ha3 0) (piece_jointSmooth_auxPGC hAU (hZ j).1 0))
      (piece_jointSmooth_auxJ_P_smulFun (ha3 1) (piece_jointSmooth_auxPGC hAU (hZ j).1 1))
  have hTh :=
    piece_jointSmooth_auxJ_P_add
      (piece_jointSmooth_auxJ_P_add (piece_jointSmooth_auxJ_P_add hT1 hT2) hT3) hT4
  have hqO : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.quadOm R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) :=
    piece_jointSmooth_auxJ_P_add
      (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMj m) (fun m ↦
        piece_jointSmooth_auxPG R hwf N (piece_jointSmooth_auxOT (hS j).1.2) m))
      (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMs m) (fun m ↦
        piece_jointSmooth_auxPG R hwf N (piece_jointSmooth_auxOT (hZ j).2) m))
  have hO1 := hF _ (piece_jointSmooth_auxJ_P_Ppos hqO)
  have hO2 : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.FtOm_taylor R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) :=
    piece_jointSmooth_auxJ_P_add (piece_jointSmooth_auxJ_P_smulFun (ha4 0) (hUMj 0))
      (piece_jointSmooth_auxJ_P_smulFun (ha4 1) (hUMj 1))
  have hO3 : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.FtOm_transport R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) :=
    piece_jointSmooth_auxJ_P_add
      (piece_jointSmooth_auxJ_P_smulFun (ha3 0)
        (piece_jointSmooth_auxPGC hAU (piece_jointSmooth_auxOT (hZ j).2) 0))
      (piece_jointSmooth_auxJ_P_smulFun (ha3 1)
        (piece_jointSmooth_auxPGC hAU (piece_jointSmooth_auxOT (hZ j).2) 1))
  have hO4 : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.FtOm_torqueCurv R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) := piece_jointSmooth_auxTqC R hwf N (hZ j).1
  have hO5 : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((Def46.FtOm_torqueEnv R N Z j).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) := piece_jointSmooth_auxTqE R hwf N (hZ j).1
  have hOm :=
    piece_jointSmooth_auxJ_P_add
      (piece_jointSmooth_auxJ_P_add
        (piece_jointSmooth_auxJ_P_add (piece_jointSmooth_auxJ_P_add hO1 hO2) hO3) hO4) hO5
  exact ⟨hTh, piece_jointSmooth_auxTO hOm⟩

/-- The error `Def46.Ft` passed on by piece `j` has jointly smooth coefficients when all pieces are
jointly smooth and supported in the ball where the phase gradient does not vanish. -/
private theorem piece_jointSmooth_auxFt (R : RecipeKin κ M B) (N : ℝ) (hN : N ≠ 0)
    (hwf : B.WellFormed)
    {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    (hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖)
    {Z : ℕ → Pres2} (hZ : ∀ i,
      (∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry (((Z i).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry (((Z i).om).g l sl)) (Icc B.tIn B.τ ×ˢ univ))))
    (hZs : ∀ i, (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
      ((Z i).th).g l sl t x = 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
        ((Z i).om).g l sl t x = 0)) (j : ℕ) :
    (∀ (l : ℕ) (sl : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry (((Def46.Ft R N Z j).th).g l sl))
      (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry (((Def46.Ft R N Z j).om).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) :=
  piece_jointSmooth_of_quad_map R N hN hwf hr hpos hξ id (fun _ hP ↦ hP) hZ hZs j

/-- Above a threshold, for every `j ≥ 1` the coefficients of piece `j` and of the error `Ftilde j`
are jointly smooth in time and space on the stage. -/
theorem piece_jointSmooth (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).th.g l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).om.g l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Ftilde Pr p R Nprev j).th.g l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Ftilde Pr p R Nprev j).om.g l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) := by
  obtain ⟨Nthr, hM⟩ := piece_smooth_auxMain Pr β Cg
  refine ⟨Nthr, fun p hpβ hpN κ B R K Nprev hG hH ↦ ?_⟩
  obtain ⟨hr, hpos, hξ, hFs, -⟩ := hM p hpβ hpN R K Nprev hG hH
  have hwf := hH.wf
  have hN : p.N ≠ 0 := (lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge).ne'
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  obtain ⟨hΦc, hRc⟩ := piece_jointSmooth_auxProps R hwf hG.Aflat.1 hξ
  have hseed : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry (((seedMode Pr p).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry (((seedMode Pr p).om).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
      (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
    constructor
    · intro l sl
      by_cases hc : l = 1 ∧ sl = 0
      · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [seedMode, hc])
            (piece_jointSmooth_auxJ_xonly hf)
      · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [seedMode, hc])
            (piece_jointSmooth_auxJ_zero2 _)
    · intro _ _
      exact piece_jointSmooth_auxJ_zero2 _
  have hramp : ContDiffOn ℝ ∞ (ramp Pr B Nprev) (Icc B.tIn B.τ) :=
    (Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
  have hmain : ∀ l sl, (ContDiffOn ℝ ∞ (Function.uncurry ((mainPiece Pr p R Nprev).th.g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
      (ContDiffOn ℝ ∞ (Function.uncurry ((mainPiece Pr p R Nprev).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ)) := by
    intro l sl
    obtain ⟨h1, h2⟩ := piece_jointSmooth_auxSol R p.N hΦc hRc hseed.1 hseed.2 l sl
    have h1' := piece_jointSmooth_auxJ_param (g := fun (pp : ℝ × ℝ) x ↦
        (solOp R p.N pp.2 (seedMode Pr p)).th.g l sl pp.1 x)
      ((contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ ∞
        (fun t : ℝ ↦ (t, B.tIn)) (Icc B.tIn B.τ)))
      (fun t ht ↦ mk_mem_prod ht htIn) h1
    have h2' := piece_jointSmooth_auxJ_param (g := fun (pp : ℝ × ℝ) x ↦
        (solOp R p.N pp.2 (seedMode Pr p)).om.g l sl pp.1 x)
      ((contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ ∞
        (fun t : ℝ ↦ (t, B.tIn)) (Icc B.tIn B.τ)))
      (fun t ht ↦ mk_mem_prod ht htIn) h2
    exact ⟨piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (piece_jointSmooth_auxJ_smul hramp h1'),
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (piece_jointSmooth_auxJ_smul hramp h2')⟩
  have hFam : ∀ (j i : ℕ) (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((pieceFam Pr p R Nprev j i).th.g l sl))
        (Icc B.tIn B.τ ×ˢ univ)) ∧
        (ContDiffOn ℝ ∞ (Function.uncurry ((pieceFam Pr p R Nprev j i).om.g l sl))
          (Icc B.tIn B.τ ×ˢ univ)) := by
    intro j
    induction j with
    | zero => intro i l sl; exact ⟨piece_jointSmooth_auxJ_zero2 _, piece_jointSmooth_auxJ_zero2 _⟩
    | succ j ih =>
        intro i l sl
        by_cases h1 : i ≤ j
        · have e : pieceFam Pr p R Nprev (j + 1) i =
              pieceFam Pr p R Nprev j i := by simp [pieceFam, h1]
          rw [e]; exact ih i l sl
        · by_cases h2 : i = j + 1
          · by_cases h3 : j = 0
            · have e : pieceFam Pr p R Nprev (j + 1) i =
                  mainPiece Pr p R Nprev := by simp [pieceFam, h2, h3]
              rw [e]; exact hmain l sl
            · have e : pieceFam Pr p R Nprev (j + 1) i =
                  Def46.nextPiece R p.N (pieceFam Pr p R Nprev j) j := by simp [pieceFam, h2, h3]
              rw [e]
              have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
                  (ContDiffOn ℝ ∞ (Function.uncurry (((pieceFam Pr p R Nprev j i).th).g l sl))
                    (Icc B.tIn B.τ ×ˢ univ))) ∧
                  (∀ (l : ℕ) (sl : Fin 2),
                    (ContDiffOn ℝ ∞ (Function.uncurry (((pieceFam Pr p R Nprev j i).om).g l sl))
                      (Icc B.tIn B.τ ×ˢ univ))) :=
                fun i ↦ ⟨fun l sl ↦ (ih i l sl).1, fun l sl ↦ (ih i l sl).2⟩
              have hF := piece_jointSmooth_auxFt R p.N hN hwf hr hpos hξ hZ (hFs j) j
              exact piece_jointSmooth_auxDuh R p.N hwf hΦc hRc
                (piece_jointSmooth_auxJ_P_neg hF.1) (piece_jointSmooth_auxJ_P_neg hF.2) l sl
          · have e : pieceFam Pr p R Nprev (j + 1) i = Pres2.zero := by simp [pieceFam, h1, h2]
            rw [e]; exact ⟨piece_jointSmooth_auxJ_zero2 _, piece_jointSmooth_auxJ_zero2 _⟩
  intro j _ l q
  have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry (((pieceFam Pr p R Nprev j i).th).g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry (((pieceFam Pr p R Nprev j i).om).g l sl))
          (Icc B.tIn B.τ ×ˢ univ))) :=
    fun i ↦ ⟨fun l sl ↦ (hFam j i l sl).1, fun l sl ↦ (hFam j i l sl).2⟩
  have hF := piece_jointSmooth_auxFt R p.N hN hwf hr hpos hξ hZ (hFs j) j
  exact ⟨(hFam j j l q).1, (hFam j j l q).2, hF.1 l q, hF.2 l q⟩

/-- A presentation with jointly smooth coefficients has jointly smooth realised temperature and
vorticity. -/
theorem Fgood_jointSmooth_auxReal (R : RecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ) {P : Pres2}
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P.th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P.om).g l sl)) (Icc B.tIn B.τ ×ˢ univ))) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Pres2.realTh R.X N P t x))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Pres2.realOm R.X N P t x))
      (Icc B.tIn B.τ ×ˢ univ)) := by
  have hX := piece_jointSmooth_auxX R hwf
  have hph : ∀ (l : ℕ) (q : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Pres2.phase R.X N l q t x))
        (Icc B.tIn B.τ ×ˢ univ)) := by
    intro l q
    have h :=
      piece_jointSmooth_auxJ_add
          (piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ))) hX)
      (piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ)
        (contDiffOn_const (c := Analysis.slotPhase q)))
    exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [Pres2.phase]) h
  have hsin : ∀ (l : ℕ) (q : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Real.sin (Pres2.phase R.X N l q t x)))
        (Icc B.tIn B.τ ×ˢ univ)) := by
    fun_prop
  have hcos : ∀ (l : ℕ) (q : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Real.cos (Pres2.phase R.X N l q t x)))
        (Icc B.tIn B.τ ×ˢ univ)) := by
    fun_prop
  constructor
  · have h := piece_jointSmooth_auxJ_sum (Finset.range (P.th.L + 1)) (fun l _ ↦
      piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦
        piece_jointSmooth_auxJ_mul (hth l q) (hsin l q)))
    exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [Pres2.realTh]) h
  · have h := piece_jointSmooth_auxJ_sum (Finset.range (P.om.L + 1)) (fun l _ ↦
      piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦
        piece_jointSmooth_auxJ_mul (hom l q) (hcos l q)))
    exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [Pres2.realOm]) h

/-- The realised temperature and vorticity vanish off any set off which all coefficients vanish. -/
theorem Fgood_jointSmooth_auxRealSupp (X : ℝ → R2 → ℝ) (N : ℝ) {P : Pres2} {t : ℝ} {K : Set R2}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((P.th).g l sl) t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((P.om).g l sl) t x = 0)) :
    (∀ x ∉ K, Pres2.realTh X N P t x = 0) ∧ (∀ x ∉ K, Pres2.realOm X N P t x = 0) := by
  constructor
  · intro x hx
    unfold Pres2.realTh
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by rw [h.1 l q x hx, zero_mul]
  · intro x hx
    unfold Pres2.realOm
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by rw [h.2 l q x hx, zero_mul]

/-- Advection of a jointly smooth function by a jointly smooth field is jointly smooth. -/
theorem Fgood_jointSmooth_auxAdvect (hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ)) {u : ℝ → R2 → R2}
    {g : ℝ → R2 → ℝ}
    (hu : ∀ i : Fin 2,
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ u t x i)) (Icc B.tIn B.τ ×ˢ univ)))
    (hg : (ContDiffOn ℝ ∞ (Function.uncurry (g)) (Icc B.tIn B.τ ×ˢ univ))) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ advect (u t) (g t) x))
      (Icc B.tIn B.τ ×ˢ univ)) := by
  have h :=
    piece_jointSmooth_auxJ_add
        (piece_jointSmooth_auxJ_mul (hu 0) (piece_jointSmooth_auxJ_pderiv hAU 0 hg))
    (piece_jointSmooth_auxJ_mul (hu 1) (piece_jointSmooth_auxJ_pderiv hAU 1 hg))
  exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) h

/-- The exact Biot–Savart velocity of a jointly smooth presentation supported in a fixed ball is
jointly smooth. -/
theorem Fgood_jointSmooth_auxUEx (R : RecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ)
    {r : ℝ} {P : Pres2}
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P.th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P.om).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))
    (hs : (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
      (P.th).g l sl t x = 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
        (P.om).g l sl t x = 0)) :
    ∀ i : Fin 2, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.uEx R N P t x i))
      (Icc B.tIn B.τ ×ˢ univ)) := by
  have hζ := (Fgood_jointSmooth_auxReal R hwf N hth hom).2
  have hsupp : ∀ t ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) r →
      Pres2.realOm R.X N P t x = 0 :=
    fun t ht x hx ↦ (Fgood_jointSmooth_auxRealSupp R.X N ⟨hs.1 t ht, hs.2 t ht⟩).2 x hx
  intro i
  have h :=
    (Kit.biotSavart_contDiffOn_Icc B.tIn B.τ hwf.tIn_lt (fun t x ↦
        Pres2.realOm R.X N P t x) r hζ hsupp).2.2 i
  simp only [piece_jointSmooth_auxJ_unc]
  exact h

/-- On harmonic 0 the local velocity `uK` vanishes. -/
private theorem Fgood_jointSmooth_auxUK0 (X : ℝ → R2 → ℝ) (N ϑ : ℝ) (g : R2 → ℝ) (K : ℕ)
    (t : ℝ) (x : R2) :
    uK N (fun y ↦ ((0 : ℕ) : ℝ) * X t y) ϑ g K x = 0 := by
  have hφ : (fun y : R2 ↦ ((0 : ℕ) : ℝ) * X t y) = fun _ ↦ (0 : ℝ) := by funext y; simp
  have hgs : ∀ y : R2, gradSq (fun _ : R2 ↦ (0 : ℝ)) y = 0 := fun y ↦ by simp [gradSq, pd]
  have hA : ∀ k : ℕ, parA N (fun _ : R2 ↦ (0 : ℝ)) g k = fun _ ↦ 0 := by
    intro k
    induction k with
    | zero => funext y; simp [parA, hgs y]
    | succ k ih => funext y; simp [parA, ih, hgs y]
  have hAK : parAK N (fun _ : R2 ↦ (0 : ℝ)) g K = fun _ ↦ 0 := by
    funext y; unfold parAK; exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k]
  have hψ : psiK N (fun _ : R2 ↦ (0 : ℝ)) ϑ g K = fun _ ↦ 0 := by
    funext y; unfold psiK; rw [hAK]; simp
  rw [hφ]
  unfold uK
  rw [hψ]
  ext i
  fin_cases i <;> simp [perpGrad, pd, e]

/-- The approximate stream function `psiK` of a jointly smooth envelope of harmonic `l ≥ 1` is
jointly smooth. -/
private theorem Fgood_jointSmooth_auxPsiK (R : RecipeKin κ M B) (hwf : B.WellFormed)
    (N : ℝ) (hN : N ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    {g : ℝ → R2 → ℝ} (hg : (ContDiffOn ℝ ∞ (Function.uncurry (g)) (Icc B.tIn B.τ ×ˢ univ)))
    (hgs : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r, g t x = 0)
    (l : ℕ) (hl : 1 ≤ l) (K : ℕ) (ϑ : ℝ) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ psiK N (fun y ↦ (l : ℝ) * R.X t y) ϑ (g t) K x))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
    ∀ i : Fin 2,
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ uK N (fun y ↦ (l : ℝ) * R.X t y) ϑ (g t) K x i))
        (Icc B.tIn B.τ ×ˢ univ)) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  have hX := piece_jointSmooth_auxX R hwf
  have main := (piece_jointSmooth_auxPar R hwf N hN hr hpos hg hgs l hl K).1
  have hAre :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        (parAK N (fun y ↦ (l : ℝ) * R.X t y) (g t) K x).re)) (Icc B.tIn B.τ ×ˢ univ)) := by
    have h := piece_jointSmooth_auxJ_sum (Finset.range (K + 1)) (fun k _ ↦ (main k).1)
    refine piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) h
    funext x; simp [parAK, Complex.re_sum]
  have hAim :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        (parAK N (fun y ↦ (l : ℝ) * R.X t y) (g t) K x).im)) (Icc B.tIn B.τ ×ˢ univ)) := by
    have h := piece_jointSmooth_auxJ_sum (Finset.range (K + 1)) (fun k _ ↦ (main k).2.1)
    refine piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) h
    funext x; simp [parAK, Complex.im_sum]
  have hθ :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ N * ((l : ℝ) * R.X t x) + ϑ))
        (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N))
      (piece_jointSmooth_auxJ_smul (contDiffOn_const (c := (l : ℝ))) hX))
      (piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ) (contDiffOn_const (c := ϑ)))
  have hc : (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Real.cos (N * ((l : ℝ) * R.X t x) + ϑ)))
      (Icc B.tIn B.τ ×ˢ univ)) := by
    fun_prop
  have hs' : (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Real.sin (N * ((l : ℝ) * R.X t x) + ϑ)))
      (Icc B.tIn B.τ ×ˢ univ)) := by
    fun_prop
  have hψ :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ psiK N (fun y ↦ (l : ℝ) * R.X t y) ϑ (g t) K x))
        (Icc B.tIn B.τ ×ˢ univ)) := by
    have h := piece_jointSmooth_auxJ_sub (piece_jointSmooth_auxJ_mul hAre hc)
        (piece_jointSmooth_auxJ_mul hAim hs')
    refine piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) h
    funext x
    simp only [psiK, Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.mul_im,
        Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add,
        Real.exp_zero, mul_zero]
  refine ⟨hψ, fun i ↦ ?_⟩
  fin_cases i
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [uK, perpGrad, e, pd]; rfl)
      (piece_jointSmooth_auxJ_neg (piece_jointSmooth_auxJ_pderiv hAU 1 hψ))
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [uK, perpGrad, e, pd]; rfl)
      (piece_jointSmooth_auxJ_pderiv hAU 0 hψ)

/-- The local velocity `uMfun` of a jointly smooth presentation supported in the ball where the
phase gradient does not vanish is jointly smooth. -/
theorem Fgood_jointSmooth_auxUMf (R : RecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ) (hN : N ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    {P : Analysis.Pres} (h : ∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))
    (hs : ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) r, (P).g l sl t x = 0) :
    ∀ i : Fin 2, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ uMfun M R.X N P t x i))
      (Icc B.tIn B.τ ×ˢ univ)) := by
  intro i
  have hterm : ∀ (l : ℕ) (q : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
      uK N (fun y ↦ (l : ℝ) * R.X t y) (Analysis.slotPhase q) (P.g l q t) M x i)) (Icc B.tIn
        B.τ ×ˢ univ)) := by
    intro l q
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · refine piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) (piece_jointSmooth_auxJ_zero2 _)
      funext x
      rw [Fgood_jointSmooth_auxUK0]
      rfl
    · exact (Fgood_jointSmooth_auxPsiK R hwf N hN hr hpos (h l q)
          (fun t ht x hx ↦ hs t ht l q x hx) l hl M
        (Analysis.slotPhase q)).2 i
  have hsum := piece_jointSmooth_auxJ_sum (Finset.range (P.L + 1)) (fun l _ ↦
    piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦ hterm l q))
  refine piece_jointSmooth_auxJ_congr (fun t _ ↦ ?_) hsum
  funext x
  simp only [uMfun, WithLp.ofLp_sum, Finset.sum_apply]

/-- `sin` and `cos` of the phase of every harmonic and slot are jointly smooth. -/
theorem Fgood_jointSmooth_auxTrig (R : RecipeKin κ M B) (hwf : B.WellFormed) (N : ℝ)
    (l : ℕ) (q : Fin 2) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Real.sin (Pres2.phase R.X N l q t x)))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Real.cos (Pres2.phase R.X N l q t x)))
      (Icc B.tIn B.τ ×ˢ univ)) := by
  have hX := piece_jointSmooth_auxX R hwf
  have hph :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Pres2.phase R.X N l q t x))
        (Icc B.tIn B.τ ×ˢ univ)) := by
    have h :=
      piece_jointSmooth_auxJ_add
          (piece_jointSmooth_auxJ_smul (contDiffOn_const (c := N * (l : ℝ))) hX)
      (piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ)
        (contDiffOn_const (c := Analysis.slotPhase q)))
    exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [Pres2.phase]) h
  constructor
  · have := Real.contDiff_sin.comp_contDiffOn hph
    simp only [piece_jointSmooth_auxJ_unc] at this ⊢
    exact this
  · have := Real.contDiff_cos.comp_contDiffOn hph
    simp only [piece_jointSmooth_auxJ_unc] at this ⊢
    exact this

/-- The truncation remainder `R.RX` of the phase is jointly smooth on the stage. -/
theorem Fgood_jointSmooth_auxRX (R : RecipeKin κ M B) (hwf : B.WellFormed) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ R.RX t x)) (Icc B.tIn B.τ ×ˢ univ)) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  obtain ⟨-, -, -, -, hPMU, -, -⟩ := piece_jointSmooth_auxBg hwf
  have hX := piece_jointSmooth_auxX R hwf
  have hA := Fgood_jointSmooth_auxAdvect hAU (hPMU M) hX
  have h := piece_jointSmooth_auxJ_sub hA (piece_jointSmooth_auxJ_taylor hA M)
  exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) h

/-- The coefficients of the insertion force are jointly smooth on the stage. -/
private theorem Fgood_jointSmooth_auxIns (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B)
    (Nprev : ℝ) (hwf : B.WellFormed)
    (hA : 1 ≤ B.Aflat) (hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖) :
    (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((((insertionForce Pr p R Nprev).th).g l sl)))
        (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((((insertionForce Pr p R Nprev).om).g l sl)))
        (Icc B.tIn B.τ ×ˢ univ))) := by
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  obtain ⟨hΦc, hRc⟩ := piece_jointSmooth_auxProps R hwf hA hξ
  have hseed : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((((seedMode Pr p).th).g l sl))) (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry ((((seedMode Pr p).om).g l sl)))
        (Icc B.tIn B.τ ×ˢ univ))) := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
      (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
    constructor
    · intro l sl
      by_cases hc : l = 1 ∧ sl = 0
      · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [seedMode, hc])
            (piece_jointSmooth_auxJ_xonly hf)
      · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [seedMode, hc])
            (piece_jointSmooth_auxJ_zero2 _)
    · intro _ _
      exact piece_jointSmooth_auxJ_zero2 _
  have hwd : ContDiff ℝ ∞ (deriv Pr.wb) := (contDiff_infty_iff_deriv.mp Pr.hw.smooth).2
  have hramp : ContDiffOn ℝ ∞ (rampDeriv Pr B Nprev) (Icc B.tIn B.τ) :=
    (contDiff_const.mul (hwd.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).contDiffOn
  have hmain : ∀ l sl, (ContDiffOn ℝ ∞ (Function.uncurry ((insertionForce Pr p R Nprev).th.g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
      (ContDiffOn ℝ ∞ (Function.uncurry ((insertionForce Pr p R Nprev).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ)) := by
    intro l sl
    obtain ⟨h1, h2⟩ := piece_jointSmooth_auxSol R p.N hΦc hRc hseed.1 hseed.2 l sl
    have h1' := piece_jointSmooth_auxJ_param (g := fun (pp : ℝ × ℝ) x ↦
        (solOp R p.N pp.2 (seedMode Pr p)).th.g l sl pp.1 x)
      ((contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ ∞
        (fun t : ℝ ↦ (t, B.tIn)) (Icc B.tIn B.τ)))
      (fun t ht ↦ mk_mem_prod ht htIn) h1
    have h2' := piece_jointSmooth_auxJ_param (g := fun (pp : ℝ × ℝ) x ↦
        (solOp R p.N pp.2 (seedMode Pr p)).om.g l sl pp.1 x)
      ((contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ ∞
        (fun t : ℝ ↦ (t, B.tIn)) (Icc B.tIn B.τ)))
      (fun t ht ↦ mk_mem_prod ht htIn) h2
    exact ⟨piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (piece_jointSmooth_auxJ_smul hramp h1'),
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (piece_jointSmooth_auxJ_smul hramp h2')⟩
  exact ⟨fun l sl ↦ (hmain l sl).1, fun l sl ↦ (hmain l sl).2⟩

/-- Above a threshold, with `PotentialTheoryR2`, the good temperature and vorticity forces of every
piece `j` are jointly smooth in time and space on the stage. -/
theorem Fgood_jointSmooth (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → PotentialTheoryR2 →
      ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ FgoodTh Pr p R Nprev j z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ FgoodOm Pr p R Nprev j z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) := by
  obtain ⟨N₁, hM⟩ := piece_smooth_auxMain Pr β Cg
  obtain ⟨N₂, hJ⟩ := piece_jointSmooth Pr β Cg
  refine ⟨max N₁ N₂, fun p hpβ hpN κ B R K Nprev hG hH _ ↦ ?_⟩
  obtain ⟨hr, hpos, hξ, hFs, -⟩ := hM p hpβ (le_trans (le_max_left _ _) hpN) R K Nprev hG hH
  have hJ' := hJ p hpβ (le_trans (le_max_right _ _) hpN) R K Nprev hG hH
  have hwf := hH.wf
  have hN : p.N ≠ 0 := (lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge).ne'
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  obtain ⟨hTh, hU, hOm, hPMTh, hPMU, hPMOm, -⟩ := piece_jointSmooth_auxBg hwf
  have hRX := Fgood_jointSmooth_auxRX R hwf
  have hFam : ∀ (j i : ℕ), (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((((pieceFam Pr p R Nprev j i).th).g l sl)))
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry ((((pieceFam Pr p R Nprev j i).om).g l sl)))
          (Icc B.tIn B.τ ×ˢ univ))) := by
    intro j i
    by_cases hij : i ≤ j
    · rw [(pieceFam_stable Pr p R Nprev j i).1 hij]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact ⟨fun l sl ↦ piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
            (piece_jointSmooth_auxJ_zero2 _),
          fun l sl ↦ piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
            (piece_jointSmooth_auxJ_zero2 _)⟩
      · exact ⟨fun l sl ↦ (hJ' i hi l sl).1, fun l sl ↦ (hJ' i hi l sl).2.1⟩
    · rw [(pieceFam_stable Pr p R Nprev j i).2 (not_le.mp hij)]
      exact ⟨fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _, fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _⟩
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hI := Fgood_jointSmooth_auxIns Pr p R Nprev hwf hG.Aflat.1 hξ
    obtain ⟨h1, h2⟩ := Fgood_jointSmooth_auxReal R hwf p.N hI.1 hI.2
    exact ⟨piece_jointSmooth_auxJ_congr (G := fun t x ↦ FgoodTh Pr p R Nprev 0 t x)
        (fun t _ ↦ by funext x; simp only [FgoodTh, ite_true]) h1,
      piece_jointSmooth_auxJ_congr (G := fun t x ↦ FgoodOm Pr p R Nprev 0 t x)
        (fun t _ ↦ by funext x; simp only [FgoodOm, ite_true]) h2⟩
  · suffices h :
        (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
          Def46.FgTh R p.N (pieceFam Pr p R Nprev j) j t x)) (Icc B.tIn B.τ ×ˢ univ)) ∧
        (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
          Def46.FgOm R p.N (pieceFam Pr p R Nprev j) j t x)) (Icc B.tIn B.τ ×ˢ univ)) by
      exact ⟨piece_jointSmooth_auxJ_congr (G := fun t x ↦ FgoodTh Pr p R Nprev j t x)
          (fun t _ ↦ by funext x; simp only [FgoodTh, hj.ne', ite_false]) h.1,
        piece_jointSmooth_auxJ_congr (G := fun t x ↦ FgoodOm Pr p R Nprev j t x)
          (fun t _ ↦ by funext x; simp only [FgoodOm, hj.ne', ite_false]) h.2⟩
    have hZ := hFam j
    have hZs := hFs j
    generalize pieceFam Pr p R Nprev j = Z at hZ hZs ⊢
    have hS :
        ∀ n,
        ((∀ (l : ℕ) (sl : Fin 2),
          (ContDiffOn ℝ ∞ (Function.uncurry ((((Def46.sumTo Z n).th).g l sl)))
            (Icc B.tIn B.τ ×ˢ univ))) ∧
        (∀ (l : ℕ) (sl : Fin 2),
          (ContDiffOn ℝ ∞ (Function.uncurry ((((Def46.sumTo Z n).om).g l sl)))
            (Icc B.tIn B.τ ×ˢ univ)))) ∧
        ((∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
          ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
          ((Def46.sumTo Z n).th).g l sl t x = 0) ∧
          (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
            ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
            ((Def46.sumTo Z n).om).g l sl t x = 0)) := by
      intro n
      induction n with
      | zero =>
          exact ⟨⟨fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _, fun _ _ ↦
              piece_jointSmooth_auxJ_zero2 _⟩,
            fun t _ l sl x _ ↦ rfl, fun t _ l sl x _ ↦ rfl⟩
      | succ n ih =>
          refine ⟨⟨piece_jointSmooth_auxJ_P_add ih.1.1 (hZ (n + 1)).1,
              piece_jointSmooth_auxJ_P_add ih.1.2 (hZ (n + 1)).2⟩,
            fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · exact pres_add_eq_zero_off (fun l sl x hx ↦ ih.2.1 t ht l sl x hx) (fun l sl x hx ↦
                (hZs (n + 1)).1 t ht l sl x hx)
          · exact pres_add_eq_zero_off (fun l sl x hx ↦ ih.2.2 t ht l sl x hx) (fun l sl x hx ↦
                (hZs (n + 1)).2 t ht l sl x hx)
    have hUEj := Fgood_jointSmooth_auxUEx R hwf p.N (hZ j).1 (hZ j).2 (hZs j)
    have hUEs := Fgood_jointSmooth_auxUEx R hwf p.N (hS (j - 1)).1.1 (hS (j - 1)).1.2 (hS (j - 1)).2
    have hUMj := Fgood_jointSmooth_auxUMf R hwf p.N hN hr hpos (hZ j).2 (hZs j).2
    have hUMs := Fgood_jointSmooth_auxUMf R hwf p.N hN hr hpos (hS (j - 1)).1.2 (hS (j - 1)).2.2
    have hdj :
        ∀ i : Fin 2,
        (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
          (Def46.uEx R p.N (Z j) t x - Def46.uMf R p.N (Z j) t x) i)) (Icc B.tIn B.τ ×ˢ univ)) :=
      fun i ↦
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (piece_jointSmooth_auxJ_sub (hUEj i) (hUMj i))
    have hds :
        ∀ i : Fin 2,
        (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
          (Def46.uEx R p.N (Def46.sumTo Z (j - 1)) t x -
            Def46.uMf R p.N (Def46.sumTo Z (j - 1)) t x) i)) (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (piece_jointSmooth_auxJ_sub (hUEs i) (hUMs i))
    have hUd :
        ∀ i : Fin 2, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ (B.U t x - B.PMU p.M t x) i))
          (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (piece_jointSmooth_auxJ_sub (hU i) (hPMU p.M i))
    have hRj := Fgood_jointSmooth_auxReal R hwf p.N (hZ j).1 (hZ j).2
    have hRs := Fgood_jointSmooth_auxReal R hwf p.N (hS j).1.1 (hS j).1.2
    have hUMpj : ∀ m, (∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry (((uMpres p.M R.X p.N (Z j).om m).g l sl)))
          (Icc B.tIn B.τ ×ˢ univ))) := fun m ↦
      piece_jointSmooth_auxUMp R hwf p.N hN hr hpos p.M (hZ j).2 (hZs j).2 m
    have hUMps : ∀ m, (∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry
          (((uMpres p.M R.X p.N (Def46.sumTo Z (j - 1)).om m).g l sl))) (Icc B.tIn B.τ ×ˢ univ))) :=
      fun m ↦
      piece_jointSmooth_auxUMp R hwf p.N hN hr hpos p.M (hS (j - 1)).1.2 (hS (j - 1)).2.2 m
    have hq : (∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry (((Def46.quadTh R p.N Z j).g l sl)))
          (Icc B.tIn B.τ ×ˢ univ))) :=
      piece_jointSmooth_auxJ_P_add (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMpj m) (fun m ↦
        piece_jointSmooth_auxPG R hwf p.N (hS j).1.1 m))
        (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMps m) (fun m ↦
          piece_jointSmooth_auxPG R hwf p.N (hZ j).1 m))
    have hqO : (∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry (((Def46.quadOm R p.N Z j).g l sl)))
          (Icc B.tIn B.τ ×ˢ univ))) :=
      piece_jointSmooth_auxJ_P_add
        (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMpj m) (fun m ↦
          piece_jointSmooth_auxPG R hwf p.N (piece_jointSmooth_auxOT (hS j).1.2) m))
        (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMps m) (fun m ↦
          piece_jointSmooth_auxPG R hwf p.N (piece_jointSmooth_auxOT (hZ j).2) m))
    have t1 :
        (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgTh_quad R p.N Z j t x))
          (Icc B.tIn B.τ ×ˢ univ)) :=
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) (hq 0 1)
    have t2 : (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgTh_leakSelf R p.N Z j t x))
        (Icc B.tIn B.τ ×ˢ univ)) :=
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (Fgood_jointSmooth_auxAdvect hAU hdj hRs.1)
    have t3 : (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgTh_leakOlder R p.N Z j t x))
        (Icc B.tIn B.τ ×ˢ univ)) :=
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (Fgood_jointSmooth_auxAdvect hAU hds hRj.1)
    have t4 :
        (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgTh_brace R p.N Z j t x))
          (Icc B.tIn B.τ ×ˢ univ)) :=
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (piece_jointSmooth_auxJ_sub (Fgood_jointSmooth_auxAdvect hAU hUEj hTh)
          (Fgood_jointSmooth_auxAdvect hAU hUMj (hPMTh p.M)))
    have t5 : (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgTh_transport R p.N Z j t x))
        (Icc B.tIn B.τ ×ˢ univ)) :=
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (Fgood_jointSmooth_auxAdvect hAU hUd hRj.1)
    have t6 :
        (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgTh_RX R p.N Z j t x))
          (Icc B.tIn B.τ ×ˢ univ)) := by
      have h := piece_jointSmooth_auxJ_sum (Finset.range ((Z j).th.L + 1)) (fun l _ ↦
        piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦
          piece_jointSmooth_auxJ_mul (piece_jointSmooth_auxJ_mul ((hZ j).1 l q)
            (piece_jointSmooth_auxJ_mul
              (piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ)
                (contDiffOn_const (c := p.N * (l : ℝ)))) hRX))
            (Fgood_jointSmooth_auxTrig R hwf p.N l q).2))
      exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) h
    have hθ := piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_add
      (piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_add t1 t2) t3) t4) t5) t6
    have o1 :
        (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgOm_quad R p.N Z j t x))
          (Icc B.tIn B.τ ×ˢ univ)) :=
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) (hqO 0 1)
    have o2 : (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgOm_leakSelf R p.N Z j t x))
        (Icc B.tIn B.τ ×ˢ univ)) :=
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (Fgood_jointSmooth_auxAdvect hAU hdj hRs.2)
    have o3 : (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgOm_leakOlder R p.N Z j t x))
        (Icc B.tIn B.τ ×ˢ univ)) :=
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (Fgood_jointSmooth_auxAdvect hAU hds hRj.2)
    have o4 :
        (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgOm_brace R p.N Z j t x))
          (Icc B.tIn B.τ ×ˢ univ)) :=
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (piece_jointSmooth_auxJ_sub (Fgood_jointSmooth_auxAdvect hAU hUEj hOm)
          (Fgood_jointSmooth_auxAdvect hAU hUMj (hPMOm p.M)))
    have o5 : (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgOm_transport R p.N Z j t x))
        (Icc B.tIn B.τ ×ˢ univ)) :=
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
        (Fgood_jointSmooth_auxAdvect hAU hUd hRj.2)
    have o6 :
        (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46.FgOm_RX R p.N Z j t x))
          (Icc B.tIn B.τ ×ˢ univ)) := by
      have h :=
        piece_jointSmooth_auxJ_neg
            (piece_jointSmooth_auxJ_sum (Finset.range ((Z j).om.L + 1)) (fun l _ ↦
        piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦
          piece_jointSmooth_auxJ_mul (piece_jointSmooth_auxJ_mul ((hZ j).2 l q)
            (piece_jointSmooth_auxJ_mul
              (piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ)
                (contDiffOn_const (c := p.N * (l : ℝ)))) hRX))
            (Fgood_jointSmooth_auxTrig R hwf p.N l q).1)))
      exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) h
    have hω := piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_add
      (piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_add o1 o2) o3) o4) o5) o6
    exact ⟨piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) hθ,
      piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) hω⟩

/-- A finite sum of presentations whose `i`-th term has at most `2 ^ (i + 1)` harmonics has at most
`2 ^ n` harmonics. -/
theorem piece_bands_auxLsum {F : ℕ → Pres2}
    (hF : ∀ i, (F i).th.L ≤ 2 ^ (i + 1) ∧ (F i).om.L ≤ 2 ^ (i + 1)) :
    ∀ n, (Pres2.sum F n).th.L ≤ 2 ^ n ∧ (Pres2.sum F n).om.L ≤ 2 ^ n
  | 0 => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | n + 1 => by
      obtain ⟨h1, h2⟩ := piece_bands_auxLsum hF n
      have hp : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
      exact ⟨max_le (h1.trans hp) (hF n).1, max_le (h2.trans hp) (hF n).2⟩

/-- The frozen velocity `uFrPres` vanishes on harmonic 0. -/
theorem piece_bands_auxUFr0 (ξ : ℝ → R2) (P : Analysis.Pres) (m : Fin 2) :
    (∀ (q : Fin 2) (t : ℝ), (uFrPres ξ P m).g 0 q t = fun _ ↦ 0) := by
  intro q t
  funext x
  change (∑ s : Fin 2, requad s (P.g 0 s t x * perp (((0 : ℕ) : ℝ) • ξ t) m /
      ‖((0 : ℕ) : ℝ) • ξ t‖ ^ 2) 0 q) = 0
  simp only [Nat.cast_zero, zero_smul, norm_zero]
  rw [Fin.sum_univ_two]
  fin_cases q <;> simp [requad]

/-- Vanishing on harmonic 0 is kept by sums. -/
theorem piece_bands_auxAdd0 {P Q : Analysis.Pres}
    (hP : (∀ (q : Fin 2) (t : ℝ), (P).g 0 q t = fun _ ↦ 0))
    (hQ : (∀ (q : Fin 2) (t : ℝ), (Q).g 0 q t = fun _ ↦ 0)) :
    (∀ (q : Fin 2) (t : ℝ), (Analysis.Pres.add P Q).g 0 q t = fun _ ↦ 0) := by
  intro q t
  funext x
  change P.coef 0 q t x + Q.coef 0 q t x = 0
  unfold Analysis.Pres.coef
  rw [hP q t, hQ q t]
  simp

/-- Vanishing on harmonic 0 is kept by multiplication by a function. -/
theorem piece_bands_auxSmul0 (a : ℝ → R2 → ℝ) {P : Analysis.Pres}
    (hP : (∀ (q : Fin 2) (t : ℝ), (P).g 0 q t = fun _ ↦ 0)) :
    (∀ (q : Fin 2) (t : ℝ), (Analysis.Pres.smulFun a P).g 0 q t = fun _ ↦ 0) := by
  intro q t
  funext x
  change a t x * P.g 0 q t x = 0
  rw [hP q t]
  simp

/-- Vanishing on harmonic 0 is kept by negation. -/
theorem piece_bands_auxNeg0 {P : Analysis.Pres}
    (hP : (∀ (q : Fin 2) (t : ℝ), (P).g 0 q t = fun _ ↦ 0)) :
    (∀ (q : Fin 2) (t : ℝ), (Analysis.Pres.neg P).g 0 q t = fun _ ↦ 0) := by
  intro q t
  funext x
  change -P.g 0 q t x = 0
  rw [hP q t]
  simp

/-- `Ppos` vanishes on harmonic 0. -/
theorem piece_bands_auxPpos0 (P : Analysis.Pres) :
    (∀ (q : Fin 2) (t : ℝ), (Analysis.Pres.Ppos P).g 0 q t = fun _ ↦ 0) := by
  intro q t
  funext x
  change (if (0 : ℕ) = 0 then (0 : ℝ) else P.g 0 q t x) = 0
  simp

/-- Vanishing on harmonic 0 is kept by `presGradCoeff`. -/
theorem piece_bands_auxPGC0 (i : Fin 2) {P : Analysis.Pres}
    (hP : (∀ (q : Fin 2) (t : ℝ), (P).g 0 q t = fun _ ↦ 0)) :
    (∀ (q : Fin 2) (t : ℝ), (presGradCoeff i P).g 0 q t = fun _ ↦ 0) := by
  intro q t
  funext x
  change pd i (P.g 0 q t) x = 0
  rw [hP q t]
  simp [pd]

/-- Vanishing on harmonic 0 is kept by `omToTrig`. -/
theorem piece_bands_auxOT0 {P : Analysis.Pres}
    (hP : (∀ (q : Fin 2) (t : ℝ), (P).g 0 q t = fun _ ↦ 0)) :
    (∀ (q : Fin 2) (t : ℝ), (omToTrig P).g 0 q t = fun _ ↦ 0) := by
  intro q t
  funext x
  fin_cases q
  · change -P.g 0 1 t x = 0
    rw [hP 1 t]; simp
  · change P.g 0 0 t x = 0
    rw [hP 0 t]

/-- Vanishing on harmonic 0 is kept by `trigToOm`. -/
theorem piece_bands_auxTO0 {Q : Analysis.Pres}
    (hQ : (∀ (q : Fin 2) (t : ℝ), (Q).g 0 q t = fun _ ↦ 0)) :
    (∀ (q : Fin 2) (t : ℝ), (trigToOm Q).g 0 q t = fun _ ↦ 0) := by
  intro q t
  funext x
  fin_cases q
  · change Q.g 0 1 t x = 0
    rw [hQ 1 t]
  · change -Q.g 0 0 t x = 0
    rw [hQ 0 t]; simp

/-- If the pieces `i` have at most `2 ^ i` harmonics and none on harmonic 0, the error passed on by
piece `j` has at most `2 ^ (j + 1)` harmonics and none on harmonic 0. The quadratic terms double the
harmonics. -/
private theorem piece_bands_auxFt (R : RecipeKin κ M B) (N : ℝ) {Z : ℕ → Pres2}
    (hL : ∀ i, (Z i).th.L ≤ 2 ^ i ∧ (Z i).om.L ≤ 2 ^ i)
    (h0 : ∀ i, (∀ (q : Fin 2) (t : ℝ), ((Z i).th).g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), ((Z i).om).g 0 q t = fun _ ↦ 0)) (j : ℕ) :
    ((Def46.Ft R N Z j).th.L ≤ 2 ^ (j + 1) ∧ (Def46.Ft R N Z j).om.L ≤ 2 ^ (j + 1)) ∧
      ((∀ (q : Fin 2) (t : ℝ), ((Def46.Ft R N Z j).th).g 0 q t = fun _ ↦ 0) ∧
        (∀ (q : Fin 2) (t : ℝ), ((Def46.Ft R N Z j).om).g 0 q t = fun _ ↦ 0)) := by
  have hS : ∀ n, (Def46.sumTo Z n).th.L ≤ 2 ^ n ∧ (Def46.sumTo Z n).om.L ≤ 2 ^ n :=
    fun n ↦ piece_bands_auxLsum (F := fun i ↦ Z (i + 1)) (fun i ↦ hL (i + 1)) n
  have hjm : 2 ^ (j - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)
  have hq : (Def46.quadTh R N Z j).L ≤ 2 ^ (j + 1) := by
    change max (max ((Z j).om.L + (Def46.sumTo Z j).th.L) ((Z j).om.L + (Def46.sumTo Z j).th.L))
      (max ((Def46.sumTo Z (j - 1)).om.L + (Z j).th.L)
        ((Def46.sumTo Z (j - 1)).om.L + (Z j).th.L)) ≤ 2 ^ (j + 1)
    have := (hL j).1; have := (hL j).2; have := (hS j).1; have := (hS (j - 1)).2
    omega
  have hqO : (Def46.quadOm R N Z j).L ≤ 2 ^ (j + 1) := by
    change max (max ((Z j).om.L + (Def46.sumTo Z j).om.L) ((Z j).om.L + (Def46.sumTo Z j).om.L))
      (max ((Def46.sumTo Z (j - 1)).om.L + (Z j).om.L)
        ((Def46.sumTo Z (j - 1)).om.L + (Z j).om.L)) ≤ 2 ^ (j + 1)
    have := (hL j).2; have := (hS j).2; have := (hS (j - 1)).2
    omega
  have hTh : (Def46.FtTh R N Z j).L ≤ 2 ^ (j + 1) := by
    change max (max (max (Def46.quadTh R N Z j).L (max (Z j).om.L (Z j).om.L))
      (max (max (Z j).om.L (Z j).om.L) (max (Z j).om.L (Z j).om.L))) (max (Z j).th.L (Z j).th.L) ≤
        2 ^ (j + 1)
    have := (hL j).1; have := (hL j).2
    omega
  have hOm : (Def46.FtOmTrig R N Z j).L ≤ 2 ^ (j + 1) := by
    change max (max (max (max (Def46.quadOm R N Z j).L (max (Z j).om.L (Z j).om.L))
      (max (Z j).om.L (Z j).om.L)) (Z j).th.L) (Z j).th.L ≤ 2 ^ (j + 1)
    have := (hL j).1; have := (hL j).2
    omega
  refine ⟨⟨hTh, hOm⟩, ?_, ?_⟩
  · have hT1 : (∀ (q : Fin 2) (t : ℝ),
        (Def46.FtTh_quad R N Z j).g 0 q t = fun _ ↦ 0) := piece_bands_auxPpos0 _
    have hT2 : (∀ (q : Fin 2) (t : ℝ), (Def46.FtTh_taylor R N Z j).g 0 q t = fun _ ↦ 0) :=
      piece_bands_auxAdd0 (piece_bands_auxSmul0 _ (piece_smooth_auxUM0 M R.X N _ 0))
        (piece_bands_auxSmul0 _ (piece_smooth_auxUM0 M R.X N _ 1))
    have hT3 : (∀ (q : Fin 2) (t : ℝ), (Def46.FtTh_frozen R N Z j).g 0 q t = fun _ ↦ 0) :=
      piece_bands_auxAdd0 (piece_bands_auxSmul0 _
        (piece_bands_auxAdd0 (piece_smooth_auxUM0 M R.X N _ 0)
          (piece_bands_auxNeg0 (piece_bands_auxUFr0 _ _ 0))))
        (piece_bands_auxSmul0 _ (piece_bands_auxAdd0 (piece_smooth_auxUM0 M R.X N _ 1)
          (piece_bands_auxNeg0 (piece_bands_auxUFr0 _ _ 1))))
    have hT4 : (∀ (q : Fin 2) (t : ℝ), (Def46.FtTh_transport R N Z j).g 0 q t = fun _ ↦ 0) :=
      piece_bands_auxAdd0 (piece_bands_auxSmul0 _ (piece_bands_auxPGC0 0 (h0 j).1))
        (piece_bands_auxSmul0 _ (piece_bands_auxPGC0 1 (h0 j).1))
    exact piece_bands_auxAdd0 (piece_bands_auxAdd0 (piece_bands_auxAdd0 hT1 hT2) hT3) hT4
  · have hO1 : (∀ (q : Fin 2) (t : ℝ),
        (Def46.FtOm_quad R N Z j).g 0 q t = fun _ ↦ 0) := piece_bands_auxPpos0 _
    have hO2 : (∀ (q : Fin 2) (t : ℝ), (Def46.FtOm_taylor R N Z j).g 0 q t = fun _ ↦ 0) :=
      piece_bands_auxAdd0 (piece_bands_auxSmul0 _ (piece_smooth_auxUM0 M R.X N _ 0))
        (piece_bands_auxSmul0 _ (piece_smooth_auxUM0 M R.X N _ 1))
    have hO3 : (∀ (q : Fin 2) (t : ℝ), (Def46.FtOm_transport R N Z j).g 0 q t = fun _ ↦ 0) :=
      piece_bands_auxAdd0 (piece_bands_auxSmul0 _
        (piece_bands_auxPGC0 0 (piece_bands_auxOT0 (h0 j).2)))
        (piece_bands_auxSmul0 _ (piece_bands_auxPGC0 1 (piece_bands_auxOT0 (h0 j).2)))
    have hO4 : (∀ (q : Fin 2) (t : ℝ), (Def46.FtOm_torqueCurv R N Z j).g 0 q t = fun _ ↦ 0) := by
      intro q t
      funext x
      change (∑ s : Fin 2, requad s 0
        (-(κ * ((Z j).th.g 0 s t x * (N * ((0 : ℕ) : ℝ) * (pd 0 (R.X t) x - pd 0 (R.X t) 0)))))
          q) = 0
      rw [Fin.sum_univ_two]
      fin_cases q <;> simp [requad]
    have hO5 : (∀ (q : Fin 2) (t : ℝ), (Def46.FtOm_torqueEnv R N Z j).g 0 q t = fun _ ↦ 0) := by
      intro q t
      funext x
      have hz : ∀ s : Fin 2, pd 0 ((Z j).th.g 0 s t) x = 0 := fun s ↦ by
        rw [(h0 j).1 s t]; simp [pd]
      change (∑ s : Fin 2, requad s (-(κ * pd 0 ((Z j).th.g 0 s t) x)) 0 q) = 0
      rw [Fin.sum_univ_two, hz 0, hz 1]
      fin_cases q <;> simp [requad]
    exact piece_bands_auxTO0 (piece_bands_auxAdd0
        (piece_bands_auxAdd0 (piece_bands_auxAdd0 (piece_bands_auxAdd0 hO1 hO2) hO3) hO4) hO5)

/-- The Duhamel piece of minus a source with at most `2 ^ j` harmonics and none on harmonic 0 has
the same two properties. -/
private theorem piece_bands_auxNext (R : RecipeKin κ M B) (N : ℝ) {j : ℕ} {H : Pres2}
    (hL : H.th.L ≤ 2 ^ j ∧ H.om.L ≤ 2 ^ j)
    (h0 : (∀ (q : Fin 2) (t : ℝ), (H.th).g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (H.om).g 0 q t = fun _ ↦ 0)) :
    ((duhamel R N (Pres2.neg H)).th.L ≤ 2 ^ j ∧ (duhamel R N (Pres2.neg H)).om.L ≤ 2 ^ j) ∧
      ((∀ (q : Fin 2) (t : ℝ), ((duhamel R N (Pres2.neg H)).th).g 0 q t = fun _ ↦ 0) ∧
        (∀ (q : Fin 2) (t : ℝ), ((duhamel R N (Pres2.neg H)).om).g 0 q t = fun _ ↦ 0)) := by
  have hc : ∀ (q : Fin 2) (s : ℝ) (y : R2), (Pres2.neg H).th.coef 0 q s y = 0 ∧
      (Pres2.neg H).om.coef 0 q s y = 0 := by
    intro q s y
    constructor
    · change (if 0 ≤ H.th.L then -H.th.g 0 q s y else 0) = 0
      rw [h0.1 q s]; simp
    · change (if 0 ≤ H.om.L then -H.om.g 0 q s y else 0) = 0
      rw [h0.2 q s]; simp
  refine ⟨⟨max_le hL.1 hL.2, max_le hL.1 hL.2⟩, fun q t ↦ ?_, fun q t ↦ ?_⟩
  · funext x
    change (∫ s in B.tIn..t, (solOp R N s (Pres2.neg H)).th.g 0 q t x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s _
    simp only [solOp, solOpPair]
    rw [(hc q s _).1, (hc q s _).2]
    simp
  · funext x
    change (∫ s in B.tIn..t, (solOp R N s (Pres2.neg H)).om.g 0 q t x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s _
    simp only [solOp, solOpPair]
    rw [(hc q s _).1, (hc q s _).2]
    simp

/-- Harmonic count of the pieces: piece `j ≥ 1` uses at most `2 ^ j` harmonics and the error it
passes on at most `2 ^ (j + 1)`, and none of them has a harmonic 0 part. -/
theorem piece_bands (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) :
    ∀ j, 1 ≤ j →
      (piece Pr p R Nprev j).th.L ≤ 2 ^ j ∧ (piece Pr p R Nprev j).om.L ≤ 2 ^ j ∧
      (Ftilde Pr p R Nprev j).th.L ≤ 2 ^ (j + 1) ∧ (Ftilde Pr p R Nprev j).om.L ≤ 2 ^ (j + 1) ∧
      (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (Ftilde Pr p R Nprev j).th.g 0 q t = fun _ ↦ 0) ∧
      (∀ (q : Fin 2) (t : ℝ), (Ftilde Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0) := by
  have hmain : ((mainPiece Pr p R Nprev).th.L ≤ 2 ^ 1 ∧ (mainPiece Pr p R Nprev).om.L ≤ 2 ^ 1) ∧
      ((∀ (q : Fin 2) (t : ℝ), ((mainPiece Pr p R Nprev).th).g 0 q t = fun _ ↦ 0) ∧
        (∀ (q : Fin 2) (t : ℝ), ((mainPiece Pr p R Nprev).om).g 0 q t = fun _ ↦ 0)) := by
    refine ⟨⟨?_, ?_⟩, fun q t ↦ ?_, fun q t ↦ ?_⟩
    · change max 1 0 ≤ 2 ^ 1; norm_num
    · change max 1 0 ≤ 2 ^ 1; norm_num
    · funext x
      simp [mainPiece, Pres2.smulTime, Analysis.Pres.smulFun, solOp, solOpPair, seedMode,
          Analysis.Pres.coef,
        Analysis.Pres.zero]
    · funext x
      simp [mainPiece, Pres2.smulTime, Analysis.Pres.smulFun, solOp, solOpPair, seedMode,
          Analysis.Pres.coef,
        Analysis.Pres.zero]
  have hzero : ∀ i, (Pres2.zero.th.L ≤ 2 ^ i ∧ Pres2.zero.om.L ≤ 2 ^ i) ∧
      ((∀ (q : Fin 2) (t : ℝ), (Pres2.zero.th).g 0 q t = fun _ ↦ 0) ∧
        (∀ (q : Fin 2) (t : ℝ), (Pres2.zero.om).g 0 q t = fun _ ↦ 0)) :=
    fun i ↦ ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hFam : ∀ j i, ((pieceFam Pr p R Nprev j i).th.L ≤ 2 ^ i ∧
      (pieceFam Pr p R Nprev j i).om.L ≤ 2 ^ i) ∧
      ((∀ (q : Fin 2) (t : ℝ), ((pieceFam Pr p R Nprev j i).th).g 0 q t = fun _ ↦ 0) ∧
        (∀ (q : Fin 2) (t : ℝ), ((pieceFam Pr p R Nprev j i).om).g 0 q t = fun _ ↦ 0)) := by
    intro j
    induction j with
    | zero => intro i; exact hzero i
    | succ j ih =>
        intro i
        simp only [pieceFam]
        split_ifs with h1 h2 h3
        · exact ih i
        · subst h3; rw [h2]; exact hmain
        · rw [h2]
          obtain ⟨hL, h0⟩ := piece_bands_auxFt R p.N (fun i ↦ (ih i).1) (fun i ↦ (ih i).2) j
          exact piece_bands_auxNext R p.N hL h0
        · exact hzero i
  intro j _
  obtain ⟨⟨hL1, hL2⟩, h01, h02⟩ := hFam j j
  obtain ⟨⟨hL3, hL4⟩, h03, h04⟩ :=
    piece_bands_auxFt R p.N (fun i ↦ (hFam j i).1) (fun i ↦ (hFam j i).2) j
  exact ⟨hL1, hL2, hL3, hL4, h01, h02, h03, h04⟩

end Layer
end BoussinesqBlowup

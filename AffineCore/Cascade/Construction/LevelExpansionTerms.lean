/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.AmpOpBridge
import AffineCore.Cascade.Construction.GradedSumCalculus
import AffineCore.Cascade.Construction.SourceMeansDivergence
import Mathlib.Analysis.Calculus.Deriv.Prod

public import AffineCore.Cascade.Construction.GoodFunctions
import AffineCore.Cascade.Framework.Parity
import AffineCore.Cascade.Framework.AmpMatrix
import AffineCore.Cascade.Construction.SeparatedProduct
import AffineCore.Cascade.Construction.SeparatedProductDeriv
import AffineCore.Cascade.Construction.FlatCoreCalculus
import AffineCore.Cascade.Construction.LevelSettingFacets
import AffineCore.Framework.ODE.Stage1Basics

/-!
# The core of Lemma 5.5: means, principal equations and ramp terms

Lemma 5.5 (`LevelExpansionStatement`) describes the residual of a layer built from a level setting.
Its parts that concern single levels hold: every level `1 ≤ n ≤ J` and its stream function have zero
`s` mean (`smean_level_eq_zero`), each level solves the principal equations
`∂_t V_n + N c1 ∂_s Ψ_n = -Pne Stheta_n` and its vorticity analogue (`principal_theta`,
`principal_omega`), the corrections are `calZ = (σ / N) Zflat` (`calZ_eq_Zflat`), and the ramp
sources are `w' Θ F f` and `w' (N / σ) Ωh F' f` (`ramp_theta`, `ramp_omega`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (e)

namespace AffineCore.Construction.Cascade.LevelExpansionCore

open AffineCore.Cascade
open AffineCore.Construction.Cascade.GoodFunctions
open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The time derivative `dd t φ` at `x` is the derivative of the time slice `τ ↦ φ (τ, x.2)`. -/
private theorem hasDerivAt_slice_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : CascadeClasses.P3 → E} {x : CascadeClasses.P3} (hd : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun τ : ℝ ↦ φ (τ, x.2)) (CascadeClasses.dd Ltr.t.vec φ x) x.1 := by
  have hl : HasDerivAt (fun τ : ℝ ↦ ((τ, x.2) : CascadeClasses.P3)) Ltr.t.vec x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact hd.hasFDerivAt.comp_hasDerivAt x.1 hl

/-- If the time slice of `φ` at `x` has derivative `g`, then `dd t φ x = g`. -/
private theorem dd_t_eq_of_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : CascadeClasses.P3 → E} {x : CascadeClasses.P3} (hd : DifferentiableAt ℝ φ x) {g : E}
    (h : HasDerivAt (fun τ : ℝ ↦ φ (τ, x.2)) g x.1) : CascadeClasses.dd Ltr.t.vec φ x = g :=
  (hasDerivAt_slice_t hd).unique h

/-- The first component of `ampOp a b v` is `a v_1`. -/
private theorem ampOp_apply_zero (a b : ℝ) (v : BoussinesqBlowup.R2) : ampOp a b v 0 = a * v 1 := by
  have := (Mat2.ofEntries_apply 0 a b 0 v).1
  simpa [ampOp] using this

/-- The second component of `ampOp a b v` is `b v_0`. -/
private theorem ampOp_apply_one (a b : ℝ) (v : BoussinesqBlowup.R2) : ampOp a b v 1 = b * v 0 := by
  have := (Mat2.ofEntries_apply 0 a b 0 v).2
  simpa [ampOp] using this

/-- A solution `y` of the forced system satisfies `∂_t y_0 = ah y_1 + f_0` and
`∂_t y_1 = bh y_0 + f_1` on the slab. -/
private theorem dd_t_rows {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ}
    {f y : CascadeClasses.P3 → BoussinesqBlowup.R2} (hsol : SolvesForced D ah bh f y)
    (hV : Good D (fun x ↦ y x 0)) (hW : Good D (fun x ↦ y x 1)) {z : CascadeClasses.P3}
    (hz : z ∈ D.slab) :
    CascadeClasses.dd Ltr.t.vec (fun x ↦ y x 0) z = ah z.1 * y z 1 + f z 0 ∧
    CascadeClasses.dd Ltr.t.vec (fun x ↦ y x 1) z = bh z.1 * y z 0 + f z 1 := by
  have hzc : z.1 ∈ D.cdom := hz
  have hode := hsol.ode z.2.1 z.2.2 z.1 hzc
  have hU := D.isOpen_slab
  constructor
  · have h0 := Skeleton.StageAux.Stage1Basics.hasDerivAt_coord hode 0
    rw [dd_t_eq_of_slice (differentiableAt_of_contDiffOn hU hV.smooth hz) h0]
    simp [ampOp_apply_zero]
  · have h1 := Skeleton.StageAux.Stage1Basics.hasDerivAt_coord hode 1
    rw [dd_t_eq_of_slice (differentiableAt_of_contDiffOn hU hW.smooth hz) h1]
    simp [ampOp_apply_one]

/-- A `Good` solution of the forced system with a `Good` forcing of zero `s` mean has zero `s` mean
on the slab, because the means solve the homogeneous system and vanish before planting. -/
private theorem means_zero_of_solves {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ}
    (hah : ContDiffOn ℝ ∞ ah D.cdom) (hbh : ContDiffOn ℝ ∞ bh D.cdom)
    {f y : CascadeClasses.P3 → BoussinesqBlowup.R2} (hsol : SolvesForced D ah bh f y)
    (hV : Good D (fun x ↦ y x 0)) (hW : Good D (fun x ↦ y x 1))
    (hf0 : Good D (fun x ↦ f x 0)) (hf1 : Good D (fun x ↦ f x 1))
    (hm0 : ∀ x ∈ D.slab, CascadeClasses.smean (fun x ↦ f x 0) x = 0)
    (hm1 : ∀ x ∈ D.slab, CascadeClasses.smean (fun x ↦ f x 1) x = 0) :
    ∀ x ∈ D.slab, CascadeClasses.smean (fun x ↦ y x 0) x = 0
      ∧ CascadeClasses.smean (fun x ↦ y x 1) x = 0 := by
  have hU := D.isOpen_slab
  have hUs := D.sCyl_slab
  have hearly : ∀ x : CascadeClasses.P3, x.1 ≤ D.tin →
      CascadeClasses.smean (fun x ↦ y x 0) x = 0 ∧ CascadeClasses.smean
          (fun x ↦ y x 1) x = 0 :=
    fun x hx ↦ ⟨smean_eq_zero_of (fun σ ↦ hV.early _ (by simpa using hx)),
      smean_eq_zero_of (fun σ ↦ hW.early _ (by simpa using hx))⟩
  intro x hx
  rcases lt_or_ge x.1 D.tin with hlt | hge
  · exact hearly x hlt.le
  set mV : ℝ → ℝ := fun t ↦ CascadeClasses.smean (fun x ↦ y x 0) (t, x.2) with hmV
  set mW : ℝ → ℝ := fun t ↦ CascadeClasses.smean (fun x ↦ y x 1) (t, x.2) with hmW
  set M : ℝ → BoussinesqBlowup.R2 := fun t ↦ mV t • e 0 + mW t • e 1 with hM
  have hsmV := contDiffOn_smean hU hUs hV.smooth
  have hsmW := contDiffOn_smean hU hUs hW.smooth
  have hder : ∀ t ∈ D.cdom, HasDerivAt mV (ah t * mW t) t ∧ HasDerivAt mW (bh t * mV t) t := by
    intro t ht
    have htz : ((t, x.2) : CascadeClasses.P3) ∈ D.slab := ht
    have e0 : CascadeClasses.dd Ltr.t.vec (CascadeClasses.smean (fun x ↦ y x 0)) (t, x.2)
        = ah t * mW t := by
      rw [dd_smean_t hU hUs hV.smooth htz]
      have hc : EqOn (CascadeClasses.dd Ltr.t.vec (fun x ↦ y x 0))
          (fun z ↦ ah z.1 * y z 1 + f z 0) D.slab := fun z hz ↦ (dd_t_rows hsol hV hW hz).1
      have hs1 : SliceCont (fun z : CascadeClasses.P3 ↦ ah z.1 * y z 1) (t, x.2) :=
        sliceCont_of_contDiffOn hUs ((contDiffOn_tlift (D := D) hah).mul hW.smooth) htz
      have hs2 : SliceCont (fun z : CascadeClasses.P3 ↦ f z 0) (t, x.2) :=
        sliceCont_of_contDiffOn hUs hf0.smooth htz
      rw [smean_congr hUs hc htz, smean_add hs1 hs2,
        smean_sIndep_mul (c := fun z : CascadeClasses.P3 ↦ ah z.1) (fun _ _ ↦ rfl)
            (fun x ↦ y x 1),
        hm0 _ htz, add_zero]
    have e1 : CascadeClasses.dd Ltr.t.vec (CascadeClasses.smean (fun x ↦ y x 1)) (t, x.2)
        = bh t * mV t := by
      rw [dd_smean_t hU hUs hW.smooth htz]
      have hc : EqOn (CascadeClasses.dd Ltr.t.vec (fun x ↦ y x 1))
          (fun z ↦ bh z.1 * y z 0 + f z 1) D.slab := fun z hz ↦ (dd_t_rows hsol hV hW hz).2
      have hs1 : SliceCont (fun z : CascadeClasses.P3 ↦ bh z.1 * y z 0) (t, x.2) :=
        sliceCont_of_contDiffOn hUs ((contDiffOn_tlift (D := D) hbh).mul hV.smooth) htz
      have hs2 : SliceCont (fun z : CascadeClasses.P3 ↦ f z 1) (t, x.2) :=
        sliceCont_of_contDiffOn hUs hf1.smooth htz
      rw [smean_congr hUs hc htz, smean_add hs1 hs2,
        smean_sIndep_mul (c := fun z : CascadeClasses.P3 ↦ bh z.1) (fun _ _ ↦ rfl)
            (fun x ↦ y x 0),
        hm1 _ htz, add_zero]
    refine ⟨?_, ?_⟩
    · have := hasDerivAt_slice_t (differentiableAt_of_contDiffOn hU hsmV htz)
      rw [e0] at this; exact this
    · have := hasDerivAt_slice_t (differentiableAt_of_contDiffOn hU hsmW htz)
      rw [e1] at this; exact this
  have hMder : ∀ t ∈ D.cdom, HasDerivAt M (ampOp (ah t) (bh t) (M t) + 0) t := by
    intro t ht
    obtain ⟨d0, d1⟩ := hder t ht
    have h := (d0.smul_const (e 0)).add (d1.smul_const (e 1))
    refine h.congr_deriv ?_
    rw [add_zero, AmpOpBridge.ampOp_eq_antidiag, antidiag_apply]
    simp [hM, e]
  have hA : ContinuousOn (fun t ↦ ampOp (ah t) (bh t)) D.cdom := by
    have : (fun t ↦ ampOp (ah t) (bh t)) = ampMatrix ah bh :=
      funext (fun t ↦ AmpOpBridge.ampOp_eq_antidiag _ _)
    rw [this]; exact (contDiffOn_ampMatrix hah hbh).continuousOn
  have hsub : Icc D.tin x.1 ⊆ D.cdom := fun t ht ↦
    ⟨D.t0_lt_tin.trans_le ht.1, ht.2.trans_lt hx.2⟩
  have hMc : ContinuousOn M (Icc D.tin x.1) := by
    intro t ht
    exact (hMder t (hsub ht)).continuousAt.continuousWithinAt
  have hZc : ContinuousOn (fun _ : ℝ ↦ (0 : BoussinesqBlowup.R2)) (Icc D.tin x.1) :=
    continuousOn_const
  have hZder : ∀ t ∈ Ico D.tin x.1,
      HasDerivAt (fun _ : ℝ ↦ (0 : BoussinesqBlowup.R2)) (ampOp (ah t) (bh t) 0 + 0) t := by
    intro t _; simpa using hasDerivAt_const t (0 : BoussinesqBlowup.R2)
  have h0 : M D.tin = (fun _ : ℝ ↦ (0 : BoussinesqBlowup.R2)) D.tin := by
    obtain ⟨a0, a1⟩ := hearly ((D.tin, x.2) : CascadeClasses.P3) le_rfl
    change M D.tin = 0
    simp [hM, hmV, hmW, a0, a1]
  have huniq := amp_unique (D := D) hA hx.2 (fun _ ↦ 0) hMc hZc
    (fun t ht ↦ hMder t (hsub ⟨ht.1, ht.2.le⟩)) hZder h0 ⟨hge, le_rfl⟩
  have hM0 : M x.1 = 0 := huniq
  have c0 := congrArg (fun v : BoussinesqBlowup.R2 ↦ v 0) hM0
  have c1 := congrArg (fun v : BoussinesqBlowup.R2 ↦ v 1) hM0
  simp only [Fin.isValue, hM, e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
      add_zero, PiLp.zero_apply, one_ne_zero, zero_add] at c0 c1
  exact ⟨c0, c1⟩

/-- `LevelDataOK` gives a smooth `PΘ` on the time domain. -/
private theorem data_PΘ {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiffOn ℝ ∞ PΘ D.cdom := h.2.2.2.2.2.2.2.2.2.2.2.1
/-- `LevelDataOK` gives a smooth `PΩ` on the time domain. -/
private theorem data_PΩ {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiffOn ℝ ∞ PΩ D.cdom := h.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `LevelDataOK` gives a smooth ramp `w`. -/
private theorem data_w {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) : ContDiff ℝ ∞ w :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `LevelDataOK` gives `kap · kinv = 1` on the time domain. -/
private theorem data_kk {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ∀ t ∈ D.cdom, L.kap t * L.kinv t = 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `LevelDataOK` gives a smooth profile `F`. -/
private theorem data_F {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) : ContDiff ℝ ∞ F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `LevelDataOK` gives an odd profile `F`. -/
private theorem data_F_odd {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) : ∀ s : ℝ, F (-s) = -F s :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `LevelDataOK` gives a `2π` periodic profile `F`. -/
private theorem data_F_per {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    Function.Periodic F (2 * π) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `LevelDataOK` gives a smooth bump `f`. -/
private theorem data_f {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) : ContDiff ℝ ∞ f :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- In a level setting, each level `1 ≤ n ≤ J` of the family truncated at `J + 1` solves its forced
system with the truncated forcing. -/
private theorem solves_trunc {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y)
    {n : ℕ} (hn1 : 1 ≤ n) (hnJ : n ≤ J) :
    SolvesForced D ah bh (fPair L (truncLv Y (J + 1)) n) (yPair (truncLv Y (J + 1)) n) := by
  rw [fPair_truncLv L Y (show n < J + 1 by omega), yPair_truncLv Y (show n < J + 1 by omega)]
  exact h.2.1.2.2 n hn1 hnJ

/-- The stream function of a `Good` function has zero `s` mean on the slab. -/
private theorem Psi_mean_zero {D : CascadeClasses.Frame} (L : LayerCoeffs)
    {W : CascadeClasses.P3 → ℝ} (hW : Good D W) {x : CascadeClasses.P3} (hx : x ∈ D.slab) :
    CascadeClasses.smean (Psi L W) x = 0 := by
  have hind : CascadeClasses.SIndep (fun y : CascadeClasses.P3 ↦
      (L.N * L.sigma)⁻¹ * L.kinv y.1) :=
    fun _ _ ↦ rfl
  have h := smean_sIndep_mul hind (CascadeClasses.sAnti W) x
  have h0 := smean_sAnti D.isOpen_slab D.sCyl_slab hW.smooth hW.periodic hx
  change CascadeClasses.smean
    (fun y ↦ (L.N * L.sigma)⁻¹ * (L.kinv y.1 * CascadeClasses.sAnti W y)) x = 0
  have hfun : (fun y : CascadeClasses.P3 ↦ (L.N * L.sigma)⁻¹ *
      (L.kinv y.1 * CascadeClasses.sAnti W y))
      = fun y ↦ ((L.N * L.sigma)⁻¹ * L.kinv y.1) * CascadeClasses.sAnti W y := by grind
  rw [hfun, h, h0, mul_zero]

/-- In a level setting, the temperature and vorticity of each level `1 ≤ n ≤ J` have zero `s` mean
on the slab. -/
private theorem level_means_zero {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y)
    {n : ℕ} (hn1 : 1 ≤ n) (hnJ : n ≤ J) {x : CascadeClasses.P3} (hx : x ∈ D.slab) :
    CascadeClasses.smean (lvV Y n) x = 0 ∧ CascadeClasses.smean (lvW Y n) x = 0 := by
  have hL := coeffsOK_of_setting h
  have hY := niceFamily_trunc h
  have hsol := solves_trunc h hn1 hnJ
  have hU := D.isOpen_slab
  have hUs := D.sCyl_slab
  have hlt : n < J + 1 := by omega
  have eV : (fun x ↦ yPair (truncLv Y (J + 1)) n x 0) = lvV (truncLv Y (J + 1)) n :=
    funext (FlatCoreCalculus.l56B_yPair_fst _ n)
  have eW : (fun x ↦ yPair (truncLv Y (J + 1)) n x 1) = lvW (truncLv Y (J + 1)) n :=
    funext (FlatCoreCalculus.l56B_yPair_snd _ n)
  have ef0 : (fun x ↦ fPair L (truncLv Y (J + 1)) n x 0) = fTheta L (truncLv Y (J + 1)) n := by
    funext x; simp [fPair, BoussinesqBlowup.e]
  have ef1 : (fun x ↦ fPair L (truncLv Y (J + 1)) n x 1) = fOmega L (truncLv Y (J + 1)) n := by
    funext x; simp [fPair, BoussinesqBlowup.e]
  have hm0 : ∀ x ∈ D.slab, CascadeClasses.smean (fTheta L (truncLv Y (J + 1)) n) x = 0 := by
    intro x hx
    change CascadeClasses.smean
      (fun x ↦ -(CascadeClasses.Pne (Stheta L (truncLv Y (J + 1)) n) x)) x = 0
    rw [smean_neg, smean_Pne (sliceCont_of_contDiffOn hUs
        (Good.Stheta hL hY n).smooth hx), neg_zero]
  have hm1 : ∀ x ∈ D.slab, CascadeClasses.smean (fOmega L (truncLv Y (J + 1)) n) x = 0 := by
    intro x hx
    have hP := (Good.Stomega hL hY n).Pne
    change CascadeClasses.smean (fun x ↦ -(CascadeClasses.sAnti
      (CascadeClasses.Pne (Stomega L (truncLv Y (J + 1)) n)) x)) x = 0
    rw [smean_neg, smean_sAnti hU hUs hP.smooth hP.periodic hx, neg_zero]
  have main := means_zero_of_solves (LevelDataOK.ah_smooth h.1) (LevelDataOK.bh_smooth h.1) hsol
    (by rw [eV]; exact (hY n).1) (by rw [eW]; exact (hY n).2)
    (by rw [ef0]; exact Good.fTheta hL hY n) (by rw [ef1]; exact Good.fOmega hL hY n)
    (by rw [ef0]; exact hm0) (by rw [ef1]; exact hm1) x hx
  rw [eV, eW, lvV_truncLv_of_lt hlt, lvW_truncLv_of_lt hlt] at main
  exact main

/-- The mean part of Lemma 5.5: every level `1 ≤ n ≤ J`, and its stream function, has zero `s` mean
on the slab. -/
theorem smean_level_eq_zero {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    ∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ z ∈ D.slab,
      CascadeClasses.smean (lvV Y n) z = 0 ∧ CascadeClasses.smean (lvW Y n) z = 0 ∧
        CascadeClasses.smean (PsiLv L Y n) z = 0 := by
  intro n hn1 hnJ z hz
  obtain ⟨a, b⟩ := level_means_zero h hn1 hnJ hz
  have hW : Good D (lvW Y n) := by
    have := (niceFamily_trunc h n).2; rwa [lvW_truncLv_of_lt (show n < J + 1 by omega)] at this
  exact ⟨a, b, Psi_mean_zero L hW hz⟩

/-- On the slab, `∂_s Psi L W = (N σ)⁻¹ kinv W` for a `Good` `W` of zero `s` mean. -/
private theorem dd_s_Psi {D : CascadeClasses.Frame} {L : LayerCoeffs} (hL : CoeffsOK D L)
    {W : CascadeClasses.P3 → ℝ} (hW : Good D W)
    (hmean : ∀ x ∈ D.slab, CascadeClasses.smean W x = 0) {x : CascadeClasses.P3}
        (hx : x ∈ D.slab) :
    CascadeClasses.dd Ltr.s.vec (Psi L W) x = (L.N * L.sigma)⁻¹ * (L.kinv x.1 * W x) := by
  have hU := D.isOpen_slab
  have hUs := D.sCyl_slab
  have hA := hW.sAnti
  have hprod : ContDiffOn ℝ ∞
      (fun y : CascadeClasses.P3 ↦ L.kinv y.1 * CascadeClasses.sAnti W y)
      D.slab := (contDiffOn_tlift (D := D) hL.2.1).mul hA.smooth
  change CascadeClasses.dd Ltr.s.vec
    (fun y ↦ (L.N * L.sigma)⁻¹ * (L.kinv y.1 * CascadeClasses.sAnti W y)) x = _
  have hkd' : ∀ y ∈ D.slab, DifferentiableAt ℝ L.kinv y.1 := fun y hy ↦
    (hL.2.1.contDiffAt (D.isOpen_cdom.mem_nhds (show y.1 ∈ D.cdom from hy))).differentiableAt
      (by simp)
  rw [GradedSumCalculus.dd_const_mul,
    GradedSumCalculus.dd_tmul_of_fst_zero hU hkd' hA.smooth (by simp) hx]
  dsimp only
  rw [dd_s_sAnti hU hUs hW.smooth hW.periodic hx]
  simp only [CascadeClasses.Pne, hmean x hx, sub_zero]

/-- In a level setting, every vorticity of the family truncated at `J + 1` has zero `s` mean on the
slab. -/
private theorem trunc_W_mean_zero {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y)
    (j : ℕ) {x : CascadeClasses.P3} (hx : x ∈ D.slab) :
    CascadeClasses.smean (lvW (truncLv Y (J + 1)) j) x = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [lvW_truncLv_of_lt (Nat.succ_pos J), h.2.1.2.1]
    have hodd := data_F_odd h.1
    have hper := data_F_per h.1
    have := SeparatedProduct.smean_sepProd0_eq_zero PΩ F (fun a ↦ f (D.ell⁻¹ • a)) hodd hper
    exact congrFun this x
  · by_cases hjJ : j ≤ J
    · rw [lvW_truncLv_of_lt (show j < J + 1 by omega)]
      exact (level_means_zero h hj hjJ hx).2
    · rw [lvW_truncLv_of_ge (show J + 1 ≤ j by omega)]
      exact smean_eq_zero_of (fun _ ↦ rfl)

/-- On the slab, `N² kap ∂_s² Psi L W = (N / σ) ∂_s W` for a `Good` `W` of zero `s` mean, the
leading term of the Laplacian of the stream function. -/
private theorem carrier_eqOn {D : CascadeClasses.Frame} {L : LayerCoeffs} (hL : CoeffsOK D L)
    (hN : L.N ≠ 0) (hσ : L.sigma ≠ 0) (hkk : ∀ t ∈ D.I, L.kap t * L.kinv t = 1)
    {W : CascadeClasses.P3 → ℝ} (hW : Good D W)
    (hmean : ∀ x ∈ D.slab, CascadeClasses.smean W x = 0) :
    EqOn (fun y : CascadeClasses.P3 ↦ L.N ^ 2 * L.kap y.1 *
        CascadeClasses.dd Ltr.s.vec (CascadeClasses.dd Ltr.s.vec (Psi L W)) y)
      (fun y ↦ L.N / L.sigma * CascadeClasses.dd Ltr.s.vec W y) D.slab := by
  intro y hy
  have hU := D.isOpen_slab
  have hkd : ∀ y ∈ D.slab, DifferentiableAt ℝ L.kinv y.1 := fun y hy ↦
    (hL.2.1.contDiffAt (D.isOpen_cdom.mem_nhds (show y.1 ∈ D.cdom from hy))).differentiableAt
      (by simp)
  have hprod : ContDiffOn ℝ ∞ (fun y : CascadeClasses.P3 ↦ L.kinv y.1 * W y) D.slab :=
    (contDiffOn_tlift (D := D) hL.2.1).mul hW.smooth
  have e1 : EqOn (CascadeClasses.dd Ltr.s.vec (Psi L W))
      (fun y ↦ (L.N * L.sigma)⁻¹ *
          (L.kinv y.1 * W y)) D.slab := fun y hy ↦ dd_s_Psi hL hW hmean hy
  simp only
  rw [dd_congr hU e1 Ltr.s.vec hy, GradedSumCalculus.dd_const_mul,
    GradedSumCalculus.dd_tmul_of_fst_zero hU hkd hW.smooth (by simp) hy]
  dsimp only
  rcases lt_or_ge y.1 D.tin with hlt | hge
  · rw [dd_early hW.early Ltr.s.vec y hlt.le]; simp
  · have hk := hkk y.1 ⟨hge, hy.2⟩
    field_simp
    linear_combination (CascadeClasses.dd Ltr.s.vec W y) * hk

/-- The principal temperature equation of Lemma 5.5: at every point whose time is in the window
`D.I`, each truncated level `1 ≤ n ≤ J` satisfies `∂_t V_n + N c1 ∂_s Ψ_n = -Pne (Stheta_n)`. -/
theorem principal_theta {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y)
    {n : ℕ} (hn1 : 1 ≤ n) (hnJ : n ≤ J) {z : CascadeClasses.P3} (hzI : z.1 ∈ D.I) :
    CascadeClasses.dd Ltr.t.vec (lvV (truncLv Y (J + 1)) n) z
        + L.N * L.c1 z.1 * CascadeClasses.dd Ltr.s.vec (PsiLv L (truncLv Y (J + 1)) n) z
      = -(CascadeClasses.Pne (Stheta L (truncLv Y (J + 1)) n) z) := by
  have hz : z ∈ D.slab := D.mem_slab_of_I hzI
  have hL := coeffsOK_of_setting h
  have hY := niceFamily_trunc h
  have hsol := solves_trunc h hn1 hnJ
  have eV : (fun x ↦ yPair (truncLv Y (J + 1)) n x 0) = lvV (truncLv Y (J + 1)) n :=
    funext (FlatCoreCalculus.l56B_yPair_fst _ n)
  have eW : (fun x ↦ yPair (truncLv Y (J + 1)) n x 1) = lvW (truncLv Y (J + 1)) n :=
    funext (FlatCoreCalculus.l56B_yPair_snd _ n)
  have rows := dd_t_rows hsol (by rw [eV]; exact (hY n).1) (by rw [eW]; exact (hY n).2) hz
  rw [eV] at rows
  obtain ⟨r0, -⟩ := rows
  have hds : CascadeClasses.dd Ltr.s.vec (PsiLv L (truncLv Y (J + 1)) n) z
      = (L.N * L.sigma)⁻¹ * (L.kinv z.1 * lvW (truncLv Y (J + 1)) n z) :=
    dd_s_Psi hL (hY n).2 (fun x hx ↦ trunc_W_mean_zero h n hx) hz
  rw [r0, hds]
  obtain ⟨-, -, -, -, -, hak, -⟩ := LevelDataOK.onI h.1 z.1 hzI
  have hkk : L.kap z.1 * L.kinv z.1 = 1 := data_kk h.1 z.1 hz
  have hN := LevelDataOK.N_ne h.1
  have hσ := LevelDataOK.sigma_ne h.1
  have key : ah z.1 * L.sigma + L.c1 z.1 * L.kinv z.1 = 0 := by grind
  simp only [FlatCoreCalculus.l56B_yPair_snd, fPair, fTheta, BoussinesqBlowup.e]
  simp
  field_simp
  linear_combination (lvW (truncLv Y (J + 1)) n z) * key

/-- The principal vorticity equation of Lemma 5.5: at every point whose time is in the window `D.I`,
each truncated level `1 ≤ n ≤ J` satisfies
`∂_t (N² kap ∂_s² Ψ_n) - N c2 ∂_s V_n = -Pne (Somega_n)`. -/
theorem principal_omega {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y)
    {n : ℕ} (hn1 : 1 ≤ n) (hnJ : n ≤ J) {z : CascadeClasses.P3} (hzI : z.1 ∈ D.I) :
    CascadeClasses.dd Ltr.t.vec (fun y : CascadeClasses.P3 ↦ L.N ^ 2 * L.kap y.1 *
          CascadeClasses.dd Ltr.s.vec (CascadeClasses.dd Ltr.s.vec
            (PsiLv L (truncLv Y (J + 1)) n)) y) z
        - L.N * L.c2 z.1 * CascadeClasses.dd Ltr.s.vec (lvV (truncLv Y (J + 1)) n) z
      = -(CascadeClasses.Pne (Somega L (truncLv Y (J + 1)) n) z) := by
  have hz : z ∈ D.slab := D.mem_slab_of_I hzI
  have hL := coeffsOK_of_setting h
  have hY := niceFamily_trunc h
  have hsol := solves_trunc h hn1 hnJ
  have hU := D.isOpen_slab
  have hUs := D.sCyl_slab
  have hN := LevelDataOK.N_ne h.1
  have hσ := LevelDataOK.sigma_ne h.1
  have eV : (fun x ↦ yPair (truncLv Y (J + 1)) n x 0) = (lvV (truncLv Y (J + 1)) n) := funext
      (FlatCoreCalculus.l56B_yPair_fst _ n)
  have eW : (fun x ↦ yPair (truncLv Y (J + 1)) n x 1) = (lvW (truncLv Y (J + 1)) n) := funext
      (FlatCoreCalculus.l56B_yPair_snd _ n)
  have hVg : Good D (lvV (truncLv Y (J + 1)) n) := (hY n).1
  have hWg : Good D (lvW (truncLv Y (J + 1)) n) := (hY n).2
  have hkk : ∀ t ∈ D.I, L.kap t * L.kinv t = 1 := fun t ht ↦
    data_kk h.1 t (D.I_subset_cdom ht)
  have hcar : EqOn (fun y : CascadeClasses.P3 ↦ L.N ^ 2 * L.kap y.1 *
      CascadeClasses.dd Ltr.s.vec (CascadeClasses.dd Ltr.s.vec
        (PsiLv L (truncLv Y (J + 1)) n)) y)
      (fun y ↦ L.N / L.sigma * CascadeClasses.dd Ltr.s.vec (lvW (truncLv Y
          (J + 1)) n) y) D.slab :=
    carrier_eqOn hL hN hσ hkk hWg (fun x hx ↦ trunc_W_mean_zero h n hx)
  rw [dd_congr hU hcar Ltr.t.vec hz,
    GradedSumCalculus.dd_const_mul]
  rw [SourceMeans.dd_comm hU hWg.smooth Ltr.t.vec Ltr.s.vec hz]
  have hrow : EqOn (CascadeClasses.dd Ltr.t.vec (lvW (truncLv Y (J + 1)) n))
      (fun y ↦ bh y.1 * (lvV (truncLv Y (J + 1)) n) y + fOmega L (truncLv Y
          (J + 1)) n y) D.slab := by
    intro y hy
    have := (dd_t_rows hsol (by rw [eV]; exact hVg) (by rw [eW]; exact hWg) hy).2
    rw [eW] at this
    rw [this, FlatCoreCalculus.l56B_yPair_fst]
    simp [fPair, BoussinesqBlowup.e]
  rw [dd_congr hU hrow Ltr.s.vec hz]
  have hbd : ∀ y ∈ D.slab, DifferentiableAt ℝ bh y.1 := fun y hy ↦
    ((LevelDataOK.bh_smooth h.1).contDiffAt (D.isOpen_cdom.mem_nhds
        (show y.1 ∈ D.cdom from hy))).differentiableAt
      (by simp)
  have hfOg := Good.fOmega hL hY n
  have hbV : ContDiffOn ℝ ∞ (fun y : CascadeClasses.P3 ↦ bh y.1 * (lvV (truncLv Y
      (J + 1)) n) y) D.slab :=
    (contDiffOn_tlift (D := D) (LevelDataOK.bh_smooth h.1)).mul hVg.smooth
  rw [dd_add' (differentiableAt_of_contDiffOn hU hbV hz)
      (differentiableAt_of_contDiffOn hU hfOg.smooth hz),
    GradedSumCalculus.dd_tmul_of_fst_zero hU hbd hVg.smooth (by simp) hz]
  dsimp only
  have hP := (Good.Stomega hL hY n).Pne
  have hfo : CascadeClasses.dd Ltr.s.vec (fOmega L (truncLv Y (J + 1)) n) z
      = -(L.sigma / L.N * CascadeClasses.Pne (Somega L (truncLv Y (J + 1)) n) z) := by
    change CascadeClasses.dd Ltr.s.vec (fun x ↦ -(CascadeClasses.sAnti
      (CascadeClasses.Pne (Stomega L (truncLv Y (J + 1)) n)) x)) z = _
    rw [dd_neg, dd_s_sAnti hU hUs hP.smooth hP.periodic hz,
      GradedSumCalculus.Pne_Pne (sliceCont_of_contDiffOn hUs (Good.Stomega hL hY n).smooth hz)]
    exact congrArg Neg.neg (GradedSumCalculus.Pne_const_mul _ _ z)
  rw [hfo]
  obtain ⟨-, -, -, -, -, -, hbh, -⟩ := LevelDataOK.onI h.1 z.1 hzI
  rw [hbh]
  field_simp
  ring

/-- On the slab, the mixed term `(2 / N) kinv (cp · ∇_a W)` equals `σ D1 cp (Psi L W)` for a `Good`
`W` of zero `s` mean. -/
private theorem termZ1_eq_D1 {D : CascadeClasses.Frame} {L : LayerCoeffs} (hL : CoeffsOK D L)
    (hN : L.N ≠ 0) (hσ : L.sigma ≠ 0) {W : CascadeClasses.P3 → ℝ} (hW : Good D W)
    (hmean : ∀ x ∈ D.slab, CascadeClasses.smean W x = 0) {z : CascadeClasses.P3}
        (hz : z ∈ D.slab) :
    (2 / L.N) * (L.kinv z.1 * (L.cp 0 z.1 * CascadeClasses.dd (Ltr.a 0).vec W z
        + L.cp 1 z.1 * CascadeClasses.dd (Ltr.a 1).vec W z))
      = L.sigma * CascadeClasses.D1 L.cp (Psi L W) z := by
  have hU := D.isOpen_slab
  have hkd : ∀ y ∈ D.slab, DifferentiableAt ℝ L.kinv y.1 := fun y hy ↦
    (hL.2.1.contDiffAt (D.isOpen_cdom.mem_nhds (show y.1 ∈ D.cdom from hy))).differentiableAt
      (by simp)
  have hprod : ContDiffOn ℝ ∞ (fun y : CascadeClasses.P3 ↦ L.kinv y.1 * W y) D.slab :=
    (contDiffOn_tlift (D := D) hL.2.1).mul hW.smooth
  have e1 : EqOn (CascadeClasses.dd Ltr.s.vec (Psi L W))
      (fun y ↦ (L.N * L.sigma)⁻¹ *
          (L.kinv y.1 * W y)) D.slab := fun y hy ↦ dd_s_Psi hL hW hmean hy
  have hk : ∀ k : Fin 2, CascadeClasses.dd (Ltr.a k).vec (CascadeClasses.dd Ltr.s.vec
      (Psi L W)) z
      = (L.N * L.sigma)⁻¹ * (L.kinv z.1 * CascadeClasses.dd (Ltr.a k).vec W z) := by
    intro k
    rw [dd_congr hU e1 _ hz, GradedSumCalculus.dd_const_mul,
      GradedSumCalculus.dd_tmul_of_fst_zero hU hkd hW.smooth (by simp) hz]
  simp only [CascadeClasses.D1, hk]
  field_simp

/-- The correction part of Lemma 5.5: for `q ≥ 1`, `calZ = (σ / N) Zflat` on the slab for the
truncated family. -/
theorem calZ_eq_Zflat {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    ∀ {q : ℕ}, 1 ≤ q → ∀ {z : CascadeClasses.P3}, z ∈ D.slab →
      calZ L (truncLv Y (J + 1)) q z = L.sigma / L.N * Zflat L (truncLv Y (J + 1)) q z
  | 0, hq, _, _ => absurd hq (by omega)
  | 1, _, z, hz => by
    have hL := coeffsOK_of_setting h
    have hY := niceFamily_trunc h
    have hN := LevelDataOK.N_ne h.1
    have hσ := LevelDataOK.sigma_ne h.1
    have e := termZ1_eq_D1 hL hN hσ (hY 0).2 (fun x hx ↦ trunc_W_mean_zero h 0 hx) hz
    simp only [AffineCore.Cascade.calZ, AffineCore.Cascade.termZ1, AffineCore.Cascade.termZ2,
      AffineCore.Cascade.Zflat, add_zero,
      AffineCore.Cascade.PsiLv]
    rw [e]
    field_simp
  | q + 2, _, z, hz => by
    have hL := coeffsOK_of_setting h
    have hY := niceFamily_trunc h
    have hN := LevelDataOK.N_ne h.1
    have hσ := LevelDataOK.sigma_ne h.1
    have e := termZ1_eq_D1 hL hN hσ (hY (q + 1)).2 (fun x hx ↦ trunc_W_mean_zero h (q + 1) hx) hz
    simp only [AffineCore.Cascade.calZ, AffineCore.Cascade.termZ1, AffineCore.Cascade.termZ2,
      AffineCore.Cascade.Zflat, AffineCore.Cascade.PsiLv, show q + 2 - 1 = q + 1 by omega]
    rw [e]
    field_simp

/-- The derivative of `P = w A` at a time of the window where `A` has derivative `a` within the
window. -/
theorem deriv_ramped {D : CascadeClasses.Frame} {P w A : ℝ → ℝ} {a : ℝ} {t : ℝ} (ht : t ∈ D.I)
    (hP : DifferentiableAt ℝ P t) (hPeq : ∀ τ ∈ D.I, P τ = w τ * A τ) (hw : DifferentiableAt ℝ w t)
    (hA : HasDerivWithinAt A a D.I t) : deriv P t = deriv w t * A t + w t * a := by
  have h1 : HasDerivWithinAt P (deriv P t) D.I t := hP.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun τ ↦ w τ * A τ) (deriv w t * A t + w t * a) D.I t :=
    hw.hasDerivAt.hasDerivWithinAt.mul hA
  have h2' : HasDerivWithinAt P (deriv w t * A t + w t * a) D.I t := h2.congr hPeq (hPeq t ht)
  have hu : UniqueDiffWithinAt ℝ D.I t := uniqueDiffOn_Ico D.tin D.Tstar t ht
  exact hu.eq_deriv _ h1 h2'

/-- `ah σ + c1 kinv = 0` from `ah (kap σ) = -c1` and `kap kinv = 1`. -/
private theorem ah_sigma_add {ah c1 kap kinv σ : ℝ} (hak : ah * (kap * σ) = -c1)
    (hkk : kap * kinv = 1) :
    ah * σ + c1 * kinv = 0 := by grind

/-- The ramp part of Lemma 5.5 for the temperature: at every point whose time is in the window
`D.I`, `SthetaRamp = w' Θ F(s) f(a / ℓ)`. -/
theorem ramp_theta {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y)
    {z : CascadeClasses.P3} (hzI : z.1 ∈ D.I) :
    SthetaRamp L Y z = deriv w z.1 * Θ z.1 * F z.2.1 * gLift D.ell f z := by
  have hz : z ∈ D.slab := D.mem_slab_of_I hzI
  have hL := coeffsOK_of_setting h
  have hY := niceFamily_trunc h
  have hN := LevelDataOK.N_ne h.1
  have hσ := LevelDataOK.sigma_ne h.1
  have hzc : z.1 ∈ D.cdom := hz
  obtain ⟨-, -, -, -, -, hak, -, _, hPΩw, hΘ', -⟩ := LevelDataOK.onI h.1 z.1 hzI
  have hkk : L.kap z.1 * L.kinv z.1 = 1 := data_kk h.1 z.1 hzc
  have hV0 := h.2.1.1
  have hW0 := h.2.1.2.1
  have hWg : Good D (lvW Y 0) := by
    have := (hY 0).2; rwa [lvW_truncLv_of_lt (Nat.succ_pos J)] at this
  have hmean : ∀ x ∈ D.slab, CascadeClasses.smean (lvW Y 0) x = 0 := fun x hx ↦ by
    have := trunc_W_mean_zero h 0 hx; rwa [lvW_truncLv_of_lt (Nat.succ_pos J)] at this
  have hds : CascadeClasses.dd Ltr.s.vec (PsiLv L Y 0) z
      = (L.N * L.sigma)⁻¹ * (L.kinv z.1 * lvW Y 0 z) := dd_s_Psi hL hWg hmean hz
  have hPΘd : DifferentiableAt ℝ PΘ z.1 :=
    ((data_PΘ h.1).contDiffAt (D.isOpen_cdom.mem_nhds hzc)).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ F z.2.1 := (data_F h.1).contDiffAt.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (fun a : BoussinesqBlowup.R2 ↦ f (D.ell⁻¹ • a)) z.2.2 :=
    (((data_f h.1).comp (contDiff_const_smul D.ell⁻¹)).contDiffAt).differentiableAt (by simp)
  have hdt : CascadeClasses.dd Ltr.t.vec (lvV Y 0) z
      = deriv PΘ z.1 * F z.2.1 * gLift D.ell f z := by
    rw [hV0]
    change CascadeClasses.dd Ltr.t.vec
      (fun y : CascadeClasses.P3 ↦ PΘ y.1 * F y.2.1 * (fun a : BoussinesqBlowup.R2 ↦ f
          (D.ell⁻¹ • a)) y.2.2) z
        = deriv PΘ z.1 * F z.2.1 * f (D.ell⁻¹ • z.2.2)
    rw [SeparatedProductDeriv.dd_sep3 hPΘd hFd hgd]
    simp [Ltr.vec, CascadeClasses.ddA]
  have hder : deriv PΘ z.1 = deriv w z.1 * Θ z.1 + w z.1 * (ah z.1 * Ωh z.1) :=
    deriv_ramped hzI hPΘd (fun τ hτ ↦ (LevelDataOK.onI h.1 τ hτ).2.2.2.2.2.2.2.1)
      ((data_w h.1).contDiffAt.differentiableAt (by simp)) hΘ'
  have key := ah_sigma_add hak hkk
  change CascadeClasses.dd CascadeClasses.Ltr.t.vec (lvV Y 0) z
      + L.N * L.c1 z.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y 0) z = _
  rw [ hdt, hds, hder, hW0]
  dsimp only
  rw [hPΩw]
  field_simp
  linear_combination (w z.1 * Ωh z.1 * F z.2.1 * gLift D.ell f z) * key

/-- The ramp part of Lemma 5.5 for the vorticity: at every point whose time is in the window
`D.I`, `SomegaRamp = w' (N / σ) Ωh F'(s) f(a / ℓ)`. -/
theorem ramp_omega {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y)
    {z : CascadeClasses.P3} (hzI : z.1 ∈ D.I) :
    SomegaRamp L Y z = deriv w z.1 *
        (L.N / L.sigma * Ωh z.1) * deriv F z.2.1 * gLift D.ell f z := by
  have hz : z ∈ D.slab := D.mem_slab_of_I hzI
  have hL := coeffsOK_of_setting h
  have hY := niceFamily_trunc h
  have hN := LevelDataOK.N_ne h.1
  have hσ := LevelDataOK.sigma_ne h.1
  have hU := D.isOpen_slab
  have hzc : z.1 ∈ D.cdom := hz
  have hkk : ∀ t ∈ D.I, L.kap t * L.kinv t = 1 := fun t ht ↦
    data_kk h.1 t (D.I_subset_cdom ht)
  obtain ⟨-, -, -, -, -, -, hbh, hPΘw, _, -, hΩ'⟩ := LevelDataOK.onI h.1 z.1 hzI
  have hV0 := h.2.1.1
  have hW0 := h.2.1.2.1
  have hWg : Good D (lvW Y 0) := by
    have := (hY 0).2; rwa [lvW_truncLv_of_lt (Nat.succ_pos J)] at this
  have hmean : ∀ x ∈ D.slab, CascadeClasses.smean (lvW Y 0) x = 0 := fun x hx ↦ by
    have := trunc_W_mean_zero h 0 hx; rwa [lvW_truncLv_of_lt (Nat.succ_pos J)] at this
  have hF := data_F h.1
  have hFd : ∀ s : ℝ, DifferentiableAt ℝ F s := fun s ↦ hF.contDiffAt.differentiableAt (by simp)
  have hF'd : ∀ s : ℝ, DifferentiableAt ℝ (deriv F) s := fun s ↦
    ((hF.iterate_deriv 1).contDiffAt.differentiableAt (by simp))
  have hgd : ∀ a : BoussinesqBlowup.R2, DifferentiableAt ℝ (fun a : BoussinesqBlowup.R2 ↦ f
      (D.ell⁻¹ • a)) a :=
    fun a ↦ (((data_f h.1).comp (contDiff_const_smul D.ell⁻¹)).contDiffAt).differentiableAt
        (by simp)
  have hPΩd : ∀ y ∈ D.slab, DifferentiableAt ℝ PΩ y.1 := fun y hy ↦
    ((data_PΩ h.1).contDiffAt (D.isOpen_cdom.mem_nhds
        (show y.1 ∈ D.cdom from hy))).differentiableAt
      (by simp)
  have hPΘd : DifferentiableAt ℝ PΘ z.1 :=
    ((data_PΘ h.1).contDiffAt (D.isOpen_cdom.mem_nhds hzc)).differentiableAt (by simp)
  have hcar : EqOn (fun y : CascadeClasses.P3 ↦ L.N ^ 2 * L.kap y.1 *
      CascadeClasses.dd Ltr.s.vec (CascadeClasses.dd Ltr.s.vec (PsiLv L Y 0)) y)
      (fun y ↦ L.N / L.sigma * CascadeClasses.dd Ltr.s.vec (lvW Y 0) y) D.slab :=
    carrier_eqOn hL hN hσ hkk hWg hmean
  have hsW : EqOn (CascadeClasses.dd Ltr.s.vec (lvW Y 0))
      (fun y : CascadeClasses.P3 ↦ PΩ y.1 * deriv F y.2.1
        * (fun a : BoussinesqBlowup.R2 ↦ f (D.ell⁻¹ • a)) y.2.2) D.slab := by
    intro y hy
    rw [hW0]
    change CascadeClasses.dd Ltr.s.vec
      (fun y : CascadeClasses.P3 ↦ PΩ y.1 * F y.2.1 * (fun a : BoussinesqBlowup.R2 ↦ f
          (D.ell⁻¹ • a)) y.2.2) y
        = _
    rw [SeparatedProductDeriv.dd_sep3 (hPΩd y hy) (hFd _) (hgd _)]
    simp [Ltr.vec, CascadeClasses.ddA]
  have hdts : CascadeClasses.dd Ltr.t.vec (CascadeClasses.dd Ltr.s.vec (lvW Y 0)) z
      = deriv PΩ z.1 * deriv F z.2.1 * gLift D.ell f z := by
    rw [dd_congr hU hsW Ltr.t.vec hz, SeparatedProductDeriv.dd_sep3 (hPΩd z hz) (hF'd _) (hgd _)]
    simp [Ltr.vec, CascadeClasses.ddA, gLift]
  have hdsV : CascadeClasses.dd Ltr.s.vec
      (lvV Y 0) z = PΘ z.1 * deriv F z.2.1 * gLift D.ell f z := by
    rw [hV0]
    change CascadeClasses.dd Ltr.s.vec
      (fun y : CascadeClasses.P3 ↦ PΘ y.1 * F y.2.1 * (fun a : BoussinesqBlowup.R2 ↦ f
          (D.ell⁻¹ • a)) y.2.2) z
        = _
    rw [SeparatedProductDeriv.dd_sep3 hPΘd (hFd _) (hgd _)]
    simp [Ltr.vec, CascadeClasses.ddA, gLift]
  have hder : deriv PΩ z.1 = deriv w z.1 * Ωh z.1 + w z.1 * (bh z.1 * Θ z.1) :=
    deriv_ramped hzI (hPΩd z hz) (fun τ hτ ↦ (LevelDataOK.onI h.1 τ hτ).2.2.2.2.2.2.2.2.1)
      ((data_w h.1).contDiffAt.differentiableAt (by simp)) hΩ'
  change CascadeClasses.dd CascadeClasses.Ltr.t.vec
      (fun y : CascadeClasses.P3 ↦ L.N ^ 2 * L.kap y.1 *
      CascadeClasses.dd CascadeClasses.Ltr.s.vec (CascadeClasses.dd CascadeClasses.Ltr.s.vec
          (PsiLv L Y 0)) y) z
      - L.N * L.c2 z.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (lvV Y 0) z = _
  rw [dd_congr hU hcar Ltr.t.vec hz,
    GradedSumCalculus.dd_const_mul,
    hdts, hdsV, hder, hPΘw, hbh]
  field_simp
  ring

end AffineCore.Construction.Cascade.LevelExpansionCore

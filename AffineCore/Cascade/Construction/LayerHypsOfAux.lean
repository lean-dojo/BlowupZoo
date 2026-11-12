/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Induction
public import AffineCore.Cascade.Construction.LevelsOfLayerAux
import AffineCore.Cascade.Construction.HypFacets

/-!
# The layer hypotheses from the cascade hypotheses

`layerHyps_of_dataOK` and `layerHyps_of` assemble the hypotheses `LayerHyps` of layer `m` from the
base cascade hypotheses, the scales of the layer, the pins `LayerPins` that tie `L`, `Minv`, `ah`,
`bh` to the readout, and the level setting of Lemma 5.5. The other lemmas split the hypotheses they
need into single facts. `tube_subset_quarter` places the tube of the layer inside the ball of radius
`1/4`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.LayerHypsOfAux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses
open AffineCore.Cascade

section Proj

/-- `H2` gives the bounds and gauge control of the amplitude coefficients. -/
private theorem H2_A' {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb cj : ℕ → ℝ} {K : ℝ}
    (h : CascadeHypH2 W Lc P B ε N1 k S m Cb cj K) : CascadeHypH2A P N1 k S m cj := h.2.2.2.2.2.2

/-- `H8` gives the smoothness of the ramp, its vanishing up to planting and the smoothness of its
products with `Θ` and `OmegaHat`. -/
theorem H8_ramp {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (h : CascadeHypH8 W Lc P B ε N1 k S m) :
    ContDiff ℝ ∞ (S.ramp P N1 k m) ∧ (∀ t : ℝ, t ≤ S.tIn m → S.ramp P N1 k m t = 0) ∧
    ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.Theta m t) (Ioo 0 S.Tstar) ∧
    ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) (Ioo 0 S.Tstar) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hS, h0, -, -, hΘ, hΩ, -⟩ := h
  exact ⟨hS, h0, hΘ, hΩ⟩

end Proj

section LDOK

/-- The smoothness facts of `LevelDataOK`, gathered in one conjunction. -/
private theorem ldok_smooth {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiffOn ℝ ∞ Minv D.cdom ∧ ContDiffOn ℝ ∞ L.kap D.cdom ∧ ContDiffOn ℝ ∞ L.kinv D.cdom ∧
    (∀ j, ContDiffOn ℝ ∞ (L.cp j) D.cdom) ∧ (∀ j l, ContDiffOn ℝ ∞ (L.Cm j l) D.cdom) ∧
    (∀ j, ContDiffOn ℝ ∞ (L.Gt j) D.cdom) ∧ (∀ j, ContDiffOn ℝ ∞ (L.e1t j) D.cdom) ∧
    ContDiffOn ℝ ∞ ah D.cdom ∧ ContDiffOn ℝ ∞ bh D.cdom ∧
    ContDiffOn ℝ ∞ PΘ D.cdom ∧ ContDiffOn ℝ ∞ PΩ D.cdom ∧
    (∀ t ∈ D.cdom, L.kap t * L.kinv t = 1) := by
  obtain ⟨-, -, -, hMi, hk, hki, hco, -, -, ha, hb, hΘ, hΩ, -, hone, -⟩ := h
  exact ⟨hMi, hk, hki, fun j ↦ (hco j).1, fun j l ↦ (hco j).2.2.2 l, fun j ↦ (hco j).2.1,
    fun j ↦ (hco j).2.2.1, ha, hb, hΘ, hΩ, hone⟩

/-- The identities of `LevelDataOK` for `kap` and the coefficients on the window. -/
private theorem ldok_window {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ∀ t ∈ D.I, L.kap t = ‖ζ t‖ ^ 2 ∧ (∀ j, L.cp j t = (TwoScale.metricC (Minv t) L.p) j) ∧
      (∀ j l, L.Cm j l t = (TwoScale.metricC (Minv t) (BoussinesqBlowup.e l)) j) ∧
      (∀ j, L.Gt j t = (TwoScale.gTilde (M t) (G t)) j) ∧
      (∀ j, L.e1t j t = (TwoScale.eTilde (Minv t) 0) j) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hI, -⟩ := h
  intro t ht
  obtain ⟨-, hk, hco, -⟩ := hI t ht
  exact ⟨hk, fun j ↦ (hco j).1, fun j l ↦ (hco j).2.2.2 l, fun j ↦
      (hco j).2.1, fun j ↦ (hco j).2.2.1⟩

/-- The shape facts of `LevelDataOK` for the profile `F` and the bump `f`. -/
private theorem ldok_profiles {D : CascadeClasses.Frame} {L : LayerCoeffs}
    {M Minv : ℝ → Mat2} {ζ G : ℝ → R2}
    {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ}
    (h : LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh) :
    ContDiff ℝ ∞ F ∧ (∀ s : ℝ, F (-s) = -F s) ∧ Function.Periodic F (2 * π) ∧
    ContDiff ℝ ∞ f ∧ (∀ a : R2, f (-a) = f a) ∧ (∀ a : R2, ‖a‖ < 1 / 2 → f a = 1) ∧
    (∀ a : R2, 1 < ‖a‖ → f a = 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrest⟩ := h
  exact hrest

end LDOK

/-- The layer pins: `N`, `σ`, `p` of `L` are those of layer `m`, and `Minv`, `ah`, `bh` agree with
the readout on the window. -/
private theorem pins_split {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} (h : LayerPins P N1 k S m L Minv ah bh) :
    L.N = N P N1 m ∧ L.sigma = S.sigma (m - 1) ∧ L.p = S.p m ∧
    (∀ t ∈ S.Iwin m, Minv t = S.Minv m t) ∧ (∀ t ∈ S.Iwin m, ah t = aHat P N1 k S m t) ∧
    (∀ t ∈ S.Iwin m, bh t = S.bhat m t) := by
  obtain ⟨hN, hs, hp, hI⟩ := h
  exact ⟨hN, hs, hp, fun t ht ↦ (hI t ht).1, fun t ht ↦ (hI t ht).2.1, fun t ht ↦ (hI t ht).2.2⟩

/-- The scales of layer `m` written out field by field. -/
theorem scales_split {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ}
    {Sc : CascadeClasses.Scales} (h : IsLayerScales P N1 S m Sc) :
    Sc.t0 = 0 ∧ Sc.tin = S.tIn m ∧ Sc.Tstar = S.Tstar ∧ Sc.ell = ell P N1 m ∧
    Sc.piL = gaugePi P N1 m ∧ (∀ t : ℝ, Sc.wt t = ‖S.Ytop P N1 m t‖ / Sc.Ystar) ∧
    Sc.N = N P N1 m ∧ Sc.sigma = S.sigma (m - 1) ∧ Sc.p = S.p m := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, hN, hs, -, hp⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, hN, hs, hp⟩

/-- The window of the layer scales is the stage window. -/
theorem scales_I {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ}
    {Sc : CascadeClasses.Scales} (h : IsLayerScales P N1 S m Sc) : Sc.toFrame.I = S.Iwin m := by
  obtain ⟨-, h1, h2, -⟩ := scales_split h
  change Ico Sc.tin Sc.Tstar = Ico (S.tIn m) S.Tstar
  rw [h1, h2]

/-- The derivative part of `H4`: the amplitude vector is smooth on the window with
`|∂_t^b Ytop| ≤ Cprime b Π^b |Ytop|` for `b ≤ rStar k m`. -/
private theorem H4_deriv_split {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cprime : ℕ → ℝ} (h : CascadeHypH4Deriv P N1 k S m Cprime) :
    ContDiffOn ℝ ∞ (S.Ytop P N1 m) (S.Iwin m) ∧
    ∀ b : ℕ, b ≤ rStar k m → ∀ t ∈ S.Iwin m,
      ‖iteratedDerivWithin b (S.Ytop P N1 m) (S.Iwin m) t‖ ≤
        Cprime b * gaugePi P N1 m ^ b * ‖S.Ytop P N1 m t‖ :=
  h

/-- The propagator constant `CRdef W ε` is nonnegative, given the propagator bound of `H4`. -/
private theorem CR_nonneg_of {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Sc : CascadeClasses.Scales} {ah bh : ℝ → ℝ}
    (hSc : IsLayerScales P N1 S m Sc) (hH4p : CascadeHypH4Prop W P ε N1 k S m)
    (hah : ContDiffOn ℝ ∞ ah Sc.toFrame.cdom) (hbh : ContDiffOn ℝ ∞ bh Sc.toFrame.cdom)
    (haI : ∀ t ∈ Sc.toFrame.I, ah t = aHat P N1 k S m t)
    (hbI : ∀ t ∈ Sc.toFrame.I, bh t = S.bhat m t) : 0 ≤ CRdef W ε := by
  set D := Sc.toFrame
  have hA := contDiffOn_ampMatrix hah hbh
  have hb := LevelDataInstAux.propBound_of_layer W P ε N1 k S m Sc hSc hH4p (ampMatrix ah bh) hA
    (LevelDataInstAux.ampMatrix_eq_calA P N1 k S m haI hbI) (LevelDataOfAux.ldoR hA)
    (LevelDataOfAux.ldo_R_pre hA) D.tin D.tin_mem_I D.tin D.tin_mem_I le_rfl
  have hw := D.wt_pos D.tin D.tin_mem_I
  rw [mul_div_assoc, div_self (show Sc.wt D.tin ≠ 0 from hw.ne'), mul_one] at hb
  exact (norm_nonneg _).trans hb

/-- The layer hypotheses from the base cascade hypotheses, the layer scales, the pins, the bound
`Ystar ≤ thetaStar` and `LevelDataOK` for the layer. -/
theorem layerHyps_of_dataOK {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ}
    {K : ℝ} {Kmaster : ℕ → ℝ} {Sc : CascadeClasses.Scales} {L : LayerCoeffs} {Minv : ℝ → Mat2}
    {ah bh : ℝ → ℝ} (hW : W.Valid)
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (hSc : IsLayerScales P N1 S m Sc) (hpins : LayerPins P N1 k S m L Minv ah bh)
    (hY : Sc.Ystar ≤ thetaStar P N1 W.CTheta m)
    (hLD : LevelDataOK Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh) :
    LevelsOfLayerAux.LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh := by
  have hI := scales_I hSc
  have h2 := CascadeHypBase.h2 hbase
  obtain ⟨hYsm, hYb⟩ := H4_deriv_split (CascadeHypBase.h4 hbase).2
  obtain ⟨hrS, hr0, hPΘ, hPΩ⟩ := H8_ramp (CascadeHypBase.h8 hbase)
  obtain ⟨-, hkap, hkinv, hcp, hCm, hGt, he1, hah, hbh, -, -, hone⟩ := ldok_smooth hLD
  have hwin := ldok_window hLD
  obtain ⟨hF, hFodd, hFper, hf, hfev, hf1, hf0⟩ := ldok_profiles hLD
  obtain ⟨hN, hsig, hp, hMinv, haI, hbI⟩ := pins_split hpins
  have haI' : ∀ t ∈ Sc.toFrame.I, ah t = aHat P N1 k S m t := fun t ht ↦ haI t (hI ▸ ht)
  have hbI' : ∀ t ∈ Sc.toFrame.I, bh t = S.bhat m t := fun t ht ↦ hbI t (hI ▸ ht)
  exact
    { hSc := hSc
      hB := (CascadeHypBase.h1 hbase).2
      hF := hF, hFodd := hFodd, hFper := hFper, hf := hf, hfev := hfev, hf1 := hf1, hf0 := hf0
      hH2c := CascadeHypH2.coeff h2, hH2z := CascadeHypH2.zeta h2, hH2A := H2_A' h2, hramp :=
        CascadeHypH2.ramp h2
      hH4p := (CascadeHypBase.h4 hbase).1, hYsm := hYsm, hYb := hYb, hY := hY
      hrampS := hrS, hramp0 := hr0, hPΘ := hPΘ, hPΩ := hPΩ
      hz := hW.zetaLo_pos
      hCR := CR_nonneg_of hSc (CascadeHypBase.h4 hbase).1 hah hbh haI' hbI'
      hkap := hkap, hkinv := hkinv, hcp := hcp, hCm := hCm, hGt := hGt, he1 := he1
      hah := hah, hbh := hbh, hone := hone
      hkapI := fun t ht ↦ (hwin t ht).1
      hcpI := fun t ht ↦ (hwin t ht).2.1
      hCmI := fun t ht ↦ (hwin t ht).2.2.1
      hGtI := fun t ht ↦ (hwin t ht).2.2.2.1
      he1I := fun t ht ↦ (hwin t ht).2.2.2.2
      hN := hN, hsig := hsig, hp := hp
      hMinv := fun t ht ↦ hMinv t (hI ▸ ht)
      haI := haI', hbI := hbI' }

/-- The layer hypotheses from the base cascade hypotheses and the level setting of the layer. -/
theorem layerHyps_of {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} {Sc : CascadeClasses.Scales} {L : LayerCoeffs} {Minv : ℝ → Mat2}
    {ah bh : ℝ → ℝ} {Y : ℕ → LevelPair} (hW : W.Valid)
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (hSc : IsLayerScales P N1 S m Sc) (hpins : LayerPins P N1 k S m L Minv ah bh)
    (hY : Sc.Ystar ≤ thetaStar P N1 W.CTheta m)
    (hLS : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y) :
    LevelsOfLayerAux.LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh :=
  layerHyps_of_dataOK hW hbase hSc hpins hY hLS.1

/-- In the level setting of a layer, level zero is the pair `V0of`, `W0of`. -/
theorem levelEqs_h0 {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Sc : CascadeClasses.Scales} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ G : ℝ → R2}
    {w Θ Ωh : ℝ → ℝ} {ah bh : ℝ → ℝ} {Jm : ℕ} {Y : ℕ → LevelPair}
    (hLS : LevelSetting Sc.toFrame L M Minv ζ G w Θ Ωh (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh Jm Y) :
    Y 0 = (LevelsOfLayerAux.V0of P N1 k S m Sc, LevelsOfLayerAux.W0of P N1 k S m Sc) :=
  Prod.ext hLS.2.1.1 hLS.2.1.2.1

/-- In the level setting, each level `1 ≤ n ≤ J` solves its forced system. -/
theorem levelEqs_hsol {D : CascadeClasses.Frame} {L : LayerCoeffs}
    {M Minv : ℝ → Mat2} {ζ G : ℝ → R2}
    {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {Jm : ℕ} {Y : ℕ → LevelPair}
    (hLS : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh Jm Y) :
    ∀ n : ℕ, 1 ≤ n → n ≤ Jm → SolvesForced D ah bh (fPair L Y n) (yPair Y n) :=
  hLS.2.1.2.2

/-- In the level setting, the inverse flow map is smooth on the time domain. -/
theorem Minv_smooth {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ G : ℝ → R2}
    {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {Jm : ℕ} {Y : ℕ → LevelPair}
    (hLS : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh Jm Y) :
    ContDiffOn ℝ ∞ Minv D.cdom :=
  (ldok_smooth hLS.1).1

/-- The nesting part of `H6` puts the tube of layer `m` in the ball of radius `1/4`. -/
private theorem tube_subset_quarter_of_nesting {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout}
    {m : ℕ} {K : ℝ} (h : CascadeHypH6Nesting P N1 S m K) :
    ∀ t ∈ S.Iwin m, TwoScale.tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4) :=
  fun t ht ↦ (h t ht).2.2.2.2.2.2.1

/-- The cascade hypotheses put the tube of layer `m` in the ball of radius `1/4` on the window. -/
theorem tube_subset_quarter {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ} {Θb Ψb : ℝ → R2 → ℝ}
    (h : CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster Θb Ψb) :
    ∀ t ∈ S.Iwin m, TwoScale.tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4) :=
  tube_subset_quarter_of_nesting h.2.1

end AffineCore.Construction.Cascade.LayerHypsOfAux

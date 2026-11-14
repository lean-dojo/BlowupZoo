/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Construction.LevelsOfLayerAux
import AffineCore.Cascade.Construction.LevelFamilyAux
import AffineCore.Cascade.Construction.LevelDataOfAux
import AffineCore.Cascade.Construction.Decomp
import CAS.CEGA

/-!
# Level data for every order

The bounds of the cascade hypotheses hold up to the order `rStar k m` only, but the readout
quantities are smooth with bounded derivatives of every order on the stage window
(`AllOrderHyps`), and the boundedness and force parts of the cascade lemma (`casc_i_bdd_m_aux`,
`ForcesAllOrdersMemAux`) use level bounds at every order. From this, `allOrders_datum''` and
`allOrders_datum'` build, for every order `R ≥ 2J - 1`, level data with unit weight whose levels are
the given family `Y`, with the level invariants and parities up to `J`. The helpers turn all order
bounds into gauge control (`piControlled_of_allOrders`, `coeffBudgets_of_allOrders`,
`acoefBudgets_of_allOrders`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.LevelDataAllOrders

open AffineCore AffineCore.Cascade AffineCore.Framework.Cascade AffineCore.CascadeClasses
    AffineCore.Ladders
open AffineCore.Construction.Cascade.LevelDataOfAux AffineCore.Construction.Cascade.LevelsOfLayerAux
open AffineCore.Construction.Cascade.LevelDataInstAux
    AffineCore.Construction.Cascade.LevelZeroInputsAux
open AffineCore.Construction.Cascade.UniversalOfAux AffineCore.Construction.Cascade.FamilyLeavesAux
open AffineCore.Construction.Cascade.LevelFamilyAux AffineCore.Construction.Cascade.Decomp

/-- `f` is smooth on `I` and each of its derivatives within `I` is bounded there. -/
@[expose] def AllOrderBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (I : Set ℝ)
    (f : ℝ → E) : Prop :=
  ContDiffOn ℝ ∞ f I ∧ ∀ b : ℕ, ∃ K : ℝ, ∀ t ∈ I, ‖iteratedDerivWithin b f I t‖ ≤ K

/-- `SmoothBoundedOn` on the stage window gives all order bounds there. -/
theorem allOrderBounds_of_smoothBoundedOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : SkeletonReadout} {m : ℕ} {X : ℝ → E} (h : Cascade.SmoothBoundedOn S m X) :
    AllOrderBounds (S.Iwin m) X := ⟨h.1, h.2⟩

/-- A function with all order bounds on `[t₁, T)` is gauge controlled at every order, for any
positive size `S` and gauge `P`, with suitable constants. -/
theorem piControlled_of_allOrders {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₁ T : ℝ} {f : ℝ → E}
    (h : AllOrderBounds (Ico t₁ T) f) {S P : ℝ} (hS : 0 < S) (hP : 0 < P) :
    ∃ C : ℕ → ℝ, ∀ n, IsPiControlled C n t₁ T f S P := by
  classical
  obtain ⟨hs, hb⟩ := h
  choose K hK using hb
  refine ⟨fun b ↦ K b / (P ^ b * S), fun n ↦ ⟨hs, fun b _ t ht ↦ ?_⟩⟩
  have : K b / (P ^ b * S) * P ^ b * S = K b := by field_simp
  rw [this]
  exact hK b t ht

/-- Gauge control persists when the constants are increased. -/
private theorem piControlled_mono_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₁ T : ℝ} {f : ℝ → E}
    {C C' : ℕ → ℝ} {n : ℕ} {S P : ℝ} (h : IsPiControlled C n t₁ T f S P) (hS : 0 ≤ S) (hP : 0 ≤ P)
    (hC : ∀ b, C b ≤ C' b) : IsPiControlled C' n t₁ T f S P :=
  h.piMonoEnvelope (fun b _ ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC b) (pow_nonneg hP b)) hS)

/-- All order bounds on the readout coefficients give one constant sequence `Cb` with which they are
gauge controlled at every order, with the sizes the cascade hypotheses use. -/
private theorem coeffBudgets_of_allOrders {t₁ T Pg ck : ℝ} (hPg : 0 < Pg) (hck : 0 < ck)
    {fK : ℝ → ℝ} {fP fG fE : ℝ → R2}
    {fM : ℝ → Mat2} (hK : AllOrderBounds (Ico t₁ T) fK) (hP : AllOrderBounds (Ico t₁ T) fP)
    (hM : AllOrderBounds (Ico t₁ T) fM) (hG : AllOrderBounds (Ico t₁ T) fG)
    (hE : AllOrderBounds (Ico t₁ T) fE) :
    ∃ Cb : ℕ → ℝ, ∀ R,
      IsPiControlled Cb R t₁ T fG (Pg ^ 2) Pg ∧ IsPiControlled Cb R t₁ T fM Pg Pg ∧
      IsPiControlled Cb R t₁ T fP Pg Pg ∧
      IsPiControlled Cb R t₁ T fE Pg Pg ∧ IsPiControlled Cb R t₁ T fK ck Pg := by
  obtain ⟨C1, h1⟩ := piControlled_of_allOrders hG (pow_pos hPg 2) hPg
  obtain ⟨C2, h2⟩ := piControlled_of_allOrders hM hPg hPg
  obtain ⟨C3, h3⟩ := piControlled_of_allOrders hP hPg hPg
  obtain ⟨C4, h4⟩ := piControlled_of_allOrders hE hPg hPg
  obtain ⟨C5, h5⟩ := piControlled_of_allOrders hK hck hPg
  refine ⟨fun b ↦ max (max (max (max (C1 b) (C2 b)) (C3 b)) (C4 b)) (C5 b), fun R ↦
      ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact piControlled_mono_const (h1 R) (pow_nonneg hPg.le 2) hPg.le (fun b ↦ by simp)
  · exact piControlled_mono_const (h2 R) hPg.le hPg.le (fun b ↦ by simp)
  · exact piControlled_mono_const (h3 R) hPg.le hPg.le (fun b ↦ by simp)
  · exact piControlled_mono_const (h4 R) hPg.le hPg.le (fun b ↦ by simp)
  · exact piControlled_mono_const (h5 R) hck.le hPg.le (fun b ↦ by simp)

/-- All order bounds on `aR` and `bR` give one constant sequence with which both are gauge
controlled at every order. -/
private theorem acoefBudgets_of_allOrders {t₁ T Pg : ℝ} (hPg : 0 < Pg) {aR bR : ℝ → ℝ}
    (ha : AllOrderBounds (Ico t₁ T) aR)
    (hb : AllOrderBounds (Ico t₁ T) bR) :
    ∃ c : ℕ → ℝ, ∀ R, IsPiControlled c R t₁ T aR Pg Pg ∧ IsPiControlled c R t₁ T bR Pg Pg := by
  obtain ⟨Ca, hCa⟩ := piControlled_of_allOrders ha hPg hPg
  obtain ⟨Cb, hCb⟩ := piControlled_of_allOrders hb hPg hPg
  exact ⟨fun j ↦ max (Ca j) (Cb j), fun R ↦
    ⟨piControlled_mono_const (hCa R) hPg.le hPg.le (fun b ↦ le_max_left _ _),
      piControlled_mono_const (hCb R) hPg.le hPg.le (fun b ↦ le_max_right _ _)⟩⟩

/-- The scales `Sc` with the weight replaced by 1. -/
@[expose] def ldoUnitWt (Sc : Scales) : Scales :=
  { Sc with wt := fun _ ↦ 1, wt_pos := fun _ _ ↦ one_pos, wt_le_one := fun _ _ ↦ le_rfl }

/-- `Ystar ≤ max (Ystar N^(7/8)) 1 · N^(-7/8)`, so an amplitude ratio for `Ystar` always exists. -/
private theorem ystar_le_unit (Sc : Scales) :
    Sc.Ystar ≤ max (Sc.Ystar * Sc.N ^ ((7 : ℝ) / 8)) 1 * Sc.N ^ (-(7 / 8 : ℝ)) := by
  have hN : 0 < Sc.N := zero_lt_one.trans Sc.one_lt_N
  have hpow : 0 < Sc.N ^ (-(7 / 8 : ℝ)) := Real.rpow_pos_of_pos hN _
  have hmul : Sc.N ^ ((7 : ℝ) / 8) * Sc.N ^ (-(7 / 8 : ℝ)) = 1 := by cas
  calc Sc.Ystar = Sc.Ystar * Sc.N ^ ((7 : ℝ) / 8) * Sc.N ^
        (-(7 / 8 : ℝ)) := by rw [mul_assoc, hmul, mul_one]
    _ ≤ max (Sc.Ystar * Sc.N ^ ((7 : ℝ) / 8)) 1 * Sc.N ^ (-(7 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le

/-- The skeleton quantities of stage `m` that are smooth with bounded derivatives of every order on
the stage window: the ramp, the amplitude vector, `aHat`, `bhat`, `kap`, the metric, the metric
applied to `p`, the transported gradient and unit vector, together with `0 < zetaHi`. -/
structure AllOrderHyps (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (m : ℕ) : Prop where
  /-- The ramp is smooth and bounded with all derivatives on the window. -/
  aoW : Cascade.SmoothBoundedOn S m (S.ramp P N1 k m)
  /-- The amplitude vector `Ytop` is smooth and bounded with all derivatives on the window. -/
  aoY : Cascade.SmoothBoundedOn S m (S.Ytop P N1 m)
  /-- The coefficient `aHat` is smooth and bounded with all derivatives on the window. -/
  aoA : Cascade.SmoothBoundedOn S m (Cascade.aHat P N1 k S m)
  /-- The coefficient `bhat` is smooth and bounded with all derivatives on the window. -/
  aoB : Cascade.SmoothBoundedOn S m (S.bhat m)
  /-- `kap = |ζ|²` is smooth and bounded with all derivatives on the window. -/
  aoK : Cascade.SmoothBoundedOn S m (Cascade.kap S m)
  /-- The metric is smooth and bounded with all derivatives on the window. -/
  aoM : Cascade.SmoothBoundedOn S m (Cascade.metric S m)
  /-- The metric applied to `p` is smooth and bounded with all derivatives on the window. -/
  aoP : Cascade.SmoothBoundedOn S m (Cascade.metricP S m)
  /-- The transported gradient below is smooth and bounded with all derivatives on the window. -/
  aoG : Cascade.SmoothBoundedOn S m (Cascade.gTil P N1 k S m)
  /-- The transported unit vector is smooth and bounded with all derivatives on the window. -/
  aoE : Cascade.SmoothBoundedOn S m (Cascade.eOneTilde S m)
  /-- The upper window for `|ζ|` is positive. -/
  hzhi : 0 < W.zetaHi

/-- A solution of the forced amplitude system for the scales `Sc` is one for the unit weight scales.
-/
private theorem solvesForced_unitWt {Sc : CascadeClasses.Scales} {ah bh : ℝ → ℝ} {f y : P3 → R2}
    (h : SolvesForced Sc.toFrame ah bh f y) : SolvesForced (ldoUnitWt Sc).toFrame ah bh f y :=
  ⟨h.ode, h.planted, h.off⟩

/-- For every order `R ≥ 2J - 1` there is level data with unit weight and order `R` whose levels up
to `J` are the family `Y` (level zero from the datum, later levels solving the forced system), with
the level invariants and parities up to `J`, the source builders of `fieldsOf L`, the three leaves
and parity leaves, and coefficient bounds `CoeffMem`. -/
theorem allOrders_datum'' (h52f : ClassAlgebraStatement) {W : LemmaSWindows} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ}
    {Sc : CascadeClasses.Scales}
    {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) (A : AllOrderHyps W P N1 k S m)
    {Y : ℕ → LevelPair} {J : ℕ}
    (h0 : Y 0 = (V0of P N1 k S m Sc, W0of P N1 k S m Sc))
    (hsol : ∀ n, 1 ≤ n → n ≤ J → SolvesForced Sc.toFrame ah bh (fPair L Y n) (yPair Y n)) :
    ∀ R, 2 * J ≤ R + 1 → ∃ C : LevelData, C.S = ldoUnitWt Sc ∧ C.rstar = R ∧
      (∀ n, n ≤ J → Y n = C.levels n) ∧ (∀ n, n ≤ J → C.LevelOK Y n) ∧
      (∀ n, n ≤ J → LevelData.ParityOK Y n) ∧
      C.Stheta = Construction.Cascade.Stheta C.S (fieldsOf L) ∧
      C.Stomega = Construction.Cascade.Stomega C.S (fieldsOf L) ∧
      C.calZ = Construction.Cascade.calZ C.S (fieldsOf L) ∧
      (C.LeafZ ∧ C.LeafTheta ∧ C.LeafOmega) ∧
      (C.ParityLeafZ ∧ C.ParityLeafTheta ∧ C.ParityLeafOmega) ∧
      ∃ kap Cbar : ℕ → ℝ, CoeffMem C (fieldsOf L) kap Cbar := by
  intro R hJR
  have hFr := H.hSc.1
  have ht0 : (ldoUnitWt Sc).t0 = 0 := hFr.1
  have htin : (ldoUnitWt Sc).tin = S.tIn m := hFr.2.1
  have hT : (ldoUnitWt Sc).Tstar = S.Tstar := hFr.2.2.1
  have hpi : (ldoUnitWt Sc).piL = gaugePi P N1 m := hFr.2.2.2.2.1
  have hPi : 0 < gaugePi P N1 m := by rw [← hpi]; exact (ldoUnitWt Sc).piL_pos
  have hck : 0 < W.zetaHi ^ 2 := pow_pos A.hzhi 2
  obtain ⟨Cb', hCb'⟩ := coeffBudgets_of_allOrders hPi hck (allOrderBounds_of_smoothBoundedOn A.aoK)
    (allOrderBounds_of_smoothBoundedOn A.aoP) (allOrderBounds_of_smoothBoundedOn A.aoM)
    (allOrderBounds_of_smoothBoundedOn A.aoG) (allOrderBounds_of_smoothBoundedOn A.aoE)
  obtain ⟨cj', hcj'⟩ := acoefBudgets_of_allOrders hPi (allOrderBounds_of_smoothBoundedOn A.aoA)
    (allOrderBounds_of_smoothBoundedOn A.aoB)
  set Sc₁ : Scales := ldoUnitWt Sc
  have hCR : 0 ≤ Real.exp (Sc₁.piL * Sc₁.piL) := (Real.exp_pos _).le
  set U : UniversalData := universalOfAO P B H.hB (aoConst A.aoW.2 (gaugePi P N1 m) 1) Cb'
    (aoConst A.aoY.2 (gaugePi P N1 m) Sc₁.Ystar) cj' (Real.exp (Sc₁.piL * Sc₁.piL)) hCR
      CRc (W.zetaLo ^ 2)
    (pow_pos H.hz 2) (max (Sc₁.Ystar * Sc₁.N ^ ((7 : ℝ) / 8)) 1) (le_max_right _ _)
  have hA : ContDiffOn ℝ ∞ (ampMatrix ah bh) Sc₁.toFrame.cdom := contDiffOn_ampMatrix H.hah H.hbh
  have hab := acoef_budget_at P N1 k S m R cj' Sc₁ U htin hT hpi
    (fun j ↦ universalOfAO_cbar H.hB _ Cb' _ cj' hCR CRc (pow_pos H.hz 2) (le_max_right _ _) le_rfl)
    (hcj' R).1 (hcj' R).2
  have hlz := lz_unitWt P B N1 k S m Sc₁ ht0 htin hT hpi (fun _ ↦ rfl) H.hB H.hF H.hFodd
      H.hFper H.hf H.hfev
    H.hf1 H.hf0 A.aoW H.hrampS H.hramp0 H.hPΘ H.hPΩ A.aoY Cb' cj'
      (Real.exp (Sc₁.piL * Sc₁.piL)) hCR CRc
    (W.zetaLo ^ 2) (pow_pos H.hz 2) (max (Sc₁.Ystar * Sc₁.N ^ ((7 : ℝ) / 8)) 1) (le_max_right _ _) R
  have hin :
      LevelDataInputs (ldoGeom Sc₁ (fieldsOf L) ah bh hA (V0of P N1 k S m Sc₁)
        (W0of P N1 k S m Sc₁)) U R :=
    ldo_inputs_of Sc₁ (fieldsOf L) H.hah H.hbh H.haI H.hbI U hab.1 hab.2
      (propBound_unitWt' (ldo_R_pre hA) Sc₁.piL_pos.le
        (ampMatrix_norm_le_of_layer P N1 k S m cj Sc₁ htin hT hpi H.haI H.hbI H.hH2A) (fun _ ↦ rfl))
      (ystar_le_unit Sc₁) hlz
  have hb := coeff_bundle_at h52f W P N1 k S m R Cb' Sc₁ L Minv U htin hT hpi
    (fun r b hb ↦ universalOfAO_Cbar H.hB _ Cb' _ cj' hCR CRc (pow_pos H.hz 2)
      (le_max_right _ _) hb)
    H.hkap H.hcp H.hCm H.hGt H.he1 H.hone H.hkapI H.hcpI H.hCmI H.hGtI H.he1I H.hp H.hMinv
    (hCb' R).1 (hCb' R).2.1 (hCb' R).2.2.1 (hCb' R).2.2.2.1 (hCb' R).2.2.2.2 H.hH2z H.hz
  set kapS : ℕ → ℝ := kapRec (W.zetaLo ^ 2)⁻¹ (W.zetaHi ^ 2) U.Cbar
  have hkap0 : ∀ r, 0 ≤ kapS r :=
    ldo_kapRec_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _) (fun b ↦ U.Cbar_nonneg b)
  set LC : LeafConsts := FamilyLeavesAux.leafConstsOf kapS U.Cbar U.Ybr hkap0
      (fun r ↦ U.Cbar_nonneg r)
    U.Ybr_nonneg
  set C : LevelData := levelDataOf _ U LC R hin
  have hm : CoeffMem C (fieldsOf L) kapS U.Cbar :=
    ⟨hkap0, fun r ↦ U.Cbar_nonneg r, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
  have hl : C.LeafZ ∧ C.LeafTheta ∧ C.LeafOmega := familyLeaves_fl C (fieldsOf L) hm rfl rfl rfl rfl
  have hp : C.ParityLeafZ ∧ C.ParityLeafTheta ∧ C.ParityLeafOmega :=
    familyParity_fl C (fieldsOf L) rfl rfl rfl
  have hN0 : Sc₁.N ≠ 0 := (zero_lt_one.trans Sc₁.one_lt_N).ne'
  have hs0 : Sc₁.sigma ≠ 0 := (zero_lt_one.trans_le Sc₁.one_le_sigma).ne'
  have hagree : CoeffsAgree Sc₁.toFrame Sc₁ L (fieldsOf L) :=
    coeffsAgree_fieldsOf (H.hN.trans H.hSc.2.1.symm) (H.hsig.trans H.hSc.2.2.1.symm)
      (H.hp.trans H.hSc.2.2.2.2.symm) H.hone hN0 hs0
  have hreg : CoeffsRegular Sc₁.toFrame L :=
    ⟨H.hkinv, H.hkap, fun j ↦ ⟨H.hcp j, H.hGt j, H.he1 j, fun l ↦ H.hCm j l⟩⟩
  have hY : ∀ n, n ≤ J → Y n = C.levels n :=
    lf_levels_eq_of_layer hA hin hl.1 hl.2.1 hl.2.2 hagree hreg hJR h0 (fun n hn hnJ ↦
      solvesForced_unitWt (hsol n hn hnJ))
  exact ⟨C, rfl, rfl, hY, ldo_levelOK_of_eq C hl.1 hl.2.1 hl.2.2 hY,
      ldo_parityOK_of_eq C hp.1 hp.2.1 hp.2.2 hY,
    rfl, rfl, rfl, hl, hp, kapS, U.Cbar, hm⟩

/-- The part of `allOrders_datum''` that later steps use: level data of every order `R ≥ 2J - 1`
with the levels `Y`, their invariants and parities up to `J`, and coefficient bounds. -/
theorem allOrders_datum' (h52f : ClassAlgebraStatement) {W : LemmaSWindows} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ}
    {Sc : CascadeClasses.Scales}
    {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) (A : AllOrderHyps W P N1 k S m)
    {Y : ℕ → LevelPair} {J : ℕ}
    (h0 : Y 0 = (V0of P N1 k S m Sc, W0of P N1 k S m Sc))
    (hsol : ∀ n, 1 ≤ n → n ≤ J → SolvesForced Sc.toFrame ah bh (fPair L Y n) (yPair Y n)) :
    ∀ R, 2 * J ≤ R + 1 → ∃ C : LevelData, C.S = ldoUnitWt Sc ∧ C.rstar = R ∧
      (∀ n, n ≤ J → Y n = C.levels n) ∧ (∀ n, n ≤ J → C.LevelOK Y n) ∧
      (∀ n, n ≤ J → LevelData.ParityOK Y n) ∧
      ∃ kap Cbar : ℕ → ℝ, CoeffMem C (fieldsOf L) kap Cbar := by
  intro R hJR
  obtain ⟨C, hS, hR, hY, hok, hpar, -, -, -, -, -, hm⟩ :=
    allOrders_datum'' h52f CRc H A h0 hsol R hJR
  exact ⟨C, hS, hR, hY, hok, hpar, hm⟩

end AffineCore.Construction.Cascade.LevelDataAllOrders

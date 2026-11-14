/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.AmpMatrix
import AffineCore.Cascade.Framework.PropagatorExists
public import AffineCore.Cascade.Construction.Builders
public import AffineCore.Gauge.Framework.Ladder.PiControl

/-!
# Building the level data of a layer

The framework's `LevelData` bundles the geometry of a layer, the universal constants, the leaf
constants and the facts the level recursion needs. `levelDataOf` builds it from the geometry and the
facts `LevelDataInputs`, and `ldo_inputs_of` supplies these from the smooth amplitude coefficients
`ah`, `bh`, their bounds on the window, a propagator bound and the inputs of level zero
`LevelZeroInputs`. The propagator itself is chosen by `ldoR`. Gauge control of the readout
coefficients turns into time class bounds (`ldo_TMem_of_piControl` and its coordinate forms,
`ldo_TMem_kinv` for `1 / kap` through Lemma 5.2 (f), and `ldo_coeff_bundle`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2 e)

namespace AffineCore.Construction.Cascade.LevelDataOfAux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The facts that turn a level geometry into level data: a propagator with constant `CR`, the bound
`Ystar ≤ Ybr N^(-7/8)`, derivative bounds on the amplitude matrix, and the class bounds, flat core,
periodicity and parities of the level zero pair `V0`, `W0`. -/
structure LevelDataInputs (G : LevelGeom) (U : UniversalData) (rstar : ℕ) : Prop where
  /-- The propagator of the amplitude system with weight bound `CR`. -/
  ldi_prop : Propagator G.S.toFrame G.Acoef G.R U.CR
  /-- The amplitude scale is at most `Ybr N^(-7/8)`. -/
  ldi_Ystar : G.S.Ystar ≤ U.Ybr * G.S.N ^ (-(7 : ℝ) / 8)
  /-- The `j`-th derivative of the amplitude matrix is at most `2 cbar j piL^(j+1)` on the window.
  -/
  ldi_Acoef : ∀ j : ℕ, j ≤ rstar → ∀ t ∈ G.S.toFrame.I,
    ‖iteratedDeriv j G.Acoef t‖ ≤ 2 * U.cbar j * G.S.piL ^ (j + 1)
  /-- The temperature of level 0 lies in the class `Y0Mem` with amplitude `Eseq r Ystar`. -/
  ldi_V0 : ∀ r, r + 1 ≤ rstar → Y0Mem G.S.toFrame G.S.wt (U.Eseq r * G.S.Ystar) r G.V0
  /-- The vorticity of level 0 lies in the class `Y0Mem` with amplitude `Eseq r Ystar`. -/
  ldi_W0 : ∀ r, r + 1 ≤ rstar → Y0Mem G.S.toFrame G.S.wt (U.Eseq r * G.S.Ystar) r G.W0
  /-- The slow derivatives of the temperature of level 0 vanish on the flat core. -/
  ldi_V0core : ∀ k, FlatCore G.S.toFrame (dd (Ltr.a k).vec G.V0)
  /-- The slow derivatives of the vorticity of level 0 vanish on the flat core. -/
  ldi_W0core : ∀ k, FlatCore G.S.toFrame (dd (Ltr.a k).vec G.W0)
  /-- The temperature of level 0 is `s` periodic. -/
  ldi_V0per : SPeriodic G.V0
  /-- The vorticity of level 0 is `s` periodic. -/
  ldi_W0per : SPeriodic G.W0
  /-- The temperature of level 0 is odd in `s`. -/
  ldi_V0s : ∀ x : P3, G.V0 (x.1, -x.2.1, x.2.2) = -G.V0 x
  /-- The vorticity of level 0 is odd in `s`. -/
  ldi_W0s : ∀ x : P3, G.W0 (x.1, -x.2.1, x.2.2) = -G.W0 x
  /-- The temperature of level 0 is even in `a`. -/
  ldi_V0a : ∀ x : P3, G.V0 (x.1, x.2.1, -x.2.2) = G.V0 x
  /-- The vorticity of level 0 is even in `a`. -/
  ldi_W0a : ∀ x : P3, G.W0 (x.1, x.2.1, -x.2.2) = G.W0 x

/-- The level data made of a geometry, universal constants, leaf constants, an order `rstar` and the
inputs `LevelDataInputs`. -/
@[expose] def levelDataOf (G : LevelGeom) (U : UniversalData) (LC : LeafConsts) (rstar : ℕ)
    (h : LevelDataInputs G U rstar) : LevelData where
  toLevelGeom := G
  U := U
  LC := LC
  prop := h.ldi_prop
  rstar := rstar
  hYstar := h.ldi_Ystar
  hAcoef := h.ldi_Acoef
  hV0 := h.ldi_V0
  hW0 := h.ldi_W0
  hV0core := h.ldi_V0core
  hW0core := h.ldi_W0core
  hV0per := h.ldi_V0per
  hW0per := h.ldi_W0per
  hV0s := h.ldi_V0s
  hW0s := h.ldi_W0s
  hV0a := h.ldi_V0a
  hW0a := h.ldi_W0a

/-- The level invariants at `j` only depend on the level `j` of the family. -/
private theorem ldo_levelOK_congr (C : LevelData) {F F' : ℕ → Pair} {j : ℕ} (h : F' j = F j)
    (hOK : C.LevelOK F j) :
    C.LevelOK F' j where
  memV := by rw [h]; exact hOK.memV
  memW := by rw [h]; exact hOK.memW
  coreV := by rw [h]; exact hOK.coreV
  coreW := by rw [h]; exact hOK.coreW
  flatV := by rw [h]; exact hOK.flatV
  flatW := by rw [h]; exact hOK.flatW

/-- The level parities at `j` only depend on the level `j` of the family. -/
private theorem ldo_parityOK_congr {F F' : ℕ → Pair} {j : ℕ} (h : F' j = F j)
    (hP : LevelData.ParityOK F j) :
    LevelData.ParityOK F' j where
  sV := by rw [h]; exact hP.sV
  sW := by rw [h]; exact hP.sW
  aV := by rw [h]; exact hP.aV
  aW := by rw [h]; exact hP.aW
  pV := by rw [h]; exact hP.pV
  pW := by rw [h]; exact hP.pW

/-- A family that agrees with the cascade levels up to `J` satisfies the level invariants up to `J`,
given the three leaves. -/
theorem ldo_levelOK_of_eq (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega)
    {Y : ℕ → Pair} {J : ℕ} (hY : ∀ n, n ≤ J → Y n = C.levels n) : ∀ n, n ≤ J → C.LevelOK Y n :=
  fun n hn ↦ ldo_levelOK_congr C (hY n hn) (C.levelOK_all hZ hθ hω C.levels_isCascade n)

/-- A family that agrees with the cascade levels up to `J` has the level parities up to `J`, given
the three parity leaves. -/
theorem ldo_parityOK_of_eq (C : LevelData) (hZp : C.ParityLeafZ) (hθ : C.ParityLeafTheta)
    (hω : C.ParityLeafOmega)
    {Y : ℕ → Pair} {J : ℕ} (hY : ∀ n, n ≤ J → Y n = C.levels n) : ∀ n, n ≤ J →
    LevelData.ParityOK Y n :=
  fun n hn ↦ ldo_parityOK_congr (hY n hn)
    (C.parity_all hZp hθ hω C.levels_isCascade (n + 1) n (Nat.lt_succ_self n))

/-- A smooth function on the time domain that agrees with `g` on the window has the derivatives of
`g` within the window there. -/
private theorem ldo_iteratedDeriv_eq_within {D : Frame} {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f D.cdom)
    (hfg : EqOn f g D.I) (j : ℕ) {t : ℝ} (ht : t ∈ D.I) :
    iteratedDeriv j f t = iteratedDerivWithin j g D.I t := by
  have hcd : ContDiffAt ℝ ∞ f t := hf.contDiffAt (D.isOpen_cdom.mem_nhds (D.I_subset_cdom ht))
  have hU : UniqueDiffOn ℝ D.I := uniqueDiffOn_Ico D.tin D.Tstar
  rw [← iteratedDerivWithin_eq_iteratedDeriv hU (hcd.of_le (by exact_mod_cast le_top)) ht]
  exact iteratedDerivWithin_congr hfg ht

/-- Bounds `c j piL^(j+1)` on the derivatives of `ah` and `bh` within the window give the bound
`2 c j piL^(j+1)` on the derivatives of the amplitude matrix `ampMatrix ah bh`. -/
private theorem ldo_Acoef_of {D : Frame} {ah bh aR bR : ℝ → ℝ} {c : ℕ → ℝ} {rstar : ℕ}
    (hah : ContDiffOn ℝ ∞ ah D.cdom) (hbh : ContDiffOn ℝ ∞ bh D.cdom)
    (haI : EqOn ah aR D.I) (hbI : EqOn bh bR D.I)
    (hA : ∀ j ≤ rstar, ∀ t ∈ D.I, ‖iteratedDerivWithin j aR D.I t‖ ≤ c j * D.piL ^ j * D.piL)
    (hB : ∀ j ≤ rstar, ∀ t ∈ D.I, ‖iteratedDerivWithin j bR D.I t‖ ≤ c j * D.piL ^ j * D.piL) :
    ∀ j ≤ rstar, ∀ t ∈ D.I, ‖iteratedDeriv j (ampMatrix ah bh) t‖ ≤ 2 * c j * D.piL ^ (j + 1) := by
  intro j hj t ht
  rw [iteratedDeriv_ampMatrix D.isOpen_cdom hah hbh j (D.I_subset_cdom ht)]
  change ‖antidiag (iteratedDeriv j ah t) (iteratedDeriv j bh t)‖ ≤ _
  rw [ldo_iteratedDeriv_eq_within hah haI j ht, ldo_iteratedDeriv_eq_within hbh hbI j ht]
  have h1 := hA j hj t ht
  have h2 := hB j hj t ht
  rw [Real.norm_eq_abs] at h1 h2
  calc ‖antidiag (iteratedDerivWithin j aR D.I t) (iteratedDerivWithin j bR D.I t)‖
      ≤ |iteratedDerivWithin j aR D.I t| + |iteratedDerivWithin j bR D.I t| := norm_antidiag_le _ _
    _ ≤ c j * D.piL ^ j * D.piL + c j * D.piL ^ j * D.piL := add_le_add h1 h2
    _ = 2 * c j * D.piL ^ (j + 1) := by ring

/-- `Ystar ≤ C N^(-(7/8))` written with the exponent `-7/8` as `-(7 : ℝ) / 8`. -/
private theorem ldo_Ystar_of {Ystar CTheta N : ℝ} (h : Ystar ≤ CTheta * N ^ (-(7 / 8 : ℝ))) :
    Ystar ≤ CTheta * N ^ (-(7 : ℝ) / 8) := by linarith

/-- A propagator of the smooth amplitude matrix `A`, chosen from `PrePropagator.exists_pre`. -/
def ldoR {D : Frame} {A : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ A D.cdom) : ℝ → ℝ → Mat2 :=
  Classical.choose (PrePropagator.exists_pre hA)

/-- The chosen `ldoR` is a propagator of `A`. -/
theorem ldo_R_pre {D : Frame} {A : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ A D.cdom) :
    PrePropagator D A (ldoR hA) :=
  Classical.choose_spec (PrePropagator.exists_pre hA)

/-- The chosen propagator with the weight bound `‖R t τ‖ ≤ CR wt t / wt τ` is a `Propagator` with
constant `CR`. -/
private theorem ldo_prop_of {D : Frame} {A : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ A D.cdom)
    {CR : ℝ} (hCR : 0 ≤ CR)
    (hb : ∀ τ ∈ D.I, ∀ t ∈ D.I, τ ≤ t → ‖ldoR hA t τ‖ ≤ CR * D.wt t / D.wt τ) :
    Propagator D A (ldoR hA) CR :=
  Propagator.of_pre hA (ldo_R_pre hA) hCR hb

/-- The level geometry of a layer: the scales, the amplitude matrix and its chosen propagator, the
level zero pair and the source builders of `Builders.lean`. -/
@[expose] def ldoGeom (Sc : Scales) (Lfw : Construction.Cascade.LayerCoeffFns) (ah bh : ℝ → ℝ)
    (hA : ContDiffOn ℝ ∞ (ampMatrix ah bh) Sc.toFrame.cdom) (V0 W0 : P3 → ℝ) : LevelGeom where
  S := Sc
  Acoef := ampMatrix ah bh
  R := ldoR hA
  V0 := V0
  W0 := W0
  Stheta := Construction.Cascade.Stheta Sc Lfw
  Stomega := Construction.Cascade.Stomega Sc Lfw
  calZ := Construction.Cascade.calZ Sc Lfw

/-- The facts about the level zero pair `V0`, `W0` that the level data need: class bounds with
amplitudes `E r Ystar`, flat core, periodicity, oddness in `s` and evenness in `a`. -/
structure LevelZeroInputs (D : Frame) (wt : ℝ → ℝ) (E : ℕ → ℝ) (Ystar : ℝ) (rstar : ℕ)
    (V0 W0 : P3 → ℝ) : Prop where
  /-- The temperature of level 0 lies in `Y0Mem` with amplitude `E r Ystar`. -/
  lz_V0 : ∀ r, r + 1 ≤ rstar → Y0Mem D wt (E r * Ystar) r V0
  /-- The vorticity of level 0 lies in `Y0Mem` with amplitude `E r Ystar`. -/
  lz_W0 : ∀ r, r + 1 ≤ rstar → Y0Mem D wt (E r * Ystar) r W0
  /-- The slow derivatives of the temperature of level 0 vanish on the flat core. -/
  lz_V0core : ∀ k, FlatCore D (dd (Ltr.a k).vec V0)
  /-- The slow derivatives of the vorticity of level 0 vanish on the flat core. -/
  lz_W0core : ∀ k, FlatCore D (dd (Ltr.a k).vec W0)
  /-- The temperature of level 0 is `s` periodic. -/
  lz_V0per : SPeriodic V0
  /-- The vorticity of level 0 is `s` periodic. -/
  lz_W0per : SPeriodic W0
  /-- The temperature of level 0 is odd in `s`. -/
  lz_V0s : ∀ x : P3, V0 (x.1, -x.2.1, x.2.2) = -V0 x
  /-- The vorticity of level 0 is odd in `s`. -/
  lz_W0s : ∀ x : P3, W0 (x.1, -x.2.1, x.2.2) = -W0 x
  /-- The temperature of level 0 is even in `a`. -/
  lz_V0a : ∀ x : P3, V0 (x.1, x.2.1, -x.2.2) = V0 x
  /-- The vorticity of level 0 is even in `a`. -/
  lz_W0a : ∀ x : P3, W0 (x.1, x.2.1, -x.2.2) = W0 x

/-- The level data inputs of `ldoGeom`, from smooth amplitude coefficients that agree on the window
with readout coefficients bounded by `cbar j piL^(j+1)`, the weight bound of the chosen propagator,
`Ystar ≤ Ybr N^(-7/8)` and the level zero inputs. -/
theorem ldo_inputs_of (Sc : Scales) (Lfw : Construction.Cascade.LayerCoeffFns) {ah bh aR bR : ℝ → ℝ}
    (hah : ContDiffOn ℝ ∞ ah Sc.toFrame.cdom) (hbh : ContDiffOn ℝ ∞ bh Sc.toFrame.cdom)
    (haI : EqOn ah aR Sc.toFrame.I) (hbI : EqOn bh bR Sc.toFrame.I) (U : UniversalData) {rstar : ℕ}
    (hA : ∀ j ≤ rstar, ∀ t ∈ Sc.toFrame.I, ‖iteratedDerivWithin j aR Sc.toFrame.I t‖ ≤
      U.cbar j * Sc.piL ^ j * Sc.piL)
    (hB : ∀ j ≤ rstar, ∀ t ∈ Sc.toFrame.I, ‖iteratedDerivWithin j bR Sc.toFrame.I t‖ ≤
      U.cbar j * Sc.piL ^ j * Sc.piL)
    (hR : ∀ τ ∈ Sc.toFrame.I, ∀ t ∈ Sc.toFrame.I, τ ≤ t →
      ‖ldoR (contDiffOn_ampMatrix hah hbh) t τ‖ ≤ U.CR * Sc.wt t / Sc.wt τ)
    (hY : Sc.Ystar ≤ U.Ybr * Sc.N ^ (-(7 / 8 : ℝ))) {V0 W0 : P3 → ℝ}
    (h0 : LevelZeroInputs Sc.toFrame Sc.wt U.Eseq Sc.Ystar rstar V0 W0) :
    LevelDataInputs (ldoGeom Sc Lfw ah bh (contDiffOn_ampMatrix hah hbh) V0 W0) U rstar where
  ldi_prop := ldo_prop_of (contDiffOn_ampMatrix hah hbh) U.CR_nonneg hR
  ldi_Ystar := ldo_Ystar_of hY
  ldi_Acoef := ldo_Acoef_of hah hbh haI hbI hA hB
  ldi_V0 := h0.lz_V0
  ldi_W0 := h0.lz_W0
  ldi_V0core := h0.lz_V0core
  ldi_W0core := h0.lz_W0core
  ldi_V0per := h0.lz_V0per
  ldi_W0per := h0.lz_W0per
  ldi_V0s := h0.lz_V0s
  ldi_W0s := h0.lz_W0s
  ldi_V0a := h0.lz_V0a
  ldi_W0a := h0.lz_W0a

section Coeff
open AffineCore.Ladders

/-- The time class only depends on the coefficient on the time domain. -/
private theorem ldo_TMem_congr {D : Frame} {c c' : ℝ → ℝ} {A : ℝ} {n : ℕ}
    (h : TMem D (fun _ ↦ 1) A n c) (hcc : EqOn c' c D.cdom) : TMem D (fun _ ↦ 1) A n c' := by
  refine ⟨h.smooth.congr hcc, fun b hb t ht ↦ ?_⟩
  have hev : c' =ᶠ[𝓝 t] c :=
    Filter.eventuallyEq_of_mem (D.isOpen_cdom.mem_nhds (D.I_subset_cdom ht)) hcc
  rw [hev.iteratedDeriv_eq b]
  exact h.bound b hb t ht

/-- A smooth coefficient that agrees on the window with a function gauge controlled at size `S`,
with constants at most `Cbar`, lies in the time class with amplitude `Cbar S`. -/
theorem ldo_TMem_of_piControl {D : Frame} {c f : ℝ → ℝ} {C : ℕ → ℝ} {n : ℕ} {S : ℝ} (Cbar : ℝ)
    (hc : ContDiffOn ℝ ∞ c D.cdom) (hcf : EqOn c f D.I)
    (hf : IsPiControlled C n D.tin D.Tstar f S D.piL)
    (hS : 0 ≤ S) (hC : ∀ b ≤ n, C b ≤ Cbar) : TMem D (fun _ ↦ 1) (Cbar * S) n c := by
  refine TMem.ofDerivBounds hc (fun b hb t ht ↦ ?_)
  rw [ldo_iteratedDeriv_eq_within hc hcf b ht, ← Real.norm_eq_abs]
  have hpi : 0 ≤ D.piL ^ b := pow_nonneg (zero_le_one.trans D.one_le_piL) b
  calc ‖iteratedDerivWithin b f D.I t‖ ≤ C b * D.piL ^ b * S := hf.2 b hb t ht
    _ ≤ Cbar * D.piL ^ b * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC b hb) hpi) hS
    _ = Cbar * S * D.piL ^ b := by ring

/-- The same for a coefficient that is a coordinate of a gauge controlled vector function. -/
private theorem ldo_TMem_coord {D : Frame} {c : ℝ → ℝ} {f : ℝ → R2} {C : ℕ → ℝ} {n : ℕ} {S : ℝ}
    (Cbar : ℝ) (k : Fin 2) (hc : ContDiffOn ℝ ∞ c D.cdom) (hcf : ∀ t ∈ D.I, c t = f t k)
    (hf : IsPiControlled C n D.tin D.Tstar f S D.piL) (hS : 0 ≤ S) (hC : ∀ b ≤ n, C b ≤ Cbar) :
    TMem D (fun _ ↦ 1) (Cbar * S) n c :=
  ldo_TMem_of_piControl Cbar hc (fun t ht ↦ hcf t ht) (hf.piCoord k) hS hC

/-- The same for a coefficient that is an entry of a gauge controlled matrix function. -/
private theorem ldo_TMem_entry {D : Frame} {c : ℝ → ℝ} {f : ℝ → Mat2} {C : ℕ → ℝ} {n : ℕ} {S : ℝ}
    (Cbar : ℝ) (k l : Fin 2) (hc : ContDiffOn ℝ ∞ c D.cdom) (hcf : ∀ t ∈ D.I, c t = (f t (e l)) k)
    (hf : IsPiControlled C n D.tin D.Tstar f S D.piL) (hS : 0 ≤ S) (hC : ∀ b ≤ n, C b ≤ Cbar) :
    TMem D (fun _ ↦ 1) (Cbar * S) n c := by
  have hev : IsPiControlled C n D.tin D.Tstar (fun t ↦ f t (e l)) S D.piL := by
    have h1 := hf.piClm (ContinuousLinearMap.apply ℝ R2 (e l)) (by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun T ↦ ?_)
      rw [one_mul, ContinuousLinearMap.apply_apply]
      exact (T.le_opNorm _).trans (by
        have : ‖(e l : R2)‖ = 1 := by simp [e]
        rw [this, mul_one]))
    simpa using h1
  exact ldo_TMem_of_piControl Cbar hc (fun t ht ↦ hcf t ht) (hev.piCoord k) hS hC

end Coeff

/-- The hypothesis `H4` on all propagators of matrices that agree with the readout matrix gives the
weight bound for the chosen propagator `ldoR`. -/
theorem ldo_propBound_of {D : Frame} {ah bh : ℝ → ℝ} {Aro : ℝ → Mat2} {CR : ℝ}
    (hah : ContDiffOn ℝ ∞ ah D.cdom) (hbh : ContDiffOn ℝ ∞ bh D.cdom)
    (hAI : ∀ t ∈ D.I, ampMatrix ah bh t = Aro t)
    (hH4 : ∀ A : ℝ → Mat2, ContDiffOn ℝ ∞ A D.cdom → (∀ t ∈ D.I, A t = Aro t) →
      ∀ R : ℝ → ℝ → Mat2, PrePropagator D A R → ∀ τ ∈ D.I, ∀ t ∈ D.I, τ ≤ t →
      ‖R t τ‖ ≤ CR * D.wt t / D.wt τ) :
    ∀ τ ∈ D.I, ∀ t ∈ D.I, τ ≤ t → ‖ldoR (contDiffOn_ampMatrix hah hbh) t τ‖ ≤
      CR * D.wt t / D.wt τ :=
  hH4 (ampMatrix ah bh) (contDiffOn_ampMatrix hah hbh) hAI _
    (ldo_R_pre (contDiffOn_ampMatrix hah hbh))

section Kinv
open AffineCore.Ladders

/-- By Lemma 5.2 (f), the reciprocal `kinv` of a smooth gauge controlled `kap ≥ zlo²` lies in the
time class with amplitude `kapRec (zlo²)⁻¹ ck Cbar n`. -/
private theorem ldo_TMem_kinv (h52f : AffineCore.Cascade.ClassAlgebraStatement) {D : Frame}
    {kap kinv f : ℝ → ℝ}
    {C Cbar : ℕ → ℝ} {n : ℕ} {zlo ck : ℝ}
    (hzlo : 0 < zlo) (hck : 0 ≤ ck) (hCbar1 : ∀ b ≤ n, 1 ≤ Cbar b)
    (hCC : ∀ b j : ℕ, j ≤ b → b ≤ n → C j ≤ Cbar b)
    (hkap : ContDiffOn ℝ ∞ kap D.cdom)
    (hone : ∀ t ∈ D.cdom, kap t * kinv t = 1) (hlo : ∀ t ∈ D.I, zlo ^ 2 ≤ kap t)
    (hkf : EqOn kap f D.I) (hf : IsPiControlled C n D.tin D.Tstar f ck D.piL) :
    TMem D (fun _ ↦ 1) (AffineCore.Cascade.kapRec (zlo ^ 2)⁻¹ ck Cbar n) n kinv := by
  have hne : ∀ t ∈ D.cdom, kap t ≠ 0 := fun t ht h0 ↦ by grind
  have hder : ∀ b ≤ n, ∀ t ∈ D.I, |iteratedDeriv b kap t| ≤ C b * D.piL ^ b * ck := by
    intro b hb t ht
    rw [ldo_iteratedDeriv_eq_within hkap hkf b ht, ← Real.norm_eq_abs]
    exact hf.2 b hb t ht
  have h := h52f.2.1 D n kap C Cbar zlo ck hzlo hck hCbar1 hCC
    hkap hne hlo hder
  have h' : TMem D (fun _ ↦ 1) (AffineCore.Cascade.kapRec (zlo ^ 2)⁻¹ ck Cbar n) n
      (fun t ↦ (kap t)⁻¹) := h
  exact ldo_TMem_congr h' (fun t ht ↦ by grind)

end Kinv

section CoeffBundle
open AffineCore.Ladders

/-- The time class bounds of all layer coefficients at once (`kinv`, `cp`, `Cm`, `Gt`, `e1t`), from
their smoothness, their agreement on the window with gauge controlled readout quantities and the
lower bound on `kap`. -/
theorem ldo_coeff_bundle (h52f : AffineCore.Cascade.ClassAlgebraStatement) {D : Frame}
    (Lfw : Construction.Cascade.LayerCoeffFns)
    {kap : ℝ → ℝ} {fK : ℝ → ℝ} {fP fG fE : ℝ → R2} {fM : ℝ → Mat2} {Cb Cbar : ℕ → ℝ} {rstar : ℕ}
    {zlo ck : ℝ} (hzlo : 0 < zlo) (hck : 0 ≤ ck)
    (hCbar1 : ∀ r, 1 ≤ Cbar r) (hCb : ∀ r b, b ≤ r → r ≤ rstar → Cb b ≤ Cbar r)
    (hkap : ContDiffOn ℝ ∞ kap D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (Lfw.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (Lfw.Cm k l) D.cdom)
    (hGt : ∀ k, ContDiffOn ℝ ∞ (Lfw.Gt k) D.cdom) (he1 : ∀ k, ContDiffOn ℝ ∞ (Lfw.e1t k) D.cdom)
    (hone : ∀ t ∈ D.cdom, kap t * Lfw.kinv t = 1) (hlo : ∀ t ∈ D.I, zlo ^ 2 ≤ kap t)
    (eK : EqOn kap fK D.I) (eP : ∀ k, ∀ t ∈ D.I, Lfw.cp k t = fP t k)
    (eM : ∀ k l, ∀ t ∈ D.I, Lfw.Cm k l t = (fM t (e l)) k)
    (eG : ∀ k, ∀ t ∈ D.I, Lfw.Gt k t = fG t k) (eE : ∀ k, ∀ t ∈ D.I, Lfw.e1t k t = fE t k)
    (bK : IsPiControlled Cb rstar D.tin D.Tstar fK ck D.piL)
    (bP : IsPiControlled Cb rstar D.tin D.Tstar fP D.piL D.piL)
    (bM : IsPiControlled Cb rstar D.tin D.Tstar fM D.piL D.piL)
    (bG : IsPiControlled Cb rstar D.tin D.Tstar fG (D.piL ^ 2) D.piL)
    (bE : IsPiControlled Cb rstar D.tin D.Tstar fE D.piL D.piL) :
    (∀ r, r ≤ rstar →
      TMem D (fun _ ↦ 1) (AffineCore.Cascade.kapRec (zlo ^ 2)⁻¹ ck Cbar r) r Lfw.kinv) ∧
    (∀ r, r ≤ rstar → ∀ k, TMem D (fun _ ↦ 1) (Cbar r * D.piL) r (Lfw.cp k)) ∧
    (∀ r, r ≤ rstar → ∀ k l, TMem D (fun _ ↦ 1) (Cbar r * D.piL) r (Lfw.Cm k l)) ∧
    (∀ r, r ≤ rstar → ∀ k, TMem D (fun _ ↦ 1) (Cbar r * D.piL ^ 2) r (Lfw.Gt k)) ∧
    (∀ r, r ≤ rstar → ∀ k, TMem D (fun _ ↦ 1) (Cbar r * D.piL) r (Lfw.e1t k)) := by
  have hpi : 0 ≤ D.piL := zero_le_one.trans D.one_le_piL
  refine ⟨fun r hr ↦ ?_, fun r hr k ↦ ?_, fun r hr k l ↦ ?_, fun r hr k ↦ ?_, fun r hr k ↦ ?_⟩
  · exact ldo_TMem_kinv h52f hzlo hck (fun b _ ↦ hCbar1 b) (fun b j hj hb ↦
        hCb b j hj (hb.trans hr))
      hkap hone hlo eK (bK.piOfLe hr)
  · exact ldo_TMem_coord (Cbar r) k (hcp k) (eP k) (bP.piOfLe hr) hpi (fun b hb ↦ hCb r b hb hr)
  · exact ldo_TMem_entry (Cbar r) k l (hCm k l) (eM k l) (bM.piOfLe hr) hpi
        (fun b hb ↦ hCb r b hb hr)
  · exact ldo_TMem_coord (Cbar r) k (hGt k) (eG k) (bG.piOfLe hr) (pow_nonneg hpi 2)
        (fun b hb ↦ hCb r b hb hr)
  · exact ldo_TMem_coord (Cbar r) k (he1 k) (eE k) (bE.piOfLe hr) hpi (fun b hb ↦ hCb r b hb hr)

end CoeffBundle

/-- The amplitudes `kapRec` are nonnegative. -/
theorem ldo_kapRec_nonneg {kap0 ck : ℝ} {Cbar : ℕ → ℝ} (hk : 0 ≤ kap0) (hck : 0 ≤ ck)
    (hCb : ∀ b : ℕ, 0 ≤ Cbar b) : ∀ b : ℕ, 0 ≤ AffineCore.Cascade.kapRec kap0 ck Cbar b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    cases b with
    | zero => rw [AffineCore.Cascade.kapRec]; exact hk
    | succ b =>
      rw [AffineCore.Cascade.kapRec]
      refine mul_nonneg (mul_nonneg (mul_nonneg hck hk) (hCb _)) (Finset.sum_nonneg (fun j _ ↦ ?_))
      exact mul_nonneg (Nat.cast_nonneg _) (ih _ (Nat.lt_succ_of_le (Nat.sub_le b j)))

end AffineCore.Construction.Cascade.LevelDataOfAux

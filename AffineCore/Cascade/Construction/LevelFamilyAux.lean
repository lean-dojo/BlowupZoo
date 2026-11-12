/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Statement.ClassAlgebra
import AffineCore.Cascade.Framework.Operators
import AffineCore.Cascade.Construction.Lem53BridgeAux
import AffineCore.Cascade.Framework.Parity
import AffineCore.Cascade.Framework.Cutoff
import AffineCore.Cascade.Framework.Duhamel
import AffineCore.Cascade.Framework.Levels
import AffineCore.Cascade.Statement.LevelOps
import AffineCore.Cascade.Construction.Builders
public import AffineCore.Cascade.Construction.Decomp
import AffineCore.Cascade.Construction.LevelSourcesAux
public import AffineCore.Cascade.Construction.LevelDataOfAux
import CAS.CEGA

/-!
# The level family of a layer is the framework cascade

The statement describes the levels of a layer by the forced amplitude systems `SolvesForced` that
each level solves, while the framework builds them by Duhamel's formula (`LevelGeom.levels`). The
forced system has unique solutions (`lf_solvesForced_unique`), so the two families agree:
`lf_levels_eq`, `lf_levels_eq_of_sources`, `lf_levels_eq_of_record` and `lf_levels_eq_of_layer` show
this under more and more concrete hypotheses. The forced system also respects the reflections and
scalings, from which the parities of the levels follow, and the sources of level `n` depend only on
the levels below `n`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.LevelFamilyAux

open AffineCore AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- A solution of the forced system composed with the reflection `s ↦ -s` solves the system with the
reflected forcing. -/
private theorem lf_solvesForced_sNeg {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ} {f y : P3 → R2}
    (h : Cascade.SolvesForced D ah bh f y) :
    Cascade.SolvesForced D ah bh (fun x ↦ f (sNegL x)) (fun x ↦ y (sNegL x)) where
  ode s a t ht := by simpa using h.ode (-s) a t ht
  planted x hx := h.planted (sNegL x) (by simpa using hx)
  off x hx := h.off (sNegL x) (by simpa using hx)

/-- A solution of the forced system composed with the reflection `a ↦ -a` solves the system with the
reflected forcing. -/
private theorem lf_solvesForced_aNeg {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ} {f y : P3 → R2}
    (h : Cascade.SolvesForced D ah bh f y) :
    Cascade.SolvesForced D ah bh (fun x ↦ f (aNegL x)) (fun x ↦ y (aNegL x)) where
  ode s a t ht := by simpa using h.ode s (-a) t ht
  planted x hx := h.planted (aNegL x) (by simpa using hx)
  off x hx := h.off (aNegL x) (by simpa using hx)

/-- Scaling a solution and its forcing by `c` gives a solution. -/
private theorem lf_solvesForced_smul {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ} {f y : P3 → R2}
    (c : ℝ) (h : Cascade.SolvesForced D ah bh f y) :
    Cascade.SolvesForced D ah bh (fun x ↦ c • f x) (fun x ↦ c • y x) where
  ode s a t ht := by
    have := (h.ode s a t ht).const_smul c
    refine this.congr_deriv ?_
    rw [smul_add, ContinuousLinearMap.map_smul]
  planted x hx := by simp [h.planted x hx]
  off x hx := by simp [h.off x hx]

/-- The forced system only sees the forcing on the slab. -/
private theorem lf_solvesForced_congr {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ} {f g y : P3 → R2}
    (h : Cascade.SolvesForced D ah bh f y) (hfg : ∀ x ∈ D.slab, f x = g x) :
    Cascade.SolvesForced D ah bh g y where
  ode s a t ht := by
    have := h.ode s a t ht
    rwa [hfg (t, s, a) ht] at this
  planted := h.planted
  off := h.off

/-- For continuous amplitude coefficients the forced system has at most one solution. -/
private theorem lf_solvesForced_unique {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ}
    {f y₁ y₂ : P3 → R2} (hA : ContinuousOn ah D.cdom) (hB : ContinuousOn bh D.cdom)
    (h₁ : Cascade.SolvesForced D ah bh f y₁) (h₂ : Cascade.SolvesForced D ah bh f y₂) :
      y₁ = y₂ := by
  funext x
  rcases le_or_gt x.1 D.tin with hle | hlt
  · rw [h₁.planted x hle, h₂.planted x hle]
  rcases le_or_gt D.Tstar x.1 with hge | hltT
  · rw [h₁.off x hge, h₂.off x hge]
  have hAc : ContinuousOn (fun t ↦ Cascade.ampOp (ah t) (bh t)) D.cdom := by
    have hfun : (fun t ↦ Cascade.ampOp (ah t) (bh t)) = ampMatrix ah bh :=
      AmpOpBridge.lem_5_3_br_ampOp_fun_eq ah bh
    rw [hfun, ampMatrix_eq]
    exact (hA.smul continuousOn_const).add (hB.smul continuousOn_const)
  have hsub : Icc D.tin x.1 ⊆ D.cdom :=
    fun t ht ↦ ⟨D.t0_lt_tin.trans_le ht.1, ht.2.trans_lt hltT⟩
  have hz' : ∀ t ∈ Icc D.tin x.1, HasDerivAt (fun τ ↦ y₁ (τ, x.2))
      (Cascade.ampOp (ah t) (bh t) (y₁ (t, x.2)) + f (t, x.2)) t :=
    fun t ht ↦ h₁.ode x.2.1 x.2.2 t (hsub ht)
  have hw' : ∀ t ∈ Icc D.tin x.1, HasDerivAt (fun τ ↦ y₂ (τ, x.2))
      (Cascade.ampOp (ah t) (bh t) (y₂ (t, x.2)) + f (t, x.2)) t :=
    fun t ht ↦ h₂.ode x.2.1 x.2.2 t (hsub ht)
  have heq := amp_unique hAc hltT (fun t ↦ f (t, x.2))
    (fun t ht ↦ (hz' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hw' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hz' t (Ico_subset_Icc_self ht)) (fun t ht ↦ hw' t (Ico_subset_Icc_self ht))
    (by
      show y₁ (D.tin, x.2) = y₂ (D.tin, x.2)
      rw [h₁.planted _ le_rfl, h₂.planted _ le_rfl])
  exact heq ⟨hlt.le, le_rfl⟩

/-- A forcing with sign `ε` under `s ↦ -s` gives a solution with sign `ε`, by uniqueness. -/
theorem lf_parity_s {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ} {f y : P3 → R2} {ε : ℝ}
    (hA : ContinuousOn ah D.cdom) (hB : ContinuousOn bh D.cdom)
    (h : Cascade.SolvesForced D ah bh f y) (hf : ∀ x, f (sNegL x) = ε • f x) :
    ∀ x, y (sNegL x) = ε • y x := by
  have hfe : (fun x ↦ f (sNegL x)) = fun x ↦ ε • f x := funext hf
  have h1 : Cascade.SolvesForced D ah bh (fun x ↦ ε • f x) (fun x ↦ y (sNegL x)) := by
    rw [← hfe]; exact lf_solvesForced_sNeg h
  have h2 := lf_solvesForced_smul ε h
  have := lf_solvesForced_unique hA hB h1 h2
  exact fun x ↦ congrFun this x

/-- A forcing with sign `ε` under `a ↦ -a` gives a solution with sign `ε`, by uniqueness. -/
theorem lf_parity_a {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ} {f y : P3 → R2} {ε : ℝ}
    (hA : ContinuousOn ah D.cdom) (hB : ContinuousOn bh D.cdom)
    (h : Cascade.SolvesForced D ah bh f y) (hf : ∀ x, f (aNegL x) = ε • f x) :
    ∀ x, y (aNegL x) = ε • y x := by
  have hfe : (fun x ↦ f (aNegL x)) = fun x ↦ ε • f x := funext hf
  have h1 : Cascade.SolvesForced D ah bh (fun x ↦ ε • f x) (fun x ↦ y (aNegL x)) := by
    rw [← hfe]; exact lf_solvesForced_aNeg h
  have h2 := lf_solvesForced_smul ε h
  have := lf_solvesForced_unique hA hB h1 h2
  exact fun x ↦ congrFun this x

/-- On the slab a solution of the forced system is Duhamel's integral `duh R f` of its forcing, for
a propagator `R` of the amplitude matrix. -/
private theorem lf_solvesForced_eqOn_duh {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ} {A : ℝ → Mat2}
    {R : ℝ → ℝ → Mat2}
    {CR : ℝ} {f y : P3 → R2} (hR : Propagator D A R CR)
    (hAI : ∀ t ∈ D.I, A t = Cascade.ampOp (ah t) (bh t))
    (hF : Forcing D f) (hy : Cascade.SolvesForced D ah bh f y) :
    ∀ x ∈ D.slab, y x = duh D R f x := by
  intro x hx
  rcases le_or_gt x.1 D.tin with hle | hlt
  · rw [hy.planted x hle, duh_eq_zero_of_le hF (show x.1 ≤ D.tin from hle)]
  · have hb : x.1 < D.Tstar := hx.2
    have hAc : ContinuousOn A D.cdom := hR.smoothA.continuousOn
    have hsub : Icc D.tin x.1 ⊆ D.cdom :=
      fun t ht ↦ ⟨D.t0_lt_tin.trans_le ht.1, ht.2.trans_lt hb⟩
    have hsubI : Icc D.tin x.1 ⊆ D.I := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hb⟩
    have hz' : ∀ t ∈ Icc D.tin x.1,
        HasDerivAt (fun τ ↦ y (τ, x.2)) (A t (y (t, x.2)) + f (t, x.2)) t := by
      intro t ht
      rw [hAI t (hsubI ht)]
      exact hy.ode x.2.1 x.2.2 t (hsub ht)
    have hw' : ∀ t ∈ Icc D.tin x.1, HasDerivAt (fun τ ↦ duh D R f (τ, x.2))
        (A t (duh D R f (t, x.2)) + f (t, x.2)) t :=
      fun t ht ↦ duh_hasDerivAt hR hF x.2 (hsub ht)
    have heq := amp_unique hAc hb (fun t ↦ f (t, x.2))
      (fun t ht ↦ (hz' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hw' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hz' t (Ico_subset_Icc_self ht)) (fun t ht ↦ hw' t (Ico_subset_Icc_self ht))
      (by
        show y (D.tin, x.2) = duh D R f (D.tin, x.2)
        rw [hy.planted _ le_rfl, duh_eq_zero_of_le hF (le_refl D.tin)])
    exact heq ⟨hlt.le, le_rfl⟩

/-- A solution of the forced system equals the time cut off `cutT` of Duhamel's integral everywhere.
-/
private theorem lf_solvesForced_eq_cutT_duh {D : CascadeClasses.Frame} {ah bh : ℝ → ℝ}
    {A : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    {CR : ℝ} {f y : P3 → R2} (hR : Propagator D A R CR)
    (hAI : ∀ t ∈ D.I, A t = Cascade.ampOp (ah t) (bh t))
    (hF : Forcing D f) (hy : Cascade.SolvesForced D ah bh f y) :
    y = cutT D (duh D R f) := by
  funext x
  rcases le_or_gt x.1 D.tin with hle | hlt
  · rw [hy.planted x hle, cutT_of_le _ (show x.1 ≤ D.tin from hle)]
  rcases le_or_gt D.Tstar x.1 with hge | hltT
  · rw [hy.off x hge, cutT_of_ge _ (show D.Tstar ≤ x.1 from hge)]
  rw [cutT_of_mem _ (show D.tin < x.1 from hlt) (show x.1 < D.Tstar from hltT)]
  exact lf_solvesForced_eqOn_duh hR hAI hF hy x ⟨(D.t0_lt_tin.trans hlt : D.t0 < x.1), hltT⟩

/-- The pair of a level as a vector is `pairOf` of its temperature and vorticity. -/
theorem lf_yPair_eq_pairOf (Y : ℕ → Cascade.LevelPair) (n : ℕ) :
    Cascade.yPair Y n = pairOf (Cascade.lvV Y n) (Cascade.lvW Y n) := by rfl

/-- Taking a component commutes with the time cut off `cutT`. -/
private theorem lf_comp_cutT {D : Frame} (V : P3 → R2) (i : Fin 2) : comp i (cutT D V) =
    cutT D (comp i V) := by
  funext x
  by_cases hx : D.tin < x.1 ∧ x.1 < D.Tstar
  · simp only [comp, cutT, hx, and_self, ite_true]
  · simp only [comp, cutT, hx, ite_false, PiLp.zero_apply]

/-- A family that starts at the level zero pair of the geometry and whose levels `1 ≤ n ≤ J` solve
the forced systems, with forcings equal to the framework forcing whenever the levels below agree, is
the framework cascade `G.levels` up to `J`. -/
private theorem lf_levels_eq (G : LevelGeom) {ah bh : ℝ → ℝ} {CR : ℝ}
    (hR : Propagator G.D G.Acoef G.R CR)
    (hAI : ∀ t ∈ G.D.I, G.Acoef t = Cascade.ampOp (ah t) (bh t))
    {Y : ℕ → Cascade.LevelPair} {fS : ℕ → P3 → R2} {J : ℕ}
    (h0 : Y 0 = (G.V0, G.W0))
    (hsol : ∀ n, 1 ≤ n → n ≤ J → Cascade.SolvesForced G.D ah bh (fS n) (Cascade.yPair Y n))
    (hforc : ∀ n, 1 ≤ n → n ≤ J → (∀ j < n, Y j = G.levels j) →
      Forcing G.D (G.forcing (trunc G.levels n) n) ∧
        ∀ x ∈ G.D.slab, fS n x = G.forcing (trunc G.levels n) n x) :
    ∀ n, n ≤ J → Y n = G.levels n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero => rw [h0, LevelGeom.levels]
    | succ m =>
      have hlow : ∀ j < m + 1, Y j = G.levels j := fun j hj ↦ ih j hj (by omega)
      obtain ⟨hF, hagree⟩ := hforc (m + 1) (by omega) hn hlow
      have hsol' := lf_solvesForced_congr (hsol (m + 1) (by omega) hn) hagree
      have hy := lf_solvesForced_eq_cutT_duh (D := G.D) hR hAI hF hsol'
      rw [G.levels_isCascade.succ m]
      have hpair : pairOf (Cascade.lvV Y (m + 1)) (Cascade.lvW Y (m + 1))
          = cutT G.D (duh G.D G.R (G.forcing (trunc G.levels (m + 1)) (m + 1))) := by cas
      have hc0 := congrArg (comp 0) hpair
      have hc1 := congrArg (comp 1) hpair
      rw [lf_comp_cutT] at hc0 hc1
      have e0 : comp 0 (pairOf (Cascade.lvV Y (m + 1)) (Cascade.lvW Y (m + 1))) = (Y (m + 1)).1 :=
        funext (fun x ↦ pairOf_apply_zero _ _ x)
      have e1 : comp 1 (pairOf (Cascade.lvV Y (m + 1)) (Cascade.lvW Y (m + 1))) = (Y (m + 1)).2 :=
        funext (fun x ↦ pairOf_apply_one _ _ x)
      rw [e0] at hc0
      rw [e1] at hc1
      exact Prod.ext hc0 hc1

section Locality
open AffineCore.Construction.Cascade

/-- The correction of level `q ≥ 1` only depends on the levels below `q`. -/
private theorem lf_calZ_congr (Sc : Scales) (Lfw : LayerCoeffFns) {F F' : ℕ → Pair} {q : ℕ}
    (hq : 1 ≤ q) (h : ∀ j < q, F j = F' j) : Construction.Cascade.calZ Sc Lfw F q =
      Construction.Cascade.calZ Sc Lfw F' q := by
  funext x
  simp only [Construction.Cascade.calZ]
  congr 1
  · simp only [Construction.Cascade.Z1, h (q - 1) (by omega)]
  · rcases q with _ | _ | m
    · rfl
    · rfl
    · simp only [Construction.Cascade.Z2, h m (by omega)]

/-- The temperature source of level `n ≥ 1` only depends on the levels below `n`. -/
theorem lf_Stheta_congr (Sc : Scales) (Lfw : LayerCoeffFns) {F F' : ℕ → Pair} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ j < n, F j = F' j) : Construction.Cascade.Stheta Sc Lfw F n =
      Construction.Cascade.Stheta Sc Lfw F' n := by
  funext x
  simp only [Construction.Cascade.Stheta]
  congr 1
  · congr 1
    · simp only [Construction.Cascade.T1, h (n - 1) (by omega)]
    · simp only [Construction.Cascade.T2]
      congr 1
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      have hi' : i < n := Finset.mem_range.1 hi
      rw [h i hi', h (n - 1 - i) (by omega)]
  · simp only [Construction.Cascade.T3]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    have hi' : i < n - 1 := Finset.mem_range.1 hi
    rw [h i (by omega), h (n - 2 - i) (by omega)]

/-- The vorticity source of level `n ≥ 1` only depends on the levels below `n`. -/
theorem lf_Stomega_congr (Sc : Scales) (Lfw : LayerCoeffFns) {F F' : ℕ → Pair} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ j < n, F j = F' j) :
    Construction.Cascade.Stomega Sc Lfw F n = Construction.Cascade.Stomega Sc Lfw F' n := by
  have hZ : ∀ q, 1 ≤ q → q < n → Construction.Cascade.calZ Sc Lfw F q =
      Construction.Cascade.calZ Sc Lfw F' q :=
    fun q hq hqn ↦ lf_calZ_congr Sc Lfw hq (fun j hj ↦ h j (by omega))
  funext x
  simp only [Construction.Cascade.Stomega]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · simp only [Construction.Cascade.U1, h (n - 1) (by omega)]
        · rcases n with _ | _ | m
          · rfl
          · rfl
          · simp only [Construction.Cascade.U2, h m (by omega)]
      · simp only [Construction.Cascade.U3, h (n - 1) (by omega)]
    · simp only [Construction.Cascade.U4, Construction.Cascade.U4W, Construction.Cascade.U4Z]
      congr 1
      · refine Finset.sum_congr rfl (fun i hi ↦ ?_)
        have hi' : i < n := Finset.mem_range.1 hi
        rw [h i hi', h (n - 1 - i) (by omega)]
      · refine Finset.sum_congr rfl (fun i hi ↦ ?_)
        have hi' : i < n - 1 := Finset.mem_range.1 hi
        rw [h i (by omega), hZ (n - 1 - i) (by omega) (by omega)]
  · simp only [Construction.Cascade.U5]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      have hi' : i < n - 1 := Finset.mem_range.1 hi
      rw [h i (by omega), h (n - 1 - 1 - i) (by omega)]
    · refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      have hi' : i < n - 1 - 1 := Finset.mem_range.1 hi
      rw [h i (by omega), hZ (n - 1 - 1 - i) (by omega) (by omega)]

/-- The framework forcing of level `n ≥ 1` only depends on the levels below `n`, when the sources
are the builders. -/
theorem lf_forcing_congr (G : LevelGeom) {Sc : Scales} {Lfw : LayerCoeffFns}
    (hθ : G.Stheta = Construction.Cascade.Stheta Sc Lfw)
    (hω : G.Stomega = Construction.Cascade.Stomega Sc Lfw)
    {F F' : ℕ → Pair} {n : ℕ} (hn : 1 ≤ n) (h : ∀ j < n, F j = F' j) :
      G.forcing F n = G.forcing F' n := by
  simp only [LevelGeom.forcing, hθ, hω, lf_Stheta_congr Sc Lfw hn h, lf_Stomega_congr Sc Lfw hn h]

end Locality

section StatementLocality

/-- The statement's stream function of level `i` only depends on level `i`. -/
private theorem lf_st_PsiLv_congr (L : AffineCore.Cascade.LayerCoeffs)
    {Y Y' : ℕ → AffineCore.Cascade.LevelPair} {i : ℕ}
    (h : Y i = Y' i) : AffineCore.Cascade.PsiLv L Y i = AffineCore.Cascade.PsiLv L Y' i := by
  simp only [AffineCore.Cascade.PsiLv, AffineCore.Cascade.lvW, h]

/-- The statement's `Zq` of level `q` only depends on the levels up to `q`. -/
private theorem lf_st_Zq_congr (L : AffineCore.Cascade.LayerCoeffs)
    {Y Y' : ℕ → AffineCore.Cascade.LevelPair} {q : ℕ}
    (h : ∀ j ≤ q, Y j = Y' j) : AffineCore.Cascade.Zq L Y q = AffineCore.Cascade.Zq L Y' q := by
  have hP : ∀ j ≤ q, AffineCore.Cascade.PsiLv L Y j = AffineCore.Cascade.PsiLv L Y' j :=
    fun j hj ↦ lf_st_PsiLv_congr L (h j hj)
  funext x
  simp only [AffineCore.Cascade.Zq]
  congr 1
  · rw [hP q le_rfl]
  · rcases q with _ | _ | m
    · rfl
    · simp only [AffineCore.Cascade.Zflat, hP 0 (by omega)]
    · simp only [AffineCore.Cascade.Zflat, hP (m + 1) (by omega), hP m (by omega)]

/-- The statement's temperature source of level `n ≥ 1` only depends on the levels below `n`. -/
theorem lf_st_Stheta_congr (L : AffineCore.Cascade.LayerCoeffs)
    {Y Y' : ℕ → AffineCore.Cascade.LevelPair} {n : ℕ}
    (hn : 1 ≤ n) (h : ∀ j < n, Y j = Y' j) :
    AffineCore.Cascade.Stheta L Y n = AffineCore.Cascade.Stheta L Y' n := by
  have hP : ∀ j < n, AffineCore.Cascade.PsiLv L Y j = AffineCore.Cascade.PsiLv L Y' j :=
    fun j hj ↦ lf_st_PsiLv_congr L (h j hj)
  have hV : ∀ j < n, AffineCore.Cascade.lvV Y j = AffineCore.Cascade.lvV Y' j :=
    fun j hj ↦ by simp only [AffineCore.Cascade.lvV, h j hj]
  funext x
  simp only [AffineCore.Cascade.Stheta]
  congr 1
  · congr 1
    · simp only [AffineCore.Cascade.termT1, hP (n - 1) (by omega)]
    · simp only [AffineCore.Cascade.termT2]
      congr 1
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      have hi' : i < n := Finset.mem_range.1 hi
      rw [hP i hi', hV (n - 1 - i) (by omega)]
  · simp only [AffineCore.Cascade.termT3]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    have hi' : i < n - 1 := Finset.mem_range.1 hi
    rw [hP i (by omega), hV (n - 2 - i) (by omega)]

/-- The statement's vorticity source of level `n ≥ 1` only depends on the levels below `n`. -/
theorem lf_st_Stomega_congr (L : AffineCore.Cascade.LayerCoeffs)
    {Y Y' : ℕ → AffineCore.Cascade.LevelPair} {n : ℕ}
    (hn : 1 ≤ n) (h : ∀ j < n, Y j = Y' j) :
    AffineCore.Cascade.Stomega L Y n = AffineCore.Cascade.Stomega L Y' n := by
  have hP : ∀ j < n, AffineCore.Cascade.PsiLv L Y j = AffineCore.Cascade.PsiLv L Y' j :=
    fun j hj ↦ lf_st_PsiLv_congr L (h j hj)
  have hV : ∀ j < n, AffineCore.Cascade.lvV Y j = AffineCore.Cascade.lvV Y' j :=
    fun j hj ↦ by simp only [AffineCore.Cascade.lvV, h j hj]
  have hZ : ∀ q < n, AffineCore.Cascade.Zq L Y q = AffineCore.Cascade.Zq L Y' q :=
    fun q hq ↦ lf_st_Zq_congr L (fun j hj ↦ h j (by omega))
  funext x
  simp only [AffineCore.Cascade.Stomega, AffineCore.Cascade.Somega]
  congr 1
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · simp only [AffineCore.Cascade.termU1, hP (n - 1) (by omega)]
        · rcases n with _ | _ | m
          · rfl
          · rfl
          · simp only [AffineCore.Cascade.termU2, hP m (by omega)]
      · simp only [AffineCore.Cascade.termU3, hV (n - 1) (by omega)]
    · simp only [AffineCore.Cascade.termU4]
      congr 1
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      have hi' : i < n := Finset.mem_range.1 hi
      rw [hP i hi', hZ (n - 1 - i) (by omega)]
  · simp only [AffineCore.Cascade.termU5]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    have hi' : i < n - 1 := Finset.mem_range.1 hi
    rw [hP i (by omega), hZ (n - 2 - i) (by omega)]

end StatementLocality

/-- The statement's forcing pair `fPair` written with `pairOf`. -/
private theorem lf_fPair_eq (L : Cascade.LayerCoeffs) (Y : ℕ → Cascade.LevelPair) (n : ℕ) :
    AffineCore.Cascade.fPair L Y n = pairOf (fun x ↦ -(Pne (AffineCore.Cascade.Stheta L Y n) x))
      (fun x ↦ -(sAnti (Pne (AffineCore.Cascade.Stomega L Y n)) x)) := rfl

/-- On the slab the statement's forcing `fPair` of level `n` equals the framework forcing, when the
sources agree there. -/
theorem lf_forcing_agree (G : LevelGeom) {Sc : Scales} {Lfw : Construction.Cascade.LayerCoeffFns}
    (hθ : G.Stheta = Construction.Cascade.Stheta Sc Lfw)
    (hω : G.Stomega = Construction.Cascade.Stomega Sc Lfw)
    {L : Cascade.LayerCoeffs} {Y : ℕ → Cascade.LevelPair} {n : ℕ}
    (hΘ : ∀ x ∈ G.D.slab, AffineCore.Cascade.Stheta L Y n x =
      Construction.Cascade.Stheta Sc Lfw Y n x)
    (hΩ : ∀ x ∈ G.D.slab, AffineCore.Cascade.Stomega L Y n x =
      Construction.Cascade.Stomega Sc Lfw Y n x) :
    ∀ x ∈ G.D.slab, AffineCore.Cascade.fPair L Y n x = G.forcing Y n x := by
  intro x hx
  rw [lf_fPair_eq]
  have h1 : Pne (AffineCore.Cascade.Stheta L Y n) x = Pne (G.Stheta Y n) x := by
    rw [hθ]; simp only [Pne, hΘ x hx, smean_congr G.D.sCyl_slab hΘ hx]
  have h2 : sAnti (Pne (AffineCore.Cascade.Stomega L Y n)) x = sAnti (Pne (G.Stomega Y n)) x := by
    rw [hω]
    refine sAnti_congr G.D.sCyl_slab (fun y hy ↦ ?_) hx
    simp only [Pne, hΩ y hy, smean_congr G.D.sCyl_slab hΩ hy]
  simp only [LevelGeom.forcing, pairOf, h1, h2]

/-- `lf_levels_eq` when the sources of the geometry are the builders and agree with the statement
sources on the slab. -/
private theorem lf_levels_eq_of_sources (G : LevelGeom) {Sc : Scales}
    {Lfw : Construction.Cascade.LayerCoeffFns}
    (hθ : G.Stheta = Construction.Cascade.Stheta Sc Lfw)
    (hω : G.Stomega = Construction.Cascade.Stomega Sc Lfw)
    {ah bh : ℝ → ℝ} {CR : ℝ} (hR : Propagator G.D G.Acoef G.R CR)
    (hAI : ∀ t ∈ G.D.I, G.Acoef t = Cascade.ampOp (ah t) (bh t))
    {L : Cascade.LayerCoeffs} {Y : ℕ → Cascade.LevelPair} {J : ℕ}
    (h0 : Y 0 = (G.V0, G.W0))
    (hsol : ∀ n, 1 ≤ n → n ≤ J →
      Cascade.SolvesForced G.D ah bh (AffineCore.Cascade.fPair L Y n) (Cascade.yPair Y n))
    (hF : ∀ n, 1 ≤ n → n ≤ J → (∀ j < n, Y j = G.levels j) → Forcing G.D (G.forcing Y n))
    (hΘ : ∀ n, 1 ≤ n → n ≤ J → (∀ j < n, Y j = G.levels j) →
      ∀ x ∈ G.D.slab, AffineCore.Cascade.Stheta L Y n x = Construction.Cascade.Stheta Sc Lfw Y n x)
    (hΩ : ∀ n, 1 ≤ n → n ≤ J → (∀ j < n, Y j = G.levels j) →
      ∀ x ∈ G.D.slab, AffineCore.Cascade.Stomega L Y n x =
        Construction.Cascade.Stomega Sc Lfw Y n x) :
    ∀ n, n ≤ J → Y n = G.levels n := by
  refine lf_levels_eq G hR hAI h0 hsol (fun n hn hnJ hlow ↦ ?_)
  have hfc : G.forcing (trunc G.levels n) n = G.forcing Y n :=
    lf_forcing_congr G hθ hω hn (fun j hj ↦ by rw [trunc_of_lt hj, hlow j hj])
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [hfc]; exact hF n hn hnJ hlow
  · rw [hfc]; exact lf_forcing_agree G hθ hω (hΘ n hn hnJ hlow) (hΩ n hn hnJ hlow) x hx

section Record
open AffineCore.Construction.Cascade.Decomp AffineCore.Construction.Cascade.LevelSourcesAux

/-- A family that agrees with the cascade levels below `n` is regular after truncation at `n`, when
`2n ≤ rstar + 1` and the three leaves hold. -/
private theorem lf_regular_trunc (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) {Y : ℕ → AffineCore.Cascade.LevelPair} {n : ℕ} (hn : 2 * n ≤ C.rstar + 1)
    (hlow : ∀ j < n, Y j = C.levels j) : FamilyRegular C.D (trunc Y n) := by
  intro j
  by_cases hj : j < n
  · have hOK := C.levelOK_all hZ hθ hω C.levels_isCascade j
    have hV : Y0Mem C.D C.S.wt (C.ampV j 0) 0 (Y j).1 := by
      rw [hlow j hj]; exact hOK.memV 0 (by omega)
    have hW : Y0Mem C.D C.S.wt (C.ampV j 0) 0 (Y j).2 := by
      rw [hlow j hj]; exact hOK.memW 0 (by omega)
    simp only [trunc_of_lt hj]
    exact ⟨hV.smooth, hW.smooth, hV.periodic, hW.periodic, hW.mean_zero⟩
  · have hz : trunc Y n j = (fun _ ↦ 0, fun _ ↦ 0) := by simp [trunc, hj]
    rw [hz]
    refine ⟨contDiffOn_const, contDiffOn_const, fun _ ↦ by simp, fun _ ↦ by simp, fun x _ ↦ ?_⟩
    simp [smean]

/-- A family that agrees with the cascade levels below `n` vanishes before planting after truncation
at `n`. -/
private theorem lf_planted_trunc (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) {Y : ℕ → AffineCore.Cascade.LevelPair} {n : ℕ} (hn : 2 * n ≤ C.rstar + 1)
    (hlow : ∀ j < n, Y j = C.levels j) : Planted C.D.tin (trunc Y n) := by
  intro j
  by_cases hj : j < n
  · have hOK := C.levelOK_all hZ hθ hω C.levels_isCascade j
    simp only [trunc_of_lt hj, hlow j hj]
    exact ⟨(hOK.memV 0 (by omega)).vanish, (hOK.memW 0 (by omega)).vanish⟩
  · have hz : trunc Y n j = (fun _ ↦ 0, fun _ ↦ 0) := by simp [trunc, hj]
    rw [hz]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- For level data whose sources are the builders of coefficients agreeing with `L`, a family
solving the statement's forced systems up to `J` with `2J ≤ rstar + 1` is the cascade up to `J`. -/
private theorem lf_levels_eq_of_record (C : LevelData) (hZ : C.LeafZ) (hθl : C.LeafTheta)
    (hωl : C.LeafOmega)
    {Lfw : Construction.Cascade.LayerCoeffFns}
    (hθ : C.Stheta = Construction.Cascade.Stheta C.S Lfw)
    (hω : C.Stomega = Construction.Cascade.Stomega C.S Lfw)
    {L : AffineCore.Cascade.LayerCoeffs} (hagree : CoeffsAgree C.D C.S L Lfw)
    (hreg : CoeffsRegular C.D L)
    {ah bh : ℝ → ℝ} (hAI : ∀ t ∈ C.D.I, C.Acoef t = Cascade.ampOp (ah t) (bh t))
    {Y : ℕ → AffineCore.Cascade.LevelPair} {J : ℕ} (hJ : 2 * J ≤ C.rstar + 1)
    (h0 : Y 0 = (C.V0, C.W0))
    (hsol : ∀ n, 1 ≤ n → n ≤ J →
      Cascade.SolvesForced C.D ah bh (AffineCore.Cascade.fPair L Y n)
        (AffineCore.Cascade.yPair Y n)) :
    ∀ n, n ≤ J → Y n = C.levels n := by
  refine lf_levels_eq_of_sources C.toLevelGeom hθ hω C.prop hAI h0 hsol ?_ ?_ ?_
  · intro n hn hnJ hlow
    have hreg' := lf_regular_trunc C hZ hθl hωl (by omega) hlow
    have hpl := lf_planted_trunc C hZ hθl hωl (by omega) hlow
    have hF := forcing_regular' (Sc := C.S) hagree hreg hreg' hpl n
    have heq : ∀ j < n, trunc Y n j = Y j := fun j hj ↦ trunc_of_lt hj
    rw [lf_Stheta_congr C.S Lfw hn heq, lf_Stomega_congr C.S Lfw hn heq] at hF
    simpa only [LevelGeom.forcing, hθ, hω] using hF
  · intro n hn hnJ hlow x hx
    have hreg' := lf_regular_trunc C hZ hθl hωl (by omega) hlow
    have heq : ∀ j < n, trunc Y n j = Y j := fun j hj ↦ trunc_of_lt hj
    have := (sources_agree' (Sc := C.S) hagree hreg hreg' n).1 n hn le_rfl x hx
    rwa [lf_st_Stheta_congr L hn heq, lf_Stheta_congr C.S Lfw hn heq] at this
  · intro n hn hnJ hlow x hx
    have hreg' := lf_regular_trunc C hZ hθl hωl (by omega) hlow
    have heq : ∀ j < n, trunc Y n j = Y j := fun j hj ↦ trunc_of_lt hj
    have := (sources_agree' (Sc := C.S) hagree hreg hreg' n).2 n hn le_rfl x hx
    rwa [lf_st_Stomega_congr L hn heq, lf_Stomega_congr C.S Lfw hn heq] at this

end Record

section Layer
open AffineCore.Construction.Cascade.Decomp AffineCore.Construction.Cascade.LevelDataOfAux

/-- `lf_levels_eq_of_record` for the level data `levelDataOf` built from the layer geometry
`ldoGeom`. -/
theorem lf_levels_eq_of_layer {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs} {ah bh : ℝ → ℝ}
    (hA : ContDiffOn ℝ ∞ (ampMatrix ah bh) Sc.toFrame.cdom) {V0 W0 : P3 → ℝ} {U : UniversalData}
    {LC : LeafConsts} {rstar : ℕ}
    (hin : LevelDataInputs (ldoGeom Sc (fieldsOf L) ah bh hA V0 W0) U rstar)
    (hZ : (levelDataOf _ U LC rstar hin).LeafZ) (hθl : (levelDataOf _ U LC rstar hin).LeafTheta)
    (hωl : (levelDataOf _ U LC rstar hin).LeafOmega)
    (hagree : CoeffsAgree Sc.toFrame Sc L (fieldsOf L)) (hreg : CoeffsRegular Sc.toFrame L)
    {Y : ℕ → AffineCore.Cascade.LevelPair} {J : ℕ} (hJ : 2 * J ≤ rstar + 1)
    (h0 : Y 0 = (V0, W0))
    (hsol : ∀ n, 1 ≤ n → n ≤ J →
      Cascade.SolvesForced Sc.toFrame ah bh (AffineCore.Cascade.fPair L Y n)
        (AffineCore.Cascade.yPair Y n)) :
    ∀ n, n ≤ J → Y n = (levelDataOf _ U LC rstar hin).levels n :=
  lf_levels_eq_of_record (levelDataOf _ U LC rstar hin) hZ hθl hωl rfl rfl hagree hreg
    (fun t _ ↦ (AmpOpBridge.lem_5_3_br_ampOp_eq (ah t) (bh t)).symm) hJ h0 hsol

end Layer

end AffineCore.Construction.Cascade.LevelFamilyAux

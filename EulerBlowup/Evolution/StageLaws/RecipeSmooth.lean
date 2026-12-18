/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.TimeIntegral
import BoussinesqBlowup.Evolution.StageLaws.Laws.Regularity
import BoussinesqBlowup.Evolution.StageLaws.StageLaw.Phases
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.ModelSize
import EulerBlowup.Evolution.RecipeRegR.VorticityForce.BackgroundJets

public import EulerBlowup.Evolution.Tower.Field
public import EulerBlowup.Evolution.RecipeRegR.RecipeOps
import EulerBlowup.TowerData.State
import PDE.FDeriv.PartialDeriv
import BoussinesqBlowup.Kit.SmoothODE
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Time smoothness of the ring recipe

The ring recipe operations are `C^n` in time along `C^n` data (`recipeOpsN`). The step that needs
care is the Taylor truncation of the background, which `smoothFamN_taylorTrunc_of_jet_eq_sum`
handles.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer PDE
open BoussinesqBlowup.Evolution.Tower
    (PhaseData PhaseBox pNorm dPu dPC dHold slowOf svOf PsiProf dPsiS dPsiC bound_lipschitz_mul)

/-- Along a `C^n` node path off the axis, the mixed partials of `r^(-k)` at the node are `C^n` in
time. -/
private theorem recipeOpsN_s_lit3_1_aux_pathN (g : RingGeom) (k : ℕ) {n : ℕ∞}
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContDiffOn ℝ n xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) (p q : ℕ) :
    ContDiffOn ℝ n (fun t ↦ Analysis.mixedPartial p q
      (fun y : R2 ↦ ((g.rad y) ^ k)⁻¹) (xc t)) I := by
  obtain ⟨hU, hsm, -, -, hKU, hball, -⟩ := reg_bgJetsR_fam_s_cyl_0_aux_half g k
  have hmaps : Set.MapsTo xc I {y : R2 | 0 < g.rad y} := fun t ht ↦ by
    have := hball (xc t) (hok t ht) 0 (Metric.mem_ball_self (by have := g.R₀_pos; positivity))
    rw [add_zero] at this
    exact hKU this
  exact ((BoussinesqBlowup.Evolution.cnormOn_add_le_aux_smooth hU hsm _).of_le
      (by exact_mod_cast le_top)).comp hxc hmaps

/-- The Taylor polynomials of `1 / r` at a `C^n` node form a `C^n` family. -/
private theorem recipeOpsN_s_lit3_1_aux_famN_invR (g : RingGeom) (M : ℕ) {n : ℕ∞}
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContDiffOn ℝ n xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) :
    Evolution.SmoothFamN n I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ (g.radN (xc t) x)⁻¹) x) := by
  refine Evolution.smoothFamN_taylorTrunc I M _ fun p q _ ↦ ?_
  have e : (fun t ↦ Analysis.mixedPartial p q (fun x ↦ (g.radN (xc t) x)⁻¹) 0) =
      fun t ↦ Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) (xc t) :=
    funext fun t ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_invR g (xc t) p q
  rw [e]; exact recipeOpsN_s_lit3_1_aux_pathN g 1 hxc hok p q

/-- The Taylor polynomials of `c(t) / r` form a `C^n` family. -/
private theorem recipeOpsN_s_lit3_1_aux_famN_cR (g : RingGeom) (M : ℕ) {n : ℕ∞}
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContDiffOn ℝ n xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) {c : ℝ → ℝ} (hc : ContDiffOn ℝ n c I) :
    Evolution.SmoothFamN n I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ c t / g.radN (xc t) x) x) := by
  refine Evolution.smoothFamN_taylorTrunc I M _ fun p q _ ↦ ?_
  have e : (fun t ↦ Analysis.mixedPartial p q (fun x ↦ c t / g.radN (xc t) x) 0) =
      fun t ↦ c t * Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 1)⁻¹) (xc t) :=
    funext fun t ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_cR g (xc t) (c t) p q
  rw [e]; exact hc.mul (recipeOpsN_s_lit3_1_aux_pathN g 1 hxc hok p q)

/-- The Taylor polynomials of `1 / r³` form a `C^n` family. -/
private theorem recipeOpsN_s_lit3_1_aux_famN_invR3 (g : RingGeom) (M : ℕ) {n : ℕ∞}
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContDiffOn ℝ n xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) :
    Evolution.SmoothFamN n I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ ((g.radN (xc t) x) ^ 3)⁻¹) x) := by
  refine Evolution.smoothFamN_taylorTrunc I M _ fun p q _ ↦ ?_
  have e : (fun t ↦ Analysis.mixedPartial p q (fun x ↦ ((g.radN (xc t) x) ^ 3)⁻¹) 0) =
      fun t ↦ Analysis.mixedPartial p q (fun y : R2 ↦ ((g.rad y) ^ 3)⁻¹) (xc t) :=
    funext fun t ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_invR3 g (xc t) p q
  rw [e]; exact recipeOpsN_s_lit3_1_aux_pathN g 3 hxc hok p q

/-- A Taylor-truncated family is `C^n` in time when each jet at the origin is a Leibniz sum of `C^n`
coefficients against the jets of `c / rad ^ k` along a `C^n` centre path. -/
private theorem smoothFamN_taylorTrunc_of_jet_eq_sum (g : RingGeom) (M k : ℕ) (c : ℝ) {n : ℕ∞}
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContDiffOn ℝ n xc I) (hok : ∀ t ∈ I, g.NodeOK (xc t)) {F : ℝ → R2 → ℝ}
    (u : ℝ → ℕ → ℕ → ℝ)
    (hu : ∀ a b : ℕ, a + b ≤ M → ContDiffOn ℝ n (fun t ↦ u t a b) I)
    (hF : ∀ t ∈ I, ∀ p q : ℕ, Analysis.mixedPartial p q (F t) 0 =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (Nat.choose p a : ℝ) * Nat.choose q b * u t a b *
          (c * Analysis.mixedPartial (p - a) (q - b) (fun y : R2 ↦ ((g.rad y) ^ k)⁻¹) (xc t))) :
    Evolution.SmoothFamN n I univ (fun t x ↦ Analysis.taylorTrunc M (F t) x) := by
  refine Evolution.smoothFamN_taylorTrunc I M _ fun p q hpq ↦ ?_
  refine (ContDiffOn.sum fun a ha ↦ ContDiffOn.sum fun b hb ↦ ?_).congr fun t ht ↦ hF t ht p q
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  exact (contDiffOn_const.mul (hu a b (by omega))).mul
    (contDiffOn_const.mul (recipeOpsN_s_lit3_1_aux_pathN g k hxc hok _ _))

/-- The Taylor polynomials of `2 f / r³` form a `C^n` family when the jets of `f` are `C^n` in
time. -/
private theorem recipeOpsN_s_lit3_1_aux_famN_kappa (g : RingGeom) (M : ℕ) {n : ℕ∞}
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContDiffOn ℝ n xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) (f : ℝ → R2 → ℝ) (hf : ∀ t ∈ I, ContDiff ℝ ∞ (f t))
    (hj : ∀ a b : ℕ, a + b ≤ M → ContDiffOn ℝ n (fun t ↦ Analysis.mixedPartial a b (f t) 0) I) :
    Evolution.SmoothFamN n I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ 2 * f t x / (g.radN (xc t) x) ^ 3) x) :=
  smoothFamN_taylorTrunc_of_jet_eq_sum g M 3 2 hxc hok (fun t a b ↦
    Analysis.mixedPartial a b (f t) 0) hj
    fun t ht ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_kappa g (xc t) (hok t ht) (f t) (hf t ht)

/-- The Taylor polynomials of `2 ∂₀ f / r³` form a `C^n` family. -/
private theorem recipeOpsN_s_lit3_1_aux_famN_gz (g : RingGeom) (M : ℕ) {n : ℕ∞}
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContDiffOn ℝ n xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) (f : ℝ → R2 → ℝ) (hf : ∀ t ∈ I, ContDiff ℝ ∞ (f t))
    (hj : ∀ a b : ℕ, a + b ≤ M + 1 → ContDiffOn ℝ n (fun t ↦ Analysis.mixedPartial a b (f t) 0) I) :
    Evolution.SmoothFamN n I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ 2 * pd 0 (f t) x / (g.radN (xc t) x) ^ 3) x) :=
  smoothFamN_taylorTrunc_of_jet_eq_sum g M 3 2 hxc hok (fun t a b ↦
    Analysis.mixedPartial (a + 1) b (f t) 0)
    (fun a b hab ↦ hj (a + 1) b (by omega))
    fun t ht ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_gz g (xc t) (hok t ht) (f t) (hf t ht)

/-- The Taylor polynomials of `f / r` form a `C^n` family. -/
private theorem recipeOpsN_s_lit3_1_aux_famN_omR (g : RingGeom) (M : ℕ) {n : ℕ∞}
    {I : Set ℝ} {xc : ℝ → R2}
    (hxc : ContDiffOn ℝ n xc I)
    (hok : ∀ t ∈ I, g.NodeOK (xc t)) (f : ℝ → R2 → ℝ) (hf : ∀ t ∈ I, ContDiff ℝ ∞ (f t))
    (hj : ∀ a b : ℕ, a + b ≤ M → ContDiffOn ℝ n (fun t ↦ Analysis.mixedPartial a b (f t) 0) I) :
    Evolution.SmoothFamN n I univ (fun t x ↦
      Analysis.taylorTrunc M (fun x ↦ f t x / g.radN (xc t) x) x) :=
  smoothFamN_taylorTrunc_of_jet_eq_sum g M 1 1 hxc hok (fun t a b ↦
    Analysis.mixedPartial a b (f t) 0) hj
    fun t ht ↦ reg_bgJetsR_fam_s_cyl_0_aux_jet_omR g (xc t) (hok t ht) (f t) (hf t ht)

/-- On `C^n` data the node scalars and the background jets at the node are `C^n` in time. -/
private theorem recipeOpsN_s_lit3_1_aux_scalarsN {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) {n : ℕ∞}
    (hxc : ContDiffOn ℝ n B.xc (Icc B.tIn τ)) (hxcd : ContDiffOn ℝ n B.xcdot (Icc B.tIn τ))
    (hjTh : ∀ a b : ℕ, a + b ≤ p.M + 1 →
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ))
    (hjOm : ∀ a b : ℕ, a + b ≤ p.M →
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jOm a b t) (Icc B.tIn τ)) :
    ContDiffOn ℝ n B.rc (Icc B.tIn τ) ∧ (∀ t ∈ Icc B.tIn τ, 7 * g.r₀ / 8 ≤ B.rc t ∧ 0 < B.rc t) ∧
    ContDiffOn ℝ n B.mu (Icc B.tIn τ) ∧ ContDiffOn ℝ n B.kappaC (Icc B.tIn τ) ∧
    ContDiffOn ℝ n B.gz (Icc B.tIn τ) ∧
    ContDiffOn ℝ n (fun t ↦ B.OmC t / B.rc t) (Icc B.tIn τ) ∧
    (∀ i : Fin 2, ContDiffOn ℝ n (fun t ↦ B.H t i) (Icc B.tIn τ)) ∧
    (∀ a b : ℕ, a + b ≤ p.M + 1 →
      ContDiffOn ℝ n (fun t ↦ Analysis.mixedPartial a b (B.Th t) 0) (Icc B.tIn τ)) ∧
    (∀ a b : ℕ, a + b ≤ p.M →
      ContDiffOn ℝ n (fun t ↦ Analysis.mixedPartial a b (B.Om t) 0) (Icc B.tIn τ)) := by
  have hM : 1 ≤ p.M := BoussinesqBlowup.Evolution.reg_solOp_size_aux_M p
  have hrad := (reg_bgJetsR_fam_s_cyl_0_aux_half g 1).2.2.2.2.2.2
  have erc : B.rc = fun t ↦ g.r₀ + (B.xc t) 1 := funext fun t ↦ hrad _
  have hrc : ContDiffOn ℝ n B.rc (Icc B.tIn τ) := by
    rw [erc]
    exact contDiffOn_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hxc)
  have hrc7 : ∀ t ∈ Icc B.tIn τ, 7 * g.r₀ / 8 ≤ B.rc t ∧ 0 < B.rc t :=
    (reg_bgJetsR_fam_s_cyl_0_aux_scalars h).2.1
  have hjTh' : ∀ a b : ℕ, a + b ≤ p.M + 1 →
      ContDiffOn ℝ n (fun t ↦ Analysis.mixedPartial a b (B.Th t) 0) (Icc B.tIn τ) :=
    fun a b hab ↦ hjTh a b hab
  have hjOm' : ∀ a b : ℕ, a + b ≤ p.M →
      ContDiffOn ℝ n (fun t ↦ Analysis.mixedPartial a b (B.Om t) 0) (Icc B.tIn τ) :=
    fun a b hab ↦ hjOm a b hab
  have hrc3 : ContDiffOn ℝ n (fun t ↦ B.rc t ^ 3) (Icc B.tIn τ) := hrc.pow 3
  have hrc3ne : ∀ t ∈ Icc B.tIn τ, B.rc t ^ 3 ≠ 0 :=
    fun t ht ↦ pow_ne_zero _ (ne_of_gt (hrc7 t ht).2)
  refine ⟨hrc, hrc7, ?_, ?_, ?_, ?_, ?_, hjTh', hjOm'⟩
  · change ContDiffOn ℝ n (fun t ↦ (B.xcdot t) 1 / B.rc t) (Icc B.tIn τ)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hxcd).div hrc
      fun t ht ↦ ne_of_gt (hrc7 t ht).2
  · change ContDiffOn ℝ n (fun t ↦ 2 * B.GamC t / B.rc t ^ 3) (Icc B.tIn τ)
    have hG : ContDiffOn ℝ n (fun t ↦ B.GamC t) (Icc B.tIn τ) := hjTh' 0 0 (by omega)
    exact ((contDiffOn_const.mul hG).div hrc3 hrc3ne)
  · change ContDiffOn ℝ n (fun t ↦ 2 * (B.G t 0) / B.rc t ^ 3) (Icc B.tIn τ)
    have e : (fun t ↦ B.G t 0) = fun t ↦ Analysis.mixedPartial 1 0 (B.Th t) 0 :=
      funext fun t ↦ (Evolution.reg_bgScalars_fam_aux_G B.toBackground t).1
    exact ((contDiffOn_const.mul (by rw [e]; exact hjTh' 1 0 (by omega))).div hrc3 hrc3ne)
  · have hO : ContDiffOn ℝ n (fun t ↦ B.OmC t) (Icc B.tIn τ) := hjOm' 0 0 (by omega)
    exact hO.div hrc fun t ht ↦ ne_of_gt (hrc7 t ht).2
  · intro i
    have e : (fun t ↦ B.H t) = fun t ↦ (Analysis.mixedPartial 1 0 (B.Om t) 0) • (e 0 : R2) +
        (Analysis.mixedPartial 0 1 (B.Om t) 0) • e 1 := rfl
    have hH : ContDiffOn ℝ n (fun t ↦ B.H t) (Icc B.tIn τ) := by
      rw [e]
      exact ((hjOm' 1 0 (by omega)).smul contDiffOn_const).add
          ((hjOm' 0 1 (by omega)).smul contDiffOn_const)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hH

/-- On `C^n` data all ring background coefficients of the recipe are `C^n` families. -/
private theorem recipeOpsN_s_lit3_1_aux_bgJetsRN {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) {n : ℕ∞}
    (hxc : ContDiffOn ℝ n B.xc (Icc B.tIn τ)) (hxcd : ContDiffOn ℝ n B.xcdot (Icc B.tIn τ))
    (hjTh : ∀ a b : ℕ, a + b ≤ p.M + 1 →
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ))
    (hjU : ∀ (i : Fin 2) (a b : ℕ), a + b ≤ p.M →
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jU i a b t) (Icc B.tIn τ))
    (hjOm : ∀ a b : ℕ, a + b ≤ p.M →
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jOm a b t) (Icc B.tIn τ)) (i : Fin 2) :
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ -B.PMinvR p.M t x) ∧
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ -(B.PMU p.M t x 1 * B.PMinvR p.M t x) -
      B.mu t * (B.PMrcOverR p.M t x - 1)) ∧
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMkappa p.M t x - B.kappaC t) ∧
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMkappa p.M t x) ∧
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ -B.PMOmOverR p.M t x) ∧
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ -(B.PMgz p.M t x - B.gz t)) ∧
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ -B.PMinvR3 p.M t x) ∧
    ContDiffOn ℝ n (fun t ↦ B.H t i) (Icc B.tIn τ) ∧
    ContDiffOn ℝ n (fun t ↦ -(B.OmC t / B.rc t)) (Icc B.tIn τ) ∧
    ContDiffOn ℝ n (fun t ↦ -B.gz t) (Icc B.tIn τ) ∧ ContDiffOn ℝ n B.kappaC (Icc B.tIn τ) ∧
    ContDiffOn ℝ n B.mu (Icc B.tIn τ) ∧ ContDiffOn ℝ n B.rc (Icc B.tIn τ) := by
  obtain ⟨hrc, _, hmu, hkap, hgz, hOmC, hH, hjTh', hjOm'⟩ :=
    recipeOpsN_s_lit3_1_aux_scalarsN h hxc hxcd hjTh hjOm
  have hok := h.node_ok
  have hTh : ∀ t ∈ Icc B.tIn τ, ContDiff ℝ ∞ (B.Th t) := fun t ht ↦ (h.smooth_bg t ht).1
  have hOm : ∀ t ∈ Icc B.tIn τ, ContDiff ℝ ∞ (B.Om t) := fun t ht ↦ (h.smooth_bg t ht).2.1
  have hU : IsOpen (univ : Set R2) := isOpen_univ
  have f1 : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMinvR p.M t x) :=
    Evolution.regN_Ft_aux_congr hU (recipeOpsN_s_lit3_1_aux_famN_invR g p.M hxc hok)
      (fun t _ x _ ↦ rfl)
  have f2 : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMrcOverR p.M t x) :=
    Evolution.regN_Ft_aux_congr hU (recipeOpsN_s_lit3_1_aux_famN_cR g p.M hxc hok hrc)
      (fun t _ x _ ↦ rfl)
  have f3 : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMinvR3 p.M t x) :=
    Evolution.regN_Ft_aux_congr hU (recipeOpsN_s_lit3_1_aux_famN_invR3 g p.M hxc hok)
      (fun t _ x _ ↦ rfl)
  have f4 : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMkappa p.M t x) :=
    Evolution.regN_Ft_aux_congr hU
      (recipeOpsN_s_lit3_1_aux_famN_kappa g p.M hxc hok (fun t ↦ B.Th t) hTh
      (fun a b hab ↦ hjTh' a b (by omega))) (fun t _ x _ ↦ rfl)
  have f5 : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMgz p.M t x) :=
    Evolution.regN_Ft_aux_congr hU (recipeOpsN_s_lit3_1_aux_famN_gz g p.M hxc hok
      (fun t ↦ B.Th t) hTh hjTh') (fun t _ x _ ↦ rfl)
  have f6 : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMOmOverR p.M t x) :=
    Evolution.regN_Ft_aux_congr hU (recipeOpsN_s_lit3_1_aux_famN_omR g p.M hxc hok
      (fun t ↦ B.Om t) hOm hjOm') (fun t _ x _ ↦ rfl)
  have fU : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMU p.M t x 1) := by
    have hT := Evolution.smoothFamN_taylorTrunc (Icc B.tIn τ) p.M (fun t y ↦ B.U t y 1)
        (fun a b hab ↦ hjU 1 a b hab)
    exact Evolution.regN_Ft_aux_congr hU hT (fun t _ x _ ↦
        (PMU_apply_eq_taylorTrunc B.toBackground p.M t x 1).symm)
  have cmu : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.mu t) :=
    Evolution.smoothFamN_const univ hmu
  have ckap : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.kappaC t) :=
    Evolution.smoothFamN_const univ hkap
  have cgz : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.gz t) :=
    Evolution.smoothFamN_const univ hgz
  have c1 : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun (_ : ℝ) (_ : R2) ↦ (1 : ℝ)) :=
    Evolution.smoothFamN_const univ contDiffOn_const
  refine ⟨BoussinesqBlowup.Evolution.regN_Ft_aux_rneg hU f1, ?_,
      Evolution.smoothFamN_sub hU f4 ckap, f4,
      BoussinesqBlowup.Evolution.regN_Ft_aux_rneg hU f6,
    BoussinesqBlowup.Evolution.regN_Ft_aux_rneg hU (Evolution.smoothFamN_sub hU f5 cgz),
      BoussinesqBlowup.Evolution.regN_Ft_aux_rneg hU f3, hH i, hOmC.neg,
    hgz.neg, hkap, hmu, hrc⟩
  exact Evolution.smoothFamN_sub hU
      (BoussinesqBlowup.Evolution.regN_Ft_aux_rneg hU (Evolution.smoothFamN_mul hU fU f1))
    (Evolution.smoothFamN_mul hU cmu (Evolution.smoothFamN_sub hU f2 c1))

/-- `C^n` families of complex functions are closed under subtraction. -/
private theorem recipeOpsN_s_cyl_7_aux_csubN {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {n : ℕ∞}
    {Q : Set α} {S : Set R2} (hS : IsOpen S)
    {A B : α → R2 → ℂ} (hA : Evolution.SmoothFamN n Q S (fun p x ↦ (A p x).re) ∧
      Evolution.SmoothFamN n Q S (fun p x ↦ (A p x).im))
    (hB : Evolution.SmoothFamN n Q S (fun p x ↦ (B p x).re) ∧
      Evolution.SmoothFamN n Q S (fun p x ↦ (B p x).im)) :
    Evolution.SmoothFamN n Q S (fun p x ↦ (A p x - B p x).re) ∧
    Evolution.SmoothFamN n Q S (fun p x ↦ (A p x - B p x).im) :=
  ⟨Evolution.regN_Ft_aux_congr hS (Evolution.smoothFamN_sub hS hA.1 hB.1) (fun _ _ _ _ ↦ by simp),
    Evolution.regN_Ft_aux_congr hS (Evolution.smoothFamN_sub hS hA.2 hB.2) (fun _ _ _ _ ↦ by simp)⟩

/-- The distance to the axis seen from a `C^n` node is a `C^n` family. -/
private theorem recipeOpsN_s_cyl_7_aux_radNN {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {n : ℕ∞}
    {Q : Set α} {S : Set R2} (hS : IsOpen S) (rg : RingGeom)
    {xc : α → R2} (hxc : ContDiffOn ℝ n xc Q) :
      Evolution.SmoothFamN n Q S (fun p x ↦ rg.radN (xc p) x) := by
  have hc : ContDiffOn ℝ n (fun p ↦ rg.r₀ + xc p 1) Q :=
    contDiffOn_const.add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxc)
  have hcoord : ContDiff ℝ ∞ (fun x : R2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  refine Evolution.regN_Ft_aux_congr hS
      (Evolution.smoothFamN_add hS (Evolution.smoothFamN_const S hc)
        (Evolution.smoothFamN_fixed Q S hcoord))
    (fun p _ x _ ↦ ?_)
  change rg.r₀ + xc p 1 + x 1 = rg.r₀ + (xc p + x) 1
  rw [PiLp.add_apply, add_assoc]

/-- The reciprocal of a nonvanishing `C^n` family is a `C^n` family. -/
private theorem recipeOpsN_s_cyl_7_aux_invN {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {n : ℕ∞}
    {Q : Set α} {S : Set R2} (hS : IsOpen S)
    {r : α → R2 → ℝ} (hr : Evolution.SmoothFamN n Q S r) (hr0 : ∀ p ∈ Q, ∀ x ∈ S, r p x ≠ 0) :
    Evolution.SmoothFamN n Q S (fun p x ↦ (r p x)⁻¹) :=
  Evolution.regN_Ft_aux_congr hS
    (Evolution.smoothFamN_div hS
      (Evolution.smoothFamN_const S (c := fun _ ↦ (1 : ℝ)) contDiffOn_const) hr hr0)
    (fun _ _ _ _ ↦ by simp)

/-- `TLop` maps `C^n` families to `C^n` families off the axis. -/
private theorem recipeOpsN_s_cyl_7_aux_TLopN {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {n : ℕ∞}
    {Q : Set α} {S : Set R2} (hS : IsOpen S)
    {A : α → R2 → ℂ} (hA : Evolution.SmoothFamN n Q S (fun p x ↦ (A p x).re) ∧
      Evolution.SmoothFamN n Q S (fun p x ↦ (A p x).im))
    {φ : α → R2 → ℝ} (hφ : Evolution.SmoothFamN n Q S φ) (N : ℝ) (rg : RingGeom) {xc : α → R2}
    (hxc : ContDiffOn ℝ n xc Q)
    (hr0 : ∀ p ∈ Q, ∀ x ∈ S, rg.radN (xc p) x ≠ 0) :
    Evolution.SmoothFamN n Q S (fun p x ↦ (Layer.TLop rg (xc p) N (φ p) (A p) x).re) ∧
      Evolution.SmoothFamN n Q S (fun p x ↦ (Layer.TLop rg (xc p) N (φ p) (A p) x).im) := by
  have hT := Evolution.regN_Ft_aux_parT hS hA hφ N
  have h1 := Evolution.regN_Ft_aux_pdC hS hA 1
  have hφ1 : Evolution.SmoothFamN n Q S (fun p x ↦ pd 1 (φ p) x) :=
    BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd hS hφ 1
  have hinv := recipeOpsN_s_cyl_7_aux_invN hS (recipeOpsN_s_cyl_7_aux_radNN hS rg hxc) hr0
  have hB := Evolution.regN_Ft_aux_cmulC hS (Evolution.regN_Ft_aux_cofReal hinv)
    (Evolution.regN_Ft_aux_cadd hS h1
      (Evolution.regN_Ft_aux_cmulC hS
        (Evolution.regN_Ft_aux_cmulC hS (Evolution.regN_Ft_aux_cconst n Q S (Complex.I * N))
          (Evolution.regN_Ft_aux_cofReal hφ1)) hA))
  have hsub := recipeOpsN_s_cyl_7_aux_csubN hS hT hB
  exact ⟨Evolution.regN_Ft_aux_congr hS hsub.1 (fun _ _ _ _ ↦ rfl),
      Evolution.regN_Ft_aux_congr hS hsub.2 (fun _ _ _ _ ↦ rfl)⟩

/-- The ring amplitude coefficients form `C^n` families where `N² |∇φ|² ≠ 0`. -/
private theorem recipeOpsN_s_cyl_7_aux_aRingN {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {n : ℕ∞}
    {Q : Set α} {S : Set R2} (hS : IsOpen S)
    {g φ : α → R2 → ℝ} (hg : Evolution.SmoothFamN n Q S g)
    (hφ : Evolution.SmoothFamN n Q S φ) (N : ℝ)
    (rg : RingGeom) {xc : α → R2}
    (hxc : ContDiffOn ℝ n xc Q) (hr0 : ∀ p ∈ Q, ∀ x ∈ S, rg.radN (xc p) x ≠ 0)
    (hden : ∀ p ∈ Q, ∀ x ∈ S, N ^ 2 * gradSq (φ p) x ≠ 0) :
    ∀ k : ℕ, Evolution.SmoothFamN n Q S (fun p x ↦ (Layer.aRing rg (xc p) N (φ p) (g p) k x).re) ∧
      Evolution.SmoothFamN n Q S (fun p x ↦ (Layer.aRing rg (xc p) N (φ p) (g p) k x).im) := by
  have hφ0 : Evolution.SmoothFamN n Q S (fun p x ↦ pd 0 (φ p) x) :=
    BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd hS hφ 0
  have hφ1 : Evolution.SmoothFamN n Q S (fun p x ↦ pd 1 (φ p) x) :=
    BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd hS hφ 1
  have hd : Evolution.SmoothFamN n Q S (fun p x ↦
      N ^ 2 * (pd 0 (φ p) x * pd 0 (φ p) x + pd 1 (φ p) x * pd 1 (φ p) x)) :=
    Evolution.smoothFamN_mul hS (Evolution.smoothFamN_const S (c := fun _ ↦ N ^ 2) contDiffOn_const)
      (Evolution.smoothFamN_add hS (Evolution.smoothFamN_mul hS hφ0 hφ0)
        (Evolution.smoothFamN_mul hS hφ1 hφ1))
  have hd' : Evolution.SmoothFamN n Q S (fun p x ↦ N ^ 2 * gradSq (φ p) x) :=
    Evolution.regN_Ft_aux_congr hS hd (fun _ _ _ _ ↦ by simp [gradSq, sq])
  have hrg : Evolution.SmoothFamN n Q S (fun p x ↦ rg.radN (xc p) x * g p x) :=
    Evolution.smoothFamN_mul hS (recipeOpsN_s_cyl_7_aux_radNN hS rg hxc) hg
  intro k
  induction k with
  | zero =>
    have h0 := Evolution.regN_Ft_aux_cdiv hS (Evolution.regN_Ft_aux_cofReal hrg) hd' hden
    exact ⟨Evolution.regN_Ft_aux_congr hS h0.1 (fun _ _ _ _ ↦ rfl),
        Evolution.regN_Ft_aux_congr hS h0.2 (fun _ _ _ _ ↦ rfl)⟩
  | succ k ih =>
    have h1 :=
      Evolution.regN_Ft_aux_cdiv hS (recipeOpsN_s_cyl_7_aux_TLopN hS ih hφ N rg hxc hr0) hd' hden
    exact ⟨Evolution.regN_Ft_aux_congr hS h1.1 (fun _ _ _ _ ↦ rfl),
        Evolution.regN_Ft_aux_congr hS h1.2 (fun _ _ _ _ ↦ rfl)⟩

/-- `ARing` forms a `C^n` family where `N² |∇φ|² ≠ 0`. -/
private theorem recipeOpsN_s_cyl_7_aux_ARingN {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {n : ℕ∞}
    {Q : Set α} {S : Set R2} (hS : IsOpen S)
    {g φ : α → R2 → ℝ} (hg : Evolution.SmoothFamN n Q S g)
    (hφ : Evolution.SmoothFamN n Q S φ) (N : ℝ)
    (rg : RingGeom) {xc : α → R2}
    (hxc : ContDiffOn ℝ n xc Q) (hr0 : ∀ p ∈ Q, ∀ x ∈ S, rg.radN (xc p) x ≠ 0)
    (hden : ∀ p ∈ Q, ∀ x ∈ S, N ^ 2 * gradSq (φ p) x ≠ 0) (K : ℕ) :
    Evolution.SmoothFamN n Q S (fun p x ↦ (Layer.ARing rg (xc p) N (φ p) (g p) K x).re) ∧
      Evolution.SmoothFamN n Q S (fun p x ↦ (Layer.ARing rg (xc p) N (φ p) (g p) K x).im) := by
  have h := recipeOpsN_s_cyl_7_aux_aRingN hS hg hφ N rg hxc hr0 hden
  refine ⟨Evolution.regN_Ft_aux_congr hS (Evolution.smoothFamN_sum hS (Finset.range (K + 1))
      (fun k p x ↦ (Layer.aRing rg (xc p) N (φ p) (g p) k x).re) (fun k _ ↦ (h k).1))
        (fun _ _ _ _ ↦ ?_),
    Evolution.regN_Ft_aux_congr hS (Evolution.smoothFamN_sum hS (Finset.range (K + 1))
      (fun k p x ↦ (Layer.aRing rg (xc p) N (φ p) (g p) k x).im) (fun k _ ↦ (h k).2))
        (fun _ _ _ _ ↦ ?_)⟩
  · simp [Layer.ARing, Complex.re_sum]
  · simp [Layer.ARing, Complex.im_sum]

/-- The components of the rotated gradient of a `C^n` family form `C^n` families. -/
private theorem recipeOpsN_s_cyl_7_aux_perp_compN {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α]
    {n : ℕ∞} {Q : Set α} {S : Set R2} (hS : IsOpen S)
    {f : α → R2 → ℝ} (hf : Evolution.SmoothFamN n Q S f) (m : Fin 2) :
      Evolution.SmoothFamN n Q S (fun p x ↦ perpGrad (f p) x m) := by
  fin_cases m
  · exact Evolution.regN_Ft_aux_congr hS
        (BoussinesqBlowup.Evolution.regN_Ft_aux_rneg hS
          (BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd hS hf 1))
      (fun _ _ _ _ ↦ by simp [perpGrad, e]; rfl)
  · exact Evolution.regN_Ft_aux_congr hS
        (BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd hS hf 0)
        (fun _ _ _ _ ↦ by simp [perpGrad, e]; rfl)

/-- The ring packet velocities form `C^n` families. -/
private theorem recipeOpsN_s_cyl_7_aux_vSCN {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {n : ℕ∞}
    {Q : Set α} {S : Set R2} (hS : IsOpen S)
    {g X : α → R2 → ℝ} (hg : Evolution.SmoothFamN n Q S g) (hX : Evolution.SmoothFamN n Q S X)
    (N : ℝ) (l : ℕ)
    (rg : RingGeom)
    {xc : α → R2} (hxc : ContDiffOn ℝ n xc Q) (hr0 : ∀ p ∈ Q, ∀ x ∈ S, rg.radN (xc p) x ≠ 0)
    (hden : ∀ p ∈ Q, ∀ x ∈ S, N ^ 2 * gradSq (phiL l (X p)) x ≠ 0) (K : ℕ) (m : Fin 2) :
    Evolution.SmoothFamN n Q S (fun p x ↦ (Layer.vSRing rg (xc p) N l (X p) (g p) K x) m) ∧
      Evolution.SmoothFamN n Q S (fun p x ↦ (Layer.vCRing rg (xc p) N l (X p) (g p) K x) m) := by
  have hφ : Evolution.SmoothFamN n Q S (fun p ↦ phiL l (X p)) :=
    Evolution.smoothFamN_mul hS
      (Evolution.smoothFamN_const S (c := fun _ ↦ (l : ℝ)) contDiffOn_const) hX
  have hA := recipeOpsN_s_cyl_7_aux_ARingN hS hg hφ N rg hxc hr0 hden K
  have hinv := recipeOpsN_s_cyl_7_aux_invN hS (recipeOpsN_s_cyl_7_aux_radNN hS rg hxc) hr0
  have hNl : Evolution.SmoothFamN n Q S (fun (_ : α) (_ : R2) ↦ N * l) :=
    Evolution.smoothFamN_const S contDiffOn_const
  have hpX := recipeOpsN_s_cyl_7_aux_perp_compN hS hX m
  have hpre := recipeOpsN_s_cyl_7_aux_perp_compN hS hA.1 m
  have hpim := recipeOpsN_s_cyl_7_aux_perp_compN hS hA.2 m
  have hS1 :=
    Evolution.smoothFamN_add hS (Evolution.smoothFamN_mul hS
        (Evolution.smoothFamN_mul hS hinv (Evolution.smoothFamN_mul hS hNl hA.1)) hpX)
    (Evolution.smoothFamN_mul hS hinv hpim)
  have hC1 :=
    Evolution.smoothFamN_sub hS (Evolution.smoothFamN_mul hS
        (Evolution.smoothFamN_mul hS hinv (Evolution.smoothFamN_mul hS hNl hA.2)) hpX)
    (Evolution.smoothFamN_mul hS hinv hpre)
  refine ⟨Evolution.regN_Ft_aux_congr hS hS1 (fun p _ x _ ↦ ?_),
      Evolution.regN_Ft_aux_congr hS hC1 (fun p _ x _ ↦ ?_)⟩
  · rw [(reg_vMpres_pkg_s_cyl_7_aux_vSC_apply rg (xc p) N l (X p) (g p) K x m).1]
  · rw [(reg_vMpres_pkg_s_cyl_7_aux_vSC_apply rg (xc p) N l (X p) (g p) K x m).2, sub_eq_add_neg]

/-- `vMpres` of a `C^n` presentation along a `C^n` node is `C^n`. -/
private theorem recipeOpsN_s_cyl_7_aux_vMpres {n : ℕ∞} {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀)
    (hn : Evolution.RegDataN n p B.toBackground D τ)
    (hxc : ContDiffOn ℝ n B.xc (Icc B.tIn τ)) (N : ℝ) (P : Analysis.Pres)
    (hP : Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) P)
    (hPN : Evolution.PresFamN n (Icc B.tIn τ) P) (m : Fin 2) :
    Evolution.PresFamN n (Icc B.tIn τ) (Layer.vMpres g B.xc p.M D.X N P m) := by
  have hρr : γ * p.ell < r₀ := h.planar.radii
  have hsub : ∀ t ∈ Icc B.tIn τ, Evolution.Raw.seedSupp Pr p B.toBackground D t ⊆
      closedBall (0 : R2) (γ * p.ell) :=
    Evolution.seedSupp_subset h.planar
  have hr0 : ∀ t ∈ Icc B.tIn τ, ∀ x ∈ ball (0 : R2) r₀, g.radN (B.xc t) x ≠ 0 := by
    intro t ht x hx
    have hn' : ‖B.xc t‖ ≤ g.R₀ / 2 := h.node_ok t ht
    have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
      have h := PiLp.norm_apply_le (B.xc t) 1
      rwa [Real.norm_eq_abs] at h
    have h2 : |x 1| ≤ ‖x‖ := by
      have h := PiLp.norm_apply_le x 1
      rwa [Real.norm_eq_abs] at h
    rw [mem_ball, dist_zero_right] at hx
    have hR := g.R₀_le
    have hr := g.r₀_pos
    have hr₀ : r₀ ≤ g.R₀ := h.r₀_le
    change g.r₀ + (B.xc t + x) 1 ≠ 0
    rw [PiLp.add_apply]
    have := (abs_le.mp h1).1; have := (abs_le.mp h2).1
    linarith
  intro l s
  by_cases hNl : N = 0 ∨ l = 0
  · have hzero : ∀ t x, (Layer.vMpres g B.xc p.M D.X N P m).g l s t x = 0 := by
      intro t x
      refine reg_vMpres_pkg_s_cyl_7_aux_out_zero g B.xc p.M D.X N P m l s t isOpen_univ
          (fun q ↦ ?_) x (mem_univ x)
      refine reg_vMpres_pkg_s_cyl_7_aux_ARing_deg g _ N _ _ (fun y ↦ ?_) p.M
      rcases hNl with hN | hl
      · simp [hN]
      · subst hl
        have : phiL 0 (D.X t) = fun _ ↦ 0 := by funext y; simp [phiL]
        rw [this]
        simp [gradSq, pd]
    exact Evolution.regN_Ft_aux_congr isOpen_univ (Evolution.regN_Ft_aux_zero n (Icc B.tIn τ) univ)
        (fun t _ x _ ↦ (hzero t x).symm)
  · obtain ⟨hN, hl⟩ := not_or.1 hNl
    have hX : Evolution.SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ D.X t x) :=
      Evolution.regN_Ft_aux_X hn
    have hX' : Evolution.SmoothFamN n (Icc B.tIn τ) (ball (0 : R2) r₀) (fun t x ↦ D.X t x) :=
      hX.mono subset_rfl (subset_univ _)
    have hg : ∀ q : Fin 2, Evolution.SmoothFamN n (Icc B.tIn τ) (ball (0 : R2) r₀)
        (P.g l q) := fun q ↦
      (hPN l q).mono subset_rfl (subset_univ _)
    have hden : ∀ t ∈ Icc B.tIn τ, ∀ x ∈ ball (0 : R2) r₀,
        N ^ 2 * gradSq (phiL l (D.X t)) x ≠ 0 := by
      intro t ht x hx
      have hdiff : DifferentiableAt ℝ (D.X t) x :=
        ((Analysis.D3_2_equiv_aux2 (D.Xt t)).differentiable (by simp)).differentiableAt
      have hphi : phiL l (D.X t) = fun y ↦ (l : ℝ) * D.X t y := rfl
      rw [hphi, Evolution.reg_uMpres_pkg_aux_gradSq_smul _ _ _ hdiff]
      have hc : 0 < gradSq (D.X t) x := h.planar.c_pos.trans_le (h.planar.nondeg t ht x hx)
      positivity
    have hpk := fun q : Fin 2 ↦
        recipeOpsN_s_cyl_7_aux_vSCN isOpen_ball (hg q) hX' N l g hxc hr0 hden p.M m
    have hout : Evolution.SmoothFamN n (Icc B.tIn τ) (ball (0 : R2) r₀) (fun t x ↦
        (Layer.vMpres g B.xc p.M D.X N P m).g l s t x) :=
      Evolution.smoothFamN_sum isOpen_ball Finset.univ
        (fun q t x ↦ requad q ((Layer.vSRing g (B.xc t) N l (D.X t) (P.g l q t) p.M x) m)
          ((Layer.vCRing g (B.xc t) N l (D.X t) (P.g l q t) p.M x) m) s)
        (fun q _ ↦ Evolution.regN_Ft_aux_requad isOpen_ball (hpk q).1 (hpk q).2 q s)
    refine Evolution.smoothFamN_univ_of_vanish hρr hout (fun t ht x hx ↦ ?_)
    have hUo : IsOpen (closedBall (0 : R2) (γ * p.ell))ᶜ := isClosed_closedBall.isOpen_compl
    refine reg_vMpres_pkg_s_cyl_7_aux_out_zero g B.xc p.M D.X N P m l s t hUo (fun q y hy ↦ ?_) x ?_
    · exact reg_vMpres_pkg_s_cyl_7_aux_ARing_zero g _ N _ _ hUo
        (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦
          hz ((hP.supp l q t ht).trans (hsub t ht) h'))
        p.M y hy
    · rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hx

/-- `wMpres` of a `C^n` presentation along a `C^n` node is `C^n`. -/
private theorem recipeOpsN_s_cyl_7_aux_wMpres {n : ℕ∞} {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀)
    (hn : Evolution.RegDataN n p B.toBackground D τ)
    (hxc : ContDiffOn ℝ n B.xc (Icc B.tIn τ)) (N : ℝ) (P : Analysis.Pres)
    (hP : Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) P)
    (hPN : Evolution.PresFamN n (Icc B.tIn τ) P) (m : Fin 2) :
    Evolution.PresFamN n (Icc B.tIn τ) (Layer.wMpres g B.xc p.M D.X N (D.xi N) P m) := by
  unfold Layer.wMpres
  exact Evolution.regN_Ft_aux_add (recipeOpsN_s_cyl_7_aux_vMpres h hn hxc N P hP hPN m)
    (Evolution.regN_Ft_aux_neg (Evolution.regN_Ft_aux_uFrPres h.planar hn N hPN m))

/-- The passed-on error `Ft` of `C^n` pieces is `C^n`. -/
private theorem recipeOpsN_s_cyl_7_aux_FtN {n : ℕ∞} {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀)
    (hn : Evolution.RegDataN n p B.toBackground D τ)
    (hjThHi : ∀ a b : ℕ, a + b = p.M + 1 →
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ))
    (hxc : ContDiffOn ℝ n B.xc (Icc B.tIn τ)) (hxcd : ContDiffOn ℝ n B.xcdot (Icc B.tIn τ)) (N : ℝ)
    (Z : ℕ → Layer.Pres2) (j : ℕ)
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j)
    (hZN : ∀ i : ℕ, i ≤ j → Evolution.PresFamN n (Icc B.tIn τ) (Z i).th ∧
      Evolution.PresFamN n (Icc B.tIn τ) (Z i).om) :
    Evolution.PresFamN n (Icc B.tIn τ) (Raw.Def46r.Ft B κc D N Z j).th ∧
    Evolution.PresFamN n (Icc B.tIn τ) (Raw.Def46r.Ft B κc D N Z j).om := by
  set I := Icc B.tIn τ
  have hjTh : ∀ a b : ℕ, a + b ≤ p.M + 1 →
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ) := by
    intro a b hab
    rcases Nat.lt_or_eq_of_le hab with hlt | heq
    · exact hn.jTh a b (Nat.lt_succ_iff.mp hlt)
    · exact hjThHi a b heq
  have hbgR := fun i ↦ recipeOpsN_s_lit3_1_aux_bgJetsRN h hxc hxcd hjTh hn.jU hn.jOm i
  have hs' := Evolution.reg_sumTo_pkg Z (j - 1) (Evolution.reg_aux_sumTo_hyp hZ (Nat.sub_le j 1))
  have hsN := Evolution.regN_Ft_aux_sumTo (n := n) (I := I) Z j (fun i hi ↦ hZN (i + 1) (by omega))
  have hsN' := Evolution.regN_Ft_aux_sumTo (n := n)
      (I := I) Z (j - 1) (fun i hi ↦ hZN (i + 1) (by omega))
  have hjN := hZN j le_rfl
  have hX := Evolution.regN_Ft_aux_X hn
  have hbg := fun i ↦ Evolution.regN_Ft_aux_bgScalars hn i
  have hU : ∀ m : Fin 2, Evolution.PresFamN n I
      (Layer.vMpres g B.xc p.M D.X N (Z j).om m) := fun m ↦
    recipeOpsN_s_cyl_7_aux_vMpres h hn hxc N _ (hZ.om j le_rfl) hjN.2 m
  have hU' : ∀ m : Fin 2, Evolution.PresFamN n I
      (Layer.vMpres g B.xc p.M D.X N (sumTo Z (j - 1)).om m) := fun m ↦
    recipeOpsN_s_cyl_7_aux_vMpres h hn hxc N _ hs'.2 hsN'.2 m
  have hW : ∀ m : Fin 2, Evolution.PresFamN n I
      (Layer.wMpres g B.xc p.M D.X N (D.xi N) (Z j).om m) := fun m ↦
    recipeOpsN_s_cyl_7_aux_wMpres h hn hxc N _ (hZ.om j le_rfl) hjN.2 m
  have hFr : ∀ m : Fin 2, Evolution.PresFamN n I (Layer.uFrPres (D.xi N) (Z j).om m) := fun m ↦
    Evolution.regN_Ft_aux_uFrPres h.planar hn N hjN.2 m
  have hquad : Evolution.PresFamN n I (Raw.Def46r.FtG_quad B κc D N Z j) :=
    Evolution.regN_Ft_aux_Ppos (Evolution.regN_Ft_aux_add
      (Evolution.regN_Ft_aux_dot hU (fun m ↦ Evolution.regN_Ft_aux_presGrad hX N m hsN.1))
      (Evolution.regN_Ft_aux_dot hU' (fun m ↦ Evolution.regN_Ft_aux_presGrad hX N m hjN.1)))
  have htay : Evolution.PresFamN n I (Raw.Def46r.FtG_taylor B κc D N Z j) :=
    Evolution.regN_Ft_aux_add (Evolution.regN_Ft_aux_smulFun (hbg 0).1 (hU 0))
      (Evolution.regN_Ft_aux_smulFun (hbg 1).1 (hU 1))
  have hfro : Evolution.PresFamN n I (Raw.Def46r.FtG_frozen B κc D N Z j) :=
    Evolution.regN_Ft_aux_add
      (Evolution.regN_Ft_aux_smulFun (Evolution.smoothFamN_const univ (hbg 0).2.2.2) (hW 0))
      (Evolution.regN_Ft_aux_smulFun (Evolution.smoothFamN_const univ (hbg 1).2.2.2) (hW 1))
  have htra : Evolution.PresFamN n I (Raw.Def46r.FtG_transport B κc D N Z j) :=
    Evolution.regN_Ft_aux_add
      (Evolution.regN_Ft_aux_smulFun (hbg 0).2.1 (Evolution.regN_Ft_aux_presGradCoeff hjN.1 0))
      (Evolution.regN_Ft_aux_smulFun (hbg 1).2.1 (Evolution.regN_Ft_aux_presGradCoeff hjN.1 1))
  have hth : Evolution.PresFamN n I (Raw.Def46r.FtG B κc D N Z j) :=
    Evolution.regN_Ft_aux_add
      (Evolution.regN_Ft_aux_add (Evolution.regN_Ft_aux_add hquad htay) hfro) htra
  have hoquad : Evolution.PresFamN n I (Raw.Def46r.FtO_quad B κc D N Z j) :=
    Evolution.regN_Ft_aux_Ppos (Evolution.regN_Ft_aux_add
      (Evolution.regN_Ft_aux_dot hU (fun m ↦
        Evolution.regN_Ft_aux_presGrad hX N m (Evolution.regN_Ft_aux_omToTrig hsN.2)))
      (Evolution.regN_Ft_aux_dot hU' (fun m ↦
        Evolution.regN_Ft_aux_presGrad hX N m (Evolution.regN_Ft_aux_omToTrig hjN.2))))
  have hostr : Evolution.PresFamN n I (Raw.Def46r.FtO_stretchQuad B κc D N Z j) :=
    Evolution.regN_Ft_aux_Ppos (Evolution.regN_Ft_aux_smulFun (hbgR 0).1 (Evolution.regN_Ft_aux_add
      (Evolution.regN_Ft_aux_mul (hU 1) (Evolution.regN_Ft_aux_omToTrig hsN.2))
      (Evolution.regN_Ft_aux_mul (hU' 1) (Evolution.regN_Ft_aux_omToTrig hjN.2))))
  have hHline : Evolution.PresFamN n I (Raw.Def46r.FtO_Hline B κc D N Z j) :=
    Evolution.regN_Ft_aux_add
      (Evolution.regN_Ft_aux_add (Evolution.regN_Ft_aux_smulFun
        (Evolution.smoothFamN_const univ (hbgR 0).2.2.2.2.2.2.2.1) (hFr 0))
        (Evolution.regN_Ft_aux_smulFun
          (Evolution.smoothFamN_const univ (hbgR 1).2.2.2.2.2.2.2.1) (hFr 1)))
      (Evolution.regN_Ft_aux_smulFun
        (Evolution.smoothFamN_const univ (hbgR 0).2.2.2.2.2.2.2.2.1) (hFr 1))
  have hadv : Evolution.PresFamN n I (Raw.Def46r.FtO_advectBg B κc D N Z j) :=
    Evolution.regN_Ft_aux_add
      (Evolution.regN_Ft_aux_add (Evolution.regN_Ft_aux_smulFun (hbg 0).2.2.1 (hU 0))
        (Evolution.regN_Ft_aux_smulFun (hbg 1).2.2.1 (hU 1)))
      (Evolution.regN_Ft_aux_smulFun (hbgR 0).2.2.2.2.1 (hU 1))
  have hadvT : Evolution.PresFamN n I (Raw.Def46r.FtO_advTaylor B κc D N Z j) :=
    Evolution.regN_Ft_aux_add hadv (Evolution.regN_Ft_aux_neg hHline)
  have hotra : Evolution.PresFamN n I (Raw.Def46r.FtO_transport B κc D N Z j) :=
    Evolution.regN_Ft_aux_add
      (Evolution.regN_Ft_aux_smulFun (hbg 0).2.1
        (Evolution.regN_Ft_aux_presGradCoeff (Evolution.regN_Ft_aux_omToTrig hjN.2) 0))
      (Evolution.regN_Ft_aux_smulFun (hbg 1).2.1
        (Evolution.regN_Ft_aux_presGradCoeff (Evolution.regN_Ft_aux_omToTrig hjN.2) 1))
  have hstrV : Evolution.PresFamN n I (Raw.Def46r.FtO_stretchV B κc D N Z j) :=
    Evolution.regN_Ft_aux_smulFun (hbgR 0).2.1 (Evolution.regN_Ft_aux_omToTrig hjN.2)
  have hpdX : Evolution.SmoothFamN n I univ (fun t x ↦ pd 0 (D.X t) x) :=
    BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd isOpen_univ hX 0
  have hpdX0 : ContDiffOn ℝ n (fun t ↦ pd 0 (D.X t) 0) I := by
    have h0 := hpdX.contDiffOn_eval [] (mem_univ (0 : R2))
    simpa [iteratedPartialDeriv_word] using h0
  have hNl : ∀ l : ℕ, Evolution.SmoothFamN n I univ (fun (_ : ℝ) (_ : R2) ↦ N * l) :=
    fun l ↦ Evolution.smoothFamN_const univ contDiffOn_const
  have htJ : Evolution.PresFamN n I (Raw.Def46r.FtO_torqueJet B κc D N Z j) := by
    intro l s
    change Evolution.SmoothFamN n I univ (fun t x ↦ ∑ q : Fin 2,
      Layer.requad q 0
        (-((B.PMkappa p.M t x - B.kappaC t) * ((Z j).th.g l q t x * (N * l * pd 0 (D.X t) x)))) s)
    exact Evolution.smoothFamN_sum isOpen_univ Finset.univ _ (fun q _ ↦
        Evolution.regN_Ft_aux_requad isOpen_univ (Evolution.regN_Ft_aux_zero n I univ)
      (Evolution.regN_Ft_aux_rneg isOpen_univ (Evolution.smoothFamN_mul isOpen_univ (hbgR 0).2.2.1
        (Evolution.smoothFamN_mul isOpen_univ (hjN.1 l q)
          (Evolution.smoothFamN_mul isOpen_univ (hNl l) hpdX)))) q s)
  have htC : Evolution.PresFamN n I (Raw.Def46r.FtO_torqueCurv B κc D N Z j) := by
    intro l s
    change Evolution.SmoothFamN n I univ (fun t x ↦ ∑ q : Fin 2,
      Layer.requad q 0
        (-(B.kappaC t * ((Z j).th.g l q t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))) s)
    have hd : Evolution.SmoothFamN n I univ (fun t x ↦ pd 0 (D.X t) x - pd 0 (D.X t) 0) :=
      Evolution.smoothFamN_sub isOpen_univ hpdX (Evolution.smoothFamN_const univ hpdX0)
    exact Evolution.smoothFamN_sum isOpen_univ Finset.univ _ (fun q _ ↦
        Evolution.regN_Ft_aux_requad isOpen_univ (Evolution.regN_Ft_aux_zero n I univ)
      (Evolution.regN_Ft_aux_rneg isOpen_univ
        (Evolution.smoothFamN_mul isOpen_univ
          (Evolution.smoothFamN_const univ (hbgR 0).2.2.2.2.2.2.2.2.2.2.1)
        (Evolution.smoothFamN_mul isOpen_univ (hjN.1 l q)
          (Evolution.smoothFamN_mul isOpen_univ (hNl l) hd)))) q s)
  have htE : Evolution.PresFamN n I (Raw.Def46r.FtO_torqueEnv B κc D N Z j) := by
    intro l s
    change Evolution.SmoothFamN n I univ (fun t x ↦ ∑ q : Fin 2,
      Layer.requad q (-(B.PMkappa p.M t x * pd 0 ((Z j).th.g l q t) x)) 0 s)
    exact Evolution.smoothFamN_sum isOpen_univ Finset.univ _ (fun q _ ↦
        Evolution.regN_Ft_aux_requad isOpen_univ
      (Evolution.regN_Ft_aux_rneg isOpen_univ (Evolution.smoothFamN_mul isOpen_univ (hbgR 0).2.2.2.1
        (BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd isOpen_univ (hjN.1 l q) 0)))
          (Evolution.regN_Ft_aux_zero n I univ) q s)
  have hgzN : Evolution.PresFamN n I (Raw.Def46r.FtO_gzNodal B κc D N Z j) :=
    Evolution.regN_Ft_aux_smulFun
      (Evolution.smoothFamN_const univ (hbgR 0).2.2.2.2.2.2.2.2.2.1) hjN.1
  have hgzT : Evolution.PresFamN n I (Raw.Def46r.FtO_gzTaylor B κc D N Z j) :=
    Evolution.regN_Ft_aux_smulFun (hbgR 0).2.2.2.2.2.1 hjN.1
  have hbil : Evolution.PresFamN n I (Raw.Def46r.FtO_bilinear B κc D N Z j) :=
    Evolution.regN_Ft_aux_Ppos (Evolution.regN_Ft_aux_smulFun (hbgR 0).2.2.2.2.2.2.1
      (Evolution.regN_Ft_aux_presGrad hX N 0
        (Evolution.regN_Ft_aux_mul hjN.1 (Evolution.regN_Ft_aux_add hsN'.1 hsN.1))))
  have hom : Evolution.PresFamN n I (Layer.trigToOm (Raw.Def46r.FtOTrig B κc D N Z j)) :=
    Evolution.regN_Ft_aux_trigToOm
      (Evolution.regN_Ft_aux_add (Evolution.regN_Ft_aux_add
        (Evolution.regN_Ft_aux_add
          (Evolution.regN_Ft_aux_add (Evolution.regN_Ft_aux_add (Evolution.regN_Ft_aux_add
        (Evolution.regN_Ft_aux_add (Evolution.regN_Ft_aux_add
          (Evolution.regN_Ft_aux_add (Evolution.regN_Ft_aux_add (Evolution.regN_Ft_aux_add
          hoquad hostr) hHline) hadvT) hotra) hstrV) htJ) htC) htE) hgzN) hgzT) hbil)
  exact ⟨hth, hom⟩

/-- On `C^n` data every piece of the raw ring layer is `C^n` in time. -/
private theorem recipeOpsN_s_cyl_7_aux_pieceRN {n : ℕ∞} {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀)
    (hn : Evolution.RegDataN n p B.toBackground D τ)
    (hjThHi : ∀ a b : ℕ, a + b = p.M + 1 →
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ))
    (hxc : ContDiffOn ℝ n B.xc (Icc B.tIn τ)) (hxcd : ContDiffOn ℝ n B.xcdot (Icc B.tIn τ))
    (hτ : B.tIn < τ) (Nprev : ℝ) :
    ∀ j i : ℕ, i ≤ j → Evolution.PresFamN n (Icc B.tIn τ) (Raw.pieceFam Pr p B κc D Nprev j i).th ∧
      Evolution.PresFamN n (Icc B.tIn τ) (Raw.pieceFam Pr p B κc D Nprev j i).om := by
  have h0 : Evolution.PresFamN n (Icc B.tIn τ) Analysis.Pres.zero :=
    fun _ _ ↦ Evolution.regN_Ft_aux_zero n (Icc B.tIn τ) univ
  have key : ∀ j i : ℕ, Evolution.PresFamN n (Icc B.tIn τ) (Raw.pieceFam Pr p B κc D Nprev j i).th ∧
      Evolution.PresFamN n (Icc B.tIn τ) (Raw.pieceFam Pr p B κc D Nprev j i).om := by
    intro j
    induction j with
    | zero => intro i; exact ⟨h0, h0⟩
    | succ j ih =>
      intro i
      simp only [Raw.pieceFam]
      split_ifs with h1 h2 h3
      · exact ih i
      · exact Evolution.regN_mainPiece h.planar hn.Phi hn.Rhat Nprev
      · have hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
            (Raw.pieceFam Pr p B κc D Nprev j) j :=
          reg_pieceFamR_size_s_pot_6_aux_levelsPkg h Nprev j j
        have hFN := recipeOpsN_s_cyl_7_aux_FtN h hn hjThHi hxc hxcd p.N
            (Raw.pieceFam Pr p B κc D Nprev j) j hZ
          (fun i' _ ↦ ih i')
        exact Evolution.regN_duhamel hn hτ p.N
            (Layer.Pres2.neg (Raw.Def46r.Ft B κc D p.N (Raw.pieceFam Pr p B κc D Nprev j) j))
          (Evolution.regN_Ft_aux_neg hFN.1) (Evolution.regN_Ft_aux_neg hFN.2)
      · exact ⟨h0, h0⟩
  exact fun j i _ ↦ key j i

/-- The realized sum of a `C^n` presentation with a `C^n` phase jet is a `C^n` family. -/
private theorem recipeOpsN_s_lit3_1_aux_slotN {n : ℕ∞} {M : ℕ} {I : Set ℝ}
    {Xt : ℝ → Analysis.Poly M}
    (hXt : ContDiffOn ℝ n Xt I)
    (N : ℝ) (Q : Analysis.Pres) (hQ : Evolution.PresFamN n I Q) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Evolution.SmoothFamN n I univ (fun t x ↦ ∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
      Q.g l q t x * φ (N * l * Analysis.Poly.eval (Xt t) x + Analysis.slotPhase q)) := by
  have hX : Evolution.SmoothFamN n I univ (fun t x ↦ Analysis.Poly.eval (Xt t) x) :=
    Evolution.smoothFamN_polyEval I Xt hXt
  have hph : ∀ (l : ℕ) (q : Fin 2),
      Evolution.SmoothFamN n I univ (fun t x ↦
        N * l * Analysis.Poly.eval (Xt t) x + Analysis.slotPhase q) :=
    fun l q ↦ Evolution.smoothFamN_add isOpen_univ
      (Evolution.smoothFamN_mul isOpen_univ (Evolution.smoothFamN_const univ contDiffOn_const) hX)
      (Evolution.smoothFamN_const univ contDiffOn_const)
  exact Evolution.smoothFamN_sum isOpen_univ (Finset.range (Q.L + 1))
    (fun l t x ↦ ∑ q : Fin 2,
      Q.g l q t x * φ (N * l * Analysis.Poly.eval (Xt t) x + Analysis.slotPhase q))
    (fun l _ ↦ Evolution.smoothFamN_sum isOpen_univ Finset.univ
      (fun q t x ↦ Q.g l q t x * φ (N * l * Analysis.Poly.eval (Xt t) x + Analysis.slotPhase q))
      (fun q _ ↦ Evolution.smoothFamN_mul isOpen_univ (hQ l q)
        (Evolution.smoothFamN_comp_smooth isOpen_univ (hph l q) hφ)))

/-- The raw layer swirl, vorticity pieces, mean correction and corrected vorticity are `C^n` in time
on `C^n` data. -/
private theorem recipeOpsN_s_lit3_1_aux_fieldsRN {n : ℕ∞} {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀)
    (hXt : ContDiffOn ℝ n D.Xt (Icc B.tIn τ))
    (hτ : B.tIn < τ) (Nprev : ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hpc : ∀ j : ℕ, Evolution.PresFamN n (Icc B.tIn τ) (Raw.piece Pr p B κc D Nprev j).th ∧
      Evolution.PresFamN n (Icc B.tIn τ) (Raw.piece Pr p B κc D Nprev j).om) :
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (Raw.GamLayer Pr p B κc D Nprev) ∧
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (Raw.omPieces Pr p B κc D Nprev) ∧
    ContDiffOn ℝ n (Raw.corrCoeff Pr p B κc D Nprev) (Icc B.tIn τ) ∧
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (Raw.omLayer Pr p χ₀ B κc D Nprev) := by
  set I := Icc B.tIn τ
  have hθ : Evolution.SmoothFamN n I univ (Raw.GamLayer Pr p B κc D Nprev) := by
    change Evolution.SmoothFamN n I univ
      (fun t x ↦ ∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t x)
    exact Evolution.smoothFamN_sum isOpen_univ _ (fun j ↦
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j))
      fun j _ ↦ recipeOpsN_s_lit3_1_aux_slotN hXt p.N _ (hpc j).1 Real.contDiff_sin
  have hω : Evolution.SmoothFamN n I univ (Raw.omPieces Pr p B κc D Nprev) := by
    change Evolution.SmoothFamN n I univ
      (fun t x ↦ ∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t x)
    exact Evolution.smoothFamN_sum isOpen_univ _ (fun j ↦
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j))
      fun j _ ↦ recipeOpsN_s_lit3_1_aux_slotN hXt p.N _ (hpc j).2 Real.contDiff_cos
  have hsupω : ∀ t ∈ I, tsupport (Raw.omPieces Pr p B κc D Nprev t) ⊆
      closedBall (0 : R2) (γ * p.ell) :=
    fun t ht ↦ ((reg_layerR_pkg h Nprev).2.2 t ht).2
  have hc : ContDiffOn ℝ n (Raw.corrCoeff Pr p B κc D Nprev) I := by
    change ContDiffOn ℝ n (fun t ↦ -(∫ x, Raw.omPieces Pr p B κc D Nprev t x)) I
    exact (Evolution.contDiffOn_integral_famN (convex_Icc _ _) isClosed_Icc
        (uniqueDiffOn_Icc hτ) (γ * p.ell) hω
      (fun t ht ↦ BoussinesqBlowup.Evolution.reg_corrCoeff_aux1 (hsupω t ht))).neg
  have hΩ : Evolution.SmoothFamN n I univ (Raw.omLayer Pr p χ₀ B κc D Nprev) := by
    change Evolution.SmoothFamN n I univ
      (fun t x ↦ Raw.omPieces Pr p B κc D Nprev t x + Raw.corrCoeff Pr p B κc D Nprev t * χ₀ x)
    exact Evolution.smoothFamN_add isOpen_univ hω
      (Evolution.smoothFamN_mul isOpen_univ (Evolution.smoothFamN_const univ hc)
        (Evolution.smoothFamN_fixed I univ hχ.smooth))
  exact ⟨hθ, hω, hc, hΩ⟩

/-- The dressing coefficients `adOf`, `bdOf` are `C^n` in time on `C^n` data. -/
private theorem recipeOpsN_s_lit3_1_aux_adbdN {n : ℕ∞} {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀)
    (hXt : ContDiffOn ℝ n D.Xt (Icc B.tIn τ)) (hxc : ContDiffOn ℝ n B.xc (Icc B.tIn τ))
    (hjTh : ∀ a b : ℕ, a + b ≤ 1 →
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ)) :
    ContDiffOn ℝ n (Raw.adOf B D) (Icc B.tIn τ) ∧
    ContDiffOn ℝ n (Raw.bdOf B κc D) (Icc B.tIn τ) := by
  set I := Icc B.tIn τ
  have hP := h.planar
  have hxi : ContDiffOn ℝ n (fun t ↦ Layer.xiN D.Xt t) I := by
    change ContDiffOn ℝ n (fun t ↦ Analysis.Poly.linVec (D.Xt t)) I
    exact (Evolution.regN_Ft_aux_linVec _ |>.of_le (by exact_mod_cast le_top)).comp_contDiffOn hXt
  have hxi0 : ∀ t ∈ I, Layer.xiN D.Xt t ≠ 0 := by
    intro t ht h0
    have := hP.xiN_bd t ht
    have e0 : Evolution.KinData.xiN D t = Layer.xiN D.Xt t := rfl
    rw [e0, h0, norm_zero] at this
    linarith [hP.c_pos]
  have hAf : B.toBackground.Aflat ≠ 0 := by have := hP.Aflat; intro h0; rw [h0] at this; linarith
  have hG : ContDiffOn ℝ n (fun t ↦ B.G t) I := by
    have e : (fun t ↦ B.G t) = fun t ↦ (B.toBackground.jTh 1 0 t) • (e 0 : R2) +
        (B.toBackground.jTh 0 1 t) • e 1 := by
      rfl
    rw [e]
    exact ((hjTh 1 0 (by omega)).smul contDiffOn_const).add
        ((hjTh 0 1 (by omega)).smul contDiffOn_const)
  have ha : ContDiffOn ℝ n (fun t ↦ Layer.aCoef B.toBackground D.Xt t) I := by
    unfold Layer.aCoef
    refine ContDiffOn.div ?_ ((hxi.norm_sq (𝕜 := ℝ)).mul contDiffOn_const) fun t ht ↦ ?_
    · exact (((Evolution.regN_Ft_aux_perp.of_le
          (by exact_mod_cast le_top)).comp_contDiffOn hxi).inner
          (𝕜 := ℝ) hG).neg
    · exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hxi0 t ht))) hAf
  have hb : ContDiffOn ℝ n (fun t ↦ Layer.bCoef D.Xt t) I := by
    unfold Layer.bCoef
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) (0 : Fin 2)).contDiff.comp_contDiffOn hxi
  have hrad := (reg_bgJetsR_fam_s_cyl_0_aux_half g 1).2.2.2.2.2.2
  have erc : B.rc = fun t ↦ g.r₀ + (B.xc t) 1 := funext fun t ↦ hrad _
  have hrc : ContDiffOn ℝ n B.rc I := by
    rw [erc]
    exact contDiffOn_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hxc)
  have hrc7 : ∀ t ∈ I, 7 * g.r₀ / 8 ≤ B.rc t ∧ 0 < B.rc t :=
    (reg_bgJetsR_fam_s_cyl_0_aux_scalars h).2.1
  have hκ : ContDiffOn ℝ n B.kappaC I := by
    change ContDiffOn ℝ n (fun t ↦ 2 * B.GamC t / B.rc t ^ 3) I
    have hGc : ContDiffOn ℝ n (fun t ↦ B.GamC t) I := hjTh 0 0 (by omega)
    exact (contDiffOn_const.mul hGc).div (hrc.pow 3) fun t ht ↦
        pow_ne_zero _ (ne_of_gt (hrc7 t ht).2)
  refine ⟨ha, ?_⟩
  change ContDiffOn ℝ n (fun t ↦ Layer.bCoef D.Xt t * (B.kappaC t / κc)) I
  exact hb.mul (hκ.div_const κc)

/-- A primitive `∫ₐᶻ f(p, s) ds` gains one order of joint smoothness over its integrand. -/
private theorem recipeOpsN_s_pot_6_aux_prim_step {a b : ℝ} (hab : a < b) (N : ℕ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : (ℝ × R2) × ℝ → E)
    (hf : ContDiffOn ℝ N f ((Icc a b ×ˢ (univ : Set R2)) ×ˢ Icc a b))
    (g : (ℝ × R2) × ℝ → ((ℝ × R2) →L[ℝ] E))
    (hgs : ContDiffOn ℝ N g ((Icc a b ×ˢ (univ : Set R2)) ×ˢ Icc a b))
    (hfg : ∀ p ∈ Icc a b ×ˢ (univ : Set R2), ∀ s ∈ Icc a b,
      HasFDerivWithinAt (fun q ↦ f (q, s)) (g (p, s)) (Icc a b ×ˢ (univ : Set R2)) p) :
    ContDiffOn ℝ (N + 1) (fun z : ℝ × (ℝ × R2) ↦ ∫ s in a..z.1, f (z.2, s))
      (Icc a b ×ˢ (Icc a b ×ˢ univ)) := by
  set S : Set (ℝ × R2) := Icc a b ×ˢ (univ : Set R2)
  have hS : Convex ℝ S := (convex_Icc a b).prod convex_univ
  have hSc : IsClosed S := isClosed_Icc.prod isClosed_univ
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hT' : UniqueDiffOn ℝ (Icc a b ×ˢ S) := (uniqueDiffOn_Icc hab).prod hU
  have hder := Kit.parametricPrimitive_core_contDiffOn_aux1 S hS hSc a b hab.le f hf.continuousOn g
    hgs.continuousOn hfg
  rw [show ((N : WithTop ℕ∞) + 1) = ((N + 1 : ℕ) : WithTop ℕ∞) by push_cast; rfl, Nat.cast_succ,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hT']
  refine ⟨fun h ↦ absurd h (by simp), ?_⟩
  refine ⟨fun z : ℝ × (ℝ × R2) ↦ (ContinuousLinearMap.fst ℝ ℝ (ℝ × R2)).smulRight (f (z.2, z.1)) +
    (∫ s in a..z.1, g (z.2, s)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2)), ?_, ?_⟩
  · apply ContDiffOn.add
    · have hsw : ContDiffOn ℝ (N : WithTop ℕ∞)
          (fun z : ℝ × (ℝ × R2) ↦ f (z.2, z.1)) (Icc a b ×ˢ S) :=
        hf.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun z hz ↦ ⟨hz.2, hz.1⟩)
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × (ℝ × R2)) E
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × R2))).contDiff.comp_contDiffOn hsw
    · exact (Evolution.smoothFamN_primitive_aux_nat hab N g hgs).clm_comp contDiffOn_const
  · rintro ⟨τ, p⟩ ⟨hτ, hp⟩
    exact hder τ hτ p hp

/-- The derivative of a planar function as the sum of its partials times the coordinate
projections. -/
private theorem recipeOpsN_s_pot_6_aux_fderiv_eq {f : R2 → ℝ} (y : R2) :
    fderiv ℝ f y = ∑ i : Fin 2, (∂[i] f y) • (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) :=
  fderiv_eq_sum_partialDeriv_smul_proj f y

/-- `t ↦ ∫ₐᵗ ρ(t, s) g(s) ds` is a `C^(N+1)` family when `ρ` is `C^(N+1)` and `g` a `C^N` family. -/
private theorem recipeOpsN_s_pot_6_aux_prim_gain {a b : ℝ} (hab : a < b) (N : ℕ) {ρ : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ (N + 1) (fun z : ℝ × ℝ ↦ ρ z.1 z.2) (Icc a b ×ˢ Icc a b)) {g : ℝ → R2 → ℝ}
    (hg : Evolution.SmoothFamN (N : ℕ∞) (Icc a b) univ g) :
    Evolution.SmoothFamN ((N + 1 : ℕ) : ℕ∞) (Icc a b) univ (fun t y ↦
      ∫ s in a..t, ρ t s * g s y) := by
  set I := Icc a b
  set S : Set (ℝ × R2) := I ×ˢ (univ : Set R2)
  have hUI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hI2 : UniqueDiffOn ℝ (I ×ˢ I) := hUI.prod hUI
  have hρN : ContDiffOn ℝ (N : WithTop ℕ∞) (fun z : ℝ × ℝ ↦ ρ z.1 z.2) (I ×ˢ I) :=
    hρ.of_le (by exact_mod_cast Nat.le_succ N)
  have hF : Evolution.SmoothFamN (N : ℕ∞) (I ×ˢ I) univ (fun p x ↦ ρ p.1 p.2 * g p.2 x) :=
    Evolution.smoothFamN_mul isOpen_univ (Evolution.smoothFamN_const univ hρN)
      (hg.comp_param Prod.snd contDiff_snd.contDiffOn (fun z hz ↦ hz.2))
  obtain ⟨h0, comm⟩ := Evolution.smoothFam_primitive (F := fun t s x ↦ ρ t s * g s x)
      hab.le hF.smoothFam
  refine ⟨h0.smooth, fun w ↦ ?_⟩
  set gw : ℝ → R2 → ℝ := fun s y ↦ iteratedPartialDeriv w (g s) y with hgw
  have hgwj : ContDiffOn ℝ (N : WithTop ℕ∞) (fun q : ℝ × R2 ↦ gw q.1 q.2) S := hg.joint w
  have hgwi : ∀ i : Fin 2, ContDiffOn ℝ (N : WithTop ℕ∞)
      (fun q : ℝ × R2 ↦ ∂[i] (gw q.1) q.2) S := by
    intro i
    have := hg.joint (i :: w)
    exact this
  have hgws : ∀ s ∈ I, ContDiff ℝ ∞ (gw s) := fun s hs ↦
    contDiff_top_iteratedPartialDeriv (contDiffOn_univ.1 (hg.smooth s hs)) w
  set ρ₁ : ℝ × ℝ → ℝ := fun z ↦
      fderivWithin ℝ (fun z : ℝ × ℝ ↦ ρ z.1 z.2) (I ×ˢ I) z (1, 0) with hρ₁
  have hρ' := (contDiffOn_succ_iff_fderivWithin hI2).1 (by
    rw [show ((N : WithTop ℕ∞) + 1) = ((N + 1 : ℕ) : WithTop ℕ∞) by push_cast; rfl]; exact hρ)
  have hρ₁N : ContDiffOn ℝ (N : WithTop ℕ∞) ρ₁ (I ×ˢ I) := hρ'.2.2.clm_apply contDiffOn_const
  set fstL : ℝ × R2 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ R2 with hfstL
  set sndL : ℝ × R2 →L[ℝ] R2 := ContinuousLinearMap.snd ℝ ℝ R2
  set Dg : ℝ → R2 → (R2 →L[ℝ] ℝ) :=
    fun s y ↦ ∑ i : Fin 2, (∂[i] (gw s) y) • (EuclideanSpace.proj i : R2 →L[ℝ] ℝ)
    with hDg
  set G : (ℝ × R2) × ℝ → ((ℝ × R2) →L[ℝ] ℝ) := fun y ↦
    ρ y.1.1 y.2 • ((Dg y.2 y.1.2).comp sndL) + gw y.2 y.1.2 • (ρ₁ (y.1.1, y.2) • fstL)
  set f : (ℝ × R2) × ℝ → ℝ := fun y ↦ ρ y.1.1 y.2 * gw y.2 y.1.2 with hf
  have hmapρ : ContDiffOn ℝ (N : WithTop ℕ∞) (fun y : (ℝ × R2) × ℝ ↦ ρ y.1.1 y.2) (S ×ˢ I) :=
    hρN.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun y hy ↦ ⟨hy.1.1, hy.2⟩)
  have hmapρ₁ : ContDiffOn ℝ (N : WithTop ℕ∞) (fun y : (ℝ × R2) × ℝ ↦ ρ₁ (y.1.1, y.2)) (S ×ˢ I) :=
    hρ₁N.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun y hy ↦ ⟨hy.1.1, hy.2⟩)
  have hmapg : ContDiffOn ℝ (N : WithTop ℕ∞) (fun y : (ℝ × R2) × ℝ ↦ gw y.2 y.1.2) (S ×ˢ I) :=
    hgwj.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
      (fun y hy ↦ ⟨hy.2, mem_univ _⟩)
  have hmapgi : ∀ i : Fin 2, ContDiffOn ℝ (N : WithTop ℕ∞)
      (fun y : (ℝ × R2) × ℝ ↦ ∂[i] (gw y.2) y.1.2) (S ×ˢ I) :=
    fun i ↦ (hgwi i).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
      (fun y hy ↦ ⟨hy.2, mem_univ _⟩)
  have hfN : ContDiffOn ℝ (N : WithTop ℕ∞) f (S ×ˢ I) := hmapρ.mul hmapg
  have hDgN : ContDiffOn ℝ (N : WithTop ℕ∞) (fun y : (ℝ × R2) × ℝ ↦ Dg y.2 y.1.2) (S ×ˢ I) := by
    simp only [hDg]
    exact ContDiffOn.sum fun i _ ↦ (hmapgi i).smul contDiffOn_const
  have hGN : ContDiffOn ℝ (N : WithTop ℕ∞) G (S ×ˢ I) :=
    (hmapρ.smul (hDgN.clm_comp contDiffOn_const)).add (hmapg.smul (hmapρ₁.smul contDiffOn_const))
  have hfg : ∀ p ∈ S, ∀ s ∈ I, HasFDerivWithinAt (fun q ↦ f (q, s)) (G (p, s)) S p := by
    rintro ⟨t', y⟩ ⟨ht', -⟩ s hs
    have hρd : HasFDerivWithinAt (fun z : ℝ × ℝ ↦ ρ z.1 z.2)
        (fderivWithin ℝ (fun z : ℝ × ℝ ↦ ρ z.1 z.2) (I ×ˢ I) (t', s))
        (I ×ˢ I) (t', s) := (hρ'.1 (t', s) ⟨ht', hs⟩).hasFDerivWithinAt
    have hins : HasFDerivWithinAt (fun q : ℝ × R2 ↦ ((q.1, s) : ℝ × ℝ))
        (fstL.prod (0 : ℝ × R2 →L[ℝ] ℝ)) S (t', y) :=
      ((hasFDerivAt_fst).prodMk (hasFDerivAt_const s _)).hasFDerivWithinAt
    have h1 := hρd.comp (t', y) hins (fun q hq ↦ Set.mk_mem_prod hq.1 hs)
    have e1 : (fderivWithin ℝ (fun z : ℝ × ℝ ↦ ρ z.1 z.2) (I ×ˢ I) (t', s)).comp
        (fstL.prod (0 : ℝ × R2 →L[ℝ] ℝ)) =
        ρ₁ (t', s) • fstL := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [hρ₁, hfstL, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, zero_apply,
        smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
      rw [show ((v.1, (0 : ℝ)) : ℝ × ℝ) = v.1 • ((1 : ℝ), (0 : ℝ)) by simp, map_smul,
          smul_eq_mul, mul_comm]
    rw [e1] at h1
    have hgd : HasFDerivAt (gw s) (fderiv ℝ (gw s) y) y :=
      ((hgws s hs).differentiable (by simp) y).hasFDerivAt
    have hsndd : HasFDerivAt (fun q : ℝ × R2 ↦ q.2) sndL (t', y) := hasFDerivAt_snd
    have h2' : HasFDerivAt (fun q : ℝ × R2 ↦ gw s q.2) ((fderiv ℝ (gw s) y).comp sndL) (t', y) :=
      HasFDerivAt.comp (t', y) hgd hsndd
    have h2 : HasFDerivWithinAt (fun q : ℝ × R2 ↦ gw s q.2) ((Dg s y).comp sndL) S (t', y) := by
      have := h2'.hasFDerivWithinAt (s := S)
      rw [recipeOpsN_s_pot_6_aux_fderiv_eq y] at this
      exact this
    have h12 := h1.mul h2
    have e : G ((t', y), s) = ρ t' s • ((Dg s y).comp sndL) + gw s y • (ρ₁ (t', s) • fstL) := rfl
    change HasFDerivWithinAt (fun q : ℝ × R2 ↦ ρ q.1 s * gw s q.2) (G ((t', y), s)) S (t', y)
    rw [e]; exact h12
  have hprim := recipeOpsN_s_pot_6_aux_prim_step hab N f hfN G hGN hfg
  have hdiag : ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (fun q : ℝ × R2 ↦ (q.1, (q.1, q.2))) S :=
    (contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
  have h1 := (by exact_mod_cast hprim : ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞)
    (fun z : ℝ × (ℝ × R2) ↦ ∫ s in a..z.1, f (z.2, s)) (I ×ˢ S)).comp hdiag (fun q hq ↦
      ⟨hq.1, hq.1, mem_univ _⟩)
  refine (by exact_mod_cast h1 : ContDiffOn ℝ (((N + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
    (fun q : ℝ × R2 ↦ ∫ s in a..q.1, f ((q.1, q.2), s)) S).congr fun q hq ↦ ?_
  rw [comm q.1 hq.1 w q.2]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [hf, hgw]
  rw [Analysis.iterPartial_const_mul]

/-- A family equal on `P` to a `C^n` family is a `C^n` family. -/
private theorem recipeOpsN_s_pot_6_aux_famN_congr {n : ℕ∞} {P : Set ℝ} {f f' : ℝ → R2 → ℝ}
    (hf : Evolution.SmoothFamN n P univ f')
    (heq : ∀ p ∈ P, f p = f' p) : Evolution.SmoothFamN n P univ f :=
  ⟨fun p hp ↦ by rw [heq p hp]; exact hf.smooth p hp,
   fun w ↦ (hf.joint w).congr fun q hq ↦ by simp only [heq q.1 hq.1]⟩

/-- A Duhamel slot integral along the flow `Phi` gains one order of time smoothness. -/
private theorem recipeOpsN_s_pot_6_aux_duh_slot (N : ℕ) {M : ℕ} {D : Evolution.KinData M}
    {a τ : ℝ} (hτ : a < τ)
    (hcoc : ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ, (D.Phi s a).comp (D.Phi a t) = D.Phi s t)
    (hPhi : ContDiffOn ℝ (N + 1) (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc a τ ×ˢ Icc a τ))
    {ρ₁ ρ₂ : ℝ → ℝ → ℝ} (hρ₁ : ContDiffOn ℝ (N + 1)
      (fun z : ℝ × ℝ ↦ ρ₁ z.1 z.2) (Icc a τ ×ˢ Icc a τ))
    (hρ₂ : ContDiffOn ℝ (N + 1) (fun z : ℝ × ℝ ↦ ρ₂ z.1 z.2) (Icc a τ ×ˢ Icc a τ))
    {G₁ G₂ : ℝ → R2 → ℝ} (hG₁ : Evolution.SmoothFamN (N : ℕ∞) (Icc a τ) univ G₁)
    (hG₂ : Evolution.SmoothFamN (N : ℕ∞) (Icc a τ) univ G₂) :
    Evolution.SmoothFamN ((N + 1 : ℕ) : ℕ∞) (Icc a τ) univ
      (fun t x ↦ ∫ s in a..t, (ρ₁ t s * G₁ s (D.Phi s t x) + ρ₂ t s * G₂ s (D.Phi s t x))) := by
  set I := Icc a τ
  have ha : a ∈ I := ⟨le_rfl, hτ.le⟩
  have hA : ContDiffOn ℝ (N : WithTop ℕ∞) (fun s : ℝ ↦ D.Phi s a) I :=
    (hPhi.of_le (by exact_mod_cast Nat.le_succ N)).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun s hs ↦ Set.mk_mem_prod hs ha)
  have hB : ContDiffOn ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ ↦ D.Phi a t) I := by
    have := hPhi.comp (contDiffOn_const.prodMk contDiffOn_id) (fun t ht ↦ Set.mk_mem_prod ha ht)
    exact_mod_cast this
  have hg₁ : Evolution.SmoothFamN (N : ℕ∞) I univ (fun s y ↦ G₁ s (D.Phi s a y)) :=
    Evolution.smoothFamN_compLinear hG₁ hA
  have hg₂ : Evolution.SmoothFamN (N : ℕ∞) I univ (fun s y ↦ G₂ s (D.Phi s a y)) :=
    Evolution.smoothFamN_compLinear hG₂ hA
  have hQ₁ := recipeOpsN_s_pot_6_aux_prim_gain hτ N hρ₁ hg₁
  have hQ₂ := recipeOpsN_s_pot_6_aux_prim_gain hτ N hρ₂ hg₂
  have hQ := Evolution.smoothFamN_add isOpen_univ hQ₁ hQ₂
  have hD := Evolution.smoothFamN_compLinear hQ hB
  refine recipeOpsN_s_pot_6_aux_famN_congr hD fun t ht ↦ ?_
  funext x
  have hsub : uIcc a t ⊆ I := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hcont : ∀ {ρ : ℝ → ℝ → ℝ} {g : ℝ → R2 → ℝ}, ContDiffOn ℝ (N + 1)
      (fun z : ℝ × ℝ ↦ ρ z.1 z.2) (I ×ˢ I) →
      Evolution.SmoothFamN (N : ℕ∞) I univ g →
      ∀ y : R2, IntervalIntegrable (fun s ↦ ρ t s * g s y) volume a t := by
    intro ρ g hρ hg y
    refine (ContinuousOn.mul ?_ ?_).mono hsub |>.intervalIntegrable
    · exact hρ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦
          Set.mk_mem_prod ht hs)
    · have := (hg.joint []).continuousOn
      exact this.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦
          Set.mk_mem_prod hs (mem_univ y))
  have e : ∀ s ∈ uIcc a t, ρ₁ t s * G₁ s (D.Phi s t x) + ρ₂ t s * G₂ s (D.Phi s t x) =
      ρ₁ t s * G₁ s (D.Phi s a (D.Phi a t x)) + ρ₂ t s * G₂ s (D.Phi s a (D.Phi a t x)) := by
    intro s hs
    have hc := hcoc s (hsub hs) t ht
    rw [← ContinuousLinearMap.comp_apply, hc]
  rw [intervalIntegral.integral_congr e]
  change _ = (∫ s in a..t, ρ₁ t s * G₁ s (D.Phi s a (D.Phi a t x))) + ∫ s in a..t,
      ρ₂ t s * G₂ s (D.Phi s a (D.Phi a t x))
  exact intervalIntegral.integral_add (hcont hρ₁ hg₁ _) (hcont hρ₂ hg₂ _)

/-- The Duhamel operator maps `C^N` sources to `C^(N+1)` presentations. -/
private theorem recipeOpsN_s_pot_6_aux_duhamel_gain (N : ℕ) {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κ : ℝ}
    {B : Layer.Background}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : Evolution.RegData Pr p κ B D τ R γ c r₀)
    (hPhi : ContDiffOn ℝ (N + 1) (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ))
    (hRhat : ContDiffOn ℝ (N + 1) (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ))
    (hτ : B.tIn < τ) (Nn : ℝ)
    (H : Layer.Pres2) (hthN : Evolution.PresFamN (N : ℕ∞) (Icc B.tIn τ) H.th)
    (homN : Evolution.PresFamN (N : ℕ∞) (Icc B.tIn τ) H.om) :
    Evolution.PresFamN ((N + 1 : ℕ) : ℕ∞) (Icc B.tIn τ) (Evolution.Raw.duhamel B κ D Nn H).th ∧
    Evolution.PresFamN ((N + 1 : ℕ) : ℕ∞) (Icc B.tIn τ) (Evolution.Raw.duhamel B κ D Nn H).om := by
  have hcoc : ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ,
      (D.Phi s B.tIn).comp (D.Phi B.tIn t) = D.Phi s t :=
    fun s hs t ht ↦ h.Phi_cocycle s hs B.tIn ⟨le_rfl, h.tIn_le⟩ t ht
  have hR : ∀ i j : Fin 2, ContDiffOn ℝ (N + 1)
      (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2 (e j) i) (Icc B.tIn τ ×ˢ Icc B.tIn τ) := by
    fun_prop
  constructor
  · intro l q
    have hG₁ := BoussinesqBlowup.Evolution.regN_Ft_aux_coef hthN l q
    have hG₂ : Evolution.SmoothFamN (N : ℕ∞) (Icc B.tIn τ) univ (fun s y ↦
        H.om.coef l q s y / (B.nu κ Nn * l)) := by
      have hh :=
        Evolution.smoothFamN_mul isOpen_univ (BoussinesqBlowup.Evolution.regN_Ft_aux_coef homN l q)
        (Evolution.smoothFamN_const univ (contDiffOn_const : ContDiffOn ℝ (N : ℕ∞)
          (fun _ : ℝ ↦ (B.nu κ Nn * l)⁻¹) _))
      simpa only [div_eq_mul_inv] using hh
    have hS := recipeOpsN_s_pot_6_aux_duh_slot N hτ hcoc hPhi (ρ₁ := fun t s ↦ D.Rhat t s (e 0) 0)
        (ρ₂ := fun t s ↦ D.Rhat t s (e 1) 0)
      (G₁ := H.th.coef l q) (G₂ := fun s y ↦ H.om.coef l q s y / (B.nu κ Nn * l)) (hR 0 0)
        (hR 0 1) hG₁ hG₂
    refine recipeOpsN_s_pot_6_aux_famN_congr hS fun t _ ↦ ?_
    funext x
    change (∫ s in B.tIn..t, (Evolution.Raw.solOp B κ D Nn s H).th.g l q t x) = _
    apply intervalIntegral.integral_congr
    intro s _
    simp only [Evolution.Raw.solOp, Evolution.Raw.solOpPair, Evolution.KinData.backLabel,
        Evolution.reg_solOp_pkg_aux_lin]
  · intro l q
    have hG₁ := BoussinesqBlowup.Evolution.regN_Ft_aux_coef hthN l q
    have hG₂ : Evolution.SmoothFamN (N : ℕ∞) (Icc B.tIn τ) univ (fun s y ↦
        H.om.coef l q s y / (B.nu κ Nn * l)) := by
      have hh :=
        Evolution.smoothFamN_mul isOpen_univ (BoussinesqBlowup.Evolution.regN_Ft_aux_coef homN l q)
        (Evolution.smoothFamN_const univ (contDiffOn_const : ContDiffOn ℝ (N : ℕ∞)
          (fun _ : ℝ ↦ (B.nu κ Nn * l)⁻¹) _))
      simpa only [div_eq_mul_inv] using hh
    have hρ₁ : ContDiffOn ℝ (N + 1)
        (fun z : ℝ × ℝ ↦ (B.nu κ Nn * l) * D.Rhat z.1 z.2 (e 0) 1) (Icc B.tIn τ ×ˢ Icc B.tIn τ) :=
      contDiffOn_const.mul (hR 1 0)
    have hρ₂ : ContDiffOn ℝ (N + 1)
        (fun z : ℝ × ℝ ↦ (B.nu κ Nn * l) * D.Rhat z.1 z.2 (e 1) 1) (Icc B.tIn τ ×ˢ Icc B.tIn τ) :=
      contDiffOn_const.mul (hR 1 1)
    have hS := recipeOpsN_s_pot_6_aux_duh_slot N hτ hcoc hPhi (ρ₁ := fun t s ↦
        B.nu κ Nn * l * D.Rhat t s (e 0) 1)
      (ρ₂ := fun t s ↦ B.nu κ Nn * l * D.Rhat t s (e 1) 1) (G₁ := H.th.coef l q)
        (G₂ := fun s y ↦ H.om.coef l q s y / (B.nu κ Nn * l)) hρ₁ hρ₂ hG₁ hG₂
    refine recipeOpsN_s_pot_6_aux_famN_congr hS fun t _ ↦ ?_
    funext x
    change (∫ s in B.tIn..t, (Evolution.Raw.solOp B κ D Nn s H).om.g l q t x) = _
    apply intervalIntegral.integral_congr
    intro s _
    simp only [Evolution.Raw.solOp, Evolution.Raw.solOpPair, Evolution.KinData.backLabel,
        Evolution.reg_solOp_pkg_aux_lin]
    ring

/-- A `C^n` presentation is `C^n'` for `n' ≤ n`. -/
private theorem recipeOpsN_s_pot_6_aux_presFamN_le {n n' : ℕ∞} {I : Set ℝ} {P : Analysis.Pres}
    (h : Evolution.PresFamN n I P) (hn : n' ≤ n) :
    Evolution.PresFamN n' I P := fun l q ↦ (h l q).of_le hn

/-- The zero presentation is `C^n`. -/
private theorem recipeOpsN_s_pot_6_aux_presFamN_zero (n : ℕ∞) (I : Set ℝ) :
    Evolution.PresFamN n I Analysis.Pres.zero := fun l q ↦ by
  change Evolution.SmoothFamN n I univ (fun _ _ ↦ (0 : ℝ))
  exact Evolution.smoothFamN_const univ contDiffOn_const

/-- Every piece of the raw ring layer gains one order of time smoothness over the data. -/
private theorem recipeOpsN_s_pot_6_aux_pieceGain (N : ℕ) {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀)
    (hn : Evolution.RegDataN (N : ℕ∞) p B.toBackground D τ)
    (hjThHi : ∀ a b : ℕ, a + b = p.M + 1 →
      ContDiffOn ℝ (N : ℕ∞) (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ))
    (hxc : ContDiffOn ℝ (N : ℕ∞) B.xc (Icc B.tIn τ))
    (hxcd : ContDiffOn ℝ (N : ℕ∞) B.xcdot (Icc B.tIn τ))
    (hPhiS : ContDiffOn ℝ (((N + 1 : ℕ) : ℕ∞))
      (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ))
    (hRhatS : ContDiffOn ℝ (((N + 1 : ℕ) : ℕ∞))
      (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ))
    (hτ : B.tIn < τ) (Nprev : ℝ) (j : ℕ) :
    ∀ i : ℕ, i ≤ j → Evolution.PresFamN ((N + 1 : ℕ) : ℕ∞) (Icc B.tIn τ)
      (Raw.pieceFam Pr p B κc D Nprev j i).th ∧
      Evolution.PresFamN ((N + 1 : ℕ) : ℕ∞) (Icc B.tIn τ)
        (Raw.pieceFam Pr p B κc D Nprev j i).om := by
  set I := Icc B.tIn τ
  have hle : (N : ℕ∞) ≤ ((N + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_succ N
  have hPhi' : ContDiffOn ℝ (N + 1)
      (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ) := by exact_mod_cast hPhiS
  have hRhat' : ContDiffOn ℝ (N + 1)
      (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ) := by exact_mod_cast hRhatS
  induction j with
  | zero =>
    intro i _
    simp only [Raw.pieceFam]
    exact ⟨recipeOpsN_s_pot_6_aux_presFamN_zero _ I, recipeOpsN_s_pot_6_aux_presFamN_zero _ I⟩
  | succ j ih =>
    intro i _
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · exact ih i h1
    · exact Evolution.regN_mainPiece h.planar hPhiS hRhatS Nprev
    · have hZ : Evolution.LevelsPkg I (Evolution.Raw.seedSupp Pr p B.toBackground D)
          (Raw.pieceFam Pr p B κc D Nprev j) j :=
        reg_pieceFamR_size_s_pot_6_aux_levelsPkg h Nprev j j
      have hZN : ∀ i : ℕ, i ≤ j →
          Evolution.PresFamN (N : ℕ∞) I (Raw.pieceFam Pr p B κc D Nprev j i).th ∧
          Evolution.PresFamN (N : ℕ∞) I (Raw.pieceFam Pr p B κc D Nprev j i).om := fun i hi ↦
        ⟨recipeOpsN_s_pot_6_aux_presFamN_le (ih i hi).1 hle,
          recipeOpsN_s_pot_6_aux_presFamN_le (ih i hi).2 hle⟩
      obtain ⟨hFth, hFom⟩ := recipeOpsN_s_cyl_7_aux_FtN h hn hjThHi hxc hxcd p.N _ j hZ hZN
      have hH := recipeOpsN_s_pot_6_aux_duhamel_gain N h.planar hPhi' hRhat' hτ p.N
        (Layer.Pres2.neg (Raw.Def46r.Ft B κc D p.N (Raw.pieceFam Pr p B κc D Nprev j) j))
        (Evolution.regN_Ft_aux_neg hFth) (Evolution.regN_Ft_aux_neg hFom)
      exact hH
    · exact ⟨recipeOpsN_s_pot_6_aux_presFamN_zero _ I, recipeOpsN_s_pot_6_aux_presFamN_zero _ I⟩

/-- Any family is `C^n` on a one-point interval once its slice is smooth. -/
private theorem recipeOpsN_s_pot_6_aux_famN_pt {n : ℕ∞} {F : ℝ → R2 → ℝ} {a : ℝ}
    (hF : ContDiff ℝ ∞ (F a)) :
    Evolution.SmoothFamN n (Icc a a) univ F := by
  have hpt : ∀ p ∈ Icc a a, p = a := fun p hp ↦ le_antisymm hp.2 hp.1
  refine ⟨fun p hp ↦ by rw [hpt p hp]; exact hF.contDiffOn, fun w ↦ ?_⟩
  have hs : ContDiff ℝ ∞ (iteratedPartialDeriv w (F a)) := contDiff_top_iteratedPartialDeriv hF w
  have h1 : ContDiffOn ℝ n (fun q : ℝ × R2 ↦ iteratedPartialDeriv w (F a) q.2) (Icc a a ×ˢ univ) :=
    ((hs.of_le (by exact_mod_cast le_top)).comp contDiff_snd).contDiffOn
  exact h1.congr fun q hq ↦ by rw [hpt q.1 hq.1]

/-- Every function is `C^n` on a one-point interval. -/
private theorem recipeOpsN_s_pot_6_aux_cdOn_pt {n : WithTop ℕ∞} (f : ℝ → ℝ) (a : ℝ) :
    ContDiffOn ℝ n f (Icc a a) :=
  contDiffOn_const.congr fun t ht ↦ by rw [le_antisymm ht.2 ht.1]

/-- The ring recipe operations are `C^n` in time along `C^n` data. -/
private theorem recipeOpsN_s_pot_6_aux_famN {g : RingGeom} (Pr : Layer.Profiles)
    (κc : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (n : ℕ∞) (p : Layer.LayerParams) (B : BgR g) (D : Evolution.KinData p.M) (Nprev τ R γ c r₀ : ℝ)
    (h : RegDataR Pr p κc B D τ R γ c r₀)
    (hXt : ContDiffOn ℝ n D.Xt (Icc B.tIn τ))
    (hPhi : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ))
    (hRhat : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ))
    (hj : ∀ a b : ℕ, a + b ≤ p.M → ContDiffOn ℝ n (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ) ∧
      (∀ i : Fin 2, ContDiffOn ℝ n (fun t ↦ B.toBackground.jU i a b t) (Icc B.tIn τ)) ∧
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jOm a b t) (Icc B.tIn τ))
    (hjHi : ∀ a b : ℕ, a + b = p.M + 1 →
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ))
    (hxc : ContDiffOn ℝ n B.xc (Icc B.tIn τ)) (hxcd : ContDiffOn ℝ n B.xcdot (Icc B.tIn τ)) :
    Evolution.SmoothFamN n (Icc B.tIn τ) univ ((recipeOps g Pr κc χ₀ hχ).Gam p B D Nprev) ∧
    Evolution.SmoothFamN n (Icc B.tIn τ) univ ((recipeOps g Pr κc χ₀ hχ).om p B D Nprev) ∧
    ContDiffOn ℝ n ((recipeOps g Pr κc χ₀ hχ).ad p B D) (Icc B.tIn τ) ∧
    ContDiffOn ℝ n ((recipeOps g Pr κc χ₀ hχ).bd p B D) (Icc B.tIn τ) := by
  change Evolution.SmoothFamN n (Icc B.tIn τ) univ (Raw.GamLayer Pr p B κc D Nprev) ∧
    Evolution.SmoothFamN n (Icc B.tIn τ) univ (Raw.omLayer Pr p χ₀ B κc D Nprev) ∧
    ContDiffOn ℝ n (Raw.adOf B D) (Icc B.tIn τ) ∧ ContDiffOn ℝ n (Raw.bdOf B κc D) (Icc B.tIn τ)
  have hM : 1 ≤ p.M := BoussinesqBlowup.Evolution.reg_solOp_size_aux_M p
  rcases lt_or_eq_of_le h.planar.tIn_le with hτ | hτ
  · have hn : Evolution.RegDataN n p B.toBackground D τ :=
      ⟨hXt, hPhi, hRhat, fun a b hab ↦ (hj a b hab).1, fun i a b hab ↦ (hj a b hab).2.1 i,
        fun a b hab ↦ (hj a b hab).2.2⟩
    have hpc : ∀ j : ℕ, Evolution.PresFamN n (Icc B.tIn τ) (Raw.piece Pr p B κc D Nprev j).th ∧
        Evolution.PresFamN n (Icc B.tIn τ) (Raw.piece Pr p B κc D Nprev j).om := fun j ↦
      recipeOpsN_s_cyl_7_aux_pieceRN h hn hjHi hxc hxcd hτ Nprev j j le_rfl
    obtain ⟨hG, -, -, hO⟩ := recipeOpsN_s_lit3_1_aux_fieldsRN h hXt hτ Nprev χ₀ hχ hpc
    obtain ⟨had, hbd⟩ := recipeOpsN_s_lit3_1_aux_adbdN h hXt hxc (fun a b hab ↦
        (hj a b (hab.trans hM)).1)
    exact ⟨hG, hO, had, hbd⟩
  · obtain ⟨hGf, hOf, -⟩ := (recipeOps g Pr κc χ₀ hχ).pkg p B D Nprev τ R γ c r₀ h
    have htin : B.tIn ∈ Icc B.tIn τ := ⟨le_rfl, h.planar.tIn_le⟩
    rw [← hτ]
    exact ⟨recipeOpsN_s_pot_6_aux_famN_pt (contDiffOn_univ.1 (hGf.smooth B.tIn htin)),
      recipeOpsN_s_pot_6_aux_famN_pt (contDiffOn_univ.1 (hOf.smooth B.tIn htin)),
      recipeOpsN_s_pot_6_aux_cdOn_pt _ _, recipeOpsN_s_pot_6_aux_cdOn_pt _ _⟩

/-- The ring recipe operations gain one order: the vorticity and the dressing coefficients are
`C^(n+1)` along `C^n` data. -/
private theorem recipeOpsN_s_pot_6_aux_famNgain {g : RingGeom} (Pr : Layer.Profiles)
    (κc : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (n : ℕ) (p : Layer.LayerParams) (B : BgR g) (D : Evolution.KinData p.M) (Nprev τ R γ c r₀ : ℝ)
    (h : RegDataR Pr p κc B D τ R γ c r₀)
    (hXt : ContDiffOn ℝ (n + 1) D.Xt (Icc B.tIn τ))
    (hPhi : ContDiffOn ℝ (n + 1) (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ))
    (hRhat : ContDiffOn ℝ (n + 1) (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ))
    (hjTh : ∀ a b : ℕ, a + b ≤ p.M + 1 →
      ContDiffOn ℝ (n + 1) (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ))
    (hj : ∀ a b : ℕ, a + b ≤ p.M →
      (∀ i : Fin 2, ContDiffOn ℝ n (fun t ↦ B.toBackground.jU i a b t) (Icc B.tIn τ)) ∧
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jOm a b t) (Icc B.tIn τ))
    (hxc : ContDiffOn ℝ (n + 1) B.xc (Icc B.tIn τ)) (hxcd : ContDiffOn ℝ n B.xcdot (Icc B.tIn τ)) :
    Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) (Icc B.tIn τ) univ
      ((recipeOps g Pr κc χ₀ hχ).Gam p B D Nprev) ∧
    Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) (Icc B.tIn τ) univ
      ((recipeOps g Pr κc χ₀ hχ).om p B D Nprev) ∧
    ContDiffOn ℝ (n + 1) ((recipeOps g Pr κc χ₀ hχ).ad p B D) (Icc B.tIn τ) ∧
    ContDiffOn ℝ (n + 1) ((recipeOps g Pr κc χ₀ hχ).bd p B D) (Icc B.tIn τ) := by
  change Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) (Icc B.tIn τ) univ
      (Raw.GamLayer Pr p B κc D Nprev) ∧
    Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) (Icc B.tIn τ) univ (Raw.omLayer Pr p χ₀ B κc D Nprev) ∧
    ContDiffOn ℝ (n + 1) (Raw.adOf B D) (Icc B.tIn τ) ∧
      ContDiffOn ℝ (n + 1) (Raw.bdOf B κc D) (Icc B.tIn τ)
  have hle : (n : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 1 := le_self_add
  have ecast : ((((n + 1 : ℕ) : ℕ∞)) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
  have hXtS : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) D.Xt (Icc B.tIn τ) := by
    rw [show ((((n + 1 : ℕ) : ℕ∞)) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from ecast]; exact hXt
  have hPhiS : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞)
      (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ) := by rw [ecast]; exact hPhi
  have hRhatS : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞)
      (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ) := by rw [ecast]; exact hRhat
  have hxcS : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) B.xc (Icc B.tIn τ) := by rw [ecast]; exact hxc
  have hjThS : ∀ a b : ℕ, a + b ≤ 1 →
      ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ) :=
    fun a b hab ↦ by
      rw [ecast]; exact hjTh a b
          (by have := BoussinesqBlowup.Evolution.reg_solOp_size_aux_M p; omega)
  rcases lt_or_eq_of_le h.planar.tIn_le with hτ | hτ
  · have hn : Evolution.RegDataN (n : ℕ∞) p B.toBackground D τ :=
      ⟨hXt.of_le hle, hPhi.of_le hle, hRhat.of_le hle, fun a b hab ↦
        (hjTh a b (by omega)).of_le hle,
       fun i a b hab ↦ (hj a b hab).1 i, fun a b hab ↦ (hj a b hab).2⟩
    have hjHi : ∀ a b : ℕ, a + b = p.M + 1 →
        ContDiffOn ℝ (n : ℕ∞) (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ) :=
      fun a b hab ↦ (hjTh a b hab.le).of_le hle
    have hpc : ∀ j : ℕ, Evolution.PresFamN ((n + 1 : ℕ) : ℕ∞) (Icc B.tIn τ)
        (Raw.piece Pr p B κc D Nprev j).th ∧
        Evolution.PresFamN ((n + 1 : ℕ) : ℕ∞) (Icc B.tIn τ)
          (Raw.piece Pr p B κc D Nprev j).om := fun j ↦
      recipeOpsN_s_pot_6_aux_pieceGain n h hn hjHi (hxc.of_le hle) hxcd hPhiS hRhatS hτ
        Nprev j j le_rfl
    obtain ⟨hG, -, -, hO⟩ := recipeOpsN_s_lit3_1_aux_fieldsRN h hXtS hτ Nprev χ₀ hχ hpc
    obtain ⟨had, hbd⟩ := recipeOpsN_s_lit3_1_aux_adbdN h hXtS hxcS hjThS
    rw [ecast] at had hbd
    exact ⟨hG, hO, had, hbd⟩
  · obtain ⟨hGf, hOf, -⟩ := (recipeOps g Pr κc χ₀ hχ).pkg p B D Nprev τ R γ c r₀ h
    have htin : B.tIn ∈ Icc B.tIn τ := ⟨le_rfl, h.planar.tIn_le⟩
    rw [← hτ]
    exact ⟨recipeOpsN_s_pot_6_aux_famN_pt (contDiffOn_univ.1 (hGf.smooth B.tIn htin)),
      recipeOpsN_s_pot_6_aux_famN_pt (contDiffOn_univ.1 (hOf.smooth B.tIn htin)),
      recipeOpsN_s_pot_6_aux_cdOn_pt _ _, recipeOpsN_s_pot_6_aux_cdOn_pt _ _⟩

/-- The ring recipe operations satisfy `RingRecipeOpsN`: they are `C^n` in time along `C^n` data. -/
theorem recipeOpsN {g : RingGeom} (Pr : Profiles) (κc : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    RingRecipeOpsN Pr κc (recipeOps g Pr κc χ₀ hχ) := by
  exact ⟨recipeOpsN_s_pot_6_aux_famN Pr κc χ₀ hχ, recipeOpsN_s_pot_6_aux_famNgain Pr κc χ₀ hχ⟩

end Evolution
end Ring
end EulerBlowup

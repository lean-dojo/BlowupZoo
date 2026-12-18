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
import BoussinesqBlowup.Layer.Regularity.RecipeRegDuhamel
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.ModelSize

public import BoussinesqBlowup.Analysis.FamilyN
public import BoussinesqBlowup.Layer.Regularity.RecipeRegPieces
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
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
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Time smoothness of the raw layer

If the kinematic data and the background jets of a layer are `C^n` in time (`RegDataN`), then so is
every object of the raw recipe. Presentations whose coefficients are `C^n` families (`PresFamN`) are
kept by the solution operator, the main piece and the Duhamel integral (`regN_solOp`,
`regN_mainPiece`, `regN_duhamel`).

The `regN_Ft_aux_*` lemmas are closure properties of `SmoothFamN` and `PresFamN`, including the
complex envelope operators `parT`, `parA` and `uMenvC` behind the approximate velocity.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open Layer

/-- The kinematic data and the background jets of a layer are `C^n` in time on `[tIn, τ]`: the
phase, the two propagators in both times, and the temperature, velocity and vorticity jets up to
order `M`. -/
structure RegDataN (n : ℕ∞) (p : LayerParams) (B : Background) (D : KinData p.M)
    (τ : ℝ) : Prop where
  /-- The phase is `C^n` in time. -/
  Xt : ContDiffOn ℝ n D.Xt (Icc B.tIn τ)
  /-- The flow is `C^n` in both times. -/
  Phi : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ)
  /-- The amplitude propagator is `C^n` in both times. -/
  Rhat : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ)
  /-- The temperature jets up to order `M` are `C^n` in time. -/
  jTh : ∀ a b : ℕ, a + b ≤ p.M → ContDiffOn ℝ n (fun t ↦ B.jTh a b t) (Icc B.tIn τ)
  /-- The velocity jets up to order `M` are `C^n` in time. -/
  jU : ∀ (i : Fin 2) (a b : ℕ), a + b ≤ p.M → ContDiffOn ℝ n (fun t ↦ B.jU i a b t) (Icc B.tIn τ)
  /-- The vorticity jets up to order `M` are `C^n` in time. -/
  jOm : ∀ a b : ℕ, a + b ≤ p.M → ContDiffOn ℝ n (fun t ↦ B.jOm a b t) (Icc B.tIn τ)

/-- Every coefficient of the presentation is a `C^n` family on `I`. -/
@[expose] def PresFamN (n : ℕ∞) (I : Set ℝ) (P : Analysis.Pres) : Prop :=
  ∀ (l : ℕ) (q : Fin 2), SmoothFamN n I univ (P.g l q)

/-- Each matrix entry of a propagator that is `C^n` in both times is `C^n`, with the two times
swapped. -/
private theorem regN_solOp_aux_scalar {n : ℕ∞} {I : Set ℝ} {Rh : ℝ → ℝ → (R2 →L[ℝ] R2)}
    (hR : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ Rh z.1 z.2) (I ×ˢ I)) (i j : Fin 2) :
    ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ Rh z.2 z.1 (e j) i) (I ×ˢ I) := by
  have h1 : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ Rh z.2 z.1) (I ×ˢ I) :=
    hR.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun z hz ↦ ⟨hz.2, hz.1⟩)
  exact ((Analysis.contDiff_coord i).of_le (by exact_mod_cast le_top)).comp_contDiffOn
    (h1.clm_apply contDiffOn_const)

/-- A `C^n` family composed with a `C^n` family of linear maps and multiplied by a `C^n` scalar is a
`C^n` family. -/
private theorem regN_solOp_aux_fam {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : ℕ∞} {Q : Set α}
    {g : α → R2 → ℝ} (hg : SmoothFamN n Q univ g) {A : α → (R2 →L[ℝ] R2)}
    (hA : ContDiffOn ℝ n A Q) {a : α → ℝ} (ha : ContDiffOn ℝ n a Q) :
    SmoothFamN n Q univ (fun z x ↦ a z * g z (A z x)) :=
  smoothFamN_mul isOpen_univ (smoothFamN_const univ ha) (smoothFamN_compLinear hg hA)

/-- `regN_solOp_aux_fam` with the family divided by a constant. -/
private theorem regN_solOp_aux_famdiv {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : ℕ∞} {Q : Set α}
    {g : α → R2 → ℝ} (hg : SmoothFamN n Q univ g) {A : α → (R2 →L[ℝ] R2)}
    (hA : ContDiffOn ℝ n A Q) {a : α → ℝ} (ha : ContDiffOn ℝ n a Q) (c : ℝ) :
    SmoothFamN n Q univ (fun z x ↦ a z * (g z (A z x) / c)) := by
  have h2 : SmoothFamN n Q univ (fun z x ↦ g z (A z x) / c) := by
    have h := smoothFamN_mul isOpen_univ (smoothFamN_compLinear hg hA)
      (smoothFamN_const univ (contDiffOn_const : ContDiffOn ℝ n (fun _ : α ↦ c⁻¹) Q))
    simpa only [div_eq_mul_inv] using h
  exact smoothFamN_mul isOpen_univ (smoothFamN_const univ ha) h2

/-- The coefficient of a `PresFamN` presentation, read at the first of two times, is a `C^n` family
on `I × I`. -/
private theorem regN_solOp_aux_coef {n : ℕ∞} {I : Set ℝ} {Pq : Analysis.Pres}
    (hQ : PresFamN n I Pq) (l : ℕ) (q : Fin 2) :
    SmoothFamN n (I ×ˢ I) univ (fun z : ℝ × ℝ ↦ Pq.coef l q z.1) := by
  by_cases hl : l ≤ Pq.L
  · have h := (hQ l q).comp_param (Q := I ×ˢ I) Prod.fst contDiffOn_fst (fun z hz ↦ hz.1)
    have he : (fun z : ℝ × ℝ ↦ Pq.coef l q z.1) = fun z x ↦ Pq.g l q z.1 x := by
      funext z x; simp [Analysis.Pres.coef, hl]
    rw [he]; exact h
  · have h := smoothFamN_const (P := I ×ˢ I) univ
      (contDiffOn_const : ContDiffOn ℝ n (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _)
    have he : (fun z : ℝ × ℝ ↦ Pq.coef l q z.1) = fun _ _ ↦ (0 : ℝ) := by
      funext z x; simp [Analysis.Pres.coef, hl]
    rw [he]; exact h

/-- Under `RegDataN` the solution operator from `s` to `t` of a `PresFamN` presentation is a `C^n`
family in `(s, t)`. -/
private theorem regN_solOp {n : ℕ∞} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ : ℝ} (hn : RegDataN n p B D τ) (hτ : B.tIn < τ) (N : ℝ)
    (P : Pres2)
    (hthN : PresFamN n (Icc B.tIn τ) P.th) (homN : PresFamN n (Icc B.tIn τ) P.om) :
    ∀ (l : ℕ) (q : Fin 2),
      SmoothFamN n (Icc B.tIn τ ×ˢ Icc B.tIn τ) univ (fun z x ↦
        (Raw.solOp B κ D N z.1 P).th.g l q z.2 x) ∧
      SmoothFamN n (Icc B.tIn τ ×ˢ Icc B.tIn τ) univ (fun z x ↦
        (Raw.solOp B κ D N z.1 P).om.g l q z.2 x) := by
  intro l q
  have hI2 : UniqueDiffOn ℝ (Icc B.tIn τ ×ˢ Icc B.tIn τ) :=
    (uniqueDiffOn_Icc hτ).prod (uniqueDiffOn_Icc hτ)
  have hA : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ) := hn.Phi
  have hR := regN_solOp_aux_scalar hn.Rhat
  have hgθ := regN_solOp_aux_coef hthN l q
  have hgω := regN_solOp_aux_coef homN l q
  have eth : (fun z x ↦ (Raw.solOp B κ D N z.1 P).th.g l q z.2 x) = fun (z : ℝ × ℝ) (x : R2) ↦
      D.Rhat z.2 z.1 (e 0) 0 * P.th.coef l q z.1 (D.Phi z.1 z.2 x) +
      D.Rhat z.2 z.1 (e 1) 0 * (P.om.coef l q z.1 (D.Phi z.1 z.2 x) / (B.nu κ N * l)) := by
    funext z x
    simp only [Raw.solOp, Raw.solOpPair, KinData.backLabel, reg_solOp_pkg_aux_lin]
  have eom : (fun z x ↦ (Raw.solOp B κ D N z.1 P).om.g l q z.2 x) = fun (z : ℝ × ℝ) (x : R2) ↦
      (B.nu κ N * l) * (D.Rhat z.2 z.1 (e 0) 1 * P.th.coef l q z.1 (D.Phi z.1 z.2 x) +
      D.Rhat z.2 z.1 (e 1) 1 * (P.om.coef l q z.1 (D.Phi z.1 z.2 x) / (B.nu κ N * l))) := by
    funext z x
    simp only [Raw.solOp, Raw.solOpPair, KinData.backLabel, reg_solOp_pkg_aux_lin]
  refine ⟨?_, ?_⟩
  · rw [eth]
    exact smoothFamN_add isOpen_univ (regN_solOp_aux_fam hgθ hA (hR 0 0))
      (regN_solOp_aux_famdiv hgω hA (hR 0 1) _)
  · rw [eom]
    exact smoothFamN_mul isOpen_univ (smoothFamN_const univ contDiffOn_const)
      (smoothFamN_add isOpen_univ (regN_solOp_aux_fam hgθ hA (hR 1 0))
        (regN_solOp_aux_famdiv hgω hA (hR 1 1) _))

/-- If the two propagators are `C^n` in both times, then the main piece is `PresFamN`. -/
theorem regN_mainPiece {n : ℕ∞} {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀)
    (hPhi : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ))
    (hRhat : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ))
    (Nprev : ℝ) :
    PresFamN n (Icc B.tIn τ) (Raw.mainPiece Pr p B κ D Nprev).th ∧
      PresFamN n (Icc B.tIn τ) (Raw.mainPiece Pr p B κ D Nprev).om := by
  have htin : B.tIn ∈ Icc B.tIn τ := ⟨le_rfl, h.tIn_le⟩
  have hA : ContDiffOn ℝ n (fun t : ℝ ↦ D.Phi B.tIn t) (Icc B.tIn τ) :=
    hPhi.comp (f := fun t : ℝ ↦ (B.tIn, t)) (contDiffOn_const.prodMk contDiffOn_id)
      (fun t ht ↦ Set.mk_mem_prod htin ht)
  have hR : ∀ i j : Fin 2, ContDiffOn ℝ n (fun t : ℝ ↦ D.Rhat t B.tIn (e j) i) (Icc B.tIn τ) := by
    intro i j
    have h1 : ContDiffOn ℝ n (fun t : ℝ ↦ D.Rhat t B.tIn) (Icc B.tIn τ) :=
      hRhat.comp (f := fun t : ℝ ↦ (t, B.tIn)) (contDiffOn_id.prodMk contDiffOn_const)
        (fun t ht ↦ Set.mk_mem_prod ht htin)
    exact ((Analysis.contDiff_coord i).of_le (by exact_mod_cast le_top)).comp_contDiffOn
      (h1.clm_apply contDiffOn_const)
  have hw : ContDiffOn ℝ n (ramp Pr B Nprev) (Icc B.tIn τ) := by
    have : ContDiff ℝ ∞ (ramp Pr B Nprev) := by
      change ContDiff ℝ ∞ fun t ↦ Pr.wb (Nprev * (t - B.tIn))
      exact Pr.hw.smooth.comp (by fun_prop)
    exact (this.of_le (by exact_mod_cast le_top)).contDiffOn
  obtain ⟨hsθ, hsω⟩ := reg_seedMode_pkg Pr p (Icc B.tIn τ)
  have hcθ : ∀ (l : ℕ) (q : Fin 2), SmoothFamN n (Icc B.tIn τ) univ
      (fun (_ : ℝ) x ↦ (seedMode Pr p).th.coef l q B.tIn x) :=
    fun l q ↦ smoothFamN_fixed (Icc B.tIn τ) univ (reg_mainPiece_pkg_aux_coef hsθ l q htin)
  have hcω : ∀ (l : ℕ) (q : Fin 2), SmoothFamN n (Icc B.tIn τ) univ
      (fun (_ : ℝ) x ↦ (seedMode Pr p).om.coef l q B.tIn x) :=
    fun l q ↦ smoothFamN_fixed (Icc B.tIn τ) univ (reg_mainPiece_pkg_aux_coef hsω l q htin)
  constructor
  · intro l q
    rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).1]
    exact smoothFamN_mul isOpen_univ (smoothFamN_const univ hw)
      (smoothFamN_add isOpen_univ (regN_solOp_aux_fam (hcθ l q) hA (hR 0 0))
        (regN_solOp_aux_famdiv (hcω l q) hA (hR 0 1) _))
  · intro l q
    rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).2]
    exact smoothFamN_mul isOpen_univ (smoothFamN_const univ hw)
      (smoothFamN_mul isOpen_univ (smoothFamN_const univ contDiffOn_const)
        (smoothFamN_add isOpen_univ (regN_solOp_aux_fam (hcθ l q) hA (hR 1 0))
          (regN_solOp_aux_famdiv (hcω l q) hA (hR 1 1) _)))

/-- Under `RegDataN` the Duhamel integral of a `PresFamN` source is `PresFamN`. -/
theorem regN_duhamel {n : ℕ∞} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ : ℝ} (hn : RegDataN n p B D τ) (hτ : B.tIn < τ) (N : ℝ) (H : Pres2)
    (hthN : PresFamN n (Icc B.tIn τ) H.th) (homN : PresFamN n (Icc B.tIn τ) H.om) :
    PresFamN n (Icc B.tIn τ) (Raw.duhamel B κ D N H).th ∧
    PresFamN n (Icc B.tIn τ) (Raw.duhamel B κ D N H).om := by
  have hI2 : UniqueDiffOn ℝ (Icc B.tIn τ ×ˢ Icc B.tIn τ) :=
    (uniqueDiffOn_Icc hτ).prod (uniqueDiffOn_Icc hτ)
  have hsol := regN_solOp (κ := κ) hn hτ N H hthN homN
  have hswap : ∀ {F : ℝ × ℝ → R2 → ℝ}, SmoothFamN n (Icc B.tIn τ ×ˢ Icc B.tIn τ) univ F →
      SmoothFamN n (Icc B.tIn τ ×ˢ Icc B.tIn τ) univ (fun z x ↦ F z.swap x) := fun hF ↦
    hF.comp_param Prod.swap (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun z hz ↦ ⟨hz.2, hz.1⟩)
  constructor
  · intro l q
    have hF := hswap (hsol l q).1
    exact smoothFamN_primitive (F := fun t s x ↦ (Raw.solOp B κ D N s H).th.g l q t x) hτ hF
  · intro l q
    have hF := hswap (hsol l q).2
    exact smoothFamN_primitive (F := fun t s x ↦ (Raw.solOp B κ D N s H).om.g l q t x) hτ hF

/-- On an open set, a function equal to a `C^n` family is a `C^n` family. -/
theorem regN_Ft_aux_congr {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S)
    {f g : α → R2 → ℝ} (h : SmoothFamN n Q S f) (hfg : ∀ p ∈ Q, ∀ x ∈ S, f p x = g p x) :
      SmoothFamN n Q S g := by
  refine ⟨fun p hp ↦ (h.smooth p hp).congr fun x hx ↦ (hfg p hp x hx).symm, fun w ↦ ?_⟩
  refine (h.joint w).congr fun q hq ↦ ?_
  exact (iterPartial_congr hS (fun x hx ↦ hfg q.1 hq.1 x hx) w hq.2).symm

/-- The zero function is a `C^n` family. -/
theorem regN_Ft_aux_zero {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] (n : ℕ∞) (Q : Set α)
    (S : Set R2) : SmoothFamN n Q S (fun (_ : α) (_ : R2) ↦ (0 : ℝ)) :=
  smoothFamN_const S contDiffOn_const

/-- The negation of a `C^n` family on an open set is a `C^n` family. -/
theorem regN_Ft_aux_rneg {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S) {f : α → R2 → ℝ}
    (h : SmoothFamN n Q S f) : SmoothFamN n Q S (fun p x ↦ -f p x) :=
  regN_Ft_aux_congr hS (smoothFamN_sub hS (regN_Ft_aux_zero n Q S) h) (fun p _ x _ ↦ by simp)

/-- A constant multiple of a `C^n` family on an open set is a `C^n` family. -/
private theorem regN_Ft_aux_cmul {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S) (c : ℝ) {f : α → R2 → ℝ}
    (hf : SmoothFamN n Q S f) : SmoothFamN n Q S (fun t x ↦ c * f t x) :=
  smoothFamN_mul hS (smoothFamN_const S contDiffOn_const) hf

/-- Half of a `C^n` family on an open set is a `C^n` family. -/
private theorem regN_Ft_aux_half {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S) {f : α → R2 → ℝ}
    (hf : SmoothFamN n Q S f) : SmoothFamN n Q S (fun t x ↦ f t x / 2) := by
  have h : (fun t x ↦ f t x / 2) = fun t x ↦ f t x * (2 : ℝ)⁻¹ := by funext t x; ring
  rw [h]
  exact smoothFamN_mul hS hf (smoothFamN_const S contDiffOn_const)

/-- A case split on a fixed proposition between two `C^n` families is a `C^n` family. -/
private theorem regN_Ft_aux_ite {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : ℕ∞} {Q : Set α}
    {S : Set R2} {c : Prop} [Decidable c] {f g : α → R2 → ℝ}
    (hf : SmoothFamN n Q S f) (hg : SmoothFamN n Q S g) :
      SmoothFamN n Q S (fun t x ↦ if c then f t x else g t x) := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact hf
  · simp only [hc, ite_false]; exact hg

/-- The slot coefficient `requad q a b s` of two `C^n` families is a `C^n` family. -/
theorem regN_Ft_aux_requad {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S) {a b : α → R2 → ℝ}
    (ha : SmoothFamN n Q S a) (hb : SmoothFamN n Q S b) (q s : Fin 2) :
    SmoothFamN n Q S (fun p x ↦ requad q (a p x) (b p x) s) := by
  have hb' := regN_Ft_aux_rneg hS hb
  fin_cases q <;> fin_cases s
  · exact regN_Ft_aux_congr hS ha (fun _ _ _ _ ↦ by simp [requad])
  · exact regN_Ft_aux_congr hS hb (fun _ _ _ _ ↦ by simp [requad])
  · exact regN_Ft_aux_congr hS hb' (fun _ _ _ _ ↦ by simp [requad])
  · exact regN_Ft_aux_congr hS ha (fun _ _ _ _ ↦ by simp [requad])

/-- The coefficients of a `PresFamN` presentation are `C^n` families. -/
theorem regN_Ft_aux_coef {n : ℕ∞} {I : Set ℝ} {P : Analysis.Pres} (hN : PresFamN n I P)
    (l : ℕ) (q : Fin 2) :
    SmoothFamN n I univ (P.coef l q) := by
  by_cases hl : l ≤ P.L
  · have e : P.coef l q = P.g l q := by funext t x; simp [Analysis.Pres.coef, hl]
    rw [e]; exact hN l q
  · have e : P.coef l q = fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ) := by
      funext t x; simp [Analysis.Pres.coef, hl]
    rw [e]; exact regN_Ft_aux_zero n I univ

/-- The sum of two `PresFamN` presentations is `PresFamN`. -/
theorem regN_Ft_aux_add {n : ℕ∞} {I : Set ℝ} {P Q : Analysis.Pres} (hP : PresFamN n I P)
    (hQ : PresFamN n I Q) :
    PresFamN n I (Analysis.Pres.add P Q) := fun l q ↦ by
  change SmoothFamN n I univ (fun t x ↦ P.coef l q t x + Q.coef l q t x)
  exact smoothFamN_add isOpen_univ (regN_Ft_aux_coef hP l q) (regN_Ft_aux_coef hQ l q)

/-- The negation of a `PresFamN` presentation is `PresFamN`. -/
theorem regN_Ft_aux_neg {n : ℕ∞} {I : Set ℝ} {P : Analysis.Pres} (hP : PresFamN n I P) :
    PresFamN n I (Analysis.Pres.neg P) := fun l q ↦ by
  change SmoothFamN n I univ (fun t x ↦ -P.g l q t x)
  exact regN_Ft_aux_rneg isOpen_univ (hP l q)

/-- The oscillating part of a `PresFamN` presentation is `PresFamN`. -/
theorem regN_Ft_aux_Ppos {n : ℕ∞} {I : Set ℝ} {P : Analysis.Pres} (hP : PresFamN n I P) :
    PresFamN n I (Analysis.Pres.Ppos P) := fun l q ↦ by
  change SmoothFamN n I univ (fun t x ↦ if l = 0 then (0 : ℝ) else P.g l q t x)
  exact regN_Ft_aux_ite (regN_Ft_aux_zero n I univ) (hP l q)

/-- `omToTrig` keeps `PresFamN`. -/
theorem regN_Ft_aux_omToTrig {n : ℕ∞} {I : Set ℝ} {P : Analysis.Pres} (hP : PresFamN n I P) :
    PresFamN n I (omToTrig P) := fun l s ↦ by
  change SmoothFamN n I univ (fun t x ↦ if s = 0 then -P.g l 1 t x else P.g l 0 t x)
  exact regN_Ft_aux_ite (regN_Ft_aux_rneg isOpen_univ (hP l 1)) (hP l 0)

/-- `trigToOm` keeps `PresFamN`. -/
theorem regN_Ft_aux_trigToOm {n : ℕ∞} {I : Set ℝ} {P : Analysis.Pres} (hP : PresFamN n I P) :
    PresFamN n I (trigToOm P) := fun l q ↦ by
  change SmoothFamN n I univ (fun t x ↦ if q = 0 then P.g l 1 t x else -P.g l 0 t x)
  exact regN_Ft_aux_ite (hP l 1) (regN_Ft_aux_rneg isOpen_univ (hP l 0))

/-- Partial sums of `PresFamN` pieces are `PresFamN`. -/
theorem regN_Ft_aux_sumTo {n : ℕ∞} {I : Set ℝ} (Z : ℕ → Pres2) :
    ∀ m : ℕ, (∀ i : ℕ, i < m → PresFamN n I (Z (i + 1)).th ∧ PresFamN n I (Z (i + 1)).om) →
      PresFamN n I (Def46.sumTo Z m).th ∧ PresFamN n I (Def46.sumTo Z m).om
  | 0, _ => ⟨fun _ _ ↦ regN_Ft_aux_zero n I univ, fun _ _ ↦ regN_Ft_aux_zero n I univ⟩
  | m + 1, hZ => by
    have ih := regN_Ft_aux_sumTo Z m (fun i hi ↦ hZ i (Nat.lt_succ_of_lt hi))
    have hm := hZ m (lt_add_one m)
    exact ⟨regN_Ft_aux_add ih.1 hm.1, regN_Ft_aux_add ih.2 hm.2⟩

/-- Differentiating the coefficients keeps `PresFamN`. -/
theorem regN_Ft_aux_presGradCoeff {n : ℕ∞} {I : Set ℝ} {P : Analysis.Pres}
    (hP : PresFamN n I P) (i : Fin 2) :
    PresFamN n I (presGradCoeff i P) := fun l q ↦
  smoothFamN_localOp_aux_pd isOpen_univ (hP l q) i

/-- Multiplying a `PresFamN` presentation by a `C^n` family gives a `PresFamN` presentation. -/
theorem regN_Ft_aux_smulFun {n : ℕ∞} {I : Set ℝ} {a : ℝ → R2 → ℝ} {P : Analysis.Pres}
    (ha : SmoothFamN n I univ a)
    (hP : PresFamN n I P) : PresFamN n I (Analysis.Pres.smulFun a P) := fun l q ↦
  smoothFamN_mul isOpen_univ ha (hP l q)

/-- One term of the product of two presentations, the product-to-sum formula for harmonics `l₁` and
`l₂`, is a `C^n` family. -/
private theorem regN_Ft_aux_mul_term {n : ℕ∞} {I : Set ℝ} {P Q : Analysis.Pres}
    (hP : PresFamN n I P)
    (hQ : PresFamN n I Q)
    (l : ℕ) (s : Fin 2) (l₁ l₂ : ℕ) :
    SmoothFamN n I univ (fun t x ↦
      (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t x * Q.g l₂ 1 t x + P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t x * Q.g l₂ 1 t x - P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t x * Q.g l₂ 1 t x - P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t x * Q.g l₂ 1 t x + P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0)))) := by
  have m01 := smoothFamN_mul isOpen_univ (hP l₁ 0) (hQ l₂ 1)
  have m10 := smoothFamN_mul isOpen_univ (hP l₁ 1) (hQ l₂ 0)
  have m11 := smoothFamN_mul isOpen_univ (hP l₁ 1) (hQ l₂ 1)
  have m00 := smoothFamN_mul isOpen_univ (hP l₁ 0) (hQ l₂ 0)
  have z := regN_Ft_aux_zero n I univ
  exact regN_Ft_aux_ite
    (smoothFamN_add isOpen_univ
      (regN_Ft_aux_ite (regN_Ft_aux_half isOpen_univ (smoothFamN_add isOpen_univ m01 m10)) z)
      (regN_Ft_aux_ite (regN_Ft_aux_half isOpen_univ
        (regN_Ft_aux_cmul isOpen_univ (((l₁ : ℤ) - l₂).sign : ℝ)
          (smoothFamN_sub isOpen_univ m01 m10))) z))
    (smoothFamN_add isOpen_univ
      (regN_Ft_aux_ite (regN_Ft_aux_half isOpen_univ (smoothFamN_sub isOpen_univ m11 m00)) z)
      (regN_Ft_aux_ite (regN_Ft_aux_half isOpen_univ (smoothFamN_add isOpen_univ m11 m00)) z))

/-- The product of two `PresFamN` presentations is `PresFamN`. -/
theorem regN_Ft_aux_mul {n : ℕ∞} {I : Set ℝ} {P Q : Analysis.Pres} (hP : PresFamN n I P)
    (hQ : PresFamN n I Q) :
    PresFamN n I (Analysis.Pres.mul P Q) := fun l s ↦ by
  classical
  change SmoothFamN n I univ (fun t x ↦ ∑ l₁ ∈ Finset.range (P.L + 1),
      ∑ l₂ ∈ Finset.range (Q.L + 1), _)
  refine smoothFamN_sum isOpen_univ _ _ (fun l₁ _ ↦ ?_)
  refine smoothFamN_sum isOpen_univ _ _ (fun l₂ _ ↦ ?_)
  exact regN_Ft_aux_mul_term hP hQ l s l₁ l₂

/-- The dot product of two vectors of `PresFamN` presentations is `PresFamN`. -/
theorem regN_Ft_aux_dot {n : ℕ∞} {I : Set ℝ} {U V : Fin 2 → Analysis.Pres}
    (hU : ∀ m, PresFamN n I (U m))
    (hV : ∀ m, PresFamN n I (V m)) : PresFamN n I (Analysis.Pres.dot U V) :=
  regN_Ft_aux_add (regN_Ft_aux_mul (hU 0) (hV 0)) (regN_Ft_aux_mul (hU 1) (hV 1))

/-- Under `RegDataN` the phase `X(t, x)` is a `C^n` family. -/
theorem regN_Ft_aux_X {n : ℕ∞} {p : LayerParams} {B : Background} {D : KinData p.M} {τ : ℝ}
    (hn : RegDataN n p B D τ) : SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ D.X t x) :=
  smoothFamN_polyEval (Icc B.tIn τ) D.Xt hn.Xt

/-- Under `RegDataN` the background quantities that the passed on error reads are `C^n` in time:
`∇(PMTh M - PMTh 1)`, `PMU M - PMU 1`, `∇PMOm M` and the gradient `G` at the origin. -/
theorem regN_Ft_aux_bgScalars {n : ℕ∞} {p : LayerParams} {B : Background} {D : KinData p.M} {τ : ℝ}
    (hn : RegDataN n p B D τ) (i : Fin 2) :
    SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ pd i (B.PMTh p.M t) x - pd i (B.PMTh 1 t) x) ∧
    SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMU p.M t x i - B.PMU 1 t x i) ∧
    SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ pd i (B.PMOm p.M t) x) ∧
    ContDiffOn ℝ n (fun t ↦ B.G t i) (Icc B.tIn τ) := by
  have hM := reg_solOp_size_aux_M p
  have hTM : SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMTh p.M t x) :=
    smoothFamN_taylorTrunc (Icc B.tIn τ) p.M (fun t ↦ B.Th t) (fun a b hab ↦ hn.jTh a b hab)
  have hT1 : SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMTh 1 t x) :=
    smoothFamN_taylorTrunc (Icc B.tIn τ) 1 (fun t ↦ B.Th t) (fun a b hab ↦
      hn.jTh a b (hab.trans hM))
  have hUM : SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMU p.M t x i) :=
    regN_Ft_aux_congr isOpen_univ
      (smoothFamN_taylorTrunc (Icc B.tIn τ) p.M (fun t y ↦ B.U t y i)
        (fun a b hab ↦ hn.jU i a b hab))
      (fun t _ x _ ↦ (PMU_apply_eq_taylorTrunc B p.M t x i).symm)
  have hU1 : SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMU 1 t x i) :=
    regN_Ft_aux_congr isOpen_univ
      (smoothFamN_taylorTrunc (Icc B.tIn τ) 1 (fun t y ↦ B.U t y i) (fun a b hab ↦
        hn.jU i a b (hab.trans hM)))
      (fun t _ x _ ↦ (PMU_apply_eq_taylorTrunc B 1 t x i).symm)
  have hOm : SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ B.PMOm p.M t x) :=
    smoothFamN_taylorTrunc (Icc B.tIn τ) p.M (fun t ↦ B.Om t) (fun a b hab ↦ hn.jOm a b hab)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact smoothFamN_sub isOpen_univ (smoothFamN_localOp_aux_pd isOpen_univ hTM i)
      (smoothFamN_localOp_aux_pd isOpen_univ hT1 i)
  · exact smoothFamN_sub isOpen_univ hUM hU1
  · exact smoothFamN_localOp_aux_pd isOpen_univ hOm i
  · have hG : (fun t ↦ B.G t i) = fun t ↦
        B.jTh (if i = 0 then 1 else 0) (if i = 0 then 0 else 1) t := by
      funext t
      obtain ⟨g0, g1⟩ := reg_bgScalars_fam_aux_G B t
      fin_cases i
      · simpa using g0
      · simpa using g1
    rw [hG]
    exact hn.jTh _ _ (by split_ifs <;> simp [hM])

/-- The gradient presentation `presGrad X N i` of a `PresFamN` presentation is `PresFamN` when the
phase is a `C^n` family. -/
theorem regN_Ft_aux_presGrad {n : ℕ∞} {I : Set ℝ} {X : ℝ → R2 → ℝ} (hX : SmoothFamN n I univ X)
    (N : ℝ) (i : Fin 2)
    {P : Analysis.Pres} (hP : PresFamN n I P) : PresFamN n I (presGrad X N i P) := fun l s ↦ by
  have hg0 : SmoothFamN n I univ (fun t x ↦ pd i (P.g l 0 t) x) :=
    smoothFamN_localOp_aux_pd isOpen_univ (hP l 0) i
  have hg1 : SmoothFamN n I univ (fun t x ↦ pd i (P.g l 1 t) x) :=
    smoothFamN_localOp_aux_pd isOpen_univ (hP l 1) i
  have hφ : SmoothFamN n I univ (fun t x ↦ N * l * pd i (X t) x) :=
    smoothFamN_mul isOpen_univ (smoothFamN_const univ (c := fun _ : ℝ ↦ N * l) contDiffOn_const)
      (smoothFamN_localOp_aux_pd isOpen_univ hX i)
  by_cases hs : s = 0
  · subst hs
    exact regN_Ft_aux_congr isOpen_univ
      (smoothFamN_sub isOpen_univ hg0 (smoothFamN_mul isOpen_univ (hP l 1) hφ))
        (fun t _ x _ ↦ by simp [presGrad])
  · have hs1 : s = 1 := by fin_cases s <;> simp_all
    subst hs1
    exact regN_Ft_aux_congr isOpen_univ
      (smoothFamN_add isOpen_univ hg1 (smoothFamN_mul isOpen_univ (hP l 0) hφ))
        (fun t _ x _ ↦ by simp [presGrad])

/-- The linear part of a polynomial is a smooth function of the polynomial. -/
theorem regN_Ft_aux_linVec (M : ℕ) :
    ContDiff ℝ ∞ (fun G : Analysis.Poly M ↦ Analysis.Poly.linVec G) := by
  have hcoeff : ∀ a b : ℕ, ContDiff ℝ ∞ (fun G : Analysis.Poly M ↦ G.coeff a b) := by
    intro a b
    unfold Analysis.Poly.coeff
    split_ifs with hab
    · exact contDiff_apply ℝ (fun _ ↦ ℝ) _
    · exact contDiff_const
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [Analysis.Poly.linVec] using hcoeff 1 0
  · simpa [Analysis.Poly.linVec] using hcoeff 0 1

/-- Rotation by a right angle is smooth. -/
theorem regN_Ft_aux_perp : ContDiff ℝ ∞ (fun v : R2 ↦ perp v) := by
  have hp0 : ContDiff ℝ ∞ (fun v : R2 ↦ v 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ∞ (fun v : R2 ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  change ContDiff ℝ ∞ fun v : R2 ↦ (-(v 1)) • e 0 + (v 0) • e 1
  exact ((hp1.neg).smul contDiff_const).add (hp0.smul contDiff_const)

/-- The coefficient `(l ξ)^⊥_m / |l ξ|^2` of the frozen plane-wave velocity is `C^n` in time. -/
private theorem regN_Ft_aux_uFr_coef {n : ℕ∞} {Pr : Profiles} {p : LayerParams} {κ : ℝ}
    {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (hn : RegDataN n p B D τ) (N : ℝ)
    (m : Fin 2) (l : ℕ) :
    ContDiffOn ℝ n (fun t ↦ perp ((l : ℝ) • D.xi N t) m / ‖(l : ℝ) • D.xi N t‖ ^ 2)
      (Icc B.tIn τ) := by
  obtain ⟨-, -, hzero, hlow⟩ := reg_uFrPres_pkg_aux_coef_cont h N m l
  by_cases h0 : (l : ℝ) * N = 0
  · have : (fun t ↦ perp ((l : ℝ) • D.xi N t) m / ‖(l : ℝ) • D.xi N t‖ ^ 2) = fun _ ↦
        0 := funext (hzero h0)
    rw [this]; exact contDiffOn_const
  · have hξ : ContDiffOn ℝ n (fun t ↦ D.xi N t) (Icc B.tIn τ) := by
      change ContDiffOn ℝ n (fun t ↦ N • Analysis.Poly.linVec (D.Xt t)) (Icc B.tIn τ)
      exact (((regN_Ft_aux_linVec p.M).of_le (by exact_mod_cast le_top)).comp_contDiffOn
          hn.Xt).const_smul N
    have hv : ContDiffOn ℝ n (fun t ↦ (l : ℝ) • D.xi N t) (Icc B.tIn τ) := hξ.const_smul (l : ℝ)
    refine ContDiffOn.div ?_ (hv.norm_sq (𝕜 := ℝ)) fun t ht ↦ ?_
    · exact (EuclideanSpace.proj m : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        ((regN_Ft_aux_perp.of_le (by exact_mod_cast le_top)).comp_contDiffOn hv)
    · have hpos : 0 < |(l : ℝ) * N| * c := mul_pos (abs_pos.2 h0) h.c_pos
      exact pow_ne_zero 2 (ne_of_gt (hpos.trans_le (hlow h0 t ht)))

/-- The frozen plane-wave velocity presentation of a `PresFamN` presentation is `PresFamN`. -/
theorem regN_Ft_aux_uFrPres {n : ℕ∞} {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (hn : RegDataN n p B D τ) (N : ℝ)
    {P : Analysis.Pres}
    (hP : PresFamN n (Icc B.tIn τ) P) (m : Fin 2) :
      PresFamN n (Icc B.tIn τ) (uFrPres (D.xi N) P m) := fun l s ↦ by
  have hc := regN_Ft_aux_uFr_coef h hn N m l
  have hfam : SmoothFamN n (Icc B.tIn τ) univ (fun t x ↦ ∑ q : Fin 2,
      requad q (P.g l q t x * (perp ((l : ℝ) • D.xi N t) m / ‖(l : ℝ) • D.xi N t‖ ^ 2)) 0 s) :=
    smoothFamN_sum isOpen_univ Finset.univ _ fun q _ ↦
      regN_Ft_aux_requad isOpen_univ
        (smoothFamN_mul isOpen_univ (hP l q) (smoothFamN_const univ hc))
        (regN_Ft_aux_zero n _ univ) q s
  refine regN_Ft_aux_congr isOpen_univ hfam fun t _ x _ ↦ ?_
  change _ = ∑ q : Fin 2, requad q (P.g l q t x * perp ((l : ℝ) • D.xi N t) m /
      ‖(l : ℝ) • D.xi N t‖ ^ 2) 0 s
  simp only [mul_div_assoc]

/-- A complex-valued function whose real and imaginary parts are `C^n` families is differentiable at
each point of the open set. -/
private theorem regN_Ft_aux_diffAt {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S)
    {A : α → R2 → ℂ} (hre : SmoothFamN n Q S (fun p x ↦ (A p x).re))
    (him : SmoothFamN n Q S (fun p x ↦ (A p x).im))
    {p : α} (hp : p ∈ Q) {x : R2} (hx : x ∈ S) : DifferentiableAt ℝ (A p) x := by
  have h1 : DifferentiableAt ℝ (fun y ↦ (A p y).re) x :=
    ((hre.smooth p hp).differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
  have h2 : DifferentiableAt ℝ (fun y ↦ (A p y).im) x :=
    ((him.smooth p hp).differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
  have h3 : DifferentiableAt ℝ (fun y ↦ ((A p y).re, (A p y).im)) x := h1.prodMk h2
  have h4 : (fun y ↦ ((A p y).re, (A p y).im)) =
      (Complex.equivRealProdCLM : ℂ → ℝ × ℝ) ∘ (A p) := by
    rfl
  rw [h4] at h3
  exact Complex.equivRealProdCLM.comp_differentiableAt_iff.1 h3

/-- The complex partial derivative `pdC i` keeps `C^n` families, in real and imaginary parts. -/
theorem regN_Ft_aux_pdC {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S)
    {A : α → R2 → ℂ} (hA : SmoothFamN n Q S (fun p x ↦ (A p x).re) ∧
      SmoothFamN n Q S (fun p x ↦ (A p x).im))
    (i : Fin 2) :
    SmoothFamN n Q S (fun p x ↦ (pdC i (A p) x).re) ∧
    SmoothFamN n Q S (fun p x ↦ (pdC i (A p) x).im) := by
  constructor
  · refine regN_Ft_aux_congr hS (smoothFamN_localOp_aux_pd hS hA.1 i) fun p hp x hx ↦ ?_
    exact (reg_uMpres_pkg_aux_pdC_parts (A p) (regN_Ft_aux_diffAt hS hA.1 hA.2 hp hx) i).1.symm
  · refine regN_Ft_aux_congr hS (smoothFamN_localOp_aux_pd hS hA.2 i) fun p hp x hx ↦ ?_
    exact (reg_uMpres_pkg_aux_pdC_parts (A p) (regN_Ft_aux_diffAt hS hA.1 hA.2 hp hx) i).2.symm

/-- The sum of two complex `C^n` families is a complex `C^n` family. -/
theorem regN_Ft_aux_cadd {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S)
    {A B : α → R2 → ℂ} (hA : SmoothFamN n Q S (fun p x ↦ (A p x).re) ∧
      SmoothFamN n Q S (fun p x ↦ (A p x).im))
    (hB : SmoothFamN n Q S (fun p x ↦ (B p x).re) ∧ SmoothFamN n Q S (fun p x ↦ (B p x).im)) :
    SmoothFamN n Q S (fun p x ↦ (A p x + B p x).re) ∧
    SmoothFamN n Q S (fun p x ↦ (A p x + B p x).im) :=
  ⟨regN_Ft_aux_congr hS (smoothFamN_add hS hA.1 hB.1) (fun _ _ _ _ ↦ by simp),
    regN_Ft_aux_congr hS (smoothFamN_add hS hA.2 hB.2) (fun _ _ _ _ ↦ by simp)⟩

/-- The product of two complex `C^n` families is a complex `C^n` family. -/
theorem regN_Ft_aux_cmulC {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S)
    {A B : α → R2 → ℂ} (hA : SmoothFamN n Q S (fun p x ↦ (A p x).re) ∧
      SmoothFamN n Q S (fun p x ↦ (A p x).im))
    (hB : SmoothFamN n Q S (fun p x ↦ (B p x).re) ∧ SmoothFamN n Q S (fun p x ↦ (B p x).im)) :
    SmoothFamN n Q S (fun p x ↦ (A p x * B p x).re) ∧
    SmoothFamN n Q S (fun p x ↦ (A p x * B p x).im) :=
  ⟨regN_Ft_aux_congr hS (smoothFamN_sub hS (smoothFamN_mul hS hA.1 hB.1)
    (smoothFamN_mul hS hA.2 hB.2))
      (fun _ _ _ _ ↦ by simp [Complex.mul_re]),
    regN_Ft_aux_congr hS (smoothFamN_add hS (smoothFamN_mul hS hA.1 hB.2)
      (smoothFamN_mul hS hA.2 hB.1))
      (fun _ _ _ _ ↦ by simp [Complex.mul_im])⟩

/-- A complex constant is a complex `C^n` family. -/
theorem regN_Ft_aux_cconst {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] (n : ℕ∞) (Q : Set α)
    (S : Set R2) (c : ℂ) :
    SmoothFamN n Q S (fun (_ : α) (_ : R2) ↦ c.re) ∧
    SmoothFamN n Q S (fun (_ : α) (_ : R2) ↦ c.im) :=
  ⟨smoothFamN_const S (c := fun _ ↦ c.re) contDiffOn_const,
    smoothFamN_const S (c := fun _ ↦ c.im) contDiffOn_const⟩

/-- A real `C^n` family seen as complex-valued is a complex `C^n` family. -/
theorem regN_Ft_aux_cofReal {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {n : ℕ∞}
    {Q : Set α} {S : Set R2} {r : α → R2 → ℝ} (hr : SmoothFamN n Q S r) :
    SmoothFamN n Q S (fun p x ↦ ((r p x : ℝ) : ℂ).re) ∧
    SmoothFamN n Q S (fun p x ↦ ((r p x : ℝ) : ℂ).im) := by
  refine ⟨?_, ?_⟩
  · simpa using hr
  · simpa using (smoothFamN_const S (c := fun _ ↦ (0 : ℝ)) contDiffOn_const : SmoothFamN n Q S _)

/-- Dividing a complex `C^n` family by a real `C^n` family that does not vanish gives a complex
`C^n` family. -/
theorem regN_Ft_aux_cdiv {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S)
    {A : α → R2 → ℂ} (hA : SmoothFamN n Q S (fun p x ↦ (A p x).re) ∧
      SmoothFamN n Q S (fun p x ↦ (A p x).im))
    {r : α → R2 → ℝ} (hr : SmoothFamN n Q S r) (hr0 : ∀ p ∈ Q, ∀ x ∈ S, r p x ≠ 0) :
    SmoothFamN n Q S (fun p x ↦ (A p x / ((r p x : ℝ) : ℂ)).re) ∧
      SmoothFamN n Q S (fun p x ↦ (A p x / ((r p x : ℝ) : ℂ)).im) :=
  ⟨regN_Ft_aux_congr hS (smoothFamN_div hS hA.1 hr hr0) (fun _ _ _ _ ↦
    (Complex.div_ofReal_re _ _).symm),
    regN_Ft_aux_congr hS (smoothFamN_div hS hA.2 hr hr0) (fun _ _ _ _ ↦
      (Complex.div_ofReal_im _ _).symm)⟩

/-- The operator `parT N φ`, `T a = Δa + 2iN ∇φ · ∇a + iN a Δφ`, keeps complex `C^n` families. -/
theorem regN_Ft_aux_parT {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {n : ℕ∞} {Q : Set α}
    {S : Set R2} (hS : IsOpen S)
    {A : α → R2 → ℂ} (hA : SmoothFamN n Q S (fun p x ↦ (A p x).re) ∧
      SmoothFamN n Q S (fun p x ↦ (A p x).im))
    {φ : α → R2 → ℝ} (hφ : SmoothFamN n Q S φ) (N : ℝ) :
    SmoothFamN n Q S (fun p x ↦ (parT N (φ p) (A p) x).re) ∧
    SmoothFamN n Q S (fun p x ↦ (parT N (φ p) (A p) x).im) := by
  have h0 := regN_Ft_aux_pdC hS hA 0
  have h1 := regN_Ft_aux_pdC hS hA 1
  have h00 := regN_Ft_aux_pdC hS h0 0
  have h11 := regN_Ft_aux_pdC hS h1 1
  have hφ0 : SmoothFamN n Q S (fun p x ↦ pd 0 (φ p) x) := smoothFamN_localOp_aux_pd hS hφ 0
  have hφ1 : SmoothFamN n Q S (fun p x ↦ pd 1 (φ p) x) := smoothFamN_localOp_aux_pd hS hφ 1
  have hφ00 : SmoothFamN n Q S (fun p x ↦ pd 0 (pd 0 (φ p)) x) := smoothFamN_localOp_aux_pd hS hφ0 0
  have hφ11 : SmoothFamN n Q S (fun p x ↦ pd 1 (pd 1 (φ p)) x) := smoothFamN_localOp_aux_pd hS hφ1 1
  have hlap : SmoothFamN n Q S (fun p x ↦ lap (φ p) x) := smoothFamN_add hS hφ00 hφ11
  have hT := regN_Ft_aux_cadd hS
    (regN_Ft_aux_cadd hS (regN_Ft_aux_cadd hS h00 h11)
      (regN_Ft_aux_cmulC hS (regN_Ft_aux_cconst n Q S (2 * Complex.I * N))
        (regN_Ft_aux_cadd hS
          (regN_Ft_aux_cmulC hS (regN_Ft_aux_cofReal hφ0) h0)
          (regN_Ft_aux_cmulC hS (regN_Ft_aux_cofReal hφ1) h1))))
    (regN_Ft_aux_cmulC hS
      (regN_Ft_aux_cmulC hS (regN_Ft_aux_cconst n Q S (Complex.I * N)) hA)
      (regN_Ft_aux_cofReal hlap))
  exact ⟨regN_Ft_aux_congr hS hT.1 (fun _ _ _ _ ↦ rfl),
      regN_Ft_aux_congr hS hT.2 (fun _ _ _ _ ↦ rfl)⟩

end Evolution
end BoussinesqBlowup

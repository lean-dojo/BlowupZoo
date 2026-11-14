/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Levels
import AffineCore.Cascade.Framework.Classes
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Regularity and truncation of the statement sources

Two facts that Lemma 5.5 uses about the statement's level operators. First, the class `Good` of
functions on `P3` that are smooth on the slab, `2π` periodic in `s` and zero before planting is
closed under every operator of the recursion, so all sources, corrections and forcings of a family
of `Good` levels are `Good` (`Good.Stheta`, `Good.Stomega`, `Good.fTheta`, `Good.fOmega`), and the
truncated level family of a level setting is `Good` (`niceFamily_trunc`). Second, truncating a
family at `K` does not change any source of a level below `K` (`Stheta_truncLv` and the others).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.GoodFunctions

open AffineCore.Cascade
open AffineCore.CascadeClasses

/-- The statement coefficients of the layer, `kap`, `kinv`, `cp`, `Gt`, `e1t`, `Cm`, `c1` and `c2`,
are smooth on the time domain. -/
@[expose] def CoeffsOK (D : CascadeClasses.Frame) (L : LayerCoeffs) : Prop :=
  ContDiffOn ℝ ∞ L.kap D.cdom ∧ ContDiffOn ℝ ∞ L.kinv D.cdom ∧
  (∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom ∧ ContDiffOn ℝ ∞ (L.Gt k) D.cdom ∧
    ContDiffOn ℝ ∞ (L.e1t k) D.cdom ∧ ∀ l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom) ∧
  ContDiffOn ℝ ∞ L.c1 D.cdom ∧ ContDiffOn ℝ ∞ L.c2 D.cdom

/-- The level setting gives smooth coefficients. -/
theorem coeffsOK_of_setting {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    CoeffsOK D L := by
  obtain ⟨hd, -⟩ := h
  exact ⟨hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1⟩

/-- Truncation at `K` keeps the temperatures of the levels below `K`. -/
theorem lvV_truncLv_of_lt {Y : ℕ → LevelPair} {K j : ℕ} (h : j < K) :
    lvV (truncLv Y K) j = lvV Y j := by simp [lvV, truncLv, h]

/-- Truncation at `K` keeps the vorticities of the levels below `K`. -/
theorem lvW_truncLv_of_lt {Y : ℕ → LevelPair} {K j : ℕ} (h : j < K) :
    lvW (truncLv Y K) j = lvW Y j := by simp [lvW, truncLv, h]

/-- Truncation at `K` sets the temperatures of the levels from `K` on to zero. -/
theorem lvV_truncLv_of_ge {Y : ℕ → LevelPair} {K j : ℕ} (h : K ≤ j) :
    lvV (truncLv Y K) j = fun _ ↦ 0 := by simp [lvV, truncLv, not_lt.2 h]

/-- Truncation at `K` sets the vorticities of the levels from `K` on to zero. -/
theorem lvW_truncLv_of_ge {Y : ℕ → LevelPair} {K j : ℕ} (h : K ≤ j) :
    lvW (truncLv Y K) j = fun _ ↦ 0 := by simp [lvW, truncLv, not_lt.2 h]

/-- The stream function of zero is zero. -/
private theorem Psi_zero (L : LayerCoeffs) : Psi L (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext y
  simp [Psi, CascadeClasses.sAnti]

/-- Truncation at `K` keeps the stream functions of the levels below `K`. -/
theorem PsiLv_truncLv_of_lt (L : LayerCoeffs) {Y : ℕ → LevelPair} {K j : ℕ} (h : j < K) :
    PsiLv L (truncLv Y K) j = PsiLv L Y j := by
  simp [PsiLv, lvW_truncLv_of_lt h]

/-- Truncation at `K` sets the stream functions of the levels from `K` on to zero. -/
theorem PsiLv_truncLv_of_ge (L : LayerCoeffs) {Y : ℕ → LevelPair} {K j : ℕ} (h : K ≤ j) :
    PsiLv L (truncLv Y K) j = fun _ ↦ 0 := by
  simp [PsiLv, lvW_truncLv_of_ge h, Psi_zero]

/-- Smooth on the slab, `2π` periodic in `s` and zero up to the planting time. -/
structure Good (D : CascadeClasses.Frame) (φ : CascadeClasses.P3 → ℝ) : Prop where
  /-- Smooth on the slab. -/
  smooth : ContDiffOn ℝ ∞ φ D.slab
  /-- `2π` periodic in `s`. -/
  periodic : CascadeClasses.SPeriodic φ
  /-- Zero up to the planting time. -/
  early : ∀ x : CascadeClasses.P3, x.1 ≤ D.tin → φ x = 0

/-- A function that vanishes up to `tin` has derivatives that vanish up to `tin`. -/
theorem dd_early {tin : ℝ} {φ : CascadeClasses.P3 → ℝ}
    (h : ∀ x : CascadeClasses.P3, x.1 ≤ tin → φ x = 0)
    (v : CascadeClasses.P3) : ∀ x : CascadeClasses.P3, x.1 ≤ tin → CascadeClasses.dd v φ x = 0
        := by
  intro x hx
  unfold CascadeClasses.dd
  by_cases hd : DifferentiableAt ℝ φ x
  · rw [fderiv_eq_zero_of_early hx hd h]; rfl
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

namespace Good

/-- Zero is `Good`. -/
theorem zero (D : CascadeClasses.Frame) : Good D (fun _ ↦ 0) :=
  ⟨contDiffOn_const, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `Good` is closed under sums. -/
theorem add {D : CascadeClasses.Frame} {φ ψ : CascadeClasses.P3 → ℝ} (hφ : Good D φ)
    (hψ : Good D ψ) :
    Good D (fun x ↦ φ x + ψ x) :=
  ⟨hφ.smooth.add hψ.smooth, hφ.periodic.add hψ.periodic,
    fun x hx ↦ by rw [hφ.early x hx, hψ.early x hx, add_zero]⟩

/-- `Good` is closed under negation. -/
theorem neg {D : CascadeClasses.Frame} {φ : CascadeClasses.P3 → ℝ} (hφ : Good D φ) :
    Good D (fun x ↦ -φ x) :=
  ⟨hφ.smooth.neg, fun x ↦ by simp [hφ.periodic x], fun x hx ↦ by rw [hφ.early x hx, neg_zero]⟩

/-- `Good` is closed under differences. -/
theorem sub {D : CascadeClasses.Frame} {φ ψ : CascadeClasses.P3 → ℝ} (hφ : Good D φ)
    (hψ : Good D ψ) :
    Good D (fun x ↦ φ x - ψ x) :=
  ⟨hφ.smooth.sub hψ.smooth, fun x ↦ by simp [hφ.periodic x, hψ.periodic x],
    fun x hx ↦ by rw [hφ.early x hx, hψ.early x hx, sub_zero]⟩

/-- `Good` is closed under products. -/
theorem mul {D : CascadeClasses.Frame} {φ ψ : CascadeClasses.P3 → ℝ} (hφ : Good D φ)
    (hψ : Good D ψ) :
    Good D (fun x ↦ φ x * ψ x) :=
  ⟨hφ.smooth.mul hψ.smooth, fun x ↦ by simp [hφ.periodic x, hψ.periodic x],
    fun x hx ↦ by rw [hφ.early x hx, zero_mul]⟩

/-- `Good` is closed under constant multiples. -/
theorem const_mul {D : CascadeClasses.Frame} {φ : CascadeClasses.P3 → ℝ} (hφ : Good D φ) (c : ℝ) :
    Good D (fun x ↦ c * φ x) :=
  ⟨contDiffOn_const.mul hφ.smooth, fun x ↦ by simp [hφ.periodic x],
    fun x hx ↦ by rw [hφ.early x hx, mul_zero]⟩

/-- `Good` is closed under multiplication by a smooth coefficient of time, on the left. -/
theorem tcoef_mul {D : CascadeClasses.Frame} {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c D.cdom)
    {φ : CascadeClasses.P3 → ℝ} (hφ : Good D φ) : Good D (fun x ↦ c x.1 * φ x) :=
  ⟨(contDiffOn_tlift (D := D) hc).mul hφ.smooth,
    fun x ↦ by
      show c (x + sPer).1 * φ (x + sPer) = c x.1 * φ x
      rw [hφ.periodic x]; simp [CascadeClasses.sPer],
    fun x hx ↦ by rw [hφ.early x hx, mul_zero]⟩

/-- `Good` is closed under multiplication by a smooth coefficient of time, on the right. -/
theorem mul_tcoef {D : CascadeClasses.Frame} {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c D.cdom)
    {φ : CascadeClasses.P3 → ℝ} (hφ : Good D φ) : Good D (fun x ↦ φ x * c x.1) :=
  ⟨hφ.smooth.mul (contDiffOn_tlift (D := D) hc),
    fun x ↦ by
      show φ (x + sPer) * c (x + sPer).1 = φ x * c x.1
      rw [hφ.periodic x]; simp [CascadeClasses.sPer],
    fun x hx ↦ by rw [hφ.early x hx, zero_mul]⟩

/-- `Good` is closed under finite sums. -/
theorem fsum {D : CascadeClasses.Frame} {ι : Type*} (s : Finset ι) {φ : ι → CascadeClasses.P3 → ℝ}
    (h : ∀ i ∈ s, Good D (φ i)) : Good D (fun x ↦ ∑ i ∈ s, φ i x) :=
  ⟨ContDiffOn.sum (fun i hi ↦ (h i hi).smooth),
    fun x ↦ Finset.sum_congr rfl (fun i hi ↦ (h i hi).periodic x),
    fun x hx ↦ Finset.sum_eq_zero (fun i hi ↦ (h i hi).early x hx)⟩

/-- `Good` is closed under directional derivatives. -/
theorem dd {D : CascadeClasses.Frame} {φ : CascadeClasses.P3 → ℝ}
    (hφ : Good D φ) (v : CascadeClasses.P3) :
    Good D (CascadeClasses.dd v φ) :=
  ⟨contDiffOn_dd D.isOpen_slab hφ.smooth v, dd_periodic hφ.periodic v, dd_early hφ.early v⟩

/-- `Good` is closed under the `s` antiderivative. -/
theorem sAnti {D : CascadeClasses.Frame} {φ : CascadeClasses.P3 → ℝ} (hφ : Good D φ) :
    Good D (CascadeClasses.sAnti φ) :=
  ⟨contDiffOn_sAnti D.isOpen_slab D.sCyl_slab hφ.smooth, sAnti_periodic hφ.periodic,
    fun x hx ↦ sAnti_eq_zero_of (fun σ ↦ hφ.early _ (by simpa using hx))⟩

/-- `Good` is closed under the `s` mean. -/
theorem smean {D : CascadeClasses.Frame} {φ : CascadeClasses.P3 → ℝ} (hφ : Good D φ) :
    Good D (CascadeClasses.smean φ) :=
  ⟨contDiffOn_smean D.isOpen_slab D.sCyl_slab hφ.smooth, (smean_sIndep φ).periodic,
    fun x hx ↦ smean_eq_zero_of (fun σ ↦ hφ.early _ (by simpa using hx))⟩

/-- `Good` is closed under the zero mean projection `Pne`. -/
theorem Pne {D : CascadeClasses.Frame} {φ : CascadeClasses.P3 → ℝ} (hφ : Good D φ) :
    Good D (CascadeClasses.Pne φ) :=
  hφ.sub hφ.smean

/-- `Good` is closed under the derivative along `p⊥`. -/
theorem dperp {D : CascadeClasses.Frame} {φ : CascadeClasses.P3 → ℝ}
    (hφ : Good D φ) (p : BoussinesqBlowup.R2) :
    Good D (CascadeClasses.dperp p φ) :=
  hφ.dd _

/-- `Good` is closed under the Jacobian `Js`. -/
theorem Js {D : CascadeClasses.Frame} {Ψ Φ : CascadeClasses.P3 → ℝ} (hΨ : Good D Ψ) (hΦ : Good D Φ)
    (p : BoussinesqBlowup.R2) : Good D (CascadeClasses.Js p Ψ Φ) :=
  ((hΨ.dd _).mul (hΦ.dperp p)).sub ((hΦ.dd _).mul (hΨ.dperp p))

/-- `Good` is closed under the bracket `brA`. -/
theorem brA {D : CascadeClasses.Frame} {Ψ Φ : CascadeClasses.P3 → ℝ} (hΨ : Good D Ψ)
    (hΦ : Good D Φ) :
    Good D (CascadeClasses.brA Ψ Φ) :=
  ((hΨ.dd _).mul (hΦ.dd _)).neg.add ((hΨ.dd _).mul (hΦ.dd _))

/-- `Good` is closed under `D1 cp` for smooth `cp`. -/
theorem D1 {D : CascadeClasses.Frame} {cp : Fin 2 → ℝ → ℝ} (hcp : ∀ k, ContDiffOn ℝ ∞ (cp k) D.cdom)
    {Ψ : CascadeClasses.P3 → ℝ} (hΨ : Good D Ψ) : Good D (CascadeClasses.D1 cp Ψ) :=
  ((tcoef_mul (hcp 0) ((hΨ.dd _).dd _)).add (tcoef_mul (hcp 1) ((hΨ.dd _).dd _))).const_mul 2

/-- `Good` is closed under `DeltaM Cm` for smooth `Cm`. -/
theorem DeltaM {D : CascadeClasses.Frame} {Cm : Fin 2 → Fin 2 → ℝ → ℝ}
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (Cm k l) D.cdom) {Ψ : CascadeClasses.P3 → ℝ} (hΨ : Good D Ψ) :
    Good D (CascadeClasses.DeltaM Cm Ψ) :=
  fsum _ (fun k _ ↦ fsum _ (fun l _ ↦ tcoef_mul (hCm k l) ((hΨ.dd _).dd _)))

end Good

/-- The level zero shape `P(t) F(s) f(a / ℓ)` is `Good` when `P` is smooth and zero up to planting,
`F` is smooth and `2π` periodic and `f` is smooth. -/
private theorem good_prod {D : CascadeClasses.Frame} {P F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    (hP : ContDiffOn ℝ ∞ P D.cdom) (hP0 : ∀ t : ℝ, t ≤ D.tin → P t = 0) (hF : ContDiff ℝ ∞ F)
    (hFp : Function.Periodic F (2 * π)) (hf : ContDiff ℝ ∞ f) :
    Good D (fun z : CascadeClasses.P3 ↦ P z.1 * F z.2.1 * gLift D.ell f z) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z : CascadeClasses.P3 ↦ P z.1) D.slab :=
      contDiffOn_tlift (D := D) hP
    have h2 : ContDiffOn ℝ ∞ (fun z : CascadeClasses.P3 ↦ F z.2.1) D.slab :=
      (hF.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
    have h3 : ContDiffOn ℝ ∞ (fun z : CascadeClasses.P3 ↦ gLift D.ell f z) D.slab :=
      ((hf.comp (contDiff_const_smul D.ell⁻¹)).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    exact (h1.mul h2).mul h3
  · intro x
    simp only [CascadeClasses.sPer, gLift, Prod.fst_add, Prod.snd_add, add_zero]
    rw [hFp]
  · intro x hx
    simp [hP0 x.1 hx]

/-- In a level setting, every level of the family truncated at `J + 1` is `Good`. -/
theorem niceFamily_trunc {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    ∀ j : ℕ, Good D (lvV (truncLv Y (J + 1)) j) ∧ Good D (lvW (truncLv Y (J + 1)) j) := by
  obtain ⟨hd, hlev, hreg⟩ := h
  have hPΘ := hd.2.2.2.2.2.2.2.2.2.2.2.1
  have hPΩ := hd.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvan := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFp := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro j
  by_cases hj : j < J + 1
  · rw [lvV_truncLv_of_lt hj, lvW_truncLv_of_lt hj]
    obtain ⟨hsV, hsW, hpV, hpW⟩ := hreg j (by omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · refine ⟨?_, ?_⟩
      · rw [hlev.1]; exact good_prod hPΘ (fun t ht ↦ (hvan t ht).1) hF hFp hf
      · rw [hlev.2.1]; exact good_prod hPΩ (fun t ht ↦ (hvan t ht).2) hF hFp hf
    · have hsol := hlev.2.2 j hj1 (by omega)
      have hV0 : ∀ x : CascadeClasses.P3, x.1 ≤ D.tin → lvV Y j x = 0 := fun x hx ↦ by
        have := congrArg (fun v ↦ v 0) (hsol.planted x hx)
        simpa [yPair, BoussinesqBlowup.e] using this
      have hW0 : ∀ x : CascadeClasses.P3, x.1 ≤ D.tin → lvW Y j x = 0 := fun x hx ↦ by
        have := congrArg (fun v ↦ v 1) (hsol.planted x hx)
        simpa [yPair, BoussinesqBlowup.e] using this
      exact ⟨⟨hsV, hpV, hV0⟩,
        ⟨hsW, hpW, hW0⟩⟩
  · rw [lvV_truncLv_of_ge (not_lt.1 hj), lvW_truncLv_of_ge (not_lt.1 hj)]
    exact ⟨Good.zero D, Good.zero D⟩

/-- The stream function of a `Good` function is `Good`, for smooth coefficients. -/
theorem Good.Psi {D : CascadeClasses.Frame} {L : LayerCoeffs} (hL : CoeffsOK D L)
    {X : CascadeClasses.P3 → ℝ} (hX : Good D X) : Good D (Psi L X) :=
  (Good.tcoef_mul hL.2.1 hX.sAnti).const_mul (L.N * L.sigma)⁻¹

/-- The stream functions of a `Good` family are `Good`. -/
theorem Good.PsiLv {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (i : ℕ) : Good D (PsiLv L Y i) :=
  Good.Psi hL (hY i).2

/-- The flat corrections `Zflat` of a `Good` family are `Good`. -/
theorem Good.Zflat {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) : ∀ q : ℕ, Good D (Zflat L Y q)
  | 0 => Good.zero D
  | 1 => (Good.D1 (fun k ↦ (hL.2.2.1 k).1) (Good.PsiLv hL hY 0)).const_mul L.N
  | q + 2 => ((Good.D1 (fun k ↦ (hL.2.2.1 k).1) (Good.PsiLv hL hY (q + 1))).const_mul L.N).add
      (Good.DeltaM (fun k l ↦ (hL.2.2.1 k).2.2.2 l) (Good.PsiLv hL hY q))

/-- The corrections `Zq` of a `Good` family are `Good`. -/
theorem Good.Zq {D : CascadeClasses.Frame} {L : LayerCoeffs} (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (q : ℕ) : Good D (Zq L Y q) := by
  have h1 : Good D (fun x : CascadeClasses.P3 ↦ L.N ^ 2 * L.kap x.1
      * CascadeClasses.dd Ltr.s.vec
        (CascadeClasses.dd Ltr.s.vec (AffineCore.Cascade.PsiLv L Y q)) x) := by
    have := (Good.tcoef_mul hL.1 (((Good.PsiLv hL hY q).dd Ltr.s.vec).dd Ltr.s.vec)).const_mul
      (L.N ^ 2)
    refine ⟨this.smooth.congr (fun x _ ↦ by ring), fun x ↦ ?_, fun x hx ↦ ?_⟩
    · have := this.periodic x; linear_combination this
    · have := this.early x hx; linear_combination this
  exact h1.add (Good.Zflat hL hY q)

/-- The term `termT1` of a `Good` family is `Good`. -/
theorem Good.termT1 {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (termT1 L Y n) :=
  (((Good.PsiLv hL hY (n - 1)).dd (Ltr.a 1).vec).neg.mul_tcoef (hL.2.2.1 0).2.1).add
    (((Good.PsiLv hL hY (n - 1)).dd (Ltr.a 0).vec).mul_tcoef (hL.2.2.1 1).2.1)

/-- The term `termT2` of a `Good` family is `Good`. -/
theorem Good.termT2 {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (termT2 L Y n) :=
  (Good.fsum (Finset.range n)
    (fun i _ ↦ Good.Js (Good.PsiLv hL hY i) (hY (n - 1 - i)).1 L.p)).const_mul L.N

/-- The term `termT3` of a `Good` family is `Good`. -/
theorem Good.termT3 {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (termT3 L Y n) :=
  Good.fsum (Finset.range (n - 1)) (fun i _ ↦ Good.brA (Good.PsiLv hL hY i) (hY (n - 2 - i)).1)

/-- The temperature source of a `Good` family is `Good`. -/
theorem Good.Stheta {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (Stheta L Y n) :=
  ((Good.termT1 hL hY n).add (Good.termT2 hL hY n)).add (Good.termT3 hL hY n)

/-- The term `termU1` of a `Good` family is `Good`. -/
theorem Good.termU1 {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (termU1 L Y n) :=
  ((Good.D1 (fun k ↦ (hL.2.2.1 k).1) (Good.PsiLv hL hY (n - 1))).const_mul L.N).dd Ltr.t.vec

/-- The term `termU2` of a `Good` family is `Good`. -/
theorem Good.termU2 {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) : ∀ n : ℕ, Good D (termU2 L Y n)
  | 0 => Good.zero D
  | 1 => Good.zero D
  | n + 2 => (Good.DeltaM (fun k l ↦ (hL.2.2.1 k).2.2.2 l) (Good.PsiLv hL hY n)).dd Ltr.t.vec

/-- The term `termU3` of a `Good` family is `Good`. -/
theorem Good.termU3 {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (termU3 L Y n) :=
  ((Good.tcoef_mul (hL.2.2.1 0).2.2.1 ((hY (n - 1)).1.dd (Ltr.a 0).vec)).add
    (Good.tcoef_mul (hL.2.2.1 1).2.2.1 ((hY (n - 1)).1.dd (Ltr.a 1).vec))).neg

/-- The term `termU4` of a `Good` family is `Good`. -/
theorem Good.termU4 {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (termU4 L Y n) :=
  (Good.fsum (Finset.range n)
    (fun i _ ↦ Good.Js (Good.PsiLv hL hY i) (Good.Zq hL hY (n - 1 - i)) L.p)).const_mul L.N

/-- The term `termU5` of a `Good` family is `Good`. -/
theorem Good.termU5 {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (termU5 L Y n) :=
  Good.fsum (Finset.range (n - 1))
    (fun i _ ↦ Good.brA (Good.PsiLv hL hY i) (Good.Zq hL hY (n - 2 - i)))

/-- The vorticity source `Somega` of a `Good` family is `Good`. -/
theorem Good.Somega {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (Somega L Y n) :=
  ((((Good.termU1 hL hY n).add (Good.termU2 hL hY n)).add (Good.termU3 hL hY n)).add
    (Good.termU4 hL hY n)).add (Good.termU5 hL hY n)

/-- The scaled vorticity source `Stomega` of a `Good` family is `Good`. -/
theorem Good.Stomega {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (Stomega L Y n) :=
  (Good.Somega hL hY n).const_mul (L.sigma / L.N)

/-- The temperature forcing of a `Good` family is `Good`. -/
theorem Good.fTheta {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (fTheta L Y n) :=
  (Good.Stheta hL hY n).Pne.neg

/-- The vorticity forcing of a `Good` family is `Good`. -/
theorem Good.fOmega {D : CascadeClasses.Frame} {L : LayerCoeffs}
    (hL : CoeffsOK D L) {Y : ℕ → LevelPair}
    (hY : ∀ j, Good D (lvV Y j) ∧ Good D (lvW Y j)) (n : ℕ) : Good D (fOmega L Y n) :=
  (Good.Stomega hL hY n).Pne.sAnti.neg

/-- Truncation at `K` does not change `Zflat` below `K`. -/
private theorem Zflat_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K : ℕ} :
    ∀ {q : ℕ}, q < K → Zflat L (truncLv Y K) q = Zflat L Y q
  | 0, _ => rfl
  | 1, h => by
    funext x; simp only [AffineCore.Cascade.Zflat, PsiLv_truncLv_of_lt L (show 0 < K by omega)]
  | q + 2, h => by
    funext x
    simp only [AffineCore.Cascade.Zflat, PsiLv_truncLv_of_lt L (show q + 1 < K by omega),
      PsiLv_truncLv_of_lt L (show q < K by omega)]

/-- Truncation at `K` does not change `Zq` below `K`. -/
private theorem Zq_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K q : ℕ} (h : q < K) :
    Zq L (truncLv Y K) q = Zq L Y q := by
  funext x
  simp only [AffineCore.Cascade.Zq, PsiLv_truncLv_of_lt L h, Zflat_truncLv L Y h]

/-- Truncation at `K` does not change `termT1` below `K`. -/
private theorem termT1_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    termT1 L (truncLv Y K) n = termT1 L Y n := by
  funext x
  simp only [AffineCore.Cascade.termT1, PsiLv_truncLv_of_lt L (show n - 1 < K by omega)]

/-- Truncation at `K` does not change `termT2` below `K`. -/
private theorem termT2_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    termT2 L (truncLv Y K) n = termT2 L Y n := by
  funext x
  simp only [AffineCore.Cascade.termT2]
  congr 1
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  rw [PsiLv_truncLv_of_lt L (show i < K by omega), lvV_truncLv_of_lt (show n - 1 - i < K by omega)]

/-- Truncation at `K` does not change `termT3` below `K`. -/
private theorem termT3_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    termT3 L (truncLv Y K) n = termT3 L Y n := by
  funext x
  simp only [AffineCore.Cascade.termT3]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  rw [PsiLv_truncLv_of_lt L (show i < K by omega), lvV_truncLv_of_lt (show n - 2 - i < K by omega)]

/-- Truncation at `K` does not change the temperature source below `K`. -/
private theorem Stheta_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    Stheta L (truncLv Y K) n = Stheta L Y n := by
  funext x
  simp only [AffineCore.Cascade.Stheta, termT1_truncLv L Y h, termT2_truncLv L Y h,
    termT3_truncLv L Y h]

/-- Truncation at `K` does not change `termU1` below `K`. -/
private theorem termU1_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    termU1 L (truncLv Y K) n = termU1 L Y n := by
  simp only [AffineCore.Cascade.termU1, PsiLv_truncLv_of_lt L (show n - 1 < K by omega)]

/-- Truncation at `K` does not change `termU2` below `K`. -/
private theorem termU2_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K : ℕ} :
    ∀ {n : ℕ}, n < K → termU2 L (truncLv Y K) n = termU2 L Y n
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, h => by
    simp only [AffineCore.Cascade.termU2, PsiLv_truncLv_of_lt L (show n < K by omega)]

/-- Truncation at `K` does not change `termU3` below `K`. -/
private theorem termU3_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    termU3 L (truncLv Y K) n = termU3 L Y n := by
  funext x
  simp only [AffineCore.Cascade.termU3, lvV_truncLv_of_lt (show n - 1 < K by omega)]

/-- Truncation at `K` does not change `termU4` below `K`. -/
private theorem termU4_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    termU4 L (truncLv Y K) n = termU4 L Y n := by
  funext x
  simp only [AffineCore.Cascade.termU4]
  congr 1
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  rw [PsiLv_truncLv_of_lt L (show i < K by omega), Zq_truncLv L Y (show n - 1 - i < K by omega)]

/-- Truncation at `K` does not change `termU5` below `K`. -/
private theorem termU5_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    termU5 L (truncLv Y K) n = termU5 L Y n := by
  funext x
  simp only [AffineCore.Cascade.termU5]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  rw [PsiLv_truncLv_of_lt L (show i < K by omega), Zq_truncLv L Y (show n - 2 - i < K by omega)]

/-- Truncation at `K` does not change `Somega` below `K`. -/
private theorem Somega_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    Somega L (truncLv Y K) n = Somega L Y n := by
  funext x
  simp only [AffineCore.Cascade.Somega, termU1_truncLv L Y h, termU2_truncLv L Y h,
    termU3_truncLv L Y h, termU4_truncLv L Y h, termU5_truncLv L Y h]

/-- Truncation at `K` does not change `Stomega` below `K`. -/
private theorem Stomega_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    Stomega L (truncLv Y K) n = Stomega L Y n := by
  funext x
  simp only [AffineCore.Cascade.Stomega, Somega_truncLv L Y h]

/-- Truncation at `K` does not change the forcing below `K`. -/
theorem fPair_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    fPair L (truncLv Y K) n = fPair L Y n := by
  funext x
  simp only [AffineCore.Cascade.fPair, AffineCore.Cascade.fTheta, AffineCore.Cascade.fOmega,
    Stheta_truncLv L Y h, Stomega_truncLv L Y h]

/-- Truncation at `K` does not change the level pairs below `K`. -/
theorem yPair_truncLv (Y : ℕ → LevelPair) {K n : ℕ} (h : n < K) :
    yPair (truncLv Y K) n = yPair Y n := by
  funext x
  simp only [AffineCore.Cascade.yPair, lvV_truncLv_of_lt h, lvW_truncLv_of_lt h]

/-- Truncation at `K > 0` does not change the ramp source of the temperature. -/
theorem SthetaRamp_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K : ℕ} (h : 0 < K) :
    SthetaRamp L (truncLv Y K) = SthetaRamp L Y := by
  funext x
  simp only [AffineCore.Cascade.SthetaRamp, lvV_truncLv_of_lt h, PsiLv_truncLv_of_lt L h]

/-- Truncation at `K > 0` does not change the ramp source of the vorticity. -/
theorem SomegaRamp_truncLv (L : LayerCoeffs) (Y : ℕ → LevelPair) {K : ℕ} (h : 0 < K) :
    SomegaRamp L (truncLv Y K) = SomegaRamp L Y := by
  funext x
  simp only [AffineCore.Cascade.SomegaRamp, lvV_truncLv_of_lt h, PsiLv_truncLv_of_lt L h]

/-- Truncation at `J + 1` does not change the sum of the temperatures up to `J`. -/
theorem levelSum_truncLv_V (Y : ℕ → LevelPair) (J : ℕ) :
    levelSum (lvV (truncLv Y (J + 1))) J = levelSum (lvV Y) J := by
  funext z
  simp only [AffineCore.Cascade.levelSum]
  refine Finset.sum_congr rfl (fun n hn ↦ ?_)
  rw [lvV_truncLv_of_lt (Finset.mem_range.1 hn)]

/-- Truncation at `J + 1` does not change the sum of the stream functions up to `J`. -/
theorem levelSum_truncLv_Psi (L : LayerCoeffs) (Y : ℕ → LevelPair) (J : ℕ) :
    levelSum (PsiLv L (truncLv Y (J + 1))) J = levelSum (PsiLv L Y) J := by
  funext z
  simp only [AffineCore.Cascade.levelSum]
  refine Finset.sum_congr rfl (fun n hn ↦ ?_)
  rw [PsiLv_truncLv_of_lt L (Finset.mem_range.1 hn)]

end AffineCore.Construction.Cascade.GoodFunctions

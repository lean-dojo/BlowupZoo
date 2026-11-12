/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Layer.Regularity.RawRecipe
public import BoussinesqBlowup.Analysis.Family
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.LinearComp
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Regularity of the raw solution operator

The raw layer recipe of `BoussinesqBlowup.Layer.Regularity.RawRecipe` is regular in its data.
`RegData` collects what is assumed of a background and kinematic data on `[tIn, τ]`: bounds and
continuity for the phase, the two propagators and the background jets, a nondegenerate phase
gradient and the cocycle law for the flow. `PresPkg` says that a presentation has smooth
coefficients, supported in the transported seed support `Raw.seedSupp`, and `PresSize` and
`PresDiff` bound it and a difference of two of them in `C^n`.

The three results are for the solution operator `Raw.solOp`. `reg_solOp_pkg` shows it keeps
`PresPkg`, `reg_solOp_size` that it is bounded in `C^n`, and `reg_solOp_lip` that it is Lipschitz in
the presentation and in the data, measured by `DataClose`. The files
`BoussinesqBlowup.Layer.Regularity.RecipeRegDuhamel`,
`BoussinesqBlowup.Layer.Regularity.RecipeRegFt.Temperature` and
`BoussinesqBlowup.Layer.Regularity.RecipeRegFt.Vorticity` carry the same three facts through the
rest of the recipe.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup

namespace Layer.Background

/-- The mixed partial `∂^a_x ∂^b_y` of the background temperature at the origin at time `t`. -/
@[expose] def jTh (B : Background) (a b : ℕ) (t : ℝ) : ℝ := Analysis.mixedPartial a b (B.Th t) 0
/-- The mixed partial `∂^a_x ∂^b_y` of component `i` of the background velocity at the origin at
time `t`. -/
@[expose] def jU (B : Background) (i : Fin 2) (a b : ℕ) (t : ℝ) : ℝ :=
  Analysis.mixedPartial a b (fun x ↦ B.U t x i) 0
/-- The mixed partial `∂^a_x ∂^b_y` of the background vorticity at the origin at time `t`. -/
@[expose] def jOm (B : Background) (a b : ℕ) (t : ℝ) : ℝ := Analysis.mixedPartial a b (B.Om t) 0

end Layer.Background

namespace Evolution

open Layer PDE

/-- The transported seed support at time `t`: the points whose back label at the start time lies in
the support of the seed profile `Pr.f (y / ell)`. -/
@[expose]
def Raw.seedSupp (Pr : Profiles) (p : LayerParams) {M : ℕ} (B : Background) (D : KinData M)
    (t : ℝ) : Set R2 :=
  {x | D.backLabel t B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))}

/-- The regularity assumptions on a background `B` and kinematic data `D` on `[tIn, τ]` with
constants `R`, `γ`, `c` and `r₀`. They bound and make continuous the phase, the two propagators and
the background jets up to order `M`, ask that the flow is a cocycle bounded by `γ`, and that the
squared phase gradient is at least `c` on the ball of radius `r₀`. -/
structure RegData (Pr : Profiles) (p : LayerParams) (κ : ℝ) (B : Background) (D : KinData p.M)
    (τ R γ c r₀ : ℝ) : Prop where
  /-- The interval `[tIn, τ]` is nonempty. -/
  tIn_le : B.tIn ≤ τ
  /-- The buoyancy constant is positive. -/
  κ_pos : 0 < κ
  /-- The flat amplitude is at least `1`. -/
  Aflat : 1 ≤ B.Aflat
  /-- The bound `R` is nonnegative. -/
  R_nonneg : 0 ≤ R
  /-- The flow bound `γ` is at least `1`. -/
  γ_one : 1 ≤ γ
  /-- The nondegeneracy constant `c` is positive. -/
  c_pos : 0 < c
  /-- The transported seed ball of radius `γ ell` fits inside the ball of radius `r₀`. -/
  radii : γ * p.ell < r₀
  /-- The phase is continuous in time. -/
  Xt_cont : ContinuousOn D.Xt (Icc B.tIn τ)
  /-- The phase is bounded by `R`. -/
  Xt_bd : ∀ t ∈ Icc B.tIn τ, ‖D.Xt t‖ ≤ R
  /-- The flow `Φ` is jointly continuous in both times. -/
  Phi_cont : ContinuousOn (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ)
  /-- The flow `Φ` is bounded by `γ`. -/
  Phi_bd : ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, ‖D.Phi s t‖ ≤ γ
  /-- The flow from a time to itself is the identity. -/
  Phi_id : ∀ t ∈ Icc B.tIn τ, D.Phi t t = ContinuousLinearMap.id ℝ R2
  /-- The flow satisfies the cocycle law `Φ(s, t) Φ(t, u) = Φ(s, u)`. -/
  Phi_cocycle : ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, ∀ u ∈ Icc B.tIn τ,
    (D.Phi s t).comp (D.Phi t u) = D.Phi s u
  /-- The amplitude propagator is jointly continuous in both times. -/
  Rhat_cont : ContinuousOn (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ)
  /-- The amplitude propagator is bounded by `R`. -/
  Rhat_bd : ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, ‖D.Rhat s t‖ ≤ R
  /-- The squared phase gradient is at least `c` on the ball of radius `r₀`. -/
  nondeg : ∀ t ∈ Icc B.tIn τ, ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (D.X t) x
  /-- The wave vector has length at least `c`. -/
  xiN_bd : ∀ t ∈ Icc B.tIn τ, c ≤ ‖D.xiN t‖
  /-- The temperature jets up to order `M` are continuous in time. -/
  jTh_cont : ∀ a b : ℕ, a + b ≤ p.M → ContinuousOn (fun t ↦ B.jTh a b t) (Icc B.tIn τ)
  /-- The velocity jets up to order `M` are continuous in time. -/
  jU_cont : ∀ (i : Fin 2) (a b : ℕ), a + b ≤ p.M → ContinuousOn (fun t ↦ B.jU i a b t) (Icc B.tIn τ)
  /-- The vorticity jets up to order `M` are continuous in time. -/
  jOm_cont : ∀ a b : ℕ, a + b ≤ p.M → ContinuousOn (fun t ↦ B.jOm a b t) (Icc B.tIn τ)
  /-- All background jets up to order `M` are bounded by `R`. -/
  jets_bd : ∀ t ∈ Icc B.tIn τ, ∀ a b : ℕ, a + b ≤ p.M →
    |B.jTh a b t| ≤ R ∧ (∀ i : Fin 2, |B.jU i a b t| ≤ R) ∧ |B.jOm a b t| ≤ R

/-- A presentation is well packaged on `I` with supports `K`: every coefficient is a continuous
family of smooth functions, supported in `K s` at time `s`, and the harmonics above `P.L` vanish. -/
structure PresPkg (I : Set ℝ) (K : ℝ → Set R2) (P : Analysis.Pres) : Prop where
  /-- Each coefficient is a continuous family of smooth functions on `I`. -/
  fam : ∀ (l : ℕ) (q : Fin 2), SmoothFam I univ (P.g l q)
  /-- At time `s` each coefficient is supported in `K s`. -/
  supp : ∀ (l : ℕ) (q : Fin 2), ∀ s ∈ I, tsupport (P.g l q s) ⊆ K s
  /-- Harmonics above the top index `P.L` vanish. -/
  clean : ∀ l : ℕ, P.L < l → ∀ (q : Fin 2), ∀ s ∈ I, ∀ x, P.g l q s x = 0

/-- Every coefficient of the presentation has `C^n` norm at most `β` at every time of `I`. -/
@[expose] def PresSize (I : Set ℝ) (n : ℕ) (β : ℝ) (P : Analysis.Pres) : Prop :=
  ∀ (l : ℕ) (q : Fin 2), ∀ s ∈ I, Analysis.cnorm n (P.g l q s) ≤ ENNReal.ofReal β

/-- Two presentations have the same top index and their coefficients differ by at most `β` in `C^n`
at every time of `I`. -/
@[expose] def PresDiff (I : Set ℝ) (n : ℕ) (β : ℝ) (P₁ P₂ : Analysis.Pres) : Prop :=
  P₁.L = P₂.L ∧ ∀ (l : ℕ) (q : Fin 2), ∀ s ∈ I,
    Analysis.cnorm n (fun x ↦ P₁.g l q s x - P₂.g l q s x) ≤
    ENNReal.ofReal β

/-- Two backgrounds with kinematic data are `δ`-close on `[tIn, τ]`: phases, flows, amplitude
propagators and background jets up to order `M` each differ by at most `δ`. -/
structure DataClose {M : ℕ} (B₁ B₂ : Background) (D₁ D₂ : KinData M) (τ δ : ℝ) : Prop where
  /-- The phases differ by at most `δ`. -/
  Xt : ∀ s ∈ Icc B₁.tIn τ, ‖D₁.Xt s - D₂.Xt s‖ ≤ δ
  /-- The flows differ by at most `δ`. -/
  Phi : ∀ s ∈ Icc B₁.tIn τ, ∀ t ∈ Icc B₁.tIn τ, ‖D₁.Phi s t - D₂.Phi s t‖ ≤ δ
  /-- The amplitude propagators differ by at most `δ`. -/
  Rhat : ∀ s ∈ Icc B₁.tIn τ, ∀ t ∈ Icc B₁.tIn τ, ‖D₁.Rhat s t - D₂.Rhat s t‖ ≤ δ
  /-- The temperature jets differ by at most `δ`. -/
  jTh : ∀ s ∈ Icc B₁.tIn τ, ∀ a b : ℕ, a + b ≤ M → |B₁.jTh a b s - B₂.jTh a b s| ≤ δ
  /-- The velocity jets differ by at most `δ`. -/
  jU : ∀ s ∈ Icc B₁.tIn τ, ∀ (i : Fin 2) (a b : ℕ), a + b ≤ M → |B₁.jU i a b s - B₂.jU i a b s| ≤ δ
  /-- The vorticity jets differ by at most `δ`. -/
  jOm : ∀ s ∈ Icc B₁.tIn τ, ∀ a b : ℕ, a + b ≤ M → |B₁.jOm a b s - B₂.jOm a b s| ≤ δ

/-- `RegData` on `[tIn, τ]` gives `RegData` on any shorter interval `[tIn, τ']`. -/
theorem RegData.mono {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ τ' R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (hτ' : B.tIn ≤ τ') (hle : τ' ≤ τ) :
    RegData Pr p κ B D τ' R γ c r₀ := by
  have hsub : Icc B.tIn τ' ⊆ Icc B.tIn τ := Icc_subset_Icc_right hle
  exact
    { tIn_le := hτ'
      κ_pos := h.κ_pos
      Aflat := h.Aflat
      R_nonneg := h.R_nonneg
      γ_one := h.γ_one
      c_pos := h.c_pos
      radii := h.radii
      Xt_cont := h.Xt_cont.mono hsub
      Xt_bd := fun t ht ↦ h.Xt_bd t (hsub ht)
      Phi_cont := h.Phi_cont.mono (prod_mono hsub hsub)
      Phi_bd := fun s hs t ht ↦ h.Phi_bd s (hsub hs) t (hsub ht)
      Phi_id := fun t ht ↦ h.Phi_id t (hsub ht)
      Phi_cocycle := fun s hs t ht u hu ↦ h.Phi_cocycle s (hsub hs) t (hsub ht) u (hsub hu)
      Rhat_cont := h.Rhat_cont.mono (prod_mono hsub hsub)
      Rhat_bd := fun s hs t ht ↦ h.Rhat_bd s (hsub hs) t (hsub ht)
      nondeg := fun t ht x hx ↦ h.nondeg t (hsub ht) x hx
      xiN_bd := fun t ht ↦ h.xiN_bd t (hsub ht)
      jTh_cont := fun a b hab ↦ (h.jTh_cont a b hab).mono hsub
      jU_cont := fun i a b hab ↦ (h.jU_cont i a b hab).mono hsub
      jOm_cont := fun a b hab ↦ (h.jOm_cont a b hab).mono hsub
      jets_bd := fun t ht a b hab ↦ h.jets_bd t (hsub ht) a b hab }

/-- The transported seed support stays in the closed ball of radius `γ ell`. -/
theorem seedSupp_subset {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) :
    ∀ t ∈ Icc B.tIn τ, Raw.seedSupp Pr p B D t ⊆ closedBall (0 : R2) (γ * p.ell) := by
  intro t ht x hx
  have htin : B.tIn ∈ Icc B.tIn τ := ⟨le_rfl, h.tIn_le⟩
  have hell : 0 < p.ell := by
    unfold LayerParams.ell; exact Real.rpow_pos_of_pos
        (by unfold LayerParams.N; exact Real.exp_pos _) _
  have hg : Continuous fun y : R2 ↦ p.ell⁻¹ • y := continuous_const_smul p.ell⁻¹
  have hy : ∀ y : R2, y ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) → ‖y‖ ≤ p.ell := by
    intro y hy
    have h1 : p.ell⁻¹ • y ∈ tsupport Pr.f := by
      have hsub : tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) ⊆
          (fun y : R2 ↦ p.ell⁻¹ • y) ⁻¹' tsupport Pr.f := by
        refine (closure_mono fun z hz ↦ ?_).trans (hg.closure_preimage_subset _)
        exact hz
      exact hsub hy
    have h2 := Pr.hf.smooth.support_subset h1
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hell] at h2
    rw [inv_mul_lt_iff₀ hell] at h2
    linarith
  have hc := h.Phi_cocycle t ht B.tIn htin t ht
  rw [h.Phi_id t ht] at hc
  have hx' : x = D.Phi t B.tIn (D.Phi B.tIn t x) := by
    have := congrArg (fun L : R2 →L[ℝ] R2 ↦ L x) hc
    simpa using this.symm
  have hb : ‖D.Phi B.tIn t x‖ ≤ p.ell := hy _ hx
  rw [mem_closedBall_zero_iff, hx']
  calc ‖D.Phi t B.tIn (D.Phi B.tIn t x)‖ ≤
        ‖D.Phi t B.tIn‖ * ‖D.Phi B.tIn t x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ γ * p.ell := mul_le_mul (h.Phi_bd t ht B.tIn htin) hb (norm_nonneg _)
        (by linarith [h.γ_one])

/-- A linear map of the plane applied to `a e₀ + b e₁`, in coordinates. -/
theorem reg_solOp_pkg_aux_lin (Rm : R2 →L[ℝ] R2) (a b : ℝ) (i : Fin 2) :
    Rm (a • e 0 + b • e 1) i = Rm (e 0) i * a + Rm (e 1) i * b := by cas

/-- Each matrix entry of a jointly continuous propagator is jointly continuous, with the two times
swapped. -/
private theorem reg_solOp_pkg_aux_scalar {I : Set ℝ} {Rh : ℝ → ℝ → (R2 →L[ℝ] R2)}
    (hR : ContinuousOn (fun z : ℝ × ℝ ↦ Rh z.1 z.2) (I ×ˢ I)) (i j : Fin 2) :
    ContinuousOn (fun z : ℝ × ℝ ↦ Rh z.2 z.1 (e j) i) (I ×ˢ I) := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ Rh z.2 z.1) (I ×ˢ I) :=
    hR.comp continuous_swap.continuousOn (fun z hz ↦ ⟨hz.2, hz.1⟩)
  exact (Analysis.differentiable_coord i).continuous.comp_continuousOn
      (h1.clm_apply continuousOn_const)

/-- A continuous family of smooth functions, composed with a continuous family of linear maps and
multiplied by a continuous scalar, is again such a family. -/
theorem reg_solOp_pkg_aux_fam {α : Type*} [TopologicalSpace α] {Q : Set α} {g : α → R2 → ℝ}
    (hg : SmoothFam Q univ g) {A : α → (R2 →L[ℝ] R2)} (hA : ContinuousOn A Q) {a : α → ℝ}
    (ha : ContinuousOn a Q) : SmoothFam Q univ (fun z x ↦ a z * g z (A z x)) :=
  smoothFam_mul isOpen_univ (smoothFam_const univ ha) (smoothFam_compLinear hg hA)

/-- `reg_solOp_pkg_aux_fam` with the family divided by a constant. -/
theorem reg_solOp_pkg_aux_famdiv {α : Type*} [TopologicalSpace α] {Q : Set α} {g : α → R2 → ℝ}
    (hg : SmoothFam Q univ g) {A : α → (R2 →L[ℝ] R2)} (hA : ContinuousOn A Q) {a : α → ℝ}
    (ha : ContinuousOn a Q) (c : ℝ) : SmoothFam Q univ (fun z x ↦ a z * (g z (A z x) / c)) := by
  have h2 : SmoothFam Q univ (fun z x ↦ g z (A z x) / c) := by
    have h := smoothFam_mul isOpen_univ (smoothFam_compLinear hg hA)
      (smoothFam_const univ (continuousOn_const : ContinuousOn (fun _ : α ↦ c⁻¹) Q))
    simpa only [div_eq_mul_inv] using h
  exact smoothFam_mul isOpen_univ (smoothFam_const univ ha) h2

/-- The coefficient of a packaged presentation, read at the first of two times, is a continuous
family on the square `I × I`. -/
private theorem reg_solOp_pkg_aux_coef {I : Set ℝ} {K : ℝ → Set R2} {Pq : Analysis.Pres}
    (hQ : PresPkg I K Pq) (l : ℕ)
    (q : Fin 2) : SmoothFam (I ×ˢ I) univ (fun z : ℝ × ℝ ↦ Pq.coef l q z.1) := by
  by_cases hl : l ≤ Pq.L
  · have h := (hQ.fam l q).comp_param (Q := I ×ˢ I) Prod.fst continuousOn_fst (fun z hz ↦ hz.1)
    have he : (fun z : ℝ × ℝ ↦ Pq.coef l q z.1) = fun z x ↦ Pq.g l q z.1 x := by
      funext z x; simp [Analysis.Pres.coef, hl]
    rw [he]; exact h
  · have h := smoothFam_const (P := I ×ˢ I) univ
        (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _)
    have he : (fun z : ℝ × ℝ ↦ Pq.coef l q z.1) = fun _ _ ↦ (0 : ℝ) := by
      funext z x; simp [Analysis.Pres.coef, hl]
    rw [he]; exact h

/-- Where a coefficient `coef` is nonzero, the underlying function `g` is nonzero. -/
theorem reg_solOp_pkg_aux_coef_ne {Pq : Analysis.Pres} {l : ℕ} {q : Fin 2} {s : ℝ} {y : R2}
    (h : Pq.coef l q s y ≠ 0) : Pq.g l q s y ≠ 0 := by
  unfold Analysis.Pres.coef at h
  split_ifs at h with hl
  · exact h
  · exact absurd rfl h

/-- The transported seed support moves with the flow: if `Φ(s, t) x` is in the support at time `s`,
then `x` is in it at time `t`. -/
private theorem reg_solOp_pkg_aux_seed {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) {s t : ℝ} (hs : s ∈ Icc B.tIn τ)
    (ht : t ∈ Icc B.tIn τ) {x : R2} (hx : D.Phi s t x ∈ Raw.seedSupp Pr p B D s) :
    x ∈ Raw.seedSupp Pr p B D t := by
  have htin : B.tIn ∈ Icc B.tIn τ := ⟨le_rfl, h.tIn_le⟩
  have hc := h.Phi_cocycle B.tIn htin s hs t ht
  simp only [Raw.seedSupp, KinData.backLabel, mem_ofPred_eq] at hx ⊢
  rw [← hc]
  simpa using hx

/-- The solution operator keeps presentations packaged. Started at `s` from a packaged presentation,
its output is a continuous family in `(s, t)`, supported in the transported seed support at time
`t`, and zero above the top index. -/
theorem reg_solOp_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (P : Pres2)
    (hth : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P.th)
    (hom : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P.om) :
    ∀ (l : ℕ) (q : Fin 2),
      SmoothFam (Icc B.tIn τ ×ˢ Icc B.tIn τ) univ (fun z x ↦
        (Raw.solOp B κ D N z.1 P).th.g l q z.2 x) ∧
      SmoothFam (Icc B.tIn τ ×ˢ Icc B.tIn τ) univ (fun z x ↦
        (Raw.solOp B κ D N z.1 P).om.g l q z.2 x) ∧
      (∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ,
        tsupport ((Raw.solOp B κ D N s P).th.g l q t) ⊆ Raw.seedSupp Pr p B D t ∧
        tsupport ((Raw.solOp B κ D N s P).om.g l q t) ⊆ Raw.seedSupp Pr p B D t) ∧
      (max P.th.L P.om.L < l → ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, ∀ x,
        (Raw.solOp B κ D N s P).th.g l q t x = 0 ∧ (Raw.solOp B κ D N s P).om.g l q t x = 0) := by
  intro l q
  set I := Icc B.tIn τ
  have hA : ContinuousOn (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (I ×ˢ I) := h.Phi_cont
  have hR := reg_solOp_pkg_aux_scalar h.Rhat_cont
  have hgθ := reg_solOp_pkg_aux_coef hth l q
  have hgω := reg_solOp_pkg_aux_coef hom l q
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eth]
    exact smoothFam_add isOpen_univ (reg_solOp_pkg_aux_fam hgθ hA (hR 0 0))
      (reg_solOp_pkg_aux_famdiv hgω hA (hR 0 1) _)
  · rw [eom]
    exact smoothFam_mul isOpen_univ (smoothFam_const univ continuousOn_const)
      (smoothFam_add isOpen_univ (reg_solOp_pkg_aux_fam hgθ hA (hR 1 0))
        (reg_solOp_pkg_aux_famdiv hgω hA (hR 1 1) _))
  · intro s hs t ht
    have hcl : IsClosed (Raw.seedSupp Pr p B D t) :=
      (isClosed_tsupport _).preimage (D.Phi B.tIn t).continuous
    have key : ∀ x : R2, D.Phi s t x ∉ Raw.seedSupp Pr p B D s →
        P.th.coef l q s (D.Phi s t x) = 0 ∧ P.om.coef l q s (D.Phi s t x) = 0 := by
      intro x hy
      constructor
      · by_contra h1
        exact hy ((hth.supp l q s hs) (subset_tsupport _ (reg_solOp_pkg_aux_coef_ne h1)))
      · by_contra h1
        exact hy ((hom.supp l q s hs) (subset_tsupport _ (reg_solOp_pkg_aux_coef_ne h1)))
    constructor
    · refine closure_minimal (fun x hx ↦ ?_) hcl
      apply reg_solOp_pkg_aux_seed h hs ht
      by_contra hy
      obtain ⟨h1, h2⟩ := key x hy
      apply hx
      simp [Raw.solOp, Raw.solOpPair, KinData.backLabel, h1, h2]
    · refine closure_minimal (fun x hx ↦ ?_) hcl
      apply reg_solOp_pkg_aux_seed h hs ht
      by_contra hy
      obtain ⟨h1, h2⟩ := key x hy
      apply hx
      simp [Raw.solOp, Raw.solOpPair, KinData.backLabel, h1, h2]
  · intro hl s _ t _ x
    have h1 : ¬ l ≤ P.th.L := not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hl)
    have h2 : ¬ l ≤ P.om.L := not_le.mpr (lt_of_le_of_lt (le_max_right _ _) hl)
    simp [Raw.solOp, Raw.solOpPair, Analysis.Pres.coef, h1, h2]

/-- A coefficient of a packaged presentation of size `β` is smooth with `C^n` norm at most `β`. -/
theorem reg_solOp_size_aux_coef {I : Set ℝ} {K : ℝ → Set R2} {Pq : Analysis.Pres} {n : ℕ} {β : ℝ}
    (hQ : PresPkg I K Pq) (hs : PresSize I n β Pq) (hβ : 0 ≤ β) (l : ℕ) (q : Fin 2) {s : ℝ}
    (hsI : s ∈ I) :
    ContDiff ℝ ∞ (Pq.coef l q s) ∧ Analysis.cnorm n (Pq.coef l q s) ≤ ENNReal.ofReal β := by
  by_cases hl : l ≤ Pq.L
  · have he : Pq.coef l q s = Pq.g l q s := by
      funext x; simp [Analysis.Pres.coef, hl]
    rw [he]
    exact ⟨contDiffOn_univ.1 ((hQ.fam l q).smooth s hsI), hs l q s hsI⟩
  · have he : Pq.coef l q s = fun _ ↦ (0 : ℝ) := by
      funext x; simp [Analysis.Pres.coef, hl]
    rw [he]
    refine ⟨contDiff_const, Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_⟩
    rw [Analysis.iterPartial_zero w]
    simpa using hβ

/-- Every layer uses at least one Taylor order, `1 ≤ p.M`. -/
theorem reg_solOp_size_aux_M (p : LayerParams) : 1 ≤ p.M :=
  Nat.ceil_pos.mpr (by have := p.β_pos; positivity)

/-- Under `RegData` the flat amplitude is at most `2R`. -/
theorem reg_solOp_size_aux_Aflat {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) : B.Aflat ≤ 2 * R := by
  have htin : B.tIn ∈ Icc B.tIn τ := ⟨le_rfl, h.tIn_le⟩
  have hM : 1 ≤ p.M := reg_solOp_size_aux_M p
  have h10 := (h.jets_bd B.tIn htin 1 0 (by simpa using hM)).1
  have h01 := (h.jets_bd B.tIn htin 0 1 (by simpa using hM)).1
  have e0 : pd 0 (B.Th B.tIn) 0 = B.jTh 1 0 B.tIn := rfl
  have e1 : pd 1 (B.Th B.tIn) 0 = B.jTh 0 1 B.tIn := rfl
  unfold Layer.Background.Aflat Layer.Background.G
  calc ‖pd 0 (B.Th B.tIn) 0 • e 0 + pd 1 (B.Th B.tIn) 0 • e 1‖
      ≤ ‖pd 0 (B.Th B.tIn) 0 • e 0‖ + ‖pd 1 (B.Th B.tIn) 0 • e 1‖ := norm_add_le _ _
    _ = |pd 0 (B.Th B.tIn) 0| + |pd 1 (B.Th B.tIn) 0| := by
      simp [norm_smul, e]
    _ ≤ R + R := by rw [e0, e1]; exact add_le_add h10 h01
    _ = 2 * R := by ring

/-- The `C^n` bound for one entry of `solOpPair`, given a bound for composition with a linear map:
`|d| ‖R̂‖ (1 + |c⁻¹|) C₁ (1 + ‖A‖)^n b`. -/
private theorem reg_solOp_size_aux_main {n : ℕ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hcomp : ∀ (g : R2 → ℝ), ContDiff ℝ ∞ g → ∀ (A : R2 →L[ℝ] R2) (b : ℝ), 0 ≤ b →
      Analysis.cnorm n g ≤ ENNReal.ofReal b →
      Analysis.cnorm n (fun x ↦ g (A x)) ≤ ENNReal.ofReal (C₁ * (1 + ‖A‖) ^ n * b))
    {G1 G2 : R2 → ℝ} (h1 : ContDiff ℝ ∞ G1) (h2 : ContDiff ℝ ∞ G2) {b : ℝ} (hb : 0 ≤ b)
    (hb1 : Analysis.cnorm n G1 ≤ ENNReal.ofReal b) (hb2 : Analysis.cnorm n G2 ≤ ENNReal.ofReal b)
    (Rm A : R2 →L[ℝ] R2) (c d : ℝ) (i : Fin 2) :
    Analysis.cnorm n (fun x ↦ d * Rm ((G1 (A x)) • e 0 + (G2 (A x) / c) • e 1) i) ≤
      ENNReal.ofReal (|d| * (‖Rm‖ * (1 + |c⁻¹|)) * (C₁ * (1 + ‖A‖) ^ n * b)) := by
  set K := C₁ * (1 + ‖A‖) ^ n * b
  have hK0 : 0 ≤ K := by positivity
  have hF1 := hcomp G1 h1 A b hb hb1
  have hF2 := hcomp G2 h2 A b hb hb2
  have hF1s : ContDiff ℝ n (fun x ↦ Rm (e 0) i * G1 (A x)) :=
    contDiff_const.mul ((h1.comp A.contDiff).of_le (by exact_mod_cast le_top))
  have hF2s : ContDiff ℝ n (fun x ↦ (Rm (e 1) i * c⁻¹) * G2 (A x)) :=
    contDiff_const.mul ((h2.comp A.contDiff).of_le (by exact_mod_cast le_top))
  have he : (fun x ↦ d * Rm ((G1 (A x)) • e 0 + (G2 (A x) / c) • e 1) i) =
      fun x ↦ d * (Rm (e 0) i * G1 (A x) + (Rm (e 1) i * c⁻¹) * G2 (A x)) := by
    funext x
    rw [reg_solOp_pkg_aux_lin, div_eq_mul_inv]
    ring
  rw [he]
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_const_mul d _ w]
  simp only [Analysis.iterPartial_add hF1s hF2s w hw, Analysis.iterPartial_const_mul]
  have b1 := Analysis.abs_iterPartial_le_of_cnorm_le hK0 hF1 w hw x
  have b2 := Analysis.abs_iterPartial_le_of_cnorm_le hK0 hF2 w hw x
  have r0 := Layer.abs_apply_e_le_opNorm Rm i 0
  have r1 := Layer.abs_apply_e_le_opNorm Rm i 1
  rw [abs_mul]
  have key : |Rm (e 0) i * iteratedPartialDeriv w (fun x ↦ G1 (A x)) x +
        Rm (e 1) i * c⁻¹ * iteratedPartialDeriv w (fun x ↦ G2 (A x)) x| ≤
          ‖Rm‖ * (1 + |c⁻¹|) * K := by
    calc |Rm (e 0) i * iteratedPartialDeriv w (fun x ↦ G1 (A x)) x +
          Rm (e 1) i * c⁻¹ * iteratedPartialDeriv w (fun x ↦ G2 (A x)) x|
        ≤ |Rm (e 0) i| * |iteratedPartialDeriv w (fun x ↦ G1 (A x)) x| +
          |Rm (e 1) i| * |c⁻¹| * |iteratedPartialDeriv w (fun x ↦ G2 (A x)) x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ ‖Rm‖ * K + ‖Rm‖ * |c⁻¹| * K := by gcongr
      _ = ‖Rm‖ * (1 + |c⁻¹|) * K := by ring
  calc _ ≤ |d| * (‖Rm‖ * (1 + |c⁻¹|) * K) := mul_le_mul_of_nonneg_left key (abs_nonneg d)
    _ = |d| * (‖Rm‖ * (1 + |c⁻¹|)) * K := by ring

/-- A lower bound on the vorticity scale `ν l = N sqrt(κ / A) l` that is uniform in the flat
amplitude `A ∈ [1, 2R]`, written as an upper bound on its inverse. -/
theorem reg_solOp_size_aux_nu_inv {κ N R Af : ℝ} (hκ : 0 < κ) (hAf1 : 1 ≤ Af)
    (hAfR : Af ≤ 2 * R) (l : ℕ) :
    |(N * Real.sqrt (κ / Af) * l)⁻¹| ≤ (|N| * Real.sqrt (κ / (2 * R)))⁻¹ := by
  by_cases h0 : N * Real.sqrt (κ / Af) * l = 0
  · rw [h0, inv_zero, abs_zero]; positivity
  · have hN : N ≠ 0 := by grind
    have hl : (l : ℝ) ≠ 0 := by grind
    have hl1 : (1 : ℝ) ≤ l := by
      have : l ≠ 0 := by exact_mod_cast hl
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    have hAf : 0 < Af := by linarith
    have hR2 : 0 < 2 * R := by linarith
    have hpos : 0 < |N| * Real.sqrt (κ / (2 * R)) := by positivity
    have hle : |N| * Real.sqrt (κ / (2 * R)) ≤ |N * Real.sqrt (κ / Af) * l| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Nat.abs_cast]
      have hs : Real.sqrt (κ / (2 * R)) ≤ Real.sqrt (κ / Af) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hκ.le hAf hAfR)
      calc |N| * Real.sqrt (κ / (2 * R)) ≤ |N| * Real.sqrt (κ / Af) * 1 := by cas
        _ ≤ |N| * Real.sqrt (κ / Af) * l := by gcongr
    rw [abs_inv]
    exact inv_anti₀ hpos hle

/-- The vorticity scale is at most `|N| sqrt |κ| l` when the flat amplitude is at least `1`. -/
theorem reg_solOp_size_aux_nu {κ N Af : ℝ} (hκ : 0 < κ) (hAf1 : 1 ≤ Af) (l : ℕ) :
    |N * Real.sqrt (κ / Af) * l| ≤ |N| * Real.sqrt |κ| * l := by
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Nat.abs_cast]
  have hs : Real.sqrt (κ / Af) ≤ Real.sqrt |κ| :=
    Real.sqrt_le_sqrt ((div_le_self hκ.le hAf1).trans (le_abs_self κ))
  gcongr

/-- The solution operator is bounded in `C^n`. There is a constant `C` such that, for data with
`RegData` on an interval of length at most `T`, each coefficient of `solOp` of a packaged
presentation of size `β` has `C^n` norm at most `C β`. -/
theorem reg_solOp_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (P : Pres2) (β : ℝ), 0 ≤ β →
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P.th →
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P.om →
      PresSize (Icc B.tIn τ) n β P.th → PresSize (Icc B.tIn τ) n β P.om →
      ∀ (q : Fin 2), ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n ((Raw.solOp B κ D N s P).th.g l q t) ≤ ENNReal.ofReal (C * β) ∧
        Analysis.cnorm n ((Raw.solOp B κ D N s P).om.g l q t) ≤ ENNReal.ofReal (C * β) := by
  obtain ⟨C₁, hC₁, hcomp⟩ := cnorm_compLinear_le n
  set V := (|N| * Real.sqrt (κ / (2 * R)))⁻¹
  set W := |N| * Real.sqrt |κ| * l
  have hV0 : 0 ≤ V := by positivity
  have hW0 : 0 ≤ W := by positivity
  refine ⟨|R| * (C₁ * (1 + |γ|) ^ n) * (2 + V + W), by positivity, ?_⟩
  intro B D τ _ h P β hβ hth hom hsth hsom q s hs t ht
  have hγ0 : (0 : ℝ) ≤ γ := zero_le_one.trans h.γ_one
  have hR0 : 0 ≤ R := h.R_nonneg
  have hRabs : |R| = R := abs_of_nonneg h.R_nonneg
  have hγabs : |γ| = γ := abs_of_nonneg hγ0
  have hA : ‖D.Phi s t‖ ≤ γ := h.Phi_bd s hs t ht
  have hRm : ‖D.Rhat t s‖ ≤ R := h.Rhat_bd t ht s hs
  obtain ⟨hθs, hθb⟩ := reg_solOp_size_aux_coef hth hsth hβ l q hs
  obtain ⟨hωs, hωb⟩ := reg_solOp_size_aux_coef hom hsom hβ l q hs
  have hAf := reg_solOp_size_aux_Aflat h
  have hVl : |(B.nu κ N * l)⁻¹| ≤ V := reg_solOp_size_aux_nu_inv h.κ_pos h.Aflat hAf l
  have hWl : |B.nu κ N * l| ≤ W := reg_solOp_size_aux_nu h.κ_pos h.Aflat l
  have hpow : (1 + ‖D.Phi s t‖) ^ n ≤ (1 + |γ|) ^ n := by
    rw [hγabs]; gcongr
  have hKK : C₁ * (1 + ‖D.Phi s t‖) ^ n * β ≤ C₁ * (1 + |γ|) ^ n * β := by gcongr
  have main := fun (d : ℝ) (i : Fin 2) ↦ reg_solOp_size_aux_main hC₁ hcomp hθs hωs hβ hθb hωb
    (D.Rhat t s) (D.Phi s t) (B.nu κ N * l) d i
  have eth : (Raw.solOp B κ D N s P).th.g l q t = fun x ↦ (1 : ℝ) * D.Rhat t s
      ((P.th.coef l q s (D.Phi s t x)) • e 0 +
        (P.om.coef l q s (D.Phi s t x) / (B.nu κ N * l)) • e 1) 0 := by
    cas
  have eom : (Raw.solOp B κ D N s P).om.g l q t = fun x ↦ (B.nu κ N * l) * D.Rhat t s
      ((P.th.coef l q s (D.Phi s t x)) • e 0 +
        (P.om.coef l q s (D.Phi s t x) / (B.nu κ N * l)) • e 1) 1 := by
    rfl
  constructor
  · rw [eth]
    refine (main 1 0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_one, one_mul]
    calc ‖D.Rhat t s‖ * (1 + |(B.nu κ N * ↑l)⁻¹|) * (C₁ * (1 + ‖D.Phi s t‖) ^ n * β)
        ≤ R * (1 + V) * (C₁ * (1 + |γ|) ^ n * β) := by gcongr
      _ ≤ R * (2 + V + W) * (C₁ * (1 + |γ|) ^ n * β) := by
          have : R * (1 + V) ≤ R * (2 + V + W) := by nlinarith
          gcongr
      _ = |R| * (C₁ * (1 + |γ|) ^ n) * (2 + V + W) * β := by rw [hRabs]; ring
  · rw [eom]
    refine (main (B.nu κ N * l) 1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hprod : |B.nu κ N * ↑l| * |(B.nu κ N * ↑l)⁻¹| ≤ 1 := by
      by_cases h0 : B.nu κ N * ↑l = 0
      · rw [h0]; simp
      · rw [← abs_mul, mul_inv_cancel₀ h0, abs_one]
    calc |B.nu κ N * ↑l| * (‖D.Rhat t s‖ * (1 + |(B.nu κ N * ↑l)⁻¹|)) * (C₁ *
        (1 + ‖D.Phi s t‖) ^ n * β)
        = (|B.nu κ N * ↑l| + |B.nu κ N * ↑l| * |(B.nu κ N * ↑l)⁻¹|) * ‖D.Rhat t s‖ *
            (C₁ * (1 + ‖D.Phi s t‖) ^ n * β) := by ring
      _ ≤ (W + 1) * R * (C₁ * (1 + |γ|) ^ n * β) := by gcongr
      _ ≤ (2 + V + W) * R * (C₁ * (1 + |γ|) ^ n * β) := by
          have : (W + 1) * R ≤ (2 + V + W) * R := by nlinarith
          gcongr
      _ = |R| * (C₁ * (1 + |γ|) ^ n) * (2 + V + W) * β := by rw [hRabs]; ring

/-- A `C^{n+1}` bound is also a `C^n` bound. -/
theorem reg_solOp_lip_aux_mono {n : ℕ} {g : R2 → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : Analysis.cnorm (n + 1) g ≤ ENNReal.ofReal b) : Analysis.cnorm n g ≤ ENNReal.ofReal b :=
  Analysis.cnorm_le_of_forall_le fun w hw x ↦
    Analysis.abs_iterPartial_le_of_cnorm_le hb h w (hw.trans (Nat.le_succ n)) x

/-- `PresDiff` bounds the difference of the coefficients `coef`, not only of the functions `g`. -/
private theorem reg_solOp_lip_aux_coefdiff {I : Set ℝ} {P₁ P₂ : Analysis.Pres} {n : ℕ}
    {βd : ℝ} (hβd : 0 ≤ βd)
    (hd : PresDiff I n βd P₁ P₂) (l : ℕ) (q : Fin 2) {s : ℝ} (hsI : s ∈ I) :
    Analysis.cnorm n (fun x ↦ P₁.coef l q s x - P₂.coef l q s x) ≤ ENNReal.ofReal βd := by
  by_cases hl : l ≤ P₁.L
  · have hl2 : l ≤ P₂.L := hd.1 ▸ hl
    have he : (fun x ↦ P₁.coef l q s x - P₂.coef l q s x) = fun x ↦
        P₁.g l q s x - P₂.g l q s x := by
      funext x; simp [Analysis.Pres.coef, hl, hl2]
    rw [he]; exact hd.2 l q s hsI
  · have hl2 : ¬ l ≤ P₂.L := hd.1 ▸ hl
    have he : (fun x ↦ P₁.coef l q s x - P₂.coef l q s x) = fun _ ↦ (0 : ℝ) := by
      funext x; simp [Analysis.Pres.coef, hl, hl2]
    rw [he]
    refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
    rw [Analysis.iterPartial_zero w]
    simpa using hβd

/-- The coefficients of a packaged presentation are supported in `K s`. -/
theorem reg_solOp_lip_aux_coefsupp {I : Set ℝ} {K : ℝ → Set R2} {Pq : Analysis.Pres}
    (hQ : PresPkg I K Pq)
    (l : ℕ) (q : Fin 2) {s : ℝ} (hsI : s ∈ I) : tsupport (Pq.coef l q s) ⊆ K s := by
  by_cases hl : l ≤ Pq.L
  · have he : Pq.coef l q s = Pq.g l q s := by
      funext x; simp [Analysis.Pres.coef, hl]
    rw [he]; exact hQ.supp l q s hsI
  · have he : Pq.coef l q s = fun _ ↦ (0 : ℝ) := by
      funext x; simp [Analysis.Pres.coef, hl]
    rw [he]; simp

/-- The seed length `p.ell` is positive. -/
theorem reg_solOp_lip_aux_ell (p : LayerParams) : 0 < p.ell := by
  unfold LayerParams.ell LayerParams.N
  exact Real.rpow_pos_of_pos (Real.exp_pos _) _

/-- Under `RegData` the flow cannot shrink a vector by more than `γ`: `‖x‖ ≤ γ ‖Φ(s, t) x‖`. -/
theorem reg_solOp_lip_aux_expand {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) {s t : ℝ} (hs : s ∈ Icc B.tIn τ)
    (ht : t ∈ Icc B.tIn τ) : ∀ x : R2, ‖x‖ ≤ γ * ‖D.Phi s t x‖ := by
  intro x
  have hc := h.Phi_cocycle t ht s hs t ht
  rw [h.Phi_id t ht] at hc
  have hx : x = D.Phi t s (D.Phi s t x) := by
    have := congrArg (fun L : R2 →L[ℝ] R2 ↦ L x) hc
    simpa using this.symm
  calc ‖x‖ = ‖D.Phi t s (D.Phi s t x)‖ := by rw [← hx]
    _ ≤ ‖D.Phi t s‖ * ‖D.Phi s t x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ γ * ‖D.Phi s t x‖ := by gcongr; exact h.Phi_bd t ht s hs

/-- A `C^n` bound for a combination `a u + b v + c w` of three smooth functions with known bounds.
-/
private theorem reg_solOp_lip_aux3 {n : ℕ} {u v w : R2 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) {bu bv bw : ℝ} (hbu : 0 ≤ bu) (hbv : 0 ≤ bv) (hbw : 0 ≤ bw)
    (h1 : Analysis.cnorm n u ≤ ENNReal.ofReal bu) (h2 : Analysis.cnorm n v ≤ ENNReal.ofReal bv)
    (h3 : Analysis.cnorm n w ≤ ENNReal.ofReal bw) (a b c : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ a * u x + b * v x + c * w x) ∧
    Analysis.cnorm n (fun x ↦ a * u x + b * v x + c * w x) ≤
      ENNReal.ofReal (|a| * bu + |b| * bv + |c| * bw) := by
  refine ⟨((contDiff_const.mul hu).add (contDiff_const.mul hv)).add (contDiff_const.mul hw), ?_⟩
  have ha : ContDiff ℝ n (fun x ↦ a * u x) :=
    contDiff_const.mul (hu.of_le (by exact_mod_cast le_top))
  have hb : ContDiff ℝ n (fun x ↦ b * v x) :=
    contDiff_const.mul (hv.of_le (by exact_mod_cast le_top))
  have hc : ContDiff ℝ n (fun x ↦ c * w x) :=
    contDiff_const.mul (hw.of_le (by exact_mod_cast le_top))
  have hab : ContDiff ℝ n (fun x ↦ a * u x + b * v x) := ha.add hb
  refine Analysis.cnorm_le_of_forall_le fun wd hwd x ↦ ?_
  simp only [Analysis.iterPartial_add hab hc wd hwd, Analysis.iterPartial_add ha hb wd hwd,
      Analysis.iterPartial_const_mul]
  have b1 := Analysis.abs_iterPartial_le_of_cnorm_le hbu h1 wd hwd x
  have b2 := Analysis.abs_iterPartial_le_of_cnorm_le hbv h2 wd hwd x
  have b3 := Analysis.abs_iterPartial_le_of_cnorm_le hbw h3 wd hwd x
  calc |a * iteratedPartialDeriv wd u x + b * iteratedPartialDeriv wd v x +
        c * iteratedPartialDeriv wd w x|
      ≤ |a * iteratedPartialDeriv wd u x| + |b * iteratedPartialDeriv wd v x| +
        |c * iteratedPartialDeriv wd w x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |a| * |iteratedPartialDeriv wd u x| + |b| * |iteratedPartialDeriv wd v x| +
        |c| * |iteratedPartialDeriv wd w x| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ |a| * bu + |b| * bv + |c| * bw := by gcongr

/-- A `C^n` bound for `d (S₁ + k S₂)` from bounds on `S₁` and `S₂`. -/
private theorem reg_solOp_lip_aux2 {n : ℕ} {S1 S2 : R2 → ℝ} (h1 : ContDiff ℝ ∞ S1)
    (h2 : ContDiff ℝ ∞ S2)
    {b1 b2 : ℝ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (c1 : Analysis.cnorm n S1 ≤ ENNReal.ofReal b1)
    (c2 : Analysis.cnorm n S2 ≤ ENNReal.ofReal b2) (d k : ℝ) :
    Analysis.cnorm n (fun x ↦ d * (S1 x + k * S2 x)) ≤ ENNReal.ofReal (|d| * (b1 + |k| * b2)) := by
  have hS1 : ContDiff ℝ n S1 := h1.of_le (by exact_mod_cast le_top)
  have hS2 : ContDiff ℝ n (fun x ↦ k * S2 x) :=
    contDiff_const.mul (h2.of_le (by exact_mod_cast le_top))
  refine Analysis.cnorm_le_of_forall_le fun wd hwd x ↦ ?_
  rw [Analysis.iterPartial_const_mul d _ wd]
  have e1 : (fun x ↦ S1 x + k * S2 x) = fun x ↦ S1 x + (fun y ↦ k * S2 y) x := rfl
  simp only [e1, Analysis.iterPartial_add hS1 hS2 wd hwd, Analysis.iterPartial_const_mul]
  have p1 := Analysis.abs_iterPartial_le_of_cnorm_le hb1 c1 wd hwd x
  have p2 := Analysis.abs_iterPartial_le_of_cnorm_le hb2 c2 wd hwd x
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg d)
  calc |iteratedPartialDeriv wd S1 x + k * iteratedPartialDeriv wd S2 x|
      ≤ |iteratedPartialDeriv wd S1 x| + |k| * |iteratedPartialDeriv wd S2 x| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul]
    _ ≤ b1 + |k| * b2 := by gcongr

/-- The difference of a matrix entry of two linear maps is bounded by the norm of their difference.
-/
theorem reg_solOp_lip_aux_entrysub (A₁ A₂ : R2 →L[ℝ] R2) (i j : Fin 2) :
    |A₁ (e i) j - A₂ (e i) j| ≤ ‖A₁ - A₂‖ := by
  have h := Layer.abs_apply_e_le_opNorm (A₁ - A₂) j i
  simpa using h

/-- The `C^n` difference bound for one entry of `solOpPair`, from the differences of the
propagators, of the flows and of the coefficients. -/
theorem reg_solOp_lip_aux_main {n : ℕ} {G1 G2 H1 H2 : R2 → ℝ} (hG1 : ContDiff ℝ ∞ G1)
    (hG2 : ContDiff ℝ ∞ G2)
    (hH1 : ContDiff ℝ ∞ H1) (hH2 : ContDiff ℝ ∞ H2) (Rm₁ Rm₂ A₁ A₂ : R2 →L[ℝ] R2)
    {KG Kd Ks δR : ℝ} (hKG : 0 ≤ KG) (hKd : 0 ≤ Kd) (hKs : 0 ≤ Ks)
    (hδR : ‖Rm₁ - Rm₂‖ ≤ δR)
    (g1 : Analysis.cnorm n (fun x ↦ G1 (A₁ x)) ≤ ENNReal.ofReal KG)
    (g2 : Analysis.cnorm n (fun x ↦ G2 (A₁ x)) ≤ ENNReal.ofReal KG)
    (d1 : Analysis.cnorm n (fun x ↦ G1 (A₁ x) - H1 (A₁ x)) ≤ ENNReal.ofReal Kd)
    (d2 : Analysis.cnorm n (fun x ↦ G2 (A₁ x) - H2 (A₁ x)) ≤ ENNReal.ofReal Kd)
    (s1 : Analysis.cnorm n (fun x ↦ H1 (A₁ x) - H1 (A₂ x)) ≤ ENNReal.ofReal Ks)
    (s2 : Analysis.cnorm n (fun x ↦ H2 (A₁ x) - H2 (A₂ x)) ≤ ENNReal.ofReal Ks)
    (c d : ℝ) (i : Fin 2) :
    Analysis.cnorm n (fun x ↦ d * Rm₁ ((G1 (A₁ x)) • e 0 + (G2 (A₁ x) / c) • e 1) i -
        d * Rm₂ ((H1 (A₂ x)) • e 0 + (H2 (A₂ x) / c) • e 1) i) ≤
      ENNReal.ofReal (|d| * (1 + |c⁻¹|) * (δR * KG + ‖Rm₂‖ * Kd + ‖Rm₂‖ * Ks)) := by
  have cu1 : ContDiff ℝ ∞ (fun x ↦ G1 (A₁ x)) := hG1.comp A₁.contDiff
  have cu2 : ContDiff ℝ ∞ (fun x ↦ G2 (A₁ x)) := hG2.comp A₁.contDiff
  have cv1 : ContDiff ℝ ∞ (fun x ↦ G1 (A₁ x) - H1 (A₁ x)) := cu1.sub (hH1.comp A₁.contDiff)
  have cv2 : ContDiff ℝ ∞ (fun x ↦ G2 (A₁ x) - H2 (A₁ x)) := cu2.sub (hH2.comp A₁.contDiff)
  have cw1 : ContDiff ℝ ∞ (fun x ↦ H1 (A₁ x) - H1 (A₂ x)) :=
    (hH1.comp A₁.contDiff).sub (hH1.comp A₂.contDiff)
  have cw2 : ContDiff ℝ ∞ (fun x ↦ H2 (A₁ x) - H2 (A₂ x)) :=
    (hH2.comp A₁.contDiff).sub (hH2.comp A₂.contDiff)
  obtain ⟨hS1s, hS1b⟩ := reg_solOp_lip_aux3 cu1 cv1 cw1 hKG hKd hKs g1 d1 s1
    (Rm₁ (e 0) i - Rm₂ (e 0) i) (Rm₂ (e 0) i) (Rm₂ (e 0) i)
  obtain ⟨hS2s, hS2b⟩ := reg_solOp_lip_aux3 cu2 cv2 cw2 hKG hKd hKs g2 d2 s2
    (Rm₁ (e 1) i - Rm₂ (e 1) i) (Rm₂ (e 1) i) (Rm₂ (e 1) i)
  have he : (fun x ↦ d * Rm₁ ((G1 (A₁ x)) • e 0 + (G2 (A₁ x) / c) • e 1) i -
        d * Rm₂ ((H1 (A₂ x)) • e 0 + (H2 (A₂ x) / c) • e 1) i) =
      fun x ↦
        d * (((Rm₁ (e 0) i - Rm₂ (e 0) i) * G1 (A₁ x) + Rm₂ (e 0) i * (G1 (A₁ x) - H1 (A₁ x)) +
          Rm₂ (e 0) i * (H1 (A₁ x) - H1 (A₂ x))) +
        c⁻¹ * ((Rm₁ (e 1) i - Rm₂ (e 1) i) * G2 (A₁ x) + Rm₂ (e 1) i * (G2 (A₁ x) - H2 (A₁ x)) +
          Rm₂ (e 1) i * (H2 (A₁ x) - H2 (A₂ x)))) := by
    funext x
    rw [reg_solOp_pkg_aux_lin, reg_solOp_pkg_aux_lin, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [he]
  refine (reg_solOp_lip_aux2 hS1s hS2s (by positivity) (by positivity) hS1b hS2b d c⁻¹).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have q0 : |Rm₁ (e 0) i - Rm₂ (e 0) i| ≤ δR := (reg_solOp_lip_aux_entrysub Rm₁ Rm₂ 0 i).trans hδR
  have q1 : |Rm₁ (e 1) i - Rm₂ (e 1) i| ≤ δR := (reg_solOp_lip_aux_entrysub Rm₁ Rm₂ 1 i).trans hδR
  have r0 := Layer.abs_apply_e_le_opNorm Rm₂ i 0
  have r1 := Layer.abs_apply_e_le_opNorm Rm₂ i 1
  have hA : |Rm₁ (e 0) i - Rm₂ (e 0) i| * KG + |Rm₂ (e 0) i| * Kd + |Rm₂ (e 0) i| * Ks ≤
      δR * KG + ‖Rm₂‖ * Kd + ‖Rm₂‖ * Ks := by gcongr
  have hB : |Rm₁ (e 1) i - Rm₂ (e 1) i| * KG + |Rm₂ (e 1) i| * Kd + |Rm₂ (e 1) i| * Ks ≤
      δR * KG + ‖Rm₂‖ * Kd + ‖Rm₂‖ * Ks := by gcongr
  calc |d| * (|Rm₁ (e 0) i - Rm₂ (e 0) i| * KG + |Rm₂ (e 0) i| * Kd + |Rm₂ (e 0) i| * Ks +
        |c⁻¹| * (|Rm₁ (e 1) i - Rm₂ (e 1) i| * KG + |Rm₂ (e 1) i| * Kd + |Rm₂ (e 1) i| * Ks))
      ≤ |d| * ((δR * KG + ‖Rm₂‖ * Kd + ‖Rm₂‖ * Ks) +
            |c⁻¹| * (δR * KG + ‖Rm₂‖ * Kd + ‖Rm₂‖ * Ks)) := by
        gcongr
    _ = |d| * (1 + |c⁻¹|) * (δR * KG + ‖Rm₂‖ * Kd + ‖Rm₂‖ * Ks) := by ring

/-- The solution operator is Lipschitz. There is a constant `L` such that, for two data sets with
`RegData` that are `δ`-close and two packaged presentations of size `β'` in `C^{n+1}` that differ by
`βd` in `C^n`, the outputs differ by at most `L (βd + β' δ)` in `C^n`. -/
theorem reg_solOp_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ (δ : ℝ), 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (P₁ P₂ : Pres2) (β' βd : ℝ), 0 ≤ β' → 0 ≤ βd →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) P₁.th →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) P₁.om →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P₂.th →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P₂.om →
      PresSize (Icc B₁.tIn τ) (n + 1) β' P₁.th → PresSize (Icc B₁.tIn τ) (n + 1) β' P₁.om →
      PresSize (Icc B₁.tIn τ) (n + 1) β' P₂.th → PresSize (Icc B₁.tIn τ) (n + 1) β' P₂.om →
      PresDiff (Icc B₁.tIn τ) n βd P₁.th P₂.th → PresDiff (Icc B₁.tIn τ) n βd P₁.om P₂.om →
      ∀ (q : Fin 2), ∀ s ∈ Icc B₁.tIn τ, ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ (Raw.solOp B₁ κ D₁ N s P₁).th.g l q t x -
          (Raw.solOp B₂ κ D₂ N s P₂).th.g l q t x) ≤
          ENNReal.ofReal (L * (βd + β' * δ)) ∧
        Analysis.cnorm n (fun x ↦ (Raw.solOp B₁ κ D₁ N s P₁).om.g l q t x -
          (Raw.solOp B₂ κ D₂ N s P₂).om.g l q t x) ≤
          ENNReal.ofReal (L * (βd + β' * δ)) := by
  obtain ⟨C₁, hC₁, hcomp⟩ := cnorm_compLinear_le n
  obtain ⟨C₂, hC₂, hsub⟩ := cnorm_compLinear_sub_le n
  obtain ⟨V, hV⟩ : ∃ v : ℝ, v = (|N| * Real.sqrt (κ / (2 * R)))⁻¹ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ v : ℝ, v = |N| * Real.sqrt |κ| * l := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ v : ℝ, v = |γ| * (|γ| * |p.ell|) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ v : ℝ, v = C₁ * (1 + |γ|) ^ n := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ v : ℝ, v = C₂ * (1 + |γ| + |γ|) ^ n * (1 + ρ) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  refine ⟨(2 + V + W) * (K₁ + |R| * K₁ + |R| * K₂), by positivity, ?_⟩
  intro B₁ B₂ D₁ D₂ τ _ htIn hAf h₁ h₂ δ hδ hD P₁ P₂ β' βd hβ' hβd hk1t hk1o hk2t hk2o
      hs1t hs1o hs2t hs2o
    hdt hdo q s hs t ht
  have hs₂ : s ∈ Icc B₂.tIn τ := by rw [← htIn]; exact hs
  have ht₂ : t ∈ Icc B₂.tIn τ := by rw [← htIn]; exact ht
  have hγ0 : (0 : ℝ) ≤ γ := zero_le_one.trans h₁.γ_one
  have hR0 : 0 ≤ R := h₁.R_nonneg
  have hRabs : |R| = R := abs_of_nonneg hR0
  have hγabs : |γ| = γ := abs_of_nonneg hγ0
  have hℓabs : |p.ell| = p.ell := abs_of_pos (reg_solOp_lip_aux_ell p)
  have hν : B₂.nu κ N = B₁.nu κ N := by simp [Layer.Background.nu, hAf]
  have hA₁ : ‖D₁.Phi s t‖ ≤ γ := h₁.Phi_bd s hs t ht
  have hA₂ : ‖D₂.Phi s t‖ ≤ γ := h₂.Phi_bd s hs₂ t ht₂
  have hRm₂ : ‖D₂.Rhat t s‖ ≤ R := h₂.Rhat_bd t ht₂ s hs₂
  have hdR : ‖D₁.Rhat t s - D₂.Rhat t s‖ ≤ δ := hD.Rhat t ht s hs
  have hdA : ‖D₁.Phi s t - D₂.Phi s t‖ ≤ δ := hD.Phi s hs t ht
  have hAf2 := reg_solOp_size_aux_Aflat h₁
  have hVl : |(B₁.nu κ N * l)⁻¹| ≤ V := hV ▸ reg_solOp_size_aux_nu_inv h₁.κ_pos h₁.Aflat hAf2 l
  have hWl : |B₁.nu κ N * l| ≤ W := hW ▸ reg_solOp_size_aux_nu h₁.κ_pos h₁.Aflat l
  obtain ⟨hG1s, hG1b'⟩ := reg_solOp_size_aux_coef hk1t hs1t hβ' l q hs
  obtain ⟨hG2s, hG2b'⟩ := reg_solOp_size_aux_coef hk1o hs1o hβ' l q hs
  obtain ⟨hH1s, hH1b'⟩ := reg_solOp_size_aux_coef hk2t hs2t hβ' l q hs
  obtain ⟨hH2s, hH2b'⟩ := reg_solOp_size_aux_coef hk2o hs2o hβ' l q hs
  have hG1b := reg_solOp_lip_aux_mono hβ' hG1b'
  have hG2b := reg_solOp_lip_aux_mono hβ' hG2b'
  have hd1 := reg_solOp_lip_aux_coefdiff hβd hdt l q hs
  have hd2 := reg_solOp_lip_aux_coefdiff hβd hdo l q hs
  have hsub2 := seedSupp_subset h₂ s hs₂
  have hH1supp : tsupport (P₂.th.coef l q s) ⊆ closedBall (0 : R2) (γ * p.ell) :=
    (reg_solOp_lip_aux_coefsupp hk2t l q hs).trans hsub2
  have hH2supp : tsupport (P₂.om.coef l q s) ⊆ closedBall (0 : R2) (γ * p.ell) :=
    (reg_solOp_lip_aux_coefsupp hk2o l q hs).trans hsub2
  have hex₁ := reg_solOp_lip_aux_expand h₁ hs ht
  have hex₂ := reg_solOp_lip_aux_expand h₂ hs₂ ht₂
  have hρ' : ρ = γ * (γ * p.ell) := by rw [hρ, hγabs, hℓabs]
  have hvan1 : ∀ x : R2, ρ < ‖x‖ → P₂.th.coef l q s (D₁.Phi s t x) = 0 ∧
      P₂.th.coef l q s (D₂.Phi s t x) = 0 :=
    fun x hx ↦ ⟨comp_eq_zero_of_support hγ0 hH1supp hex₁ x (hρ' ▸ hx),
      comp_eq_zero_of_support hγ0 hH1supp hex₂ x (hρ' ▸ hx)⟩
  have hvan2 : ∀ x : R2, ρ < ‖x‖ → P₂.om.coef l q s (D₁.Phi s t x) = 0 ∧
      P₂.om.coef l q s (D₂.Phi s t x) = 0 :=
    fun x hx ↦ ⟨comp_eq_zero_of_support hγ0 hH2supp hex₁ x (hρ' ▸ hx),
      comp_eq_zero_of_support hγ0 hH2supp hex₂ x (hρ' ▸ hx)⟩
  have hpow1 : C₁ * (1 + ‖D₁.Phi s t‖) ^ n ≤ K₁ := by rw [hK₁, hγabs]; gcongr
  have hpow2 : C₂ * (1 + ‖D₁.Phi s t‖ + ‖D₂.Phi s t‖) ^ n * (1 + ρ) ≤ K₂ := by
    rw [hK₂, hγabs]; gcongr
  have g1 : Analysis.cnorm n (fun x ↦ P₁.th.coef l q s (D₁.Phi s t x)) ≤ ENNReal.ofReal (K₁ * β') :=
    (hcomp _ hG1s (D₁.Phi s t) β' hβ' hG1b).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have g2 : Analysis.cnorm n (fun x ↦ P₁.om.coef l q s (D₁.Phi s t x)) ≤ ENNReal.ofReal (K₁ * β') :=
    (hcomp _ hG2s (D₁.Phi s t) β' hβ' hG2b).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have e1 : Analysis.cnorm n (fun x ↦
      P₁.th.coef l q s (D₁.Phi s t x) - P₂.th.coef l q s (D₁.Phi s t x)) ≤
      ENNReal.ofReal (K₁ * βd) :=
    (hcomp (fun y ↦ P₁.th.coef l q s y - P₂.th.coef l q s y) (hG1s.sub hH1s)
      (D₁.Phi s t) βd hβd hd1).trans
      (ENNReal.ofReal_le_ofReal (by gcongr))
  have e2 : Analysis.cnorm n (fun x ↦
      P₁.om.coef l q s (D₁.Phi s t x) - P₂.om.coef l q s (D₁.Phi s t x)) ≤
      ENNReal.ofReal (K₁ * βd) :=
    (hcomp (fun y ↦ P₁.om.coef l q s y - P₂.om.coef l q s y) (hG2s.sub hH2s)
      (D₁.Phi s t) βd hβd hd2).trans
      (ENNReal.ofReal_le_ofReal (by gcongr))
  have f1 : Analysis.cnorm n (fun x ↦
      P₂.th.coef l q s (D₁.Phi s t x) - P₂.th.coef l q s (D₂.Phi s t x)) ≤
      ENNReal.ofReal (K₂ * β' * δ) := by
    refine (hsub _ hH1s (D₁.Phi s t) (D₂.Phi s t) ρ β' hρ0 hβ' hH1b' hvan1).trans
        (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  have f2 : Analysis.cnorm n (fun x ↦
      P₂.om.coef l q s (D₁.Phi s t x) - P₂.om.coef l q s (D₂.Phi s t x)) ≤
      ENNReal.ofReal (K₂ * β' * δ) := by
    refine (hsub _ hH2s (D₁.Phi s t) (D₂.Phi s t) ρ β' hρ0 hβ' hH2b' hvan2).trans
        (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  have hKG0 : 0 ≤ K₁ * β' := by positivity
  have hKd0 : 0 ≤ K₁ * βd := by positivity
  have hKs0 : 0 ≤ K₂ * β' * δ := by positivity
  have main := (fun (d : ℝ) (i : Fin 2) ↦ reg_solOp_lip_aux_main hG1s hG2s hH1s hH2s (D₁.Rhat t s)
    (D₂.Rhat t s) (D₁.Phi s t) (D₂.Phi s t) hKG0 hKd0 hKs0 hdR g1 g2 e1 e2 f1 f2
      (B₁.nu κ N * l) d i)
  obtain ⟨Xb, hXb⟩ : ∃ v : ℝ, v = δ * (K₁ * β') + ‖D₂.Rhat t s‖ * (K₁ * βd) +
      ‖D₂.Rhat t s‖ * (K₂ * β' * δ) :=
    ⟨_, rfl⟩
  have hX0 : 0 ≤ Xb := by rw [hXb]; positivity
  have hβδ : 0 ≤ β' * δ := mul_nonneg hβ' hδ
  have hXle : Xb ≤ (K₁ + |R| * K₁ + |R| * K₂) * (βd + β' * δ) := by
    rw [hRabs]
    have a2 : ‖D₂.Rhat t s‖ * (K₁ * βd) ≤ R * K₁ * (βd + β' * δ) := by
      calc ‖D₂.Rhat t s‖ * (K₁ * βd) ≤ R * (K₁ * βd) := by gcongr
        _ = R * K₁ * βd := by ring
        _ ≤ R * K₁ * (βd + β' * δ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hβδ) (mul_nonneg hR0 hK₁0)
    have a3 : ‖D₂.Rhat t s‖ * (K₂ * β' * δ) ≤ R * K₂ * (βd + β' * δ) := by
      calc ‖D₂.Rhat t s‖ * (K₂ * β' * δ) ≤ R * (K₂ * β' * δ) := by gcongr
        _ = R * K₂ * (β' * δ) := by ring
        _ ≤ R * K₂ * (βd + β' * δ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hβd) (mul_nonneg hR0 hK₂0)
    calc Xb = δ * (K₁ * β') + ‖D₂.Rhat t s‖ * (K₁ * βd) + ‖D₂.Rhat t s‖ * (K₂ * β' * δ) := hXb
      _ ≤ K₁ * (βd + β' * δ) + R * K₁ * (βd + β' * δ) + R * K₂ * (βd + β' * δ) := by linarith
      _ = (K₁ + R * K₁ + R * K₂) * (βd + β' * δ) := by ring
  have eth : (fun x ↦ (Raw.solOp B₁ κ D₁ N s P₁).th.g l q t x -
      (Raw.solOp B₂ κ D₂ N s P₂).th.g l q t x) =
      fun x ↦ (1 : ℝ) * D₁.Rhat t s ((P₁.th.coef l q s (D₁.Phi s t x)) • e 0 +
          (P₁.om.coef l q s (D₁.Phi s t x) / (B₁.nu κ N * l)) • e 1) 0 -
        (1 : ℝ) * D₂.Rhat t s ((P₂.th.coef l q s (D₂.Phi s t x)) • e 0 +
          (P₂.om.coef l q s (D₂.Phi s t x) / (B₁.nu κ N * l)) • e 1) 0 := by
    funext x
    simp only [Raw.solOp, Raw.solOpPair, KinData.backLabel, one_mul, hν]
  have eom : (fun x ↦ (Raw.solOp B₁ κ D₁ N s P₁).om.g l q t x -
      (Raw.solOp B₂ κ D₂ N s P₂).om.g l q t x) =
      fun x ↦ (B₁.nu κ N * l) * D₁.Rhat t s ((P₁.th.coef l q s (D₁.Phi s t x)) • e 0 +
          (P₁.om.coef l q s (D₁.Phi s t x) / (B₁.nu κ N * l)) • e 1) 1 -
        (B₁.nu κ N * l) * D₂.Rhat t s ((P₂.th.coef l q s (D₂.Phi s t x)) • e 0 +
          (P₂.om.coef l q s (D₂.Phi s t x) / (B₁.nu κ N * l)) • e 1) 1 := by
    funext x
    simp only [Raw.solOp, Raw.solOpPair, KinData.backLabel, hν]
  constructor
  · rw [eth]
    refine (main 1 0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_one, one_mul, ← hXb]
    calc (1 + |(B₁.nu κ N * ↑l)⁻¹|) * Xb ≤
          (1 + V) * ((K₁ + |R| * K₁ + |R| * K₂) * (βd + β' * δ)) := by gcongr
      _ ≤ (2 + V + W) * ((K₁ + |R| * K₁ + |R| * K₂) * (βd + β' * δ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = (2 + V + W) * (K₁ + |R| * K₁ + |R| * K₂) * (βd + β' * δ) := by ring
  · rw [eom]
    refine (main (B₁.nu κ N * l) 1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hXb]
    have hprod : |B₁.nu κ N * ↑l| * |(B₁.nu κ N * ↑l)⁻¹| ≤ 1 := by
      by_cases h0 : B₁.nu κ N * ↑l = 0
      · rw [h0]; simp
      · rw [← abs_mul, mul_inv_cancel₀ h0, abs_one]
    calc |B₁.nu κ N * ↑l| * (1 + |(B₁.nu κ N * ↑l)⁻¹|) * Xb
        = (|B₁.nu κ N * ↑l| + |B₁.nu κ N * ↑l| * |(B₁.nu κ N * ↑l)⁻¹|) * Xb := by ring
      _ ≤ (W + 1) * ((K₁ + |R| * K₁ + |R| * K₂) * (βd + β' * δ)) := by gcongr
      _ ≤ (2 + V + W) * ((K₁ + |R| * K₁ + |R| * K₂) * (βd + β' * δ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = (2 + V + W) * (K₁ + |R| * K₁ + |R| * K₂) * (βd + β' * δ) := by ring

end Evolution
end BoussinesqBlowup

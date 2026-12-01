/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PresentationCalculus
import BoussinesqBlowup.Layer.Regularity.RecipeReg
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Layer.TimeRates.Core.Propagator.Leibniz

/-!
# Time rows of the propagator

The propagator `solOp` carries time rows of its data to time rows of its output
(`LayerKin.solOp_timeRows`, `timeRows_solOp`), which gives the rows of the main piece
(`LayerKin.timeRows_mainPiece`). The proof transports time rows along the linear label flow
(`timeRows_solOp_aux_transport`) and bounds the time derivatives of the ramp and the seed profile.
The time rows of presentations and the Leibniz rule are in
`BoussinesqBlowup.Layer.TimeRates.Core.Propagator.Leibniz`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- `CoefTimeRows` is monotone in the row bound. -/
private theorem timeRows_mul_dot_aux_mono {J : Set ℝ} {S : Set R2} {u : ℝ → R2 → ℝ} {jm : ℕ}
    {B B' : ℕ → ℕ → ℝ → ℝ}
    (hu : CoefTimeRows J S u jm B) (h : ∀ j' k t, B j' k t ≤ B' j' k t) :
      CoefTimeRows J S u jm B' :=
  ⟨hu.1, fun j' hj' k t ht ↦ (hu.2 j' hj' k t ht).trans (ENNReal.ofReal_le_ofReal (h j' k t))⟩

/-- The zero function has zero time rows. -/
private theorem timeRows_mul_dot_aux_zero (J : Set ℝ) (jm : ℕ) :
    CoefTimeRows J univ (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) jm (fun _ _ _ ↦ 0) :=
  ⟨contDiffOn_const, fun j' _ k t _ ↦ by
    rw [Analysis.cnormOn_univ]; exact timeRows_neg_Ppos_aux_zero J j' k t 0⟩

/-- `CoefTimeRows` of a product: rows `rowConv B B'`. -/
private theorem timeRows_mul_dot_aux_mul {a b : ℝ} (hab : a < b) {u v : ℝ → R2 → ℝ} {jm : ℕ}
    {B B' : ℕ → ℕ → ℝ → ℝ}
    (hB : ∀ i k t, 0 ≤ B i k t) (hB' : ∀ i k t, 0 ≤ B' i k t)
    (hu : CoefTimeRows (Icc a b) univ u jm B) (hv : CoefTimeRows (Icc a b) univ v jm B') :
    CoefTimeRows (Icc a b) univ (fun t x ↦ u t x * v t x) jm (rowConv B B') := by
  have h := timeRows_mul_fun hab u v hu.1 hv.1 jm B B' hB hB'
    (fun i hi k t ht ↦ by rw [← Analysis.cnormOn_univ]; exact hu.2 i hi k t ht)
    (fun i hi k t ht ↦ by rw [← Analysis.cnormOn_univ]; exact hv.2 i hi k t ht)
  exact ⟨h.1, fun j' hj' k t ht ↦ by rw [Analysis.cnormOn_univ]; exact h.2 j' hj' k t ht⟩

/-- `CoefTimeRows` of a sum: rows `B + B'`. -/
private theorem timeRows_mul_dot_aux_add {a b : ℝ} (hab : a < b) {u v : ℝ → R2 → ℝ} {jm : ℕ}
    {B B' : ℕ → ℕ → ℝ → ℝ}
    (hB : ∀ i k t, 0 ≤ B i k t) (hB' : ∀ i k t, 0 ≤ B' i k t)
    (hu : CoefTimeRows (Icc a b) univ u jm B) (hv : CoefTimeRows (Icc a b) univ v jm B') :
    CoefTimeRows (Icc a b) univ (fun t x ↦ u t x + v t x) jm (fun j' k t ↦
      B j' k t + B' j' k t) := by
  have h := timeRows_add_aux_sum2 hab u v hu.1 hv.1 jm B B' hB hB'
    (fun i hi k t ht ↦ by rw [← Analysis.cnormOn_univ]; exact hu.2 i hi k t ht)
    (fun i hi k t ht ↦ by rw [← Analysis.cnormOn_univ]; exact hv.2 i hi k t ht)
  exact ⟨h.1, fun j' hj' k t ht ↦ by rw [Analysis.cnormOn_univ]; exact h.2 j' hj' k t ht⟩

/-- `CoefTimeRows` of a constant multiple `c u`: rows `|c| B`. -/
private theorem timeRows_mul_dot_aux_const {a b : ℝ} (c : ℝ) {u : ℝ → R2 → ℝ} {jm : ℕ}
    {B : ℕ → ℕ → ℝ → ℝ}
    (hu : CoefTimeRows (Icc a b) univ u jm B) :
    CoefTimeRows (Icc a b) univ (fun t x ↦ c * u t x) jm (fun j' k t ↦ |c| * B j' k t) := by
  refine ⟨contDiffOn_const.mul hu.1, fun j' hj' k t ht ↦ ?_⟩
  have hfun : (fun x ↦ iteratedDerivWithin j' (fun s ↦ c * u s x) (Icc a b) t) =
      fun x ↦ c * iteratedDerivWithin j' (fun s ↦ u s x) (Icc a b) t := by norm_num
  rw [hfun]
  exact Evolution.cnormOn_const_mul_le c (hu.2 j' hj' k t ht)

/-- `CoefTimeRows` of a finite sum: the sum of the rows. -/
private theorem timeRows_mul_dot_aux_sum {ι : Type*} {a b : ℝ} (hab : a < b) (s : Finset ι)
    (u : ι → ℝ → R2 → ℝ) (jm : ℕ)
    (B : ι → ℕ → ℕ → ℝ → ℝ) (hB : ∀ i ∈ s, ∀ j' k t, 0 ≤ B i j' k t)
    (hu : ∀ i ∈ s, CoefTimeRows (Icc a b) univ (u i) jm (B i)) :
    CoefTimeRows (Icc a b) univ (fun t x ↦ ∑ i ∈ s, u i t x) jm
      (fun j' k t ↦ ∑ i ∈ s, B i j' k t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact timeRows_mul_dot_aux_zero _ jm
  | insert i₀ s hi₀ ih =>
    have hfun : (fun t x ↦ ∑ i ∈ insert i₀ s, u i t x) = fun t x ↦ u i₀ t x + ∑ i ∈ s, u i t x := by
      grind
    rw [hfun]
    have hs : ∀ i ∈ s, i ∈ insert i₀ s := fun i hi ↦ Finset.mem_insert_of_mem hi
    have h0 : i₀ ∈ insert i₀ s := Finset.mem_insert_self i₀ s
    have h := timeRows_mul_dot_aux_add hab (hB i₀ h0) (fun j' k t ↦ Finset.sum_nonneg fun i hi ↦
        hB i (hs i hi) j' k t)
      (hu i₀ h0) (ih (fun i hi ↦ hB i (hs i hi)) (fun i hi ↦ hu i (hs i hi)))
    exact timeRows_mul_dot_aux_mono h (fun j' k t ↦ by rw [Finset.sum_insert hi₀])

/-- `rowConv` of nonnegative rows is nonnegative. -/
theorem timeRows_mul_dot_aux_rc_nonneg {A A' : ℕ → ℕ → ℝ → ℝ} (hA : ∀ i k t, 0 ≤ A i k t)
    (hA' : ∀ i k t, 0 ≤ A' i k t)
    (j' k : ℕ) (t : ℝ) : 0 ≤ rowConv A A' j' k t :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) k)) (hA i k t))
      (hA' (j' - i) k t)

/-- Restricting to a subinterval `[a', b]` does not change the iterated time derivatives of a smooth
function. -/
theorem timeRows_solOp_aux_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a a' b : ℝ} (haa : a ≤ a')
    (hab : a' < b) {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Icc a b)) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a' b) :
    iteratedDerivWithin n f (Icc a' b) t = iteratedDerivWithin n f (Icc a b) t := by
  have hsub : Icc a' b ⊆ Icc a b := Icc_subset_Icc_left haa
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab)
      (uniqueDiffOn_Icc (lt_of_le_of_lt haa hab))
      (hf.of_le (by exact_mod_cast le_top)) ht,
    ← iteratedDerivWithin_eq_iteratedFDerivWithin]

/-- Time derivatives commute with evaluation of a time dependent linear map at a fixed vector and
component. -/
private theorem timeRows_solOp_aux_eval (Ψ : ℝ → R2 →L[ℝ] R2) {a b : ℝ} (hab : a < b)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Icc a b))
    (x : R2) (m : Fin 2) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin n (fun σ ↦ Ψ σ x m) (Icc a b) t =
      (iteratedDerivWithin n Ψ (Icc a b) t) x m := by
  have h :=
    timeRows_Xt_aux_clm (n := n)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).comp (ContinuousLinearMap.apply ℝ R2 x))
    ((hΨ t ht).of_le (by exact_mod_cast le_top)) (uniqueDiffOn_Icc hab) ht
  exact h

/-- The partial derivative of a component of a linear map is the constant `T eᵢ`. -/
private theorem timeRows_solOp_aux_linPd (T : R2 →L[ℝ] R2) (m i : Fin 2) :
    ∂[i] (fun x ↦ T x m) = fun _ ↦ T (e i) m := by
  funext x
  unfold PDE.partialDeriv
  have h : (fun x ↦ T x m) = ⇑((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).comp T) := by rfl
  rw [h, ContinuousLinearMap.fderiv]
  rfl

/-- On the ball of radius `r`, a component of a linear map has `C^k` norm at most `‖T‖ (r + 1)`. -/
private theorem timeRows_solOp_aux_linCnorm (T : R2 →L[ℝ] R2) (m : Fin 2) {r : ℝ}
    (hr : 0 ≤ r) (k : ℕ) :
    Analysis.cnormOn (Metric.ball (0 : R2) r) k (fun x ↦ T x m) ≤
      ENNReal.ofReal (‖T‖ * (r + 1)) := by
  refine Analysis.cnormOn_le_of_forall fun w _ x hx ↦ ?_
  have hx' : ‖x‖ ≤ r := by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
  rcases w.eq_nil_or_concat with rfl | ⟨u, l, rfl⟩
  · change |T x m| ≤ ‖T‖ * (r + 1)
    calc |T x m| ≤ ‖T x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (T x) m
      _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ ‖T‖ * (r + 1) := by gcongr; linarith
  · rw [List.concat_eq_append, Analysis.iterPartial_append]
    change |iteratedPartialDeriv u (∂[l] (fun x ↦ T x m)) x| ≤ _
    rw [timeRows_solOp_aux_linPd]
    rcases eq_or_ne u [] with rfl | hu
    · change |T (e l) m| ≤ ‖T‖ * (r + 1)
      have he : ‖(e l : R2)‖ = 1 := by simp [e]
      calc |T (e l) m| ≤
            ‖T (e l)‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (T (e l)) m
        _ ≤ ‖T‖ * ‖(e l : R2)‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (r + 1) := by rw [he]; gcongr; linarith
    · rw [Analysis.iterPartial_const _ u hu, abs_zero]; positivity

/-- Time rows of a component of a smooth family of linear maps on the ball of radius `r`:
`‖∂ₜ^i Ψ‖ (r + 1)`. -/
private theorem timeRows_solOp_aux_linRows (Ψ : ℝ → R2 →L[ℝ] R2) {a b : ℝ} (hab : a < b)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Icc a b))
    (m : Fin 2) {r : ℝ} (hr : 0 ≤ r) (jm : ℕ) :
    CoefTimeRows (Icc a b) (Metric.ball (0 : R2) r) (fun t x ↦ Ψ t x m) jm
      (fun i _ t ↦ ‖iteratedDerivWithin i Ψ (Icc a b) t‖ * (r + 1)) := by
  refine ⟨?_, fun j' _ k t ht ↦ ?_⟩
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2 m) (Icc a b ×ˢ univ)
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1) (Icc a b ×ˢ univ) :=
      hΨ.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (Icc a b ×ˢ univ) :=
      h1.clm_apply contDiffOn_snd
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).contDiff.comp_contDiffOn h2
  · have hfun : (fun x ↦ iteratedDerivWithin j' (fun s ↦ Ψ s x m) (Icc a b) t) =
        fun x ↦ (iteratedDerivWithin j' Ψ (Icc a b) t) x m := by
      funext x; exact timeRows_solOp_aux_eval Ψ hab hΨ x m j' ht
    rw [hfun]
    exact timeRows_solOp_aux_linCnorm _ m hr k

/-- Time rows of a one harmonic presentation `⟨0, F⟩` are the joint smoothness and time row bounds
of `F`. -/
private theorem timeRows_solOp_aux_pack {J : Set ℝ} {F : ℝ → R2 → ℝ} {jm : ℕ} {A : ℕ → ℕ → ℝ → ℝ} :
    PresTimeRows J (⟨0, fun _ _ ↦ F⟩ : Analysis.Pres) jm A ↔
      (EnvSmooth J F ∧ ∀ j' ≤ jm, ∀ (k : ℕ), ∀ t ∈ J,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ F s x) J t) ≤
          ENNReal.ofReal (A j' k t)) :=
  ⟨fun h ↦ ⟨h.1 0 0, fun j' hj' k t ht ↦ h.2 j' hj' k t ht 0 0⟩,
   fun h ↦ ⟨fun _ _ ↦ h.1, fun j' hj' k t ht _ _ ↦ h.2 j' hj' k t ht⟩⟩

/-- Time rows of a product `F c` where `c` has rows only on a set `S` containing the supports of
`F`: rows `rowConv Ac A` everywhere. -/
private theorem timeRows_solOp_aux_mulLoc {a b : ℝ} (hab : a < b) (S : Set R2)
    (c F : ℝ → R2 → ℝ) (jm : ℕ)
    (Ac A : ℕ → ℕ → ℝ → ℝ) (hAc : ∀ i k t, 0 ≤ Ac i k t) (hA : ∀ i k t, 0 ≤ A i k t)
    (hc : CoefTimeRows (Icc a b) S c jm Ac) (hF : CoefTimeRows (Icc a b) univ F jm A)
    (hsupp : ∀ t ∈ Icc a b, tsupport (F t) ⊆ S) :
    CoefTimeRows (Icc a b) univ (fun t x ↦ F t x * c t x) jm (rowConv Ac A) := by
  have hP : PresTimeRows (Icc a b) (⟨0, fun _ _ ↦ F⟩ : Analysis.Pres) jm A :=
    timeRows_solOp_aux_pack.2 ⟨hF.1, fun j' hj' k t ht ↦ by
      rw [← Analysis.cnormOn_univ]; exact hF.2 j' hj' k t ht⟩
  have h := timeRows_smulFun hab S c _ jm Ac A hAc hA hc hP (fun _ _ t ht ↦ hsupp t ht)
  change PresTimeRows (Icc a b) (⟨0, fun _ _ ↦ fun t x ↦ c t x * F t x⟩ : Analysis.Pres) jm
      (rowConv Ac A) at h
  have h' := timeRows_solOp_aux_pack.1 h
  refine ⟨?_, fun j' hj' k t ht ↦ ?_⟩
  · have : (fun t x ↦ F t x * c t x) = fun t x ↦ c t x * F t x := by funext t x; ring
    rw [this]; exact h'.1
  · have : (fun x ↦ iteratedDerivWithin j' (fun s ↦ F s x * c s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin j' (fun s ↦ c s x * F s x) (Icc a b) t := by grind
    rw [this, Analysis.cnormOn_univ]; exact h'.2 j' hj' k t ht

/-- A function supported in the ball of radius `ρ`, composed with an invertible linear map whose
inverse has norm at most `MΦ ≥ 1`, is supported in the ball of radius `MΦ ρ + 1`. -/
private theorem timeRows_solOp_aux_supp {ψ : R2 → ℝ} {ρ MΦ : ℝ} (hM : 1 ≤ MΦ)
    (hψ : tsupport ψ ⊆ Metric.ball 0 ρ) (A Ai : R2 →L[ℝ] R2) (hinv : ∀ x, Ai (A x) = x)
    (hAi : ‖Ai‖ ≤ MΦ) :
    tsupport (fun x ↦ ψ (A x)) ⊆ Metric.ball 0 (MΦ * ρ + 1) := by
  have hsub : Function.support (fun x ↦ ψ (A x)) ⊆ Metric.closedBall 0 (MΦ * ρ) := by
    intro x hx
    rw [Function.mem_support] at hx
    have hy : A x ∈ Metric.ball (0 : R2) ρ := hψ (subset_tsupport _ (Function.mem_support.2 hx))
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Metric.mem_closedBall, dist_zero_right, ← hinv x]
    calc ‖Ai (A x)‖ ≤ ‖Ai‖ * ‖A x‖ := Ai.le_opNorm _
      _ ≤ MΦ * ρ := mul_le_mul hAi hy.le (norm_nonneg _) (by linarith)
  exact (closure_minimal hsub Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by linarith))

/-- Chain rule in time: `∂ₜ φ(Ψ(t) x) = Σ_m ∂_m φ(Ψ(t) x) (∂ₜΨ x)_m`. -/
private theorem timeRows_solOp_aux_chain {φ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (Ψ : ℝ → R2 →L[ℝ] R2) {a b : ℝ}
    (hab : a < b) (hΨ : ContDiffOn ℝ ∞ Ψ (Icc a b)) (x : R2) {σ : ℝ} (hσ : σ ∈ Icc a b) :
    derivWithin (fun σ ↦ φ (Ψ σ x)) (Icc a b) σ =
      ∑ m : Fin 2, ∂[m] φ (Ψ σ x) * (derivWithin Ψ (Icc a b) σ) x m := by
  have hU := uniqueDiffOn_Icc hab
  have hΨd : HasDerivWithinAt Ψ (derivWithin Ψ (Icc a b) σ) (Icc a b) σ :=
    ((hΨ σ hσ).differentiableWithinAt (by simp)).hasDerivWithinAt
  have h1 : HasDerivWithinAt (fun σ ↦ Ψ σ x) ((derivWithin Ψ (Icc a b) σ) x) (Icc a b) σ := by
    have h := hΨd.clm_apply (hasDerivWithinAt_const σ (Icc a b) x)
    simpa using h
  have hφd : HasFDerivAt φ (fderiv ℝ φ (Ψ σ x)) (Ψ σ x) :=
    ((hφ.differentiable (by simp)) _).hasFDerivAt
  have h2 : HasDerivWithinAt (fun σ ↦ φ (Ψ σ x))
      ((fderiv ℝ φ (Ψ σ x)) ((derivWithin Ψ (Icc a b) σ) x)) (Icc a b) σ :=
    hφd.comp_hasDerivWithinAt σ h1
  rw [h2.derivWithin (hU σ hσ)]
  set v := (derivWithin Ψ (Icc a b) σ) x
  conv_lhs => rw [Analysis.R11_dw_aux_basis v]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Fin.sum_univ_two]
  unfold PDE.partialDeriv
  change v 0 * (fderiv ℝ φ (Ψ σ x)) (EuclideanSpace.single 0 (1 : ℝ)) +
      v 1 * (fderiv ℝ φ (Ψ σ x)) (EuclideanSpace.single 1 (1 : ℝ)) = _
  ring

/-- `CoefTimeRows` is monotone in the bound on the orders and times where it is used. -/
private theorem timeRows_solOp_aux_monoOn {a b : ℝ} {S : Set R2} {u : ℝ → R2 → ℝ} {jm : ℕ}
    {B B' : ℕ → ℕ → ℝ → ℝ}
    (hu : CoefTimeRows (Icc a b) S u jm B)
    (h : ∀ j' ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b, B j' k t ≤ B' j' k t) :
    CoefTimeRows (Icc a b) S u jm B' :=
  ⟨hu.1, fun j' hj' k t ht ↦
    (hu.2 j' hj' k t ht).trans (ENNReal.ofReal_le_ofReal (h j' hj' k t ht))⟩

/-- Exponent bookkeeping for the induction of `timeRows_solOp_aux_transport`:
`(i + 3)² + 2 (n - i + k + 2)² + (n + k + 1) ≤ 2 (n + k + 3)²`. -/
private theorem timeRows_solOp_aux_stepExp (n k i : ℕ) (hi : i ≤ n) :
    (i + 3) ^ 2 + 2 * (n - i + k + 2) ^ 2 + (n + k + 1) ≤ 2 * (n + k + 3) ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  nlinarith

/-- Arithmetic step of the induction of `timeRows_solOp_aux_transport`: the Leibniz convolution of
the flow rows with the rows at order `n` is below the rows at order `n + 1`. -/
private theorem timeRows_solOp_aux_stepArith (c₁ L MΦ ρ : ℝ) (hc : 9 ≤ c₁) (hL : 1 ≤ L)
    (hM : 1 ≤ MΦ) (hρ : 0 ≤ ρ)
    (b : ℕ → ℝ) (hb0 : ∀ k, 0 ≤ b k) (hb : Monotone b) (n k : ℕ) (t : ℝ) :
    2 * rowConv (fun a _ _ ↦ rowG c₁ (a + 1) * L ^ (a + 1) * MΦ * (2 * MΦ * (1 + ρ)))
        (fun d k _ ↦ rowG (c₁ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) *
          (1 + ρ) ^ d * b (k + d + 1)) n k t ≤
      rowG (c₁ ^ 2) (n + 1 + k) * L ^ (n + 1) * MΦ ^ (k + 2 * (n + 1)) * (1 + ρ) ^ (n + 1) *
        b (k + (n + 1)) := by
  have hc1 : 1 ≤ c₁ := by linarith
  have hρ1 : 1 ≤ 1 + ρ := by linarith
  set X : ℝ := L ^ (n + 1) * MΦ ^ (k + 2 * (n + 1)) * (1 + ρ) ^ (n + 1) * b (k + (n + 1)) with hX
  have hX0 : 0 ≤ X := by rw [hX]; have := hb0 (k + (n + 1)); positivity
  set E : ℕ := 2 * (n + k + 3) ^ 2 with hE
  set D : ℕ := n + k + 1 with hD
  have hDE : D ≤ E := by rw [hE, hD]; nlinarith
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * 2 ^ k * (rowG c₁ (i + 1) * L ^ (i + 1) * MΦ * (2 * MΦ * (1 + ρ))) *
        (rowG (c₁ ^ 2) (n - i + k) * L ^ (n - i) * MΦ ^ (k + 2 * (n - i)) * (1 + ρ) ^
          (n - i) * b (k + (n - i) + 1)) ≤
      (n.choose i : ℝ) * 2 ^ k * 2 * c₁ ^ (E - D) * X := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hcc : rowG c₁ (i + 1) * rowG (c₁ ^ 2) (n - i + k) ≤ c₁ ^ (E - D) := by
      unfold rowG
      rw [← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ hc1 ?_
      have h := timeRows_solOp_aux_stepExp n k i hin
      rw [hE, hD]
      have e1 : i + 1 + 2 = i + 3 := by ring
      rw [e1]
      omega
    have hLp : L ^ (i + 1) * L ^ (n - i) = L ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    have hMp : MΦ * MΦ * MΦ ^ (k + 2 * (n - i)) ≤ MΦ ^ (k + 2 * (n + 1)) := by
      rw [← pow_two, ← pow_add]
      exact pow_le_pow_right₀ hM (by omega)
    have hρp : (1 + ρ) * (1 + ρ) ^ (n - i) ≤ (1 + ρ) ^ (n + 1) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hρ1 (by omega)
    have hbp : b (k + (n - i) + 1) ≤ b (k + (n + 1)) := hb (by omega)
    calc (n.choose i : ℝ) * 2 ^ k * (rowG c₁ (i + 1) * L ^ (i + 1) * MΦ * (2 * MΦ * (1 + ρ))) *
          (rowG (c₁ ^ 2) (n - i + k) * L ^ (n - i) * MΦ ^ (k + 2 * (n - i)) * (1 + ρ) ^
            (n - i) * b (k + (n - i) + 1))
        = (n.choose i : ℝ) * 2 ^ k * 2 * (rowG c₁ (i + 1) * rowG (c₁ ^ 2) (n - i + k)) *
            ((L ^ (i + 1) * L ^ (n - i)) * (MΦ * MΦ * MΦ ^ (k + 2 * (n - i))) *
              ((1 + ρ) * (1 + ρ) ^ (n - i)) *
              b (k + (n - i) + 1)) := by ring
      _ ≤ (n.choose i : ℝ) * 2 ^ k * 2 * c₁ ^ (E - D) * X := by
          rw [hLp, hX]
          have h1 : (L ^ (n + 1)) * (MΦ * MΦ * MΦ ^ (k + 2 * (n - i))) *
              ((1 + ρ) * (1 + ρ) ^ (n - i)) * b (k + (n - i) + 1) ≤
              L ^ (n + 1) * MΦ ^ (k + 2 * (n + 1)) * (1 + ρ) ^ (n + 1) * b (k + (n + 1)) := by
            have := hb0 (k + (n - i) + 1)
            gcongr
          have h0 : 0 ≤ (L ^ (n + 1)) * (MΦ * MΦ * MΦ ^ (k + 2 * (n - i))) *
              ((1 + ρ) * (1 + ρ) ^ (n - i)) * b (k + (n - i) + 1) := by
            have := hb0 (k + (n - i) + 1); positivity
          gcongr
  unfold rowConv
  calc 2 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 2 ^ k *
          (rowG c₁ (i + 1) * L ^ (i + 1) * MΦ * (2 * MΦ * (1 + ρ))) *
          (rowG (c₁ ^ 2) (n - i + k) * L ^ (n - i) * MΦ ^ (k + 2 * (n - i)) * (1 + ρ) ^
            (n - i) * b (k + (n - i) + 1))
      ≤ 2 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 2 ^ k * 2 * c₁ ^ (E - D) * X :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = 4 * 2 ^ k * ((∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ))) * c₁ ^ (E - D) * X := by
        simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 4 * 2 ^ k * 2 ^ n * c₁ ^ (E - D) * X := by
        have h : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [h]
    _ ≤ c₁ ^ D * c₁ ^ (E - D) * X := by
        have h4 : (4 : ℝ) * 2 ^ k * 2 ^ n ≤ c₁ ^ D := by
          rw [hD]
          calc (4 : ℝ) * 2 ^ k * 2 ^ n = 4 * 2 ^ (n + k) := by rw [pow_add]; ring
            _ ≤ 9 * 9 ^ (n + k) := by gcongr <;> norm_num
            _ = 9 ^ (n + k + 1) := by rw [pow_succ]; ring
            _ ≤ c₁ ^ (n + k + 1) := pow_le_pow_left₀ (by norm_num) hc _
        gcongr
    _ = rowG (c₁ ^ 2) (n + 1 + k) * L ^ (n + 1) * MΦ ^ (k + 2 * (n + 1)) * (1 + ρ) ^ (n + 1) *
        b (k + (n + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hDE, hX]
        unfold rowG
        rw [← pow_mul, hE]
        have : n + 1 + k + 2 = n + k + 3 := by ring
        rw [this]; ring

/-- Time rows of a function transported by the linear flow: for `φ` smooth, supported in the ball of
radius `ρ`, with `C^k` bounds `bφ k`, and a flow `Φ` with rows `rowG c₁ i L ^ i MΦ`, the composition
`φ(Φ(t) x)` is jointly smooth with rows
`rowG (c₁²) (n + k) L ^ n MΦ ^ (k + 2n) (1 + ρ) ^ n bφ (k + n + 1)` up to order `jm`. Each time
derivative costs a factor `L` and some powers of `MΦ`. -/
private theorem timeRows_solOp_aux_transport {a b : ℝ} (hab : a < b) (Φst Φts : ℝ → R2 →L[ℝ] R2)
    (hC : ContDiffOn ℝ ∞ Φst (Icc a b)) (hinv : ∀ t ∈ Icc a b, ∀ x, Φts t (Φst t x) = x)
    (c₁ L MΦ ρ : ℝ) (hc : 9 ≤ c₁) (hL : 1 ≤ L) (hM : 1 ≤ MΦ) (hρ : 0 ≤ ρ)
    (hΦb : ∀ t ∈ Icc a b, ‖Φst t‖ ≤ MΦ ∧ ‖Φts t‖ ≤ MΦ) (jm : ℕ)
    (hrows : ∀ i ≤ jm, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i Φst (Icc a b) t‖ ≤
      rowG c₁ i * L ^ i * MΦ) :
    ∀ n ≤ jm, ∀ (φ : R2 → ℝ) (bφ : ℕ → ℝ), ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball 0 ρ →
      (∀ k, 0 ≤ bφ k) → Monotone bφ → (∀ k, Analysis.cnorm k φ ≤ ENNReal.ofReal (bφ k)) →
      EnvSmooth (Icc a b) (fun t x ↦ φ (Φst t x)) ∧
      ∀ i ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun σ ↦ φ (Φst σ x)) (Icc a b) t) ≤
          ENNReal.ofReal (rowG (c₁ ^ 2) (i + k) * L ^ i * MΦ ^ (k + 2 * i) *
            (1 + ρ) ^ i * bφ (k + i)) := by
  have hU := uniqueDiffOn_Icc hab
  have hjoint : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φst z.1 z.2) (Icc a b ×ˢ univ) :=
    (hC.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1).clm_apply contDiffOn_snd
  have hEnv : ∀ (φ : R2 → ℝ), ContDiff ℝ ∞ φ → EnvSmooth (Icc a b) (fun t x ↦ φ (Φst t x)) :=
    fun φ hφ ↦ hφ.comp_contDiffOn hjoint
  have hbase : ∀ (φ : R2 → ℝ) (bφ : ℕ → ℝ), ContDiff ℝ ∞ φ → (∀ k, 0 ≤ bφ k) →
      (∀ k, Analysis.cnorm k φ ≤ ENNReal.ofReal (bφ k)) → ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin 0 (fun σ ↦ φ (Φst σ x)) (Icc a b) t) ≤
        ENNReal.ofReal (rowG (c₁ ^ 2) (0 + k) * L ^ 0 * MΦ ^ (k + 2 * 0) *
          (1 + ρ) ^ 0 * bφ (k + 0)) := by
    intro φ bφ hφ hb0 hbφ k t ht
    simp only [iteratedDerivWithin_zero, zero_add, add_zero, mul_zero, pow_zero, mul_one]
    have hAK : ∀ i j : Fin 2, |Φst t (EuclideanSpace.single i (1 : ℝ)) j| ≤ MΦ := by
      intro i j
      have h1 : |Φst t (EuclideanSpace.single i (1 : ℝ)) j| ≤
          ‖Φst t (EuclideanSpace.single i (1 : ℝ))‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le
            (Φst t (EuclideanSpace.single i (1 : ℝ))) j
      have h2 : ‖Φst t (EuclideanSpace.single i (1 : ℝ))‖ ≤
          ‖Φst t‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (Φst t).le_opNorm _
      have h3 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [h3, mul_one] at h2
      exact h1.trans (h2.trans (hΦb t ht).1)
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    have hB := Analysis.abs_iteratedPartialDeriv_comp_clm_le (Φst t) MΦ hAK (by linarith) w
        φ (bφ k) (hb0 k)
      (hφ.of_le (by exact_mod_cast le_top)) (fun v hv y ↦
        Analysis.abs_iterPartial_le_of_cnorm_le (hb0 k) (hbφ k) v (hv.trans hw) y) x
    refine hB.trans ?_
    have h1 : (2 * MΦ) ^ w.length ≤ (2 * MΦ) ^ k := pow_le_pow_right₀ (by linarith) hw
    have h2 : (2 * MΦ) ^ k = 2 ^ k * MΦ ^ k := mul_pow _ _ _
    have h3 : (2 : ℝ) ^ k ≤ rowG (c₁ ^ 2) k := by
      unfold rowG
      calc (2 : ℝ) ^ k ≤ 2 ^ ((k + 2) ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
        _ ≤ (c₁ ^ 2) ^ ((k + 2) ^ 2) := pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    calc (2 * MΦ) ^ w.length * bφ k ≤ (2 * MΦ) ^ k * bφ k := by have := hb0 k; gcongr
      _ = 2 ^ k * MΦ ^ k * bφ k := by rw [h2]
      _ ≤ rowG (c₁ ^ 2) k * MΦ ^ k * bφ k := by have := hb0 k; gcongr
  intro n
  induction n with
  | zero =>
    intro _ φ bφ hφ _ hb0 _ hbφ
    exact ⟨hEnv φ hφ, fun i hi k t ht ↦ by
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact hbase φ bφ hφ hb0 hbφ k t ht⟩
  | succ n ih =>
    intro hn φ bφ hφ hsφ hb0 hbm hbφ
    have ihn := ih (Nat.le_of_succ_le hn)
    refine ⟨hEnv φ hφ, fun i hi k t ht ↦ ?_⟩
    rcases Nat.of_le_succ hi with hi' | rfl
    · exact (ihn φ bφ hφ hsφ hb0 hbm hbφ).2 i hi' k t ht
    set Ψ : ℝ → R2 →L[ℝ] R2 := fun σ ↦ derivWithin Φst (Icc a b) σ
    have hΨC : ContDiffOn ℝ ∞ Ψ (Icc a b) := ((contDiffOn_infty_iff_derivWithin hU).1 hC).2
    have hΨrow : ∀ i ≤ n, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i Ψ (Icc a b) t‖ ≤
        rowG c₁ (i + 1) * L ^ (i + 1) * MΦ := by
      intro i hi t ht
      have h : iteratedDerivWithin i Ψ (Icc a b) t =
          iteratedDerivWithin (i + 1) Φst (Icc a b) t := by
        rw [iteratedDerivWithin_succ']
      rw [h]
      exact hrows (i + 1) (by omega) t ht
    set r : ℝ := MΦ * ρ + 1 with hr
    have hr0 : 0 ≤ r := by positivity
    have hS : ∀ (m : Fin 2), ∀ t ∈ Icc a b,
        tsupport ((fun σ x ↦ ∂[m] φ (Φst σ x)) t) ⊆ Metric.ball (0 : R2) r :=
      fun m t ht ↦ timeRows_solOp_aux_supp hM
        ((PDE.tsupport_partialDeriv_subset m).trans hsφ) (Φst t) (Φts t) (hinv t ht) (hΦb t ht).2
    have hdφ : ∀ m : Fin 2, ContDiff ℝ ∞ (∂[m] φ) :=
      fun m ↦ contDiff_top_iteratedPartialDeriv hφ [m]
    have hbφ' : ∀ (m : Fin 2) (k : ℕ), Analysis.cnorm k (∂[m] φ) ≤ ENNReal.ofReal (bφ (k + 1)) := by
      intro m k
      have h := BoussinesqBlowup.Evolution.cnormOn_partialDeriv_le (S := univ) k φ m
      rw [Analysis.cnormOn_univ, Analysis.cnormOn_univ] at h
      exact h.trans (hbφ (k + 1))
    have hF : ∀ m : Fin 2, CoefTimeRows (Icc a b) univ (fun σ x ↦ ∂[m] φ (Φst σ x)) n
        (fun d k _ ↦ rowG (c₁ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) *
          (1 + ρ) ^ d * bφ (k + d + 1)) := by
      intro m
      have h := ihn (∂[m] φ) (fun k ↦ bφ (k + 1)) (hdφ m)
        ((PDE.tsupport_partialDeriv_subset m).trans hsφ) (fun k ↦ hb0 (k + 1))
        (fun k k' hk ↦ hbm (Nat.add_le_add_right hk 1)) (hbφ' m)
      refine ⟨h.1, fun j' hj' k t ht ↦ ?_⟩
      change Analysis.cnormOn univ k _ ≤
          ENNReal.ofReal (rowG (c₁ ^ 2) (j' + k) * L ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^
            j' * bφ (k + j' + 1))
      rw [Analysis.cnormOn_univ]
      exact h.2 j' hj' k t ht
    have hℓ : ∀ m : Fin 2, CoefTimeRows (Icc a b) (Metric.ball (0 : R2) r) (fun t x ↦ Ψ t x m) n
        (fun a _ _ ↦ rowG c₁ (a + 1) * L ^ (a + 1) * MΦ * (2 * MΦ * (1 + ρ))) := by
      intro m
      refine timeRows_solOp_aux_monoOn (timeRows_solOp_aux_linRows Ψ hab hΨC m hr0 n)
          (fun i hi _ t' ht' ↦ ?_)
      have h1 := hΨrow i hi t' ht'
      have h2 : r + 1 ≤ 2 * MΦ * (1 + ρ) := by rw [hr]; nlinarith
      have h3 : 0 ≤ rowG c₁ (i + 1) * L ^ (i + 1) * MΦ := by unfold rowG; positivity
      calc ‖iteratedDerivWithin i Ψ (Icc a b) t'‖ * (r + 1) ≤
            (rowG c₁ (i + 1) * L ^ (i + 1) * MΦ) * (2 * MΦ * (1 + ρ)) :=
          mul_le_mul h1 h2 (by linarith) h3
        _ = _ := by ring
    have hAc0 : ∀ (i _ : ℕ) (_ : ℝ), 0 ≤ rowG c₁ (i + 1) * L ^ (i + 1) * MΦ * (2 * MΦ * (1 + ρ)) :=
      fun i _ _ ↦ by unfold rowG; positivity
    have hA0 : ∀ (d k : ℕ) (t : ℝ), 0 ≤ rowG (c₁ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) * (1 + ρ) ^
        d * bφ (k + d + 1) :=
      fun d k _ ↦ by unfold rowG; have := hb0 (k + d + 1); positivity
    have hprod : ∀ m : Fin 2, CoefTimeRows (Icc a b) univ
        (fun σ x ↦ ∂[m] φ (Φst σ x) * Ψ σ x m) n
        (rowConv (fun a _ _ ↦ rowG c₁ (a + 1) * L ^ (a + 1) * MΦ * (2 * MΦ * (1 + ρ)))
          (fun d k _ ↦ rowG (c₁ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) *
            (1 + ρ) ^ d * bφ (k + d + 1))) :=
      fun m ↦ timeRows_solOp_aux_mulLoc hab _ _ _ n _ _ hAc0 hA0 (hℓ m) (hF m) (hS m)
    have hsum := timeRows_mul_dot_aux_sum hab (Finset.univ : Finset (Fin 2))
      (fun m σ x ↦ ∂[m] φ (Φst σ x) * Ψ σ x m) n
      (fun _ ↦ rowConv (fun a _ _ ↦ rowG c₁ (a + 1) * L ^ (a + 1) * MΦ * (2 * MΦ * (1 + ρ)))
        (fun d k _ ↦ rowG (c₁ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) *
          (1 + ρ) ^ d * bφ (k + d + 1)))
      (fun _ _ j' k t ↦ timeRows_mul_dot_aux_rc_nonneg hAc0 hA0 j' k t) (fun m _ ↦ hprod m)
    have hfun : (fun x ↦ iteratedDerivWithin (n + 1) (fun σ ↦ φ (Φst σ x)) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n (fun σ ↦ ∑ m : Fin 2, ∂[m] φ (Φst σ x) * Ψ σ x m)
          (Icc a b) t := by
      funext x
      rw [iteratedDerivWithin_succ']
      exact iteratedDerivWithin_congr (fun σ hσ ↦ timeRows_solOp_aux_chain hφ Φst hab hC x hσ) ht
    rw [hfun, ← Analysis.cnormOn_univ]
    refine (hsum.2 n le_rfl k t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have hstep := timeRows_solOp_aux_stepArith c₁ L MΦ ρ hc hL hM hρ bφ hb0 hbm n k t
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.succ_eq_add_one] at hstep ⊢
    exact hstep

/-- Arithmetic for combining the propagator rows with the transport rows in
`LayerKin.solOp_timeRows`. -/
private theorem timeRows_solOp_aux_convArith (c₁ c₂ L R MΦ ρ MR : ℝ) (hc₁ : 1 ≤ c₁)
    (hc₁₂ : c₁ ≤ c₂) (hc₂ : 9 ≤ c₂)
    (hL : 1 ≤ L) (hLR : L ≤ R) (hM : 1 ≤ MΦ) (hρ : 0 ≤ ρ) (hMR : 0 ≤ MR)
    (X : ℕ → ℝ) (hX0 : ∀ k, 0 ≤ X k) (hX : Monotone X) (j' k : ℕ) (t : ℝ) :
    2 * rowConv (fun i _ _ ↦ rowG c₁ i * R ^ i * MR)
        (fun d k _ ↦ rowG (c₂ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) * (1 + ρ) ^ d * X (k + d))
          j' k t ≤
      rowG (c₂ ^ 6) (j' + k) * R ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' * MR * X (k + j') := by
  have hc₂1 : 1 ≤ c₂ := by linarith
  have hR1 : 1 ≤ R := hL.trans hLR
  have hρ1 : 1 ≤ 1 + ρ := by linarith
  set n := j' + k with hn
  set Y : ℝ := R ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' * MR * X (k + j') with hY
  have hY0 : 0 ≤ Y := by rw [hY]; have := hX0 (k + j'); positivity
  have hterm : ∀ i ∈ Finset.range (j' + 1),
      (j'.choose i : ℝ) * 2 ^ k * (rowG c₁ i * R ^ i * MR) *
        (rowG (c₂ ^ 2) (j' - i + k) * L ^ (j' - i) * MΦ ^ (k + 2 * (j' - i)) * (1 + ρ) ^
          (j' - i) * X (k + (j' - i))) ≤
      (j'.choose i : ℝ) * 2 ^ k * c₂ ^ (3 * (n + 2) ^ 2) * Y := by
    intro i hi
    have hij : i ≤ j' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hcc : rowG c₁ i * rowG (c₂ ^ 2) (j' - i + k) ≤ c₂ ^ (3 * (n + 2) ^ 2) := by
      unfold rowG
      calc c₁ ^ ((i + 2) ^ 2) * (c₂ ^ 2) ^ ((j' - i + k + 2) ^ 2)
          ≤ c₂ ^ ((i + 2) ^ 2) * (c₂ ^ 2) ^ ((j' - i + k + 2) ^ 2) := by
            gcongr
        _ = c₂ ^ ((i + 2) ^ 2 + 2 * (j' - i + k + 2) ^ 2) := by rw [← pow_mul, ← pow_add]
        _ ≤ c₂ ^ (3 * (n + 2) ^ 2) := by
            refine pow_le_pow_right₀ hc₂1 ?_
            have h1 : (i + 2) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have h2 : (j' - i + k + 2) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            omega
    have hRL : R ^ i * L ^ (j' - i) ≤ R ^ j' := by
      calc R ^ i * L ^ (j' - i) ≤ R ^ i * R ^ (j' - i) := by gcongr
        _ = R ^ j' := by rw [← pow_add]; congr 1; omega
    have hMp : MΦ ^ (k + 2 * (j' - i)) ≤ MΦ ^ (k + 2 * j') := pow_le_pow_right₀ hM (by omega)
    have hρp : (1 + ρ) ^ (j' - i) ≤ (1 + ρ) ^ j' := pow_le_pow_right₀ hρ1 (by omega)
    have hXp : X (k + (j' - i)) ≤ X (k + j') := hX (by omega)
    calc (j'.choose i : ℝ) * 2 ^ k * (rowG c₁ i * R ^ i * MR) *
          (rowG (c₂ ^ 2) (j' - i + k) * L ^ (j' - i) * MΦ ^ (k + 2 * (j' - i)) * (1 + ρ) ^
            (j' - i) * X (k + (j' - i)))
        = (j'.choose i : ℝ) * 2 ^ k * (rowG c₁ i * rowG (c₂ ^ 2) (j' - i + k)) *
            ((R ^ i * L ^ (j' - i)) * MΦ ^ (k + 2 * (j' - i)) * (1 + ρ) ^ (j' - i) *
              MR * X (k + (j' - i))) := by ring
      _ ≤ (j'.choose i : ℝ) * 2 ^ k * c₂ ^ (3 * (n + 2) ^ 2) * Y := by
          rw [hY]
          have h1 : (R ^ i * L ^ (j' - i)) * MΦ ^ (k + 2 * (j' - i)) * (1 + ρ) ^ (j' - i) * MR *
              X (k + (j' - i)) ≤
              R ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' * MR * X (k + j') := by
            have := hX0 (k + (j' - i)); gcongr
          have h2 : 0 ≤ (R ^ i * L ^ (j' - i)) * MΦ ^ (k + 2 * (j' - i)) * (1 + ρ) ^ (j' - i) * MR *
              X (k + (j' - i)) := by
            have := hX0 (k + (j' - i)); positivity
          gcongr
  unfold rowConv
  calc 2 * ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) * 2 ^ k * (rowG c₁ i * R ^ i * MR) *
          (rowG (c₂ ^ 2) (j' - i + k) * L ^ (j' - i) * MΦ ^ (k + 2 * (j' - i)) * (1 + ρ) ^
            (j' - i) * X (k + (j' - i)))
      ≤ 2 * ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) * 2 ^ k * c₂ ^ (3 * (n + 2) ^ 2) * Y :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = 2 * 2 ^ k * (∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ)) * c₂ ^
        (3 * (n + 2) ^ 2) * Y := by
        simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 2 * 2 ^ k * 2 ^ j' * c₂ ^ (3 * (n + 2) ^ 2) * Y := by
        have h : (∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ)) = 2 ^ j' := by
          exact_mod_cast Nat.sum_range_choose j'
        rw [h]
    _ ≤ c₂ ^ (3 * (n + 2) ^ 2) * c₂ ^ (3 * (n + 2) ^ 2) * Y := by
        have h4 : (2 : ℝ) * 2 ^ k * 2 ^ j' ≤ c₂ ^ (3 * (n + 2) ^ 2) := by
          calc (2 : ℝ) * 2 ^ k * 2 ^ j' = 2 ^ (n + 1) := by rw [hn, pow_add, pow_add, pow_one]; ring
            _ ≤ c₂ ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
            _ ≤ c₂ ^ (3 * (n + 2) ^ 2) := pow_le_pow_right₀ hc₂1 (by nlinarith)
        gcongr
    _ = rowG (c₂ ^ 6) (j' + k) * R ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' * MR * X (k + j') := by
        rw [← pow_add, hY]
        unfold rowG
        rw [← pow_mul, ← hn]
        have : 3 * (n + 2) ^ 2 + 3 * (n + 2) ^ 2 = 6 * (n + 2) ^ 2 := by ring
        rw [this]; ring

/-- `rowG c n = c ^ ((n + 2)²)` is monotone in `c ≥ 1`. -/
theorem timeRows_solOp_aux_rowG_mono {c c' : ℝ} (hc : 1 ≤ c) (hcc : c ≤ c') (n : ℕ) :
    rowG c n ≤ rowG c' n := by
  unfold rowG; exact pow_le_pow_left₀ (by linarith) hcc _

/-- A function of time alone with derivative bounds `Rr i t` has time rows `Rr i t` in every
`C^k`. -/
private theorem timeRows_solOp_aux_constX {a b : ℝ} {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ ∞ c (Icc a b)) (jm : ℕ)
    (Rr : ℕ → ℝ → ℝ) (hR : ∀ i ≤ jm, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i c (Icc a b) t| ≤ Rr i t) :
    CoefTimeRows (Icc a b) univ (fun t _ ↦ c t) jm (fun i _ t ↦ Rr i t) := by
  refine ⟨hc.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1, fun j' hj' k t ht ↦ ?_⟩
  have h := Evolution.cnormOn_const_le (univ : Set R2) k (iteratedDerivWithin j' c (Icc a b) t)
  exact h.trans (ENNReal.ofReal_le_ofReal (hR j' hj' t ht))

/-- The truncated coefficient `coef` of a smooth, bounded, ball supported coefficient keeps these
properties and vanishes above the length. -/
private theorem timeRows_solOp_aux_coefData (P : Analysis.Pres) (l : ℕ) (q : Fin 2) (s : ℝ)
    {ρ : ℝ} {bnd : ℕ → ℝ}
    (hsm : ContDiff ℝ ∞ (P.g l q s))
    (hbd : ∀ k, Analysis.cnorm k (P.g l q s) ≤ ENNReal.ofReal (bnd k))
    (hsp : tsupport (P.g l q s) ⊆ Metric.ball 0 ρ) :
    ContDiff ℝ ∞ (P.coef l q s) ∧ (∀ k, Analysis.cnorm k (P.coef l q s) ≤ ENNReal.ofReal (bnd k)) ∧
    tsupport (P.coef l q s) ⊆ Metric.ball 0 ρ ∧ (¬ l ≤ P.L → P.coef l q s = fun _ ↦ 0) := by
  by_cases hl : l ≤ P.L
  · have hfun : P.coef l q s = P.g l q s := by funext x; simp [Analysis.Pres.coef, hl]
    rw [hfun]
    exact ⟨hsm, hbd, hsp, fun h ↦ absurd hl h⟩
  · have hfun : P.coef l q s = fun _ ↦ 0 := by funext x; simp [Analysis.Pres.coef, hl]
    rw [hfun]
    refine ⟨contDiff_const, fun k ↦ ?_, ?_, fun _ ↦ rfl⟩
    · rw [Analysis.cnorm_zero]; exact zero_le
    · have h0 : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := tsupport_eq_empty_iff.2 rfl
      rw [h0]; exact empty_subset _

/-- Time rows of the solution operator from time rows of the flow and the propagator. -/
theorem LayerKin.solOp_timeRows (K : LayerKin) (N : ℝ)
    (hν : 0 ≤ K.B.nu K.κ N) (hDc : ContinuousOn (fun t ↦ K.B.D t) (Icc K.B.tIn K.B.τ))
    (c₁ L Rt MΦ : ℝ) (hc₁ : 1 ≤ c₁) (hL : 1 ≤ L) (hLR : L ≤ Rt) (jm : ℕ)
    (hsup : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ t ∈ Icc K.B.tIn K.B.τ, ‖K.Phi t s‖ ≤ MΦ)
    (hΦC : ∀ s ∈ Icc K.B.tIn K.B.τ, ContDiffOn ℝ ∞ (fun t ↦ K.Phi s t) (Icc K.B.tIn K.B.τ))
    (hΦr : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ i ≤ jm, ∀ t ∈ Icc K.B.tIn K.B.τ,
      ‖iteratedDerivWithin i (fun t ↦ K.Phi s t) (Icc K.B.tIn K.B.τ) t‖ ≤ rowG c₁ i * L ^ i * MΦ)
    (hRC : ∀ s ∈ Icc K.B.tIn K.B.τ, ContDiffOn ℝ ∞ (fun t ↦ K.Rhat t s) (Icc K.B.tIn K.B.τ))
    (hRr : ∀ s ∈ Icc K.B.tIn K.B.τ, ∀ i ≤ jm, ∀ t ∈ Icc K.B.tIn K.B.τ,
      ‖iteratedDerivWithin i (fun t ↦ K.Rhat t s) (Icc K.B.tIn K.B.τ) t‖ ≤
        rowG c₁ i * Rt ^ i * ‖K.Rhat t s‖)
    (H : Pres2) (s ρ : ℝ) (h : ℕ → ℝ) (hs : s ∈ Icc K.B.tIn K.B.τ) (hsτ : s < K.B.τ) (hρ : 0 ≤ ρ)
    (hh0 : ∀ k, 0 ≤ h k) (hhm : Monotone h)
    (hHs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (H.th.g l q s) ∧ ContDiff ℝ ∞ (H.om.g l q s))
    (hHb : ∀ (l : ℕ) (q : Fin 2) (k : ℕ), Analysis.cnorm k (H.th.g l q s) ≤ ENNReal.ofReal (h k) ∧
      Analysis.cnorm k (H.om.g l q s) ≤ ENNReal.ofReal (K.B.nu K.κ N * l * h k) ∧
      tsupport (H.th.g l q s) ⊆ Metric.ball 0 ρ ∧ tsupport (H.om.g l q s) ⊆ Metric.ball 0 ρ) :
    Pres2TimeRows (Icc s K.B.τ) (K.solOp N s H) jm
      (fun j' k t ↦ rowG ((9 * c₁) ^ 6) (j' + k) * Rt ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' *
        ‖K.Rhat t s‖ * h (k + j'))
      (fun j' k t ↦ K.B.nu K.κ N * (max H.th.L H.om.L : ℕ) *
        (rowG ((9 * c₁) ^ 6) (j' + k) * Rt ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' *
          ‖K.Rhat t s‖ * h (k + j'))) := by
  have hJsub : Icc s K.B.τ ⊆ Icc K.B.tIn K.B.τ := Icc_subset_Icc_left hs.1
  set c₂ : ℝ := 9 * c₁ with hc₂
  have hc₂9 : 9 ≤ c₂ := by rw [hc₂]; linarith
  have hc₁₂ : c₁ ≤ c₂ := by rw [hc₂]; linarith
  have hMΦ1 : 1 ≤ MΦ := by
    have h1 := hsup s hs s hs
    rw [K.flow.init s hs, ContinuousLinearMap.norm_id] at h1
    exact h1
  have hRt1 : 1 ≤ Rt := hL.trans hLR
  set Φst : ℝ → R2 →L[ℝ] R2 := fun σ ↦ K.Phi s σ with hΦst
  set Φts : ℝ → R2 →L[ℝ] R2 := fun σ ↦ K.Phi σ s
  have hΦstC : ContDiffOn ℝ ∞ Φst (Icc s K.B.τ) := (hΦC s hs).mono hJsub
  have hinv : ∀ t ∈ Icc s K.B.τ, ∀ x, Φts t (Φst t x) = x := by
    intro t ht x
    have h1 := linPropagator_inv (fun t ↦ K.B.D t) K.B.tIn K.B.τ hDc K.Phi K.flow s hs t (hJsub ht)
    have h2 := congrArg (fun T : R2 →L[ℝ] R2 ↦ T x) h1
    simpa using h2
  have hΦb : ∀ t ∈ Icc s K.B.τ, ‖Φst t‖ ≤ MΦ ∧ ‖Φts t‖ ≤ MΦ :=
    fun t ht ↦ ⟨hsup t (hJsub ht) s hs, hsup s hs t (hJsub ht)⟩
  have hΦrows : ∀ i ≤ jm, ∀ t ∈ Icc s K.B.τ, ‖iteratedDerivWithin i Φst (Icc s K.B.τ) t‖ ≤
      rowG c₂ i * L ^ i * MΦ := by
    intro i hi t ht
    rw [hΦst, timeRows_solOp_aux_sub hs.1 hsτ (hΦC s hs) i ht]
    refine (hΦr s hs i hi t (hJsub ht)).trans ?_
    have h1 := timeRows_solOp_aux_rowG_mono hc₁ hc₁₂ i
    gcongr
  have htrans := timeRows_solOp_aux_transport hsτ Φst Φts hΦstC hinv c₂ L MΦ ρ hc₂9 hL hMΦ1
      hρ hΦb jm hΦrows
    jm le_rfl
  have hRrow : ∀ (a' b' : Fin 2), CoefTimeRows (Icc s K.B.τ) univ (fun t _ ↦
      K.Rhat t s (e b') a') jm
      (fun i _ t ↦ rowG c₁ i * Rt ^ i * ‖K.Rhat t s‖) := by
    intro a' b'
    have hcC : ContDiffOn ℝ ∞ (fun t ↦ K.Rhat t s (e b') a') (Icc s K.B.τ) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a').comp
        (ContinuousLinearMap.apply ℝ R2 (e b'))).contDiff.comp_contDiffOn
        ((hRC s hs).mono hJsub)
    refine timeRows_solOp_aux_constX hcC jm (fun i t ↦ rowG c₁ i * Rt ^ i * ‖K.Rhat t s‖)
        fun i hi t ht ↦ ?_
    have h1 : iteratedDerivWithin i (fun t ↦ K.Rhat t s (e b') a') (Icc s K.B.τ) t =
        (iteratedDerivWithin i (fun t ↦ K.Rhat t s) (Icc s K.B.τ) t) (e b') a' :=
      timeRows_solOp_aux_eval (fun t ↦ K.Rhat t s) hsτ ((hRC s hs).mono hJsub) (e b') a' i ht
    rw [h1, timeRows_solOp_aux_sub hs.1 hsτ (hRC s hs) i ht]
    refine le_trans ?_ (hRr s hs i hi t (hJsub ht))
    set T := iteratedDerivWithin i (fun t ↦ K.Rhat t s) (Icc K.B.tIn K.B.τ) t
    calc |T (e b') a'| ≤
          ‖T (e b')‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (T (e b')) a'
      _ ≤ ‖T‖ * ‖(e b' : R2)‖ := T.le_opNorm _
      _ = ‖T‖ := by simp [e]
  have hRr0 : ∀ (i _ : ℕ) (t : ℝ), 0 ≤ rowG c₁ i * Rt ^ i * ‖K.Rhat t s‖ := fun i _ t ↦ by
    unfold rowG; positivity
  have hcore0 : ∀ (j' k : ℕ) (t : ℝ), 0 ≤ rowG (c₂ ^ 6) (j' + k) * Rt ^ j' * MΦ ^ (k + 2 * j') *
      (1 + ρ) ^ j' * ‖K.Rhat t s‖ * h (k + j') :=
    fun j' k t ↦ by unfold rowG; have := hh0 (k + j'); positivity
  have hB0 : ∀ (d k : ℕ) (t : ℝ), 0 ≤ rowG (c₂ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) * (1 + ρ) ^
      d * h (k + d) :=
    fun d k _ ↦ by unfold rowG; have := hh0 (k + d); positivity
  have hband : ∀ (l : ℕ) (q : Fin 2),
      CoefTimeRows (Icc s K.B.τ) univ ((K.solOp N s H).th.g l q) jm
        (fun j' k t ↦ rowG (c₂ ^ 6) (j' + k) * Rt ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' *
          ‖K.Rhat t s‖ * h (k + j')) ∧
      CoefTimeRows (Icc s K.B.τ) univ ((K.solOp N s H).om.g l q) jm
        (fun j' k t ↦ K.B.nu K.κ N * (max H.th.L H.om.L : ℕ) *
          (rowG (c₂ ^ 6) (j' + k) * Rt ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' *
            ‖K.Rhat t s‖ * h (k + j'))) := by
    intro l q
    set νl : ℝ := K.B.nu K.κ N * l with hνl
    have hνl0 : 0 ≤ νl := by rw [hνl]; positivity
    obtain ⟨hθs, hθb, hθsp, hθz⟩ :=
      timeRows_solOp_aux_coefData H.th l q s (hHs l q).1 (fun k ↦ (hHb l q k).1)
      (hHb l q 0).2.2.1
    obtain ⟨hωs, hωb, hωsp, hωz⟩ := timeRows_solOp_aux_coefData H.om l q s (bnd := fun k ↦ νl * h k)
      (hHs l q).2 (fun k ↦ (hHb l q k).2.1) (hHb l q 0).2.2.2
    have hFθ := htrans (H.th.coef l q s) h hθs hθsp hh0 hhm hθb
    have hFω := htrans (H.om.coef l q s) (fun k ↦ νl * h k) hωs hωsp (fun k ↦
        mul_nonneg hνl0 (hh0 k))
      (fun k k' hk ↦ mul_le_mul_of_nonneg_left (hhm hk) hνl0) hωb
    have hFθ' : CoefTimeRows (Icc s K.B.τ) univ (fun t x ↦ H.th.coef l q s (Φst t x)) jm
        (fun d k _ ↦ rowG (c₂ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) * (1 + ρ) ^ d * h (k + d)) :=
      ⟨hFθ.1, fun j' hj' k t ht ↦ by rw [Analysis.cnormOn_univ]; exact hFθ.2 j' hj' k t ht⟩
    have hFω' : CoefTimeRows (Icc s K.B.τ) univ (fun t x ↦ νl⁻¹ * H.om.coef l q s (Φst t x)) jm
        (fun d k _ ↦ rowG (c₂ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) *
          (1 + ρ) ^ d * h (k + d)) := by
      have h1 : CoefTimeRows (Icc s K.B.τ) univ (fun t x ↦ H.om.coef l q s (Φst t x)) jm
          (fun d k _ ↦ rowG (c₂ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) * (1 + ρ) ^
            d * (νl * h (k + d))) :=
        ⟨hFω.1, fun j' hj' k t ht ↦ by rw [Analysis.cnormOn_univ]; exact hFω.2 j' hj' k t ht⟩
      have h2 := timeRows_mul_dot_aux_const νl⁻¹ h1
      refine timeRows_mul_dot_aux_mono h2 (fun d k t ↦ ?_)
      have hB := hB0 d k t
      rcases eq_or_ne νl 0 with hz | hz
      · rw [hz, inv_zero, abs_zero, zero_mul]; exact hB
      · rw [abs_of_pos (inv_pos.2 (lt_of_le_of_ne hνl0 hz.symm))]
        have : νl⁻¹ * (rowG (c₂ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) * (1 + ρ) ^
            d * (νl * h (k + d))) =
            rowG (c₂ ^ 2) (d + k) * L ^ d * MΦ ^ (k + 2 * d) * (1 + ρ) ^ d * h (k + d) := by grind
        rw [this]
    have hrow : ∀ a' : Fin 2, CoefTimeRows (Icc s K.B.τ) univ
        (fun t x ↦ K.Rhat t s (e 0) a' * H.th.coef l q s (Φst t x) + K.Rhat t s (e 1) a' *
          (νl⁻¹ * H.om.coef l q s (Φst t x))) jm
        (fun j' k t ↦ rowG (c₂ ^ 6) (j' + k) * Rt ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' *
          ‖K.Rhat t s‖ * h (k + j')) := by
      intro a'
      have hA := timeRows_mul_dot_aux_mul hsτ hRr0 hB0 (hRrow a' 0) hFθ'
      have hB := timeRows_mul_dot_aux_mul hsτ hRr0 hB0 (hRrow a' 1) hFω'
      have hAB := timeRows_mul_dot_aux_add hsτ (timeRows_mul_dot_aux_rc_nonneg hRr0 hB0)
        (timeRows_mul_dot_aux_rc_nonneg hRr0 hB0) hA hB
      refine timeRows_solOp_aux_monoOn hAB (fun j' _ k t _ ↦ ?_)
      rw [← two_mul]
      -- `rowConv` unfolded on both sides: matching the two `rowConv` terms directly makes the
      -- kernel compare `‖K.Rhat t s‖` at two times, which does not end once every body is visible.
      have hc := timeRows_solOp_aux_convArith c₁ c₂ L Rt MΦ ρ ‖K.Rhat t s‖ hc₁ hc₁₂ hc₂9 hL hLR hMΦ1
        hρ (norm_nonneg _) h hh0 hhm j' k t
      simp only [rowConv] at hc ⊢
      exact hc
    have hθfun : (K.solOp N s H).th.g l q =
        fun t x ↦ K.Rhat t s (e 0) 0 * H.th.coef l q s (Φst t x) + K.Rhat t s (e 1) 0 *
          (νl⁻¹ * H.om.coef l q s (Φst t x)) := by
      funext t x
      change (K.solOpPair (K.B.nu K.κ N * l) (H.th.coef l q s) (H.om.coef l q s) s t).1 x = _
      simp only [LayerKin.solOpPair, LayerKin.backLabel]
      rw [BoussinesqBlowup.Evolution.reg_solOp_pkg_aux_lin, div_eq_inv_mul]
    have hωfun : (K.solOp N s H).om.g l q =
        fun t x ↦ νl * (K.Rhat t s (e 0) 1 * H.th.coef l q s (Φst t x) + K.Rhat t s (e 1) 1 *
          (νl⁻¹ * H.om.coef l q s (Φst t x))) := by
      funext t x
      change (K.solOpPair (K.B.nu K.κ N * l) (H.th.coef l q s) (H.om.coef l q s) s t).2 x = _
      simp only [LayerKin.solOpPair, LayerKin.backLabel]
      rw [BoussinesqBlowup.Evolution.reg_solOp_pkg_aux_lin, div_eq_inv_mul]
    refine ⟨by rw [hθfun]; exact hrow 0, ?_⟩
    rw [hωfun]
    by_cases hl : l ≤ max H.th.L H.om.L
    · have h1 := timeRows_mul_dot_aux_const νl (hrow 1)
      refine timeRows_mul_dot_aux_mono h1 (fun j' k t ↦ ?_)
      rw [abs_of_nonneg hνl0, hνl, mul_assoc (K.B.nu K.κ N) (l : ℝ), mul_assoc (K.B.nu K.κ N)]
      refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (hcore0 j' k t)) hν
    · have hl1 : ¬ l ≤ H.th.L := fun h' ↦ hl (h'.trans (le_max_left _ _))
      have hl2 : ¬ l ≤ H.om.L := fun h' ↦ hl (h'.trans (le_max_right _ _))
      have hz : (fun t x ↦ νl * (K.Rhat t s (e 0) 1 * H.th.coef l q s (Φst t x) +
          K.Rhat t s (e 1) 1 * (νl⁻¹ * H.om.coef l q s (Φst t x)))) =
            fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ) := by
        cas
      rw [hz]
      refine timeRows_mul_dot_aux_mono (timeRows_mul_dot_aux_zero _ jm) (fun j' k t ↦ ?_)
      have := hcore0 j' k t; positivity
  exact ⟨⟨fun l q ↦ (hband l q).1.1, fun j' hj' k t ht l q ↦ by
      rw [← Analysis.cnormOn_univ]; exact (hband l q).1.2 j' hj' k t ht⟩,
    ⟨fun l q ↦ (hband l q).2.1, fun j' hj' k t ht l q ↦ by
      rw [← Analysis.cnormOn_univ]; exact (hband l q).2.2 j' hj' k t ht⟩⟩

/-- Time rows of the evolution `solOp R N s P` of a planar layer, transferred from
`LayerKin.solOp_timeRows` through `RecipeKin.layerKin`. -/
private theorem timeRows_solOp_aux_solRows {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (N : ℝ)
    (hν : 0 ≤ B.nu κ N) (hDc : ContinuousOn (fun t ↦ B.D t) (Icc B.tIn B.τ))
    (c₁ L Rt MΦ : ℝ) (hc₁ : 1 ≤ c₁) (hL : 1 ≤ L) (hLR : L ≤ Rt) (jm : ℕ)
    (hsup : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ MΦ)
    (hΦC : ∀ s ∈ Icc B.tIn B.τ, ContDiffOn ℝ ∞ (fun t ↦ R.Phi s t) (Icc B.tIn B.τ))
    (hΦr : ∀ s ∈ Icc B.tIn B.τ, ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin i (fun t ↦ R.Phi s t) (Icc B.tIn B.τ) t‖ ≤ rowG c₁ i * L ^ i * MΦ)
    (hRC : ∀ s ∈ Icc B.tIn B.τ, ContDiffOn ℝ ∞ (fun t ↦ R.Rhat t s) (Icc B.tIn B.τ))
    (hRr : ∀ s ∈ Icc B.tIn B.τ, ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin i (fun t ↦ R.Rhat t s) (Icc B.tIn B.τ) t‖ ≤
        rowG c₁ i * Rt ^ i * ‖R.Rhat t s‖)
    (H : Pres2) (s ρ : ℝ) (h : ℕ → ℝ) (hs : s ∈ Icc B.tIn B.τ) (hsτ : s < B.τ) (hρ : 0 ≤ ρ)
    (hh0 : ∀ k, 0 ≤ h k) (hhm : Monotone h)
    (hHs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (H.th.g l q s) ∧ ContDiff ℝ ∞ (H.om.g l q s))
    (hHb : ∀ (l : ℕ) (q : Fin 2) (k : ℕ), Analysis.cnorm k (H.th.g l q s) ≤ ENNReal.ofReal (h k) ∧
      Analysis.cnorm k (H.om.g l q s) ≤ ENNReal.ofReal (B.nu κ N * l * h k) ∧
      tsupport (H.th.g l q s) ⊆ Metric.ball 0 ρ ∧ tsupport (H.om.g l q s) ⊆ Metric.ball 0 ρ) :
    Pres2TimeRows (Icc s B.τ) (solOp R N s H) jm
      (fun j' k t ↦ rowG ((9 * c₁) ^ 6) (j' + k) * Rt ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' *
        ‖R.Rhat t s‖ * h (k + j'))
      (fun j' k t ↦ B.nu κ N * (max H.th.L H.om.L : ℕ) *
        (rowG ((9 * c₁) ^ 6) (j' + k) * Rt ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' *
          ‖R.Rhat t s‖ * h (k + j'))) :=
  R.layerKin.solOp_timeRows N hν hDc c₁ L Rt MΦ hc₁ hL hLR jm hsup hΦC hΦr hRC hRr H s ρ h hs hsτ hρ
    hh0 hhm hHs hHb

/-- If every term `A a k t B (i - a) k t` is at most `γ`, then
`rowConv A B i k t ≤ 2 ^ i 2 ^ k γ`. -/
theorem timeRows_solOp_aux_rowConvLe (A B : ℕ → ℕ → ℝ → ℝ) (i k : ℕ) (t γ : ℝ)
    (h : ∀ a ≤ i, A a k t * B (i - a) k t ≤ γ) : rowConv A B i k t ≤ 2 ^ i * 2 ^ k * γ := by
  unfold rowConv
  calc ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * 2 ^ k * A a k t * B (i - a) k t
      ≤ ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * 2 ^ k * γ := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have h1 := h a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
        have h2 : 0 ≤ (i.choose a : ℝ) * 2 ^ k := by positivity
        calc (i.choose a : ℝ) * 2 ^ k * A a k t * B (i - a) k t =
              (i.choose a : ℝ) * 2 ^ k * (A a k t * B (i - a) k t) := by ring
          _ ≤ (i.choose a : ℝ) * 2 ^ k * γ := mul_le_mul_of_nonneg_left h1 h2
    _ = 2 ^ i * 2 ^ k * γ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have hs : (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ)) = 2 ^ i := by
          exact_mod_cast Nat.sum_range_choose i
        rw [hs]

/-- Time derivatives of the ramp: `|∂ₜ^i w| ≤ (sup over [0, 1] of |w_b^(i)| + 1) N_prev ^ i`. -/
private theorem timeRows_solOp_aux_ramp (Pr : Profiles) (B : Background) {Nprev : ℝ}
    (hNp : 0 < Nprev)
    {a b : ℝ} (hab : a < b)
    (i : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    |iteratedDerivWithin i (ramp Pr B Nprev) (Icc a b) t| ≤
      (max (sSup ((fun y ↦ |iteratedDeriv i Pr.wb y|) '' Icc (0 : ℝ) 1)) 0 + 1) * Nprev ^ i := by
  set W : ℝ := max (sSup ((fun y ↦ |iteratedDeriv i Pr.wb y|) '' Icc (0 : ℝ) 1)) 0 + 1 with hW
  have hw := Pr.hw
  have hsmooth : ContDiff ℝ ∞ (ramp Pr B Nprev) := by
    unfold ramp; exact hw.smooth.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)))
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hsmooth.contDiffAt.of_le (by exact_mod_cast le_top)) ht]
  have h1 : iteratedDeriv i (ramp Pr B Nprev) t =
      Nprev ^ i * iteratedDeriv i Pr.wb (Nprev * (t - B.tIn)) := by
    have e1 : ramp Pr B Nprev = fun t ↦ (fun y ↦ Pr.wb (Nprev * y)) (t - B.tIn) := by funext t; rfl
    have h2 : iteratedDeriv i (fun t ↦ (fun y ↦ Pr.wb (Nprev * y)) (t - B.tIn)) t =
        iteratedDeriv i (fun y ↦ Pr.wb (Nprev * y)) (t - B.tIn) :=
      congrFun (iteratedDeriv_comp_sub_const (n := i)
        (f := fun y ↦ Pr.wb (Nprev * y)) (s := B.tIn)) t
    rw [e1, h2, iteratedDeriv_comp_const_smul (hw.smooth.of_le (by exact_mod_cast le_top)) Nprev]
    simp [smul_eq_mul]
  rw [h1, abs_mul, abs_pow, abs_of_pos hNp, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  set y := Nprev * (t - B.tIn)
  have hcont : Continuous (fun y ↦ |iteratedDeriv i Pr.wb y|) :=
    continuous_abs.comp (hw.smooth.continuous_iteratedDeriv i (by exact_mod_cast le_top))
  have hW1 : 1 ≤ W := by
    rw [hW]; linarith [le_max_right (sSup ((fun y ↦ |iteratedDeriv i Pr.wb y|) '' Icc (0 : ℝ) 1)) 0]
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · have hbdd : BddAbove ((fun y ↦ |iteratedDeriv i Pr.wb y|) '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.bddAbove_image hcont.continuousOn
    have h2 : |iteratedDeriv i Pr.wb y| ≤
        sSup ((fun y ↦ |iteratedDeriv i Pr.wb y|) '' Icc (0 : ℝ) 1) :=
      le_csSup hbdd (mem_image_of_mem _ hy)
    rw [hW]; linarith [le_max_left (sSup ((fun y ↦ |iteratedDeriv i Pr.wb y|) '' Icc (0 : ℝ) 1)) 0]
  · rw [mem_Icc, not_and_or, not_le, not_le] at hy
    have hconst : ∃ c : ℝ, |c| ≤ 1 ∧ Pr.wb =ᶠ[nhds y] fun _ ↦ c := by
      rcases hy with hy | hy
      · refine ⟨0, by simp, ?_⟩
        filter_upwards [Iio_mem_nhds hy] with z hz using hw.zero z (le_of_lt hz)
      · refine ⟨1, by simp, ?_⟩
        filter_upwards [Ioi_mem_nhds hy] with z hz using hw.one z (le_of_lt hz)
    obtain ⟨c, hc, hev⟩ := hconst
    rw [hev.iteratedDeriv_eq i, iteratedDeriv_const]
    split_ifs
    · exact hc.trans hW1
    · rw [abs_zero]; linarith

/-- The seed profile `f(·/ℓ)` with `ℓ ≤ 1` is smooth, supported in the ball of radius 2, with `C^k`
norm at most `ℓ ^ (-k) Σ_{i ≤ k} cn i f`. -/
private theorem timeRows_solOp_aux_seed (Pr : Profiles) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ContDiff ℝ ∞ (fun y : R2 ↦ Pr.f (ℓ⁻¹ • y)) ∧ tsupport (fun y : R2 ↦ Pr.f (ℓ⁻¹ • y)) ⊆
      Metric.ball 0 2 ∧
    ∀ k : ℕ, Analysis.cnorm k (fun y : R2 ↦ Pr.f (ℓ⁻¹ • y)) ≤
      ENNReal.ofReal ((ℓ⁻¹) ^ k * ∑ i ∈ Finset.range (k + 1), Analysis.cn i Pr.f) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) Pr.f := Pr.hf.smooth.smooth
  have hfc : HasCompactSupport Pr.f := Pr.hf.smooth.compact
  have hfs : tsupport Pr.f ⊆ Metric.ball 0 1 := Pr.hf.smooth.support_subset
  have hlam : 1 ≤ ℓ⁻¹ := one_le_inv_iff₀.2 ⟨hℓ0, hℓ1⟩
  refine ⟨hf.comp (contDiff_const_smul _), ?_, fun k ↦ ?_⟩
  · have hsub : Function.support (fun y : R2 ↦ Pr.f (ℓ⁻¹ • y)) ⊆ Metric.closedBall 0 1 := by
      intro y hy
      rw [Function.mem_support] at hy
      have h1 : ℓ⁻¹ • y ∈ Metric.ball (0 : R2) 1 :=
        hfs (subset_tsupport _ (Function.mem_support.2 hy))
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hℓ0)] at h1
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖y‖ ≤ ℓ⁻¹ * ‖y‖ := le_mul_of_one_le_left (norm_nonneg _) hlam
      linarith
    exact (closure_minimal hsub Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by norm_num))
  · have hS0 : ∀ i, 0 ≤ Analysis.cn i Pr.f := fun i ↦ ENNReal.toReal_nonneg
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    rw [Analysis.iteratedPartialDeriv_comp_smul hf ℓ⁻¹ w]
    simp only [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans hlam)]
    have hcf : Analysis.cnorm w.length Pr.f ≠ ⊤ :=
      (Analysis.cnorm_lt_top (hf.of_le (by exact_mod_cast le_top)) hfc).ne
    have h1 : |iteratedPartialDeriv w Pr.f (ℓ⁻¹ • x)| ≤ Analysis.cn w.length Pr.f :=
      Analysis.abs_iterPartial_le_cn hcf w le_rfl _
    have h2 : Analysis.cn w.length Pr.f ≤ ∑ i ∈ Finset.range (k + 1), Analysis.cn i Pr.f :=
      Finset.single_le_sum (f := fun i ↦ Analysis.cn i Pr.f) (fun i _ ↦ hS0 i)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hw))
    have h3 : (ℓ⁻¹) ^ w.length ≤ (ℓ⁻¹) ^ k := pow_le_pow_right₀ hlam hw
    calc (ℓ⁻¹) ^ w.length * |iteratedPartialDeriv w Pr.f (ℓ⁻¹ • x)| ≤
          (ℓ⁻¹) ^ k * ∑ i ∈ Finset.range (k + 1), Analysis.cn i Pr.f :=
        mul_le_mul h3 (h1.trans h2) (abs_nonneg _) (by positivity)
      _ = _ := rfl

/-- For `N ≥ 1`, `0 < ℓ ≤ 1`, `ℓ ^ (-k) = lamPow k`, and `lamPow` is monotone in `k`. -/
private theorem timeRows_solOp_aux_ell (p : LayerParams) (hN : 1 ≤ p.N) (k : ℕ) :
    0 < p.ell ∧ p.ell ≤ 1 ∧ (p.ell⁻¹) ^ k = lamPow p k ∧ ∀ k', k ≤ k' →
    lamPow p k ≤ lamPow p k' := by
  have hN0 : 0 < p.N := by linarith
  have hβ := p.β_pos
  unfold LayerParams.ell lamPow
  refine ⟨Real.rpow_pos_of_pos hN0 _, ?_, ?_, fun k' hk ↦ ?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  · rw [Real.rpow_neg hN0.le, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  · have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
    exact Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)

/-- Arithmetic for the rows of the main piece: the constants collect into `Cp (log N) ^ Cp`. -/
private theorem timeRows_solOp_aux_mainArith {lnN Cg CR γ Θ G Lb X Kc Cp : ℝ} {j' k : ℕ}
    (hln : 1 ≤ lnN) (hCR0 : 0 ≤ CR) (hCR : CR ≤ lnN ^ Cg) (hγ1 : 1 ≤ γ) (hγ : γ ≤ lnN ^ Cg)
    (hΘ : 0 ≤ Θ) (hG : 0 ≤ G) (hLb : 0 ≤ Lb) (hX : 0 ≤ X) (hKc0 : 0 ≤ Kc) (hKc : Kc ≤ Cp)
    (hCpe : |Cg| * (2 * ((j' : ℝ) + k) + 1) ≤ Cp) :
    Θ * (Kc * (CR * G) * γ ^ (k + 2 * j') * X * Lb) ≤ Cp * lnN ^ Cp * Lb * (G * Θ) * X := by
  have hln0 : 0 < lnN := by linarith
  have hCg : lnN ^ Cg ≤ lnN ^ |Cg| := Real.rpow_le_rpow_of_exponent_le hln (le_abs_self Cg)
  have hCR' : CR ≤ lnN ^ |Cg| := hCR.trans hCg
  have hγ' : γ ≤ lnN ^ |Cg| := hγ.trans hCg
  have hm : CR * γ ^ (k + 2 * j') ≤ lnN ^ Cp := by
    have h1 : γ ^ (k + 2 * j') ≤ (lnN ^ |Cg|) ^ (k + 2 * j') := pow_le_pow_left₀ (by linarith) hγ' _
    have h2 : (lnN ^ |Cg|) ^ (k + 2 * j') = lnN ^ (|Cg| * (k + 2 * j' : ℕ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hln0.le]
    calc CR * γ ^ (k + 2 * j') ≤ lnN ^ |Cg| * (lnN ^ |Cg|) ^ (k + 2 * j') :=
          mul_le_mul hCR' h1 (by positivity) (by positivity)
      _ = lnN ^ (|Cg| + |Cg| * (k + 2 * j' : ℕ)) := by rw [h2, Real.rpow_add hln0]
      _ ≤ lnN ^ Cp := by
          refine Real.rpow_le_rpow_of_exponent_le hln ?_
          have h3 : |Cg| + |Cg| * ((k + 2 * j' : ℕ) : ℝ) ≤ |Cg| * (2 * ((j' : ℝ) + k) + 1) := by
            have : ((k + 2 * j' : ℕ) : ℝ) ≤ 2 * ((j' : ℝ) + k) := by push_cast; linarith
            nlinarith [abs_nonneg Cg]
          linarith
  have hCp0 : 0 ≤ Cp := hKc0.trans hKc
  calc Θ * (Kc * (CR * G) * γ ^ (k + 2 * j') * X * Lb) =
        Kc * (CR * γ ^ (k + 2 * j')) * (Lb * (G * Θ) * X) := by ring
    _ ≤ Cp * lnN ^ Cp * (Lb * (G * Θ) * X) := by
        have : 0 ≤ Lb * (G * Θ) * X := by positivity
        gcongr
    _ = Cp * lnN ^ Cp * Lb * (G * Θ) * X := by ring

/-- Time rows of the first piece of a layer, from the time rows of its label flow and of its
propagator. -/
theorem LayerKin.timeRows_mainPiece (Pr : Profiles) (Cg : ℝ) :
    ∃ Cp : ℕ → ℝ, (∀ n, 0 ≤ Cp n) ∧ ∀ (p : LayerParams) (K : LayerKin) (Kc : S4Const) (Nprev : ℝ),
      K.RecipeBounds p Kc Nprev Cg → (∀ t ∈ Icc K.B.tIn K.B.τ, 0 ≤ K.growth t) →
      ∀ (j : ℕ) (L Lb : ℝ), 1 ≤ L → Nprev ≤ L → L ≤ Lb →
      (ContDiffOn ℝ ∞ (fun t ↦ K.Phi K.B.tIn t) (Icc K.B.tIn K.B.τ) ∧
        ∀ j' ≤ j + 1, ∀ t ∈ Icc K.B.tIn K.B.τ,
        ‖iteratedDerivWithin j' (fun t ↦ K.Phi K.B.tIn t) (Icc K.B.tIn K.B.τ) t‖ ≤
          rowG 9 j' * L ^ j' * ‖K.Phi K.B.tIn t‖) →
      (ContDiffOn ℝ ∞ (fun t ↦ K.Rhat t K.B.tIn) (Icc K.B.tIn K.B.τ) ∧
        ∀ j' ≤ j + 1, ∀ t ∈ Icc K.B.tIn K.B.τ,
        ‖iteratedDerivWithin j' (fun t ↦ K.Rhat t K.B.tIn) (Icc K.B.tIn K.B.τ) t‖ ≤
          rowG 9 j' * Lb ^ j' * ‖K.Rhat t K.B.tIn‖) →
      Pres2TimeRows (Icc K.B.tIn K.B.τ) (K.mainPiece Pr p Nprev) (j + 1)
        (fun j' k t ↦ Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * Lb ^ j' *
          (K.growth t * p.thetaSeed) *
          lamPow p (k + j'))
        (fun j' k t ↦ K.B.nu K.κ p.N * (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * Lb ^ j' *
          (K.growth t * p.thetaSeed) * lamPow p (k + j'))) := by
  set W : ℕ → ℝ := fun i ↦ max (sSup ((fun y ↦ |iteratedDeriv i Pr.wb y|) '' Icc (0 : ℝ) 1))
      0 + 1 with hWdef
  set Sf : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), Analysis.cn i Pr.f with hSfdef
  set Wsum : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range (n + 1), W i with hWsumdef
  have hW1 : ∀ i, 1 ≤ W i := fun i ↦ by grind
  have hW0 : ∀ i, 0 ≤ W i := fun i ↦ zero_le_one.trans (hW1 i)
  have hSf0 : ∀ k, 0 ≤ Sf k := fun k ↦ Finset.sum_nonneg fun i _ ↦ ENNReal.toReal_nonneg
  have hSfm : Monotone Sf := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ ↦
      ENNReal.toReal_nonneg)
  have hWsum : ∀ a n, a ≤ n → W a ≤ Wsum n := fun a n h ↦
    Finset.single_le_sum (f := W) (fun i _ ↦ hW0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  have hWsumm : Monotone Wsum := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ ↦ hW0 i)
  have hWsum0 : ∀ n, 0 ≤ Wsum n := fun n ↦ Finset.sum_nonneg fun i _ ↦ hW0 i
  set Kp : ℕ → ℝ := fun n ↦ 48 ^ n * Wsum n * rowG 9 n * rowG (9 ^ 2) n * Sf n with hKpdef
  have hrg : ∀ (c : ℝ) (i : ℕ), 1 ≤ c → 0 ≤ rowG c i := fun c i hc ↦ by unfold rowG; positivity
  have hKp0 : ∀ n, 0 ≤ Kp n := fun n ↦ by
    simp only [hKpdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) n) (hWsum0 n))
      (hrg 9 n (by norm_num))) (hrg (9 ^ 2) n (by norm_num))) (hSf0 n)
  set Cp : ℕ → ℝ := fun n ↦ Kp n + |Cg| * (2 * n + 1) + 1 with hCpdef
  have hCp0 : ∀ n, 0 ≤ Cp n := fun n ↦ by
    simp only [hCpdef]
    have h1 := hKp0 n
    have h2 : 0 ≤ |Cg| * (2 * (n : ℝ) + 1) := mul_nonneg (abs_nonneg _) (by positivity)
    linarith
  clear_value W Sf Wsum Kp Cp
  refine ⟨Cp, hCp0, ?_⟩
  intro p K Kc Nprev hK hgr0 j L Lb hL1 hNL hLR hΦ hRh
  have hG := hK.gauge
  have hτ := hK.tIn_lt
  have htIn : K.B.tIn ∈ Icc K.B.tIn K.B.τ := ⟨le_rfl, hτ.le⟩
  have hL0 : 0 ≤ L := by linarith
  have hLb0 : 0 ≤ Lb := by linarith
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hν : 0 ≤ K.B.nu K.κ p.N := by
    unfold Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hDc := hK.D_cont
  have hc := fun t x ↦
    K.smulTime_solOp_seedMode_coef Pr p (ramp Pr K.B Nprev) (P := K.mainPiece Pr p Nprev) rfl t x
  obtain ⟨hℓ0, hℓ1, -, -⟩ := timeRows_solOp_aux_ell p hN1 0
  obtain ⟨hφs, hφsupp, hφb⟩ := timeRows_solOp_aux_seed Pr hℓ0 hℓ1
  set bφ : ℕ → ℝ := fun k ↦ lamPow p k * Sf k with hbφdef
  have hlam0 : ∀ k, 0 ≤ lamPow p k := fun k ↦ by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  have hbφ0 : ∀ k, 0 ≤ bφ k := fun k ↦ mul_nonneg (hlam0 k) (hSf0 k)
  have hbφm : Monotone bφ := fun a b hab ↦
    mul_le_mul ((timeRows_solOp_aux_ell p hN1 a).2.2.2 b hab) (hSfm hab) (hSf0 a) (hlam0 b)
  have hφb' : ∀ k, Analysis.cnorm k (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) ≤ ENNReal.ofReal (bφ k) :=
    fun k ↦ by
    have h1 := hφb k
    rw [(timeRows_solOp_aux_ell p hN1 k).2.2.1] at h1
    change Analysis.cnorm k _ ≤ ENNReal.ofReal (lamPow p k * Sf k)
    rw [hSfdef]; exact h1
  have hbφn : ∀ n, bφ n = lamPow p n * Sf n := fun n ↦ by rw [hbφdef]
  clear_value bφ
  set γ := p.gammaStar with hγdef
  have hγ1 : 1 ≤ γ := by
    rw [hγdef]; unfold LayerParams.gammaStar
    rw [le_div_iff₀ hG.psi0_pos]; linarith [hG.psi0_le]
  set Φst : ℝ → R2 →L[ℝ] R2 := fun σ ↦ K.Phi K.B.tIn σ
  set Φts : ℝ → R2 →L[ℝ] R2 := fun σ ↦ K.Phi σ K.B.tIn
  have hΦstC : ContDiffOn ℝ ∞ Φst (Icc K.B.tIn K.B.τ) := hΦ.1
  have hinv : ∀ t ∈ Icc K.B.tIn K.B.τ, ∀ x, Φts t (Φst t x) = x := by
    intro t ht x
    have h1 := linPropagator_inv (fun t ↦ K.B.D t) K.B.tIn K.B.τ hDc K.Phi K.flow K.B.tIn htIn t ht
    have h2 := congrArg (fun T : R2 →L[ℝ] R2 ↦ T x) h1
    simpa using h2
  have hΦb : ∀ t ∈ Icc K.B.tIn K.B.τ, ‖Φst t‖ ≤ γ ∧ ‖Φts t‖ ≤ γ :=
    fun t ht ↦ ⟨hK.deform t ht K.B.tIn htIn, hK.deform K.B.tIn htIn t ht⟩
  have hΦrows : ∀ i ≤ j + 1, ∀ t ∈ Icc K.B.tIn K.B.τ,
      ‖iteratedDerivWithin i Φst (Icc K.B.tIn K.B.τ) t‖ ≤ rowG 9 i * L ^ i * γ :=
    fun i hi t ht ↦ (hΦ.2 i hi t ht).trans
      (mul_le_mul_of_nonneg_left (hK.deform t ht K.B.tIn htIn)
        (mul_nonneg (hrg 9 i (by norm_num)) (pow_nonneg hL0 i)))
  have htr := timeRows_solOp_aux_transport hτ Φst Φts hΦstC hinv 9 L γ 2 le_rfl hL1 hγ1
      (by norm_num) hΦb (j + 1)
    hΦrows (j + 1) le_rfl (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) bφ hφs hφsupp hbφ0 hbφm hφb'
  have hF : CoefTimeRows (Icc K.B.tIn K.B.τ) univ (fun t x ↦ Pr.f (p.ell⁻¹ • Φst t x)) (j + 1)
      (fun d k _ ↦ rowG (9 ^ 2) (d + k) * L ^ d * γ ^ (k + 2 * d) * (1 + 2) ^ d * bφ (k + d)) :=
    ⟨htr.1, fun j' hj' k t ht ↦ by rw [Analysis.cnormOn_univ]; exact htr.2 j' hj' k t ht⟩
  have hgr1 : K.growth K.B.tIn = 1 := by
    unfold LayerKin.growth; rw [K.prop.init K.B.tIn htIn]; simp [e]
  have hRle : ∀ t ∈ Icc K.B.tIn K.B.τ, ‖K.Rhat t K.B.tIn‖ ≤ Kc.CR' * K.growth t := by
    intro t ht
    have h := hK.propagator K.B.tIn htIn t ht ht.1
    rwa [hgr1, mul_one] at h
  have hcomp : ∀ (a' : Fin 2), CoefTimeRows (Icc K.B.tIn K.B.τ) univ (fun t _ ↦
      K.Rhat t K.B.tIn (e 0) a') (j + 1)
      (fun i _ t ↦ rowG 9 i * (Lb) ^ i * (Kc.CR' * K.growth t)) := by
    intro a'
    have hRC := hRh.1
    have hcC : ContDiffOn ℝ ∞ (fun t ↦ K.Rhat t K.B.tIn (e 0) a') (Icc K.B.tIn K.B.τ) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a').comp
        (ContinuousLinearMap.apply ℝ R2 (e 0))).contDiff.comp_contDiffOn hRC
    refine timeRows_solOp_aux_constX hcC (j + 1) _ fun i hi t ht ↦ ?_
    rw [timeRows_solOp_aux_eval (fun t ↦ K.Rhat t K.B.tIn) hτ hRC (e 0) a' i ht]
    set T := iteratedDerivWithin i (fun t ↦ K.Rhat t K.B.tIn) (Icc K.B.tIn K.B.τ) t
    calc |T (e 0) a'| ≤
          ‖T (e 0)‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (T (e 0)) a'
      _ ≤ ‖T‖ * ‖(e 0 : R2)‖ := T.le_opNorm _
      _ = ‖T‖ := by simp [e]
      _ ≤ rowG 9 i * (Lb) ^ i * ‖K.Rhat t K.B.tIn‖ := hRh.2 i hi t ht
      _ ≤ rowG 9 i * (Lb) ^ i * (Kc.CR' * K.growth t) :=
          mul_le_mul_of_nonneg_left (hRle t ht)
            (mul_nonneg (hrg 9 i (by norm_num)) (pow_nonneg hLb0 i))
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have hw : CoefTimeRows (Icc K.B.tIn K.B.τ) univ (fun t _ ↦ ramp Pr K.B Nprev t) (j + 1)
      (fun i _ _ ↦ W i * L ^ i) := by
    have hsm : ContDiff ℝ ∞ (ramp Pr K.B Nprev) := by
      unfold ramp; exact Pr.hw.smooth.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)))
    refine timeRows_solOp_aux_constX hsm.contDiffOn (j + 1) (fun i _ ↦ W i * L ^ i)
        fun i _ t ht ↦ ?_
    refine (timeRows_solOp_aux_ramp Pr K.B hNp hτ i ht).trans ?_
    have hWi : W i = max (sSup ((fun y ↦ |iteratedDeriv i Pr.wb y|) '' Icc (0 : ℝ) 1)) 0 + 1 := by
      rw [hWdef]
    rw [← hWi]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNp.le hNL i) (hW0 i)
  have hCR0 : 0 ≤ Kc.CR' := Kc.CR'_pos.le
  have hcomp' : ∀ (a' : Fin 2), CoefTimeRows (Icc K.B.tIn K.B.τ) univ (fun t _ ↦
      K.Rhat t K.B.tIn (e 0) a') (j + 1)
      (fun i _ t ↦ rowG 9 i * (Lb) ^ i * (Kc.CR' * |K.growth t|)) :=
    fun a' ↦ timeRows_mul_dot_aux_mono (hcomp a') fun i _ t ↦
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hCR0)
        (mul_nonneg (hrg 9 i (by norm_num)) (pow_nonneg hLb0 i))
  have hprod : ∀ (a' : Fin 2), CoefTimeRows (Icc K.B.tIn K.B.τ) univ
      (fun t x ↦ (ramp Pr K.B Nprev t * K.Rhat t K.B.tIn (e 0) a') *
        Pr.f (p.ell⁻¹ • Φst t x)) (j + 1)
      (fun j' k t ↦ (2 : ℝ) ^ j' * 2 ^ k *
        ((2 : ℝ) ^ j' * 2 ^ k * (Wsum j' * rowG 9 j' * (Kc.CR' * |K.growth t|)) *
        (rowG (9 ^ 2) (j' + k) * γ ^ (k + 2 * j') * (3 : ℝ) ^ j' * bφ (k + j')) * (Lb) ^ j')) := by
    intro a'
    have h1 := timeRows_mul_dot_aux_mul hτ (fun i _ _ ↦ mul_nonneg (hW0 i) (pow_nonneg hL0 i))
      (fun i k t ↦ mul_nonneg (mul_nonneg (hrg 9 i (by norm_num)) (pow_nonneg hLb0 i))
        (mul_nonneg hCR0 (abs_nonneg _)))
      hw (hcomp' a')
    have h1' : CoefTimeRows (Icc K.B.tIn K.B.τ) univ (fun t _ ↦
        ramp Pr K.B Nprev t * K.Rhat t K.B.tIn (e 0) a') (j + 1)
        (fun i k t ↦ (2 : ℝ) ^ i * 2 ^ k *
          (Wsum i * rowG 9 i * (Lb) ^ i * (Kc.CR' * |K.growth t|))) := by
      refine timeRows_mul_dot_aux_mono h1 (fun i k t ↦
          timeRows_solOp_aux_rowConvLe _ _ i k t _ (fun a ha ↦ ?_))
      have e1 : W a * L ^ a * (rowG 9 (i - a) * (Lb) ^ (i - a) * (Kc.CR' * |K.growth t|)) =
          W a * rowG 9 (i - a) * (L ^ a * (Lb) ^ (i - a)) * (Kc.CR' * |K.growth t|) := by ring
      have e2 : Wsum i * rowG 9 i * (Lb) ^ i * (Kc.CR' * |K.growth t|) =
          Wsum i * rowG 9 i * ((Lb) ^ a * (Lb) ^ (i - a)) * (Kc.CR' * |K.growth t|) := by
        rw [← pow_add, Nat.add_sub_cancel' ha]
      rw [e1, e2]
      have f1 : W a ≤ Wsum i := hWsum a i ha
      have f2 : rowG 9 (i - a) ≤ rowG 9 i :=
        timeRows_ampGen_aux_rowG_le (by norm_num) (Nat.sub_le i a)
      have f3 : L ^ a ≤ (Lb) ^ a := pow_le_pow_left₀ hL0 hLR a
      have := hWsum0 i; have := hrg 9 i (by norm_num); have := hrg 9 (i - a) (by norm_num)
      gcongr
    have hF0 : ∀ (d k : ℕ) (t : ℝ), 0 ≤ rowG (9 ^ 2) (d + k) * L ^ d * γ ^ (k + 2 * d) * (1 + 2) ^
        d * bφ (k + d) :=
      fun d k _ ↦ by have := hrg (9 ^ 2) (d + k) (by norm_num); have := hbφ0 (k + d); positivity
    have h10 : ∀ (i k : ℕ) (t : ℝ), 0 ≤
        (2 : ℝ) ^ i * 2 ^ k * (Wsum i * rowG 9 i * (Lb) ^ i * (Kc.CR' * |K.growth t|)) :=
      fun i k t ↦ by have := hWsum0 i; have := hrg 9 i (by norm_num); positivity
    have h2 := timeRows_mul_dot_aux_mul hτ h10 hF0 h1' hF
    refine timeRows_mul_dot_aux_mono h2 (fun j' k t ↦
        timeRows_solOp_aux_rowConvLe _ _ j' k t _ (fun a ha ↦ ?_))
    have e3 : (2 : ℝ) ^ a * 2 ^ k * (Wsum a * rowG 9 a * (Lb) ^ a * (Kc.CR' * |K.growth t|)) *
        (rowG (9 ^ 2) (j' - a + k) * L ^ (j' - a) * γ ^ (k + 2 * (j' - a)) * (1 + 2) ^
          (j' - a) * bφ (k + (j' - a))) =
        2 ^ k * (Kc.CR' * |K.growth t|) *
          ((2 : ℝ) ^ a * Wsum a * rowG 9 a * rowG (9 ^ 2) (j' - a + k) * γ ^ (k + 2 * (j' - a)) *
          (1 + 2) ^ (j' - a) * bφ (k + (j' - a)) * ((Lb) ^ a * L ^ (j' - a))) := by ring
    have e4 : (2 : ℝ) ^ j' * 2 ^ k * (Wsum j' * rowG 9 j' * (Kc.CR' * |K.growth t|)) *
        (rowG (9 ^ 2) (j' + k) * γ ^ (k + 2 * j') * (3 : ℝ) ^ j' * bφ (k + j')) * (Lb) ^ j' =
        2 ^ k * (Kc.CR' * |K.growth t|) *
          ((2 : ℝ) ^ j' * Wsum j' * rowG 9 j' * rowG (9 ^ 2) (j' + k) * γ ^ (k + 2 * j') *
          (1 + 2) ^ j' * bφ (k + j') * (Lb) ^ j') := by norm_num; ring
    rw [e3, e4]
    have f1 : (2 : ℝ) ^ a ≤ 2 ^ j' := pow_le_pow_right₀ (by norm_num) ha
    have f2 : Wsum a ≤ Wsum j' := hWsumm ha
    have f3 : rowG 9 a ≤ rowG 9 j' := timeRows_ampGen_aux_rowG_le (by norm_num) ha
    have f4 : rowG (9 ^ 2) (j' - a + k) ≤ rowG (9 ^ 2) (j' + k) :=
      timeRows_ampGen_aux_rowG_le (by norm_num) (by omega)
    have f5 : γ ^ (k + 2 * (j' - a)) ≤ γ ^ (k + 2 * j') := pow_le_pow_right₀ hγ1 (by omega)
    have f6 : ((1 : ℝ) + 2) ^ (j' - a) ≤ (1 + 2) ^ j' := pow_le_pow_right₀ (by norm_num) (by omega)
    have f7 : bφ (k + (j' - a)) ≤ bφ (k + j') := hbφm (by omega)
    have f8 : (Lb) ^ a * L ^ (j' - a) ≤ (Lb) ^ j' := by
      calc (Lb) ^ a * L ^ (j' - a) ≤ (Lb) ^ a * (Lb) ^ (j' - a) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLR _) (pow_nonneg hLb0 _)
        _ = (Lb) ^ j' := by rw [← pow_add, Nat.add_sub_cancel' ha]
    have n1 : 0 ≤ Wsum j' := hWsum0 j'
    have n2 : 0 ≤ rowG 9 j' := hrg 9 j' (by norm_num)
    have n3 : 0 ≤ rowG (9 ^ 2) (j' + k) := hrg (9 ^ 2) (j' + k) (by norm_num)
    have n4 : 0 ≤ bφ (k + j') := hbφ0 (k + j')
    have n5 : 0 ≤ bφ (k + (j' - a)) := hbφ0 (k + (j' - a))
    have n6 : 0 ≤ Wsum a := hWsum0 a
    have n7 : 0 ≤ rowG 9 a := hrg 9 a (by norm_num)
    have n8 : 0 ≤ rowG (9 ^ 2) (j' - a + k) := hrg (9 ^ 2) (j' - a + k) (by norm_num)
    have g1 : (2 : ℝ) ^ a * Wsum a * rowG 9 a ≤ 2 ^ j' * Wsum j' * rowG 9 j' :=
      mul_le_mul (mul_le_mul f1 f2 n6 (by positivity)) f3 n7 (by positivity)
    have g2 : rowG (9 ^ 2) (j' - a + k) * γ ^ (k + 2 * (j' - a)) * (1 + 2) ^ (j' - a) *
        bφ (k + (j' - a)) ≤
        rowG (9 ^ 2) (j' + k) * γ ^ (k + 2 * j') * (1 + 2) ^ j' * bφ (k + j') :=
      mul_le_mul (mul_le_mul (mul_le_mul f4 f5 (by positivity) n3) f6
        (by positivity) (by positivity)) f7 n5 (by positivity)
    have g12 := mul_le_mul g1 g2 (by positivity) (by positivity)
    have g123 := mul_le_mul g12 f8 (by positivity) (by positivity)
    have e5 : (2 : ℝ) ^ a * Wsum a * rowG 9 a * rowG (9 ^ 2) (j' - a + k) * γ ^ (k + 2 * (j' - a)) *
          (1 + 2) ^ (j' - a) * bφ (k + (j' - a)) * ((Lb) ^ a * L ^ (j' - a)) =
        ((2 : ℝ) ^ a * Wsum a * rowG 9 a) *
          (rowG (9 ^ 2) (j' - a + k) * γ ^ (k + 2 * (j' - a)) * (1 + 2) ^
            (j' - a) * bφ (k + (j' - a))) *
          ((Lb) ^ a * L ^ (j' - a)) := by ring
    have e6 : (2 : ℝ) ^ j' * Wsum j' * rowG 9 j' * rowG (9 ^ 2) (j' + k) * γ ^ (k + 2 * j') *
          (1 + 2) ^ j' * bφ (k + j') * (Lb) ^ j' =
        ((2 : ℝ) ^ j' * Wsum j' * rowG 9 j') *
          (rowG (9 ^ 2) (j' + k) * γ ^ (k + 2 * j') * (1 + 2) ^ j' * bφ (k + j')) *
          (Lb) ^ j' := by ring
    rw [e5, e6]
    exact mul_le_mul_of_nonneg_left g123 (by positivity)
  have hlnN : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hG.N_ge
  have hγg : γ ≤ Real.log p.N ^ Cg := hG.gammaStar
  have hCRg : Kc.CR' ≤ Real.log p.N ^ Cg := hG.CR'
  have hΘ0 : 0 ≤ p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_nonneg hNpos.le _
  have hdom : ∀ j' ≤ j + 1, ∀ (k : ℕ), ∀ t ∈ Icc K.B.tIn K.B.τ,
      p.thetaSeed * ((2 : ℝ) ^ j' * 2 ^ k *
        ((2 : ℝ) ^ j' * 2 ^ k * (Wsum j' * rowG 9 j' * (Kc.CR' * |K.growth t|)) *
        (rowG (9 ^ 2) (j' + k) * γ ^ (k + 2 * j') * (3 : ℝ) ^ j' * bφ (k + j')) * (Lb) ^ j')) ≤
      Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * (Lb) ^ j' * (K.growth t * p.thetaSeed) *
        lamPow p (k + j') := by
    intro j' _ k t ht
    rw [abs_of_nonneg (hgr0 t ht)]
    set n := j' + k with hn
    set Kc : ℝ := (2 : ℝ) ^ j' * 2 ^ k * (2 ^ j' * 2 ^ k) * Wsum j' * rowG 9 j' * rowG (9 ^ 2) n *
        3 ^ j' * Sf n with hKc
    have hKc0 : 0 ≤ Kc := by
      rw [hKc]; have := hWsum0 j'; have := hrg 9 j' (by norm_num); have := hrg (9 ^ 2) n
          (by norm_num); have := hSf0 n; positivity
    have hKcle : Kc ≤ Cp n := by
      have h1 : Kc ≤ Kp n := by
        rw [hKc]; simp only [hKpdef]
        have g1 : (2 : ℝ) ^ j' * 2 ^ k * (2 ^ j' * 2 ^ k) * 3 ^ j' ≤ 48 ^ n := by
          have e1 : (2 : ℝ) ^ j' * 2 ^ k * (2 ^ j' * 2 ^ k) * 3 ^ j' = 4 ^ n * 3 ^ j' := by
            rw [hn, pow_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow]; ring
          rw [e1]
          calc (4 : ℝ) ^ n * 3 ^ j' ≤ 4 ^ n * 12 ^ n :=
              mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (by norm_num) (by omega : j' ≤ n)).trans
                (pow_le_pow_left₀ (by norm_num) (by norm_num) n)) (by positivity)
            _ = 48 ^ n := by rw [← mul_pow]; norm_num
        have g2 : Wsum j' ≤ Wsum n := hWsumm (by omega)
        have g3 : rowG 9 j' ≤ rowG 9 n := timeRows_ampGen_aux_rowG_le (by norm_num) (by omega)
        have := hWsum0 n; have := hrg 9 n (by norm_num); have :=
          hrg (9 ^ 2) n (by norm_num); have := hSf0 n
        calc (2 : ℝ) ^ j' * 2 ^ k * (2 ^ j' * 2 ^ k) * Wsum j' * rowG 9 j' *
              rowG (9 ^ 2) n * 3 ^ j' * Sf n
            = ((2 : ℝ) ^ j' * 2 ^ k * (2 ^ j' * 2 ^ k) * 3 ^ j') * Wsum j' * rowG 9 j' *
              rowG (9 ^ 2) n * Sf n := by ring
          _ ≤ 48 ^ n * Wsum n * rowG 9 n * rowG (9 ^ 2) n * Sf n := by
              have a1 := mul_le_mul g1 g2 (hWsum0 j') (by positivity)
              have a2 := mul_le_mul a1 g3 (hrg 9 j' (by norm_num))
                  (mul_nonneg (by positivity) (hWsum0 n))
              have a3 := mul_le_mul_of_nonneg_right a2 (hrg (9 ^ 2) n (by norm_num))
              exact mul_le_mul_of_nonneg_right a3 (hSf0 n)
      have h2 : Kp n ≤ Cp n := by simp only [hCpdef]; have := abs_nonneg Cg; nlinarith
      exact h1.trans h2
    have hCpe : |Cg| * (2 * ((j' : ℝ) + k) + 1) ≤ Cp n := by
      simp only [hCpdef, hn]; push_cast; have := hKp0 (j' + k); linarith
    have hmain := timeRows_solOp_aux_mainArith (j' := j') (k := k) (Θ := p.thetaSeed)
        (G := K.growth t)
      (Lb := (Lb) ^ j') (X := lamPow p (k + j')) hlnN hCR0 hCRg hγ1 hγg hΘ0 (hgr0 t ht)
      (pow_nonneg hLb0 _) (hlam0 _) hKc0 hKcle hCpe
    refine le_trans (le_of_eq ?_) hmain
    rw [hKc, hbφn, show k + j' = n by omega]
    ring
  have hθ10 : (K.mainPiece Pr p Nprev).th.g 1 0 =
      fun t x ↦ (-p.thetaSeed) *
        ((ramp Pr K.B Nprev t * K.Rhat t K.B.tIn (e 0) 0) * Pr.f (p.ell⁻¹ • Φst t x)) := by
    funext t x; rw [(hc t x).1]; unfold LayerKin.growth LayerKin.backLabel; ring
  have hω10 : (K.mainPiece Pr p Nprev).om.g 1 0 =
      fun t x ↦ (-p.thetaSeed * K.B.nu K.κ p.N) *
        ((ramp Pr K.B Nprev t * K.Rhat t K.B.tIn (e 0) 1) * Pr.f (p.ell⁻¹ • Φst t x)) := by
    funext t x; rw [(hc t x).2.1]; unfold LayerKin.whatD LayerKin.backLabel; ring
  have hzero : ∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
      (K.mainPiece Pr p Nprev).th.g l q = (fun _ _ ↦ 0) ∧ (K.mainPiece Pr p Nprev).om.g l q =
        (fun _ _ ↦ 0) := by
    intro l q hne
    refine ⟨funext fun t ↦ funext fun x ↦ ?_, funext fun t ↦ funext fun x ↦ ?_⟩
    · exact ((hc t x).2.2.1 l q hne).1
    · exact ((hc t x).2.2.1 l q hne).2
  have hθrows := timeRows_mul_dot_aux_const (-p.thetaSeed) (hprod 0)
  have hωrows := timeRows_mul_dot_aux_const (-p.thetaSeed * K.B.nu K.κ p.N) (hprod 1)
  refine ⟨⟨fun l q ↦ ?_, fun j' hj' k t ht l q ↦ ?_⟩, ⟨fun l q ↦ ?_, fun j' hj' k t ht l q ↦ ?_⟩⟩
  · by_cases h10 : (l, q) = (1, (0 : Fin 2))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
      rw [hθ10]; exact hθrows.1
    · rw [(hzero l q h10).1]; exact contDiffOn_const
  · by_cases h10 : (l, q) = (1, (0 : Fin 2))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
      rw [hθ10, ← Analysis.cnormOn_univ]
      refine (hθrows.2 j' hj' k t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [abs_neg, abs_of_nonneg hΘ0]
      exact hdom j' hj' k t ht
    · rw [(hzero l q h10).1]
      exact (timeRows_neg_Ppos_aux_zero _ j' k t _)
  · by_cases h10 : (l, q) = (1, (0 : Fin 2))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
      rw [hω10]; exact hωrows.1
    · rw [(hzero l q h10).2]; exact contDiffOn_const
  · by_cases h10 : (l, q) = (1, (0 : Fin 2))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
      rw [hω10, ← Analysis.cnormOn_univ]
      refine (hωrows.2 j' hj' k t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [abs_mul, abs_neg, abs_of_nonneg hΘ0, abs_of_nonneg hν]
      calc p.thetaSeed * K.B.nu K.κ p.N * _ = K.B.nu K.κ p.N * (p.thetaSeed * _) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdom j' hj' k t ht) hν
    · rw [(hzero l q h10).2]
      exact (timeRows_neg_Ppos_aux_zero _ j' k t _)

/-- Time rows of the propagator and of the main piece. Above a threshold, under the stage
hypotheses, time data `BgTimeData` of the background of order `j` with rate `L ≥ N_prev`, rate
bounds `bbar L ^ a` on the generator and a bound `MΦ` on the flow: the evolution of data supported
in a ball has time rows of order `j + 1` with rate `L + bbar σ`, and the main piece has rows
`Cp (log N) ^ Cp (L + bbar σ) ^ j' envScale₁ N ^ (2β(k + j'))`. Each time derivative costs one
factor of the rate. -/
theorem timeRows_solOp (Pr : Profiles) (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Cp : ℕ → ℝ, (∀ n, 0 ≤ Cp n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L →
      ∀ (bbar MΦ : ℝ), (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      (∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ MΦ) →
      (∀ (H : Pres2) (s : ℝ) (ρ : ℝ) (h : ℕ → ℝ), s ∈ Icc B.tIn B.τ → s < B.τ → 0 ≤ ρ →
        (∀ k, 0 ≤ h k) → Monotone h →
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (H.th.g l q s) ∧ ContDiff ℝ ∞ (H.om.g l q s)) →
        (∀ (l : ℕ) (q : Fin 2) (k : ℕ), Analysis.cnorm k (H.th.g l q s) ≤ ENNReal.ofReal (h k) ∧
          Analysis.cnorm k (H.om.g l q s) ≤ ENNReal.ofReal (B.nu κ p.N * l * h k) ∧
          tsupport (H.th.g l q s) ⊆ Metric.ball 0 ρ ∧ tsupport (H.om.g l q s) ⊆ Metric.ball 0 ρ) →
        Pres2TimeRows (Icc s B.τ) (solOp R p.N s H) (j + 1)
          (fun j' k t ↦ rowG c (j' + k) * (L + bbar * B.sigma κ) ^ j' * MΦ ^ (k + 2 * j') *
            (1 + ρ) ^ j' * ‖R.Rhat t s‖ * h (k + j'))
          (fun j' k t ↦ B.nu κ p.N * (max H.th.L H.om.L : ℕ) *
            (rowG c (j' + k) * (L + bbar * B.sigma κ) ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' *
              ‖R.Rhat t s‖ * h (k + j')))) ∧
      Pres2TimeRows (Icc B.tIn B.τ) (mainPiece Pr p R Nprev) (j + 1)
        (fun j' k t ↦ Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * (L + bbar * B.sigma κ) ^ j' *
          envScale p R 1 t * lamPow p (k + j'))
        (fun j' k t ↦ B.nu κ p.N *
          (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * (L + bbar * B.sigma κ) ^ j' *
          envScale p R 1 t * lamPow p (k + j'))) := by
  obtain ⟨Cp, hCp0, hmain⟩ := LayerKin.timeRows_mainPiece Pr Cg
  refine ⟨(9 : ℝ) ^ 12, by norm_num, Cp, hCp0, 0, ?_⟩
  intro p _ _ κ B R K Nprev hG hS hA j L hBT hNL bbar MΦ hB hsup
  have hτ := hS.wf.tIn_lt
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hτ.le⟩
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL0 : 0 ≤ L := by linarith
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) B.tIn htIn
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLR : L ≤ L + bbar * B.sigma κ := le_add_of_nonneg_right (mul_nonneg hbbar hσ)
  have hν : 0 ≤ B.nu κ p.N := by
    unfold Background.nu; exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hDc : ContinuousOn (fun t ↦ B.D t) (Icc B.tIn B.τ) := hBT.smoothD.continuousOn
  have hKin := timeRows_props_aux_main p R K Nprev Cg hG hS j L hBT bbar hB
  refine ⟨fun H s ρ h hs hsτ hρ hh0 hhm hHs hHb ↦ ?_, ?_⟩
  · have hr9 : ∀ i, 0 ≤ rowG 9 i := fun i ↦ by unfold rowG; positivity
    have h1 := timeRows_solOp_aux_solRows R p.N hν hDc 9 L (L + bbar * B.sigma κ) MΦ (by norm_num)
        hL1 hLR (j + 1) hsup
      (fun s hs ↦ (hKin s hs).2.1.1)
      (fun s hs i hi t ht ↦ ((hKin s hs).2.1.2 i hi t ht).trans
        (mul_le_mul_of_nonneg_left (hsup t ht s hs) (mul_nonneg (hr9 i) (pow_nonneg hL0 i))))
      (fun s hs ↦ (hKin s hs).2.2.1)
      (fun s hs i hi t ht ↦ (hKin s hs).2.2.2 i hi t ht)
      H s ρ h hs hsτ hρ hh0 hhm hHs hHb
    have e : ((9 : ℝ) * 9) ^ 6 = 9 ^ 12 := by norm_num
    rw [e] at h1
    exact h1
  have henv : ∀ t, envScale p R 1 t = R.growth t * p.thetaSeed := fun t ↦ by
    unfold envScale; simp
  simp only [henv]
  exact hmain p R.layerKin K Nprev (hS.recipeBounds hG) (fun t ht ↦ (hA t ht).1) j L _ hL1 hNL hLR
    (hKin B.tIn htIn).2.1 (hKin B.tIn htIn).2.2

end Layer
end BoussinesqBlowup

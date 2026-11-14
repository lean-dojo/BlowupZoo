/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Layer.LayerSup
import BoussinesqBlowup.Original.Layer.Stage.StageProposition.Force
import BoussinesqBlowup.Original.Layer.TimeRates.Shear.StructuredShear.CorrectorRows
import Mathlib.Analysis.Complex.ExponentialBounds

import BoussinesqBlowup.Original.Layer.TimeRates.Force.Corrector.RealPacket
public import BoussinesqBlowup.Original.Layer.TimeRates.Shear.NonlocalShear
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Time rates of the corrector residual and the regularity constants

Bounds the time derivatives of the residual left by the corrector (`time_rates_force_corr`),
through Leibniz formulas for its temperature and vorticity parts (`time_rates_force_corr_aux_idTh`,
`time_rates_force_corr_aux_idOm`) and binomial convolution bounds
(`sum_choose_mul_le_mul_add_pow`). It also defines the constants `kmaxβ`, `Ereg` and `Kreg` in
which the time regularity statements of the solution construction are written. The envelope rows of
the real packets of the pieces are in `BoussinesqBlowup.Layer.TimeRates.Force.Corrector.RealPacket`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time derivatives commute with advection by a fixed field: `∂_t^n (u · ∇F) = u · ∇(∂_t^n F)` for
a jointly smooth family `F`. -/
private theorem time_rates_force_corr_aux_advect_dt {a b : ℝ} (hab : a < b) (u : R2 → R2)
    (F : ℝ → R2 → ℝ)
    (hF : EnvSmooth (Icc a b) F) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : R2) :
    iteratedDerivWithin n (fun s ↦ advect u (F s) x) (Icc a b) t =
      advect u (fun y ↦ iteratedDerivWithin n (fun s ↦ F s y) (Icc a b) t) x := by
  have hUq := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hpd : ∀ i : Fin 2, ContDiffWithinAt ℝ n (fun s ↦ pd i (F s) x) (Icc a b) t := fun i ↦
    ((timeRows_mul_fun_aux_tslice hab _ (timeRows_parA_aux_pdw F hF [i]) x) t ht).of_le (hle n)
  unfold advect
  have e1 : (fun s ↦ u x 0 * pd 0 (F s) x + u x 1 * pd 1 (F s) x) =
      ((fun s ↦ u x 0 * pd 0 (F s) x) + fun s ↦ u x 1 * pd 1 (F s) x) := by rfl
  rw [e1, iteratedDerivWithin_add ht hUq (contDiffWithinAt_const.mul (hpd 0))
      (contDiffWithinAt_const.mul (hpd 1)),
    iteratedDerivWithin_const_mul ht hUq _ (hpd 0), iteratedDerivWithin_const_mul ht hUq _ (hpd 1),
    ← timeRows_recip_aux_comm hab 0 n F hF t ht x, ← timeRows_recip_aux_comm hab 1 n F hF t ht x]

/-- The `n`-th time derivative of the advection of a fixed function `f` by a jointly smooth velocity
is the advection of `f` by the `n`-th time derivative of the velocity. -/
private theorem time_rates_force_corr_aux_advect_du {a b : ℝ} (hab : a < b) (u : ℝ → R2 → R2)
    (hu : ∀ i : Fin 2, EnvSmooth (Icc a b) (fun s x ↦ u s x i)) (f : R2 → ℝ) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b)
    (x : R2) :
    iteratedDerivWithin n (fun s ↦ advect (u s) f x) (Icc a b) t =
      iteratedDerivWithin n (fun s ↦ u s x 0) (Icc a b) t * pd 0 f x +
        iteratedDerivWithin n (fun s ↦ u s x 1) (Icc a b) t * pd 1 f x := by
  have hUq := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hc : ∀ i : Fin 2, ContDiffWithinAt ℝ n (fun s ↦ u s x i) (Icc a b) t := fun i ↦
    ((timeRows_mul_fun_aux_tslice hab _ (hu i) x) t ht).of_le (hle n)
  unfold advect
  have e1 : (fun s ↦ u s x 0 * pd 0 f x + u s x 1 * pd 1 f x) =
      ((fun s ↦ u s x 0 * pd 0 f x) + fun s ↦ u s x 1 * pd 1 f x) := by rfl
  rw [e1, iteratedDerivWithin_add ht hUq ((hc 0).mul contDiffWithinAt_const)
      ((hc 1).mul contDiffWithinAt_const),
    iteratedDerivWithin_mul_const ht hUq (hc 0) _, iteratedDerivWithin_mul_const ht hUq (hc 1) _]

/-- The Leibniz formula for the temperature residual of the correction: its `n`-th time derivative
is the sum over `a ≤ n` of `C(n, a) c^(a)(t)` times the advection by `corrVel` of the `(n - a)`-th
time derivative of background plus layer temperature. -/
private theorem time_rates_force_corr_aux_idTh {κ : ℝ} (p : LayerParams) {B : Background}
    (R : RecipeKin κ p.M B) (Pr : Profiles)
    (Nprev : ℝ) (hab : B.tIn < B.τ) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (n : ℕ) (x : R2)
    (hc : ContDiffOn ℝ ∞ (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ))
    (hF : EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.Th s y + thetaLayer Pr p R Nprev s y)) :
    iteratedDerivWithin n (fun s ↦ corrResTh Pr p R Nprev s x) (Icc B.tIn B.τ) t =
      ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * iteratedDerivWithin a (corrCoeff Pr p R Nprev)
        (Icc B.tIn B.τ) t *
        advect (corrVel Pr) (fun y ↦ iteratedDerivWithin (n - a)
          (fun s ↦ B.Th s y + thetaLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t) x := by
  have hU := uniqueDiffOn_Icc hab
  have hle : ∀ m : ℕ, (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦ by exact_mod_cast le_top
  have hcn : ContDiffWithinAt ℝ n (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t :=
    (hc t ht).of_le (hle n)
  have hpd : ∀ i : Fin 2, ContDiffWithinAt ℝ n (fun s ↦
      pd i (fun y ↦ B.Th s y + thetaLayer Pr p R Nprev s y) x)
      (Icc B.tIn B.τ) t := fun i ↦
    ((timeRows_mul_fun_aux_tslice hab _ (timeRows_parA_aux_pdw _ hF [i]) x) t ht).of_le (hle n)
  have hadv : ContDiffWithinAt ℝ n (fun s ↦
      advect (corrVel Pr) (fun y ↦ B.Th s y + thetaLayer Pr p R Nprev s y) x)
      (Icc B.tIn B.τ) t := by
    unfold advect
    exact (contDiffWithinAt_const.mul (hpd 0)).add (contDiffWithinAt_const.mul (hpd 1))
  have e : (fun s ↦ corrResTh Pr p R Nprev s x) =
      (corrCoeff Pr p R Nprev) * fun s ↦
        advect (corrVel Pr) (fun y ↦ B.Th s y + thetaLayer Pr p R Nprev s y) x := by
    rfl
  rw [e, iteratedDerivWithin_mul ht hU hcn hadv]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [time_rates_force_corr_aux_advect_dt hab (corrVel Pr) _ hF (n - a) t ht x]

/-- The Leibniz formula for the vorticity residual of the correction: its `n`-th time derivative is
`c^(n+1)(t) χ_c` plus the sum over `a ≤ n` of `C(n, a) c^(a)(t)` times the `(n - a)`-th time
derivative of the transport of `χ_c` by background plus layer velocity and of the advection by
`corrVel` of background plus pieces vorticity. -/
private theorem time_rates_force_corr_aux_idOm {κ : ℝ} (p : LayerParams) {B : Background}
    (R : RecipeKin κ p.M B) (Pr : Profiles)
    (Nprev : ℝ) (hab : B.tIn < B.τ) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (n : ℕ) (x : R2)
    (hc : ContDiffOn ℝ ∞ (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ))
    (hOP : EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.Om s y + omegaPieces Pr p R Nprev s y))
    (hW : ∀ i : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s y ↦
      B.U s y i + uLayer Pr p R Nprev s y i)) :
    iteratedDerivWithin n (fun s ↦ corrResOm Pr p R Nprev s x) (Icc B.tIn B.τ) t =
      iteratedDerivWithin (n + 1) (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t * Pr.χc x +
        ∑ a ∈ Finset.range (n + 1),
          (n.choose a : ℝ) * iteratedDerivWithin a (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t *
          (iteratedDerivWithin (n - a) (fun s ↦ B.U s x 0 + uLayer Pr p R Nprev s x 0)
            (Icc B.tIn B.τ) t * pd 0 Pr.χc x +
            iteratedDerivWithin (n - a) (fun s ↦ B.U s x 1 + uLayer Pr p R Nprev s x 1)
              (Icc B.tIn B.τ) t * pd 1 Pr.χc x +
            advect (corrVel Pr) (fun y ↦ iteratedDerivWithin (n - a)
              (fun s ↦ B.Om s y + omegaPieces Pr p R Nprev s y) (Icc B.tIn B.τ) t) x) := by
  have hU := uniqueDiffOn_Icc hab
  have hle : ∀ m : ℕ, (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦ by exact_mod_cast le_top
  have hcn : ContDiffWithinAt ℝ n (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t :=
    (hc t ht).of_le (hle n)
  have hc' : ContDiffOn ℝ ∞ (derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ))
      (Icc B.tIn B.τ) :=
    hc.derivWithin hU (by exact_mod_cast le_top)
  have hc'n : ContDiffWithinAt ℝ n (derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ))
      (Icc B.tIn B.τ) t :=
    (hc' t ht).of_le (hle n)
  have hpd : ∀ i : Fin 2, ContDiffWithinAt ℝ n (fun s ↦
      pd i (fun y ↦ B.Om s y + omegaPieces Pr p R Nprev s y) x)
      (Icc B.tIn B.τ) t := fun i ↦
    ((timeRows_mul_fun_aux_tslice hab _ (timeRows_parA_aux_pdw _ hOP [i]) x) t ht).of_le (hle n)
  have hadv : ContDiffWithinAt ℝ n (fun s ↦
      advect (corrVel Pr) (fun y ↦ B.Om s y + omegaPieces Pr p R Nprev s y) x)
      (Icc B.tIn B.τ) t := by
    unfold advect
    exact (contDiffWithinAt_const.mul (hpd 0)).add (contDiffWithinAt_const.mul (hpd 1))
  have hWs : ∀ i : Fin 2, ContDiffWithinAt ℝ n (fun s ↦ B.U s x i + uLayer Pr p R Nprev s x i)
      (Icc B.tIn B.τ) t := fun i ↦
    ((timeRows_mul_fun_aux_tslice hab _ (hW i) x) t ht).of_le (hle n)
  have hadvW : ContDiffWithinAt ℝ n (fun s ↦
      advect (fun y ↦ B.U s y + uLayer Pr p R Nprev s y) Pr.χc x) (Icc B.tIn B.τ) t := by
    unfold advect
    exact ((hWs 0).mul contDiffWithinAt_const).add ((hWs 1).mul contDiffWithinAt_const)
  have hpull : ∀ s, advect (fun y ↦ B.U s y + uLayer Pr p R Nprev s y) (fun y ↦
      corrCoeff Pr p R Nprev s * Pr.χc y) x =
      corrCoeff Pr p R Nprev s * advect (fun y ↦ B.U s y + uLayer Pr p R Nprev s y) Pr.χc x := by
    intro s
    have h0 : ∀ i : Fin 2, pd i (fun y ↦ corrCoeff Pr p R Nprev s * Pr.χc y) x =
        corrCoeff Pr p R Nprev s * pd i Pr.χc x := by
      intro i
      change ∂[i] (fun y ↦ corrCoeff Pr p R Nprev s * Pr.χc y) x =
          corrCoeff Pr p R Nprev s * ∂[i] Pr.χc x
      rw [Analysis.partialDeriv_const_mul]
    unfold advect
    rw [h0 0, h0 1]
    ring
  have e : (fun s ↦ corrResOm Pr p R Nprev s x) = fun s ↦
      (derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) s * Pr.χc x +
        corrCoeff Pr p R Nprev s * advect (fun y ↦ B.U s y + uLayer Pr p R Nprev s y) Pr.χc x) +
      corrCoeff Pr p R Nprev s * advect (corrVel Pr) (fun y ↦
        B.Om s y + omegaPieces Pr p R Nprev s y) x := by
    funext s
    rw [← hpull s]
    rfl
  have h1 : ContDiffWithinAt ℝ n (fun s ↦
      derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) s * Pr.χc x) (Icc B.tIn B.τ) t :=
    hc'n.mul contDiffWithinAt_const
  have h2 : ContDiffWithinAt ℝ n (fun s ↦ corrCoeff Pr p R Nprev s *
      advect (fun y ↦ B.U s y + uLayer Pr p R Nprev s y) Pr.χc x) (Icc B.tIn B.τ) t := hcn.mul hadvW
  have h3 : ContDiffWithinAt ℝ n (fun s ↦ corrCoeff Pr p R Nprev s *
      advect (corrVel Pr) (fun y ↦ B.Om s y + omegaPieces Pr p R Nprev s y) x) (Icc B.tIn B.τ)
        t := hcn.mul hadv
  have hm2 : iteratedDerivWithin n (fun s ↦ corrCoeff Pr p R Nprev s *
      advect (fun y ↦ B.U s y + uLayer Pr p R Nprev s y) Pr.χc x) (Icc B.tIn B.τ) t =
      ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * iteratedDerivWithin a (corrCoeff Pr p R Nprev)
        (Icc B.tIn B.τ) t *
        iteratedDerivWithin (n - a) (fun s ↦
          advect (fun y ↦ B.U s y + uLayer Pr p R Nprev s y) Pr.χc x) (Icc B.tIn B.τ) t := by
    rw [show (fun s ↦ corrCoeff Pr p R Nprev s * advect (fun y ↦
        B.U s y + uLayer Pr p R Nprev s y) Pr.χc x) =
      (corrCoeff Pr p R Nprev) * fun s ↦
        advect (fun y ↦ B.U s y + uLayer Pr p R Nprev s y) Pr.χc x from rfl,
      iteratedDerivWithin_mul ht hU hcn hadvW]
  have hm3 : iteratedDerivWithin n (fun s ↦ corrCoeff Pr p R Nprev s *
      advect (corrVel Pr) (fun y ↦ B.Om s y + omegaPieces Pr p R Nprev s y) x) (Icc B.tIn B.τ) t =
      ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * iteratedDerivWithin a (corrCoeff Pr p R Nprev)
        (Icc B.tIn B.τ) t *
        iteratedDerivWithin (n - a) (fun s ↦
          advect (corrVel Pr) (fun y ↦ B.Om s y + omegaPieces Pr p R Nprev s y) x)
          (Icc B.tIn B.τ) t := by
    rw [show (fun s ↦ corrCoeff Pr p R Nprev s * advect (corrVel Pr) (fun y ↦
        B.Om s y + omegaPieces Pr p R Nprev s y) x) =
      (corrCoeff Pr p R Nprev) * fun s ↦
        advect (corrVel Pr) (fun y ↦ B.Om s y + omegaPieces Pr p R Nprev s y) x from rfl,
      iteratedDerivWithin_mul ht hU hcn hadv]
  rw [e, iteratedDerivWithin_fun_add ht hU (h1.add h2) h3, iteratedDerivWithin_fun_add ht hU h1 h2,
    iteratedDerivWithin_mul_const ht hU hc'n, ← iteratedDerivWithin_succ', hm2, hm3, add_assoc,
      ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [time_rates_force_corr_aux_advect_du hab (fun s y ↦ B.U s y + uLayer Pr p R Nprev s y) hW Pr.χc
      (n - a) t ht x,
    time_rates_force_corr_aux_advect_dt hab (corrVel Pr) _ hOP (n - a) t ht x]
  try simp only [PiLp.add_apply]
  ring

/-- A family that vanishes outside a closed set `K` at every time of `J` has each time derivative
supported in `K`. -/
theorem time_rates_force_corr_aux_dsupp {J : Set ℝ} {f : ℝ → R2 → ℝ} {K : Set R2} (hK : IsClosed K)
    (hf : ∀ s ∈ J, ∀ x ∉ K, f s x = 0) (n : ℕ) {t : ℝ} (ht : t ∈ J) :
    tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) J t) ⊆ K := by
  refine closure_minimal (fun x hx ↦ ?_) hK
  by_contra hx'
  refine hx ?_
  have heq : Set.EqOn (fun s ↦ f s x) (fun _ ↦ (0 : ℝ)) J := fun s hs ↦ hf s hs x hx'
  change iteratedDerivWithin n (fun s ↦ f s x) J t = 0
  rw [iteratedDerivWithin_congr heq ht, iteratedDerivWithin_const]; simp

/-- A smooth compactly supported planar function has finite `C^k` norm. -/
private theorem cnorm_ne_top_of_hasCompactSupport {k : ℕ} {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Analysis.cnorm k f ≠ ⊤ :=
  (Analysis.cnorm_lt_top (hf.of_le (by exact_mod_cast le_top)) hc).ne

/-- The real `C^k` norm is subadditive on smooth compactly supported planar functions. -/
private theorem cn_add_le_of_hasCompactSupport {k : ℕ} {f g : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Analysis.cn k (fun x ↦ f x + g x) ≤ Analysis.cn k f + Analysis.cn k g :=
  Analysis.cn_add_le (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))
    (cnorm_ne_top_of_hasCompactSupport hf hfc) (cnorm_ne_top_of_hasCompactSupport hg hgc)

/-- A finite sum of smooth compactly supported functions with `C^m` norms at most `g a` is smooth,
compactly supported, of finite `C^m` norm, and of `C^m` norm at most `Σ g a`. -/
private theorem time_rates_force_corr_aux_cnsum (m : ℕ) (s : Finset ℕ) (f : ℕ → R2 → ℝ)
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a) ∧ HasCompactSupport (f a)) (g : ℕ → ℝ)
    (hg : ∀ a ∈ s, Analysis.cn m (f a) ≤ g a) :
    ContDiff ℝ ∞ (fun x ↦ ∑ a ∈ s, f a x) ∧ HasCompactSupport (fun x ↦ ∑ a ∈ s, f a x) ∧
    Analysis.cnorm m (fun x ↦ ∑ a ∈ s, f a x) ≠ ⊤ ∧ Analysis.cn m (fun x ↦ ∑ a ∈ s, f a x) ≤
      ∑ a ∈ s, g a := by
  classical
  have hreg := corrector_residual_small_sumreg_aux s f hf
  refine ⟨hreg.1, hreg.2, cnorm_ne_top_of_hasCompactSupport hreg.1 hreg.2, ?_⟩
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ENNReal.toReal_le_of_le_ofReal le_rfl (cnorm_zero_fun_le m _)
  | insert a s has ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, ContDiff ℝ ∞ (f b) ∧ HasCompactSupport (f b) :=
      fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hregs := corrector_residual_small_sumreg_aux s f hfs
    simp only [Finset.sum_insert has]
    exact (cn_add_le_of_hasCompactSupport hfa.1 hfa.2 hregs.1 hregs.2).trans (add_le_add
      (hg a (Finset.mem_insert_self a s))
      (ih hfs (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)) hregs))

/-- A constant multiple `r f` of a smooth compactly supported `f` with `C^m` norm at most `b` is
smooth, compactly supported, and of `C^m` norm at most `|r| b`. -/
private theorem time_rates_force_corr_aux_cmul (m : ℕ) {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (r : ℝ)
    {b : ℝ} (hb : Analysis.cn m f ≤ b) :
    ContDiff ℝ ∞ (fun x ↦ r * f x) ∧ HasCompactSupport (fun x ↦ r * f x) ∧
    Analysis.cn m (fun x ↦ r * f x) ≤ |r| * b :=
  ⟨contDiff_const.mul hf, hfc.mul_left,
    (Analysis.cn_smul r).trans_le (mul_le_mul_of_nonneg_left hb (abs_nonneg r))⟩

/-- A Leibniz sum `Σ_a C(n, a) c_a g_(n-a)` of smooth compactly supported `g_b` with `|c_a| ≤ cb a`
and `‖g_b‖_(C^m) ≤ gb b` is smooth, compactly supported, and of `C^m` norm at most
`Σ_a C(n, a) cb a gb(n - a)`. -/
private theorem cn_leibniz_sum_le (m n : ℕ) (c cb : ℕ → ℝ) (hcb : ∀ a ≤ n, |c a| ≤ cb a)
    (g : ℕ → R2 → ℝ) (hgs : ∀ b ≤ n, ContDiff ℝ ∞ (g b)) (hgc : ∀ b ≤ n, HasCompactSupport (g b))
    (gb : ℕ → ℝ) (hgb : ∀ b ≤ n, Analysis.cn m (g b) ≤ gb b) :
    ContDiff ℝ ∞ (fun x ↦ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * c a * g (n - a) x) ∧
    HasCompactSupport (fun x ↦ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * c a * g (n - a) x) ∧
    Analysis.cnorm m (fun x ↦ ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * c a * g (n - a) x) ≠ ⊤ ∧
    Analysis.cn m (fun x ↦ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * c a * g (n - a) x) ≤
      ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * cb a * gb (n - a) := by
  refine time_rates_force_corr_aux_cnsum m _ _ (fun a _ ↦ ?_) _ fun a ha ↦ ?_
  · exact ⟨contDiff_const.mul (hgs _ (Nat.sub_le n a)), (hgc _ (Nat.sub_le n a)).mul_left⟩
  · have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rw [Analysis.cn_smul, abs_mul, Nat.abs_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hcb a ha') (Nat.cast_nonneg _))
      (hgb _ (Nat.sub_le n a)) (Analysis.cn_nonneg _ _)
      (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hcb a ha')))

/-- The advection `u · ∇F` of a smooth compactly supported `F` by a smooth field whose components
have `C^m` norm at most `bu` is smooth, compactly supported, and of `C^m` norm at most
`2 · 2^m bu ‖F‖_(C^(m+1))`. -/
private theorem time_rates_force_corr_aux_adv (m : ℕ) (u : R2 → R2) (bu : ℝ)
    (hu : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ u x i) ∧ Analysis.cnorm m (fun x ↦ u x i) ≠ ⊤ ∧
      Analysis.cn m (fun x ↦ u x i) ≤ bu)
    {F : R2 → ℝ} (hFs : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) {fb : ℝ}
    (hfb : Analysis.cn (m + 1) F ≤ fb) :
    ContDiff ℝ ∞ (advect u F) ∧ HasCompactSupport (advect u F) ∧ Analysis.cn m (advect u F) ≤
      2 * (2 ^ m * bu * fb) := by
  have hus : ContDiff ℝ ∞ u := by rw [contDiff_euclidean]; exact fun i ↦ (hu i).1
  have hbu : 0 ≤ bu := (Analysis.cn_nonneg _ _).trans (hu 0).2.2
  obtain ⟨hAs, hAc⟩ := contDiff_advect hus hFs
  obtain ⟨-, hAb⟩ :=
    corrector_residual_small_advect_aux (m := m) hu hFs (cnorm_ne_top_of_hasCompactSupport hFs hFc)
  exact ⟨hAs, hAc hFc, hAb.trans (by gcongr)⟩

/-- Bounds a Leibniz sum `Σ_a C(n, a) c_a (u · ∇F_(n-a))` in `C^m`: when `|c_a| ≤ cb a` and
`‖F_b‖_(C^(m+1)) ≤ fb b`, it is smooth, compactly supported and at most
`Σ_a C(n, a) cb a · 2 · 2^m bu fb(n - a)`. -/
private theorem time_rates_force_corr_aux_thsum (m n : ℕ) (u : R2 → R2) (bu : ℝ)
    (hu : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ u x i) ∧ Analysis.cnorm m (fun x ↦ u x i) ≠ ⊤ ∧
      Analysis.cn m (fun x ↦ u x i) ≤ bu)
    (c : ℕ → ℝ) (cb : ℕ → ℝ) (hcb : ∀ a ≤ n, |c a| ≤ cb a) (F : ℕ → R2 → ℝ)
    (hFs : ∀ b ≤ n, ContDiff ℝ ∞ (F b))
    (hFc : ∀ b ≤ n, HasCompactSupport (F b)) (fb : ℕ → ℝ)
    (hfb : ∀ b ≤ n, Analysis.cn (m + 1) (F b) ≤ fb b) :
    ContDiff ℝ ∞ (fun x ↦ ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * c a * advect u (F (n - a)) x) ∧
    HasCompactSupport (fun x ↦ ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * c a * advect u (F (n - a)) x) ∧
    Analysis.cnorm m (fun x ↦ ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * c a * advect u (F (n - a)) x) ≠ ⊤ ∧
    Analysis.cn m (fun x ↦ ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * c a * advect u (F (n - a)) x) ≤
      ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * cb a * (2 * (2 ^ m * bu * fb (n - a))) :=
  have hadv := fun b hb ↦ time_rates_force_corr_aux_adv m u bu hu (hFs b hb) (hFc b hb) (hfb b hb)
  cn_leibniz_sum_le m n c cb hcb (fun b ↦ advect u (F b)) (fun b hb ↦ (hadv b hb).1)
    (fun b hb ↦ (hadv b hb).2.1) _ fun b hb ↦ (hadv b hb).2.2

/-- A binomial convolution of geometric bounds `a i ≤ α x ^ i` and `b i ≤ β y ^ i` is at most
`α β (x + y) ^ n`. -/
theorem sum_choose_mul_le_mul_add_pow {n : ℕ} {a b : ℕ → ℝ} {α β x y : ℝ} (hb0 : ∀ i ≤ n, 0 ≤ b i)
    (hα : 0 ≤ α) (hx : 0 ≤ x) (ha : ∀ i ≤ n, a i ≤ α * x ^ i) (hb : ∀ i ≤ n, b i ≤ β * y ^ i) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (a i * b (n - i)) ≤ α * β * (x + y) ^ n := by
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (n.choose i : ℝ) * (a i * b (n - i)) ≤
        (n.choose i : ℝ) * ((α * x ^ i) * (β * y ^ (n - i))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (ha i hin) (hb _ (Nat.sub_le _ _)) (hb0 _ (Nat.sub_le _ _))
          (mul_nonneg hα (pow_nonneg hx i))) (Nat.cast_nonneg _)
    _ = α * β * (x ^ i * y ^ (n - i) * (n.choose i : ℝ)) := by ring

/-- The binomial convolution bound: if `x a ≤ T Λ^a` and `0 ≤ y b ≤ S Λ^b`, then
`Σ_a C(n, a) x a y(n - a) ≤ 2^n T S Λ^n`. -/
private theorem time_rates_force_corr_aux_conv (n : ℕ) (x y : ℕ → ℝ) (T S Λ : ℝ)
    (hT : 0 ≤ T) (hΛ : 0 ≤ Λ)
    (hy0 : ∀ b ≤ n, 0 ≤ y b) (hx : ∀ a ≤ n, x a ≤ T * Λ ^ a) (hy : ∀ b ≤ n, y b ≤ S * Λ ^ b) :
    ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * x a * y (n - a) ≤ 2 ^ n * T * S * Λ ^ n := by
  calc ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * x a * y (n - a)
      = ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (x a * y (n - a)) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    _ ≤ T * S * (Λ + Λ) ^ n := sum_choose_mul_le_mul_add_pow hy0 hT hΛ hx hy
    _ = 2 ^ n * T * S * Λ ^ n := by rw [← two_mul, mul_pow]; ring

/-- Final arithmetic for `time_rates_force_corr`: when `U^(2mβ+150) ≤ N`, `L ≤ Lr ≤ L U^2` and `A`
is at most `(U^4 N^(mβ+3))^11 U^3 N N^(-(20mβ+200)) Lr^(j'+1)`, then `A ≤ L^(j'+1) N^(-1/4) / 2`.
The power `N^(-(20mβ+200))` is the smallness of the correction coefficient. -/
private theorem time_rates_force_corr_aux_final (mβ j' : ℕ) (U N L Lr A : ℝ)
    (hj : j' ≤ mβ) (hU : 2 ≤ U)
    (hNe : Real.exp 1 ≤ N) (hUN : U ^ (2 * mβ + 150) ≤ N) (hL : 1 ≤ L) (hLr : L ≤ Lr)
    (hLrU : Lr ≤ L * U ^ 2)
    (hA : A ≤ (U ^ 4 * N ^ (mβ + 3)) ^ 11 *
      (U ^ 3 * N * N ^ (-((20 * mβ + 200 : ℕ) : ℝ))) * Lr ^ (j' + 1)) :
    A ≤ L ^ (j' + 1) * N ^ (-(1 / 4 : ℝ)) / 2 := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hN27 : (2.7 : ℝ) ≤ N := he.trans hNe
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hLr0 : 0 ≤ Lr := by linarith
  have h1 : Lr ^ (j' + 1) ≤ L ^ (j' + 1) * U ^ (2 * mβ + 2) := by
    calc Lr ^ (j' + 1) ≤ (L * U ^ 2) ^ (j' + 1) := pow_le_pow_left₀ hLr0 hLrU _
      _ = L ^ (j' + 1) * U ^ (2 * (j' + 1)) := by rw [mul_pow, ← pow_mul]
      _ ≤ L ^ (j' + 1) * U ^ (2 * mβ + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (by omega)) (by positivity)
  have hNpow : (N ^ (mβ + 3)) ^ 11 * N = N ^ (11 * (mβ + 3) + 1) := by ring
  have h2 : (U ^ 4 * N ^ (mβ + 3)) ^ 11 * (U ^ 3 * N * N ^ (-((20 * mβ + 200 : ℕ) : ℝ))) *
      Lr ^ (j' + 1) ≤
      L ^ (j' + 1) * (U ^ (2 * mβ + 49) *
        (N ^ (11 * (mβ + 3) + 1) * N ^ (-((20 * mβ + 200 : ℕ) : ℝ)))) := by
    have hX0 : 0 ≤ (U ^ 4 * N ^ (mβ + 3)) ^ 11 *
        (U ^ 3 * N * N ^ (-((20 * mβ + 200 : ℕ) : ℝ))) := by positivity
    calc (U ^ 4 * N ^ (mβ + 3)) ^ 11 *
          (U ^ 3 * N * N ^ (-((20 * mβ + 200 : ℕ) : ℝ))) * Lr ^ (j' + 1)
        ≤ (U ^ 4 * N ^ (mβ + 3)) ^ 11 * (U ^ 3 * N * N ^ (-((20 * mβ + 200 : ℕ) : ℝ))) *
          (L ^ (j' + 1) * U ^ (2 * mβ + 2)) :=
          mul_le_mul_of_nonneg_left h1 hX0
      _ = L ^ (j' + 1) * ((U ^ 44 * U ^ 3 * U ^ (2 * mβ + 2)) *
            (((N ^ (mβ + 3)) ^ 11 * N) * N ^ (-((20 * mβ + 200 : ℕ) : ℝ)))) := by ring
      _ = L ^ (j' + 1) * (U ^ (2 * mβ + 49) *
          (N ^ (11 * (mβ + 3) + 1) * N ^ (-((20 * mβ + 200 : ℕ) : ℝ)))) := by
          ring
  have h3 : U ^ (2 * mβ + 49) ≤ N := (pow_le_pow_right₀ hU1 (by omega)).trans hUN
  have h4 : U ^ (2 * mβ + 49) * (N ^ (11 * (mβ + 3) + 1) * N ^ (-((20 * mβ + 200 : ℕ) : ℝ))) ≤
      N ^ (-(1 : ℝ)) := by
    calc U ^ (2 * mβ + 49) * (N ^ (11 * (mβ + 3) + 1) * N ^ (-((20 * mβ + 200 : ℕ) : ℝ)))
        ≤ N * (N ^ (11 * (mβ + 3) + 1) * N ^ (-((20 * mβ + 200 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = N ^ ((1 : ℝ) + ((11 * (mβ + 3) + 1 : ℕ) : ℝ) + (-((20 * mβ + 200 : ℕ) : ℝ))) := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one, Real.rpow_natCast]; ring
      _ ≤ N ^ (-(1 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) mβ]
  have h5 : N ^ (-(1 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) / 2 := by
    have h16 : (16 : ℝ) ≤ N ^ (3 : ℕ) := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) hN27 3
      have : (16 : ℝ) ≤ (2.7 : ℝ) ^ (3 : ℕ) := by norm_num
      linarith
    have h2le : (2 : ℝ) ≤ N ^ (3 / 4 : ℝ) := by
      have hq : (16 : ℝ) ^ (1 / 4 : ℝ) ≤ (N ^ (3 : ℕ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
      have h16q : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by norm_num
      have hNq : (N ^ (3 : ℕ)) ^ (1 / 4 : ℝ) = N ^ (3 / 4 : ℝ) := by cas
      rw [← h16q, ← hNq]; exact hq
    have hsplit : N ^ (-(1 : ℝ)) = N ^ (-(1 / 4 : ℝ)) * (N ^ (3 / 4 : ℝ))⁻¹ := by cas
    rw [hsplit, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by norm_num)).mpr h2le)
        (by positivity)
  calc A ≤ _ := hA
    _ ≤ L ^ (j' + 1) * (U ^ (2 * mβ + 49) *
        (N ^ (11 * (mβ + 3) + 1) * N ^ (-((20 * mβ + 200 : ℕ) : ℝ)))) := h2
    _ ≤ L ^ (j' + 1) * N ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ L ^ (j' + 1) * (N ^ (-(1 / 4 : ℝ)) / 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = L ^ (j' + 1) * N ^ (-(1 / 4 : ℝ)) / 2 := by ring

/-- Finitely many values `f k`, `k ≤ n`, have a common nonnegative upper bound. -/
private theorem exists_nonneg_forall_le (f : ℕ → ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, f k ≤ C :=
  ⟨∑ k ∈ Finset.range (n + 1), |f k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun k hk ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |f k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega)))⟩

/-- Time rows of the corrector residual. Above a threshold, under the hypotheses of Lemma 4.8 and
background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀` and every time
of the stage, the `j'`-th time derivative of the residual of the zero mean correction has
`C^(m₀ - j')` norm of its temperature part plus velocity norm of its vorticity part at most
`L^(j'+1) N^(-1/4) / 2`. -/
theorem time_rates_force_corr (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j') (fun x ↦
          iteratedDerivWithin j' (fun s ↦ corrResTh Pr p R Nprev s x) (Icc B.tIn B.τ) t) +
            velCnorm (p.m0 - j')
              (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                corrResOm Pr p R Nprev s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 2) := by
  classical
  set mβ : ℕ := Nat.floor (1 / (8 * β)) - 10 with hmβ
  set K' : ℕ := 20 * mβ + 200 with hK'
  obtain ⟨Cc, hCc0, Nc, hc5⟩ := corrCoeff_timeRows Pr β Cg K'
  obtain ⟨Nf, Cf, hCf0, hT5⟩ := time_rates_fields Pr β Cg
  obtain ⟨Cb, hCb1, hCbm, Nb, hT1⟩ := timeRows_ampGen β Cg
  obtain ⟨Nls, hls⟩ := layer_cut_smooth Pr β Cg
  obtain ⟨Nω, hωz⟩ := uLayer_decay_smooth_aux Pr β Cg
  obtain ⟨ρχ, hρχ0, hρχ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ tsupport Pr.χc ⊆ Metric.ball (0 : R2) ρ := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : R2)).1 Pr.hχc.compact.isBounded
    exact ⟨max r 1, by positivity, hr.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨cχ, hcχ0, hcχk⟩ := exists_nonneg_forall_le (fun k ↦ Analysis.cn k Pr.χc) (mβ + 2)
  obtain ⟨SCc, hSCc0, hSCca⟩ := exists_nonneg_forall_le Cc (mβ + 2)
  obtain ⟨SCf, hSCf0, hSCfn⟩ := exists_nonneg_forall_le Cf (2 * mβ + 4)
  have hCbm0 : 0 ≤ Cb mβ := zero_le_one.trans (hCb1 mβ)
  have h2pow : (0 : ℝ) ≤ 2 ^ (mβ + 4) := by positivity
  have hCg1 : |Cg| ≤ |Cg| * ((mβ : ℝ) + 4) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith only [(Nat.cast_nonneg mβ : (0 : ℝ) ≤ mβ)])
  obtain ⟨Λ0, hΛ08, h2Λ, hρχΛ, hcχΛ, hSCcΛ, hSCfΛ, hCbΛ⟩ : ∃ Λ0 : ℝ, 8 ≤ Λ0 ∧
      (2 : ℝ) ^ (mβ + 4) ≤ Λ0 ∧ ρχ ≤ Λ0 ∧ cχ ≤ Λ0 ∧ SCc ≤ Λ0 ∧ SCf ≤ Λ0 ∧ Cb mβ ≤ Λ0 :=
    ⟨2 ^ (mβ + 4) + ρχ + cχ + SCc + SCf + Cb mβ + 8, by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [hρχ0.le, hcχ0, hSCc0, hSCf0, hCbm0, h2pow]⟩
  obtain ⟨e0, he01, hSCfe, hCbe, hCge⟩ : ∃ e0 : ℝ, 1 ≤ e0 ∧ SCf ≤ e0 ∧ Cb mβ + |Cg| ≤ e0 ∧
      |Cg| * ((mβ : ℝ) + 4) ≤ e0 :=
    ⟨SCf + Cb mβ + |Cg| * ((mβ : ℝ) + 4) + 1, by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hSCf0, hCbm0, hCg1, abs_nonneg Cg]⟩
  set E : ℕ := 2 * mβ + 150
  obtain ⟨NA, hNA⟩ := polylog_absorb (Λ0 ^ E) ((E : ℝ) * e0) 1 one_pos
  refine ⟨max (max Nc (max Nf (max Nb (max Nls Nω)))) NA, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hGl hA hP _ _ j L hBT hNL j' hj' hj'm t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨hpNc, hpNf, hpNb, hpNls, hpNω⟩, hpNA⟩ := hpN
  have hpm0 : p.m0 = mβ := by rw [hmβ]; unfold LayerParams.m0; rw [hpβ]
  have hwf := hH.wf
  have hτ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hτ
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hsl : ∀ {f : ℝ → R2 → ℝ}, EnvSmooth (Icc B.tIn B.τ) f → ∀ (y : R2) (b : ℕ),
      ContDiffWithinAt ℝ b (fun s ↦ f s y) (Icc B.tIn B.τ) t := fun hf y b ↦
    ((timeRows_mul_fun_aux_tslice hτ _ hf y) t ht).of_le (hle b)
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := (Real.exp_pos 1).trans_le hNe
  have hN1 : 1 ≤ p.N := by linarith only [Real.add_one_le_exp (1 : ℝ), hNe]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith only [hlog1]
  have hg1 : 1 ≤ p.gauge Cg := hG.Aflat.1.trans hG.Aflat.2
  have hg0 : 0 ≤ p.gauge Cg := by linarith only [hg1]
  have hP1 := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.P_le
  have hL0 : 0 ≤ L := by linarith only [hL1]
  set m : ℕ := p.m0 - j'
  have hjm : j' ≤ mβ := hpm0 ▸ hj'm
  have hmk : ∀ d ≤ 3, m + d ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := fun d hd ↦
    (by omega : m + d ≤ p.m0 + 2 + 1).trans
      (Nat.add_le_add_left (Nat.mul_pos (Nat.succ_pos _) (by omega)) _)
  set U : ℝ := Λ0 * Real.log p.N ^ e0 with hU
  have hln1 : 1 ≤ Real.log p.N ^ e0 := Real.one_le_rpow hlog1 (by linarith only [he01])
  have hlnU : Real.log p.N ^ e0 ≤ U :=
    le_mul_of_one_le_left (by linarith only [hln1]) (by linarith only [hΛ08])
  have hΛU : Λ0 ≤ U := le_mul_of_one_le_right (by linarith only [hΛ08]) hln1
  have hU2 : 2 ≤ U := by linarith only [hΛ08, hΛU]
  have hU1 : 1 ≤ U := by linarith only [hU2]
  have hU0 : 0 ≤ U := by linarith only [hU2]
  have hUE : U ^ E ≤ p.N := by
    have h := hNA p.N hpNA
    rwa [Real.rpow_one, mul_comm (E : ℝ), Real.rpow_mul hlog0, Real.rpow_natCast, ← mul_pow] at h
  have hgabs : p.gauge Cg ≤ Real.log p.N ^ |Cg| :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_abs_self _)
  have hgk : ∀ k ≤ mβ + 4, p.gauge Cg ^ k ≤ U := fun k hk ↦ calc
    p.gauge Cg ^ k ≤ (Real.log p.N ^ |Cg|) ^ k := pow_le_pow_left₀ hg0 hgabs k
    _ = Real.log p.N ^ (|Cg| * k) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    _ ≤ U := (Real.rpow_le_rpow_of_exponent_le hlog1 ((mul_le_mul_of_nonneg_left
        (by exact_mod_cast hk : (k : ℝ) ≤ (mβ : ℝ) + 4) (abs_nonneg Cg)).trans hCge)).trans hlnU
  have hgU : p.gauge Cg ≤ U := (pow_one (p.gauge Cg)).ge.trans (hgk 1 (by omega))
  have h2U : (2 : ℝ) ^ (mβ + 4) ≤ U := h2Λ.trans hΛU
  have hρχU : ρχ ≤ U := hρχΛ.trans hΛU
  have hcχU : ∀ k ≤ mβ + 2, Analysis.cn k Pr.χc ≤ U := fun k hk ↦
    ((hcχk k hk).trans hcχΛ).trans hΛU
  have hCfU : ∀ n ≤ 2 * mβ + 4, Cf n * Real.log p.N ^ Cf n ≤ U := fun n hn ↦
    mul_le_mul ((hSCfn n hn).trans hSCfΛ)
      (Real.rpow_le_rpow_of_exponent_le hlog1 ((hSCfn n hn).trans hSCfe))
      (Real.rpow_nonneg hlog0 _) (by linarith only [hΛ08])
  have hPU : ∀ k ≤ mβ + 4, K.P ^ k ≤ U := fun k hk ↦
    (pow_le_pow_left₀ (zero_le_one.trans hP1) hG.P k).trans (hgk k hk)
  obtain ⟨hk0, hk1, -⟩ := hG.kappa
  have hσg : B.sigma κ ≤ p.gauge Cg := (Real.sqrt_le_sqrt (mul_le_mul hk1 hG.Aflat.2
    (zero_le_one.trans hG.Aflat.1) hg0)).trans_eq (Real.sqrt_mul_self hg0)
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  set bbar : ℝ := Cb j' * Real.log p.N ^ Cb j' * L with hbbar
  have hbbar0 : 0 ≤ bbar :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (hCb1 j')) (Real.rpow_nonneg hlog0 _)) hL0
  have hBTj : BgTimeData κ p B K j' L := bgTimeData_mono hBT hj'
  have hBrows : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    have h1 : Cb a ≤ Cb j' := hCbm a j' ha
    refine ((hT1 p hpβ hpNb R K Nprev hG hH hA j' L hBTj).2 a ha s hs).trans ?_
    calc Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) ≤ Cb j' * Real.log p.N ^ Cb j' * L ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
            (Real.rpow_nonneg hlog0 _) (zero_le_one.trans (hCb1 j'))) (by positivity)
      _ = bbar * L ^ a := by rw [hbbar, pow_succ]; ring
  obtain ⟨hcS, hcR⟩ := hc5 p hpβ hpNc R K Nprev hG hH hA j' L hBTj hj'm B.tIn bbar le_rfl hτ
      hNL hbbar0 hBrows
  set Lr : ℝ := L + bbar * B.sigma κ with hLr
  have hLLr : L ≤ Lr := le_add_of_nonneg_right (mul_nonneg hbbar0 hσ0)
  have hLr1 : 1 ≤ Lr := hL1.trans hLLr
  have hLr0 : 0 ≤ Lr := by linarith only [hLr1]
  have hUU : U * 2 ≤ U ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hU2 hU0
  have hUlt : U < U ^ 2 := by linarith only [hUU, hU2]
  have hLrLU : Lr ≤ L * U ^ 2 := by
    have h1 : Cb j' ≤ Cb mβ := hCbm j' mβ hjm
    have h2 : Real.log p.N ^ Cb j' * B.sigma κ ≤ Real.log p.N ^ e0 := calc
      _ ≤ Real.log p.N ^ Cb mβ * Real.log p.N ^ |Cg| :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hlog1 h1) (hσg.trans hgabs) hσ0
            (Real.rpow_nonneg hlog0 _)
      _ = Real.log p.N ^ (Cb mβ + |Cg|) := by rw [← Real.rpow_add (by linarith only [hlog1])]
      _ ≤ Real.log p.N ^ e0 := Real.rpow_le_rpow_of_exponent_le hlog1 hCbe
    have hbσU : bbar * B.sigma κ ≤ L * U := calc
      bbar * B.sigma κ = L * (Cb j' * (Real.log p.N ^ Cb j' * B.sigma κ)) := by rw [hbbar]; ring
      _ ≤ L * U := mul_le_mul_of_nonneg_left (mul_le_mul (h1.trans hCbΛ) h2
          (mul_nonneg (Real.rpow_nonneg hlog0 _) hσ0) (by linarith only [hΛ08])) hL0
    calc Lr ≤ L * (1 + U) := by rw [hLr]; linarith only [hbσU]
      _ ≤ L * U ^ 2 := mul_le_mul_of_nonneg_left (by linarith only [hUU, hU2]) hL0
  clear_value Lr U
  set cfun := corrCoeff Pr p R Nprev with hcfun
  set cD : ℕ → ℝ := fun a ↦ iteratedDerivWithin a cfun (Icc B.tIn B.τ) t with hcD
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed := mul_nonneg (hA t ht).1 (Real.rpow_nonneg hNpos.le _)
  have hθp1 : p.thetaPark ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [p.β_le])
  have hθp0 : 0 ≤ p.thetaPark := Real.rpow_nonneg hNpos.le _
  have hGT2 : R.growth t * p.thetaSeed ≤ 2 := (hA t ht).2.trans (by linarith only [hθp1])
  have hν0 : 0 ≤ B.nu κ p.N := mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hνU : B.nu κ p.N ≤ p.N * U := by
    unfold Background.nu
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) :=
          Real.sqrt_le_sqrt ((div_le_self hk0.le hG.Aflat.1).trans hk1)
      _ ≤ p.gauge Cg := (Real.sqrt_le_left hg0).mpr (le_self_pow₀ hg1 two_ne_zero)
      _ ≤ U := hgU
  have hNK0 : 0 ≤ p.N ^ (-(K' : ℝ)) := Real.rpow_nonneg hNpos.le _
  set Tc : ℝ := U ^ 3 * p.N * p.N ^ (-(K' : ℝ)) with hTc
  have hTc0 : 0 ≤ Tc := by rw [hTc]; positivity
  have hcb : ∀ a ≤ j' + 1, |cD a| ≤ Tc * Lr ^ a := by
    intro a ha
    have h3 : B.nu κ p.N * (R.growth t * p.thetaSeed) ≤ p.N * U ^ 2 :=
      (mul_le_mul hνU hGT2 hGT0 (by positivity)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUU hNpos.le)
    refine (hcR a ha t ht).trans ?_
    rw [hTc]
    calc _ ≤ U * Lr ^ a * p.N ^ (-(K' : ℝ)) * (p.N * U ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (((hSCca a (by omega)).trans hSCcΛ).trans hΛU) (pow_nonneg hLr0 _)) hNK0) h3
            (mul_nonneg hν0 hGT0) (by positivity)
      _ = U ^ 3 * p.N * p.N ^ (-(K' : ℝ)) * Lr ^ a := by ring
  clear_value Tc
  clear hcR hBrows hT1 hc5
  have hcV : ContDiff ℝ ∞ (corrVel Pr) := biotSavart_contDiff hP _ Pr.hχc.smooth Pr.hχc.compact
  have hcVi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ corrVel Pr x i) ∧
      Analysis.cnorm m (fun x ↦ corrVel Pr x i) ≠ ⊤ ∧
      Analysis.cn m (fun x ↦ corrVel Pr x i) ≤ U ^ 3 := by
    intro i
    obtain ⟨-, hfin, hb⟩ := corrector_residual_small_bs_aux hρχ0 Pr.hχc.smooth hρχ m i
    refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hcV, hfin, hb.trans ?_⟩
    exact (mul_le_mul (mul_le_mul hU2 hρχU hρχ0.le hU0) (hcχU m (by omega))
      (Analysis.cn_nonneg _ _) (by positivity)).trans_eq (pow_three' U).symm
  obtain ⟨hθcut, hωcut, hucut⟩ := hls p hpβ hpNls R K Nprev hG hH
  have hsub : Icc B.tIn B.τ ×ˢ (univ : Set R2) ⊆ Iic B.τ ×ˢ univ :=
    Set.prod_mono Icc_subset_Iic_self subset_rfl
  have hθLs : EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ thetaLayer Pr p R Nprev s y) :=
    (hθcut.mono hsub).congr fun z hz ↦ by simp only [ite_eq_left (mem_prod.1 hz).1.1]
  have hωLs : EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ omegaLayer Pr p R Nprev s y) :=
    (hωcut.mono hsub).congr fun z hz ↦ by simp only [ite_eq_left (mem_prod.1 hz).1.1]
  have huLs : ∀ i : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s y ↦
      uLayer Pr p R Nprev s y i) := fun i ↦
    ((hucut i).mono hsub).congr fun z hz ↦ by simp only [ite_eq_left (mem_prod.1 hz).1.1]
  have hThs : EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.Th s y) := hwf.smoothTh
  have hUis : ∀ i : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.U s y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hwf.smoothU
  have hγU : p.gammaStar * p.ell ≤ U :=
    (mul_le_of_le_one_right (div_pos (by norm_num) hG.psi0_pos).le
      (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [p.β_pos]))).trans
      (hG.gammaStar.trans hgU)
  set Kc : Set R2 := Metric.closedBall (0 : R2) (max K.P (p.gammaStar * p.ell)) ∪
      tsupport Pr.χc with hKc
  have hKcl : IsClosed Kc := Metric.isClosed_closedBall.union (isClosed_tsupport _)
  set ρK : ℝ := U ^ 2 with hρK
  have hρK0 : 0 < ρK := by rw [hρK]; positivity
  have hKcball : Kc ⊆ Metric.ball (0 : R2) ρK := Set.union_subset
    (Metric.closedBall_subset_ball (lt_of_le_of_lt
      (max_le ((le_self_pow₀ hP1 one_ne_zero).trans (hPU 1 (by omega))) hγU) hUlt))
    (hρχ.trans (Metric.ball_subset_ball (hρχU.trans hUlt.le)))
  have hzTh : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, B.Th s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl
      (Metric.closedBall_subset_closedBall (le_max_left _ _) (hGl.thSupp s hs h)))
  have hzOm : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, B.Om s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl
      (Metric.closedBall_subset_closedBall (le_max_left _ _) (hGl.omSupp s hs h)))
  have hzθ : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, thetaLayer Pr p R Nprev s x = 0 := by
    intro s hs x hx
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH s hs
    unfold thetaLayer
    refine Finset.sum_eq_zero fun jj _ ↦ ?_
    rcases Nat.eq_zero_or_pos jj with h0 | hpos
    · subst h0; simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
    · unfold Pres2.realTh
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hx' : x ∉ tsupport ((piece Pr p R Nprev jj).th.g l q s) := fun h ↦
        hx (Or.inl (Metric.closedBall_subset_closedBall (le_max_right _ _)
          (Metric.ball_subset_closedBall (hball ((hsp jj hpos l q).1 h)))))
      rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
  have hzω : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, omegaLayer Pr p R Nprev s x = 0 := fun s hs x hx ↦
    (hωz p hpβ hpNω R K Nprev hG hH s hs).2.2 x fun h ↦
      hx (Or.imp_left (fun h ↦ Metric.closedBall_subset_closedBall (le_max_right _ _) h) h)
  clear hωz hθcut hωcut hucut hls
  set ThD : ℕ → R2 → ℝ := fun b y ↦ iteratedDerivWithin b (fun s ↦ B.Th s y) (Icc B.tIn B.τ) t
  set θD : ℕ → R2 → ℝ := fun b y ↦
      iteratedDerivWithin b (fun s ↦ thetaLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t
  set ωD : ℕ → R2 → ℝ := fun b y ↦
      iteratedDerivWithin b (fun s ↦ omegaLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t
  set OmD : ℕ → R2 → ℝ := fun b y ↦ iteratedDerivWithin b (fun s ↦ B.Om s y) (Icc B.tIn B.τ) t
  set UD : ℕ → Fin 2 → R2 → ℝ :=
    fun b i y ↦ iteratedDerivWithin b (fun s ↦ B.U s y i) (Icc B.tIn B.τ) t
  set uD : ℕ → Fin 2 → R2 → ℝ :=
    fun b i y ↦ iteratedDerivWithin b (fun s ↦ uLayer Pr p R Nprev s y i) (Icc B.tIn B.τ) t
  have hThDs : ∀ b, ContDiff ℝ ∞ (ThD b) := fun b ↦ timeRows_mul_fun_aux_xsmooth hτ _ hThs b t ht
  have hθDs : ∀ b, ContDiff ℝ ∞ (θD b) := fun b ↦ timeRows_mul_fun_aux_xsmooth hτ _ hθLs b t ht
  have hωDs : ∀ b, ContDiff ℝ ∞ (ωD b) := fun b ↦ timeRows_mul_fun_aux_xsmooth hτ _ hωLs b t ht
  have hUDs : ∀ b i, ContDiff ℝ ∞ (UD b i) :=
    fun b i ↦ timeRows_mul_fun_aux_xsmooth hτ _ (hUis i) b t ht
  have huDs : ∀ b i, ContDiff ℝ ∞ (uD b i) :=
    fun b i ↦ timeRows_mul_fun_aux_xsmooth hτ _ (huLs i) b t ht
  have hThDc : ∀ b, tsupport (ThD b) ⊆ Kc := fun b ↦ time_rates_force_corr_aux_dsupp hKcl hzTh b ht
  have hθDc : ∀ b, tsupport (θD b) ⊆ Kc := fun b ↦ time_rates_force_corr_aux_dsupp hKcl hzθ b ht
  have hωDc : ∀ b, tsupport (ωD b) ⊆ Kc := fun b ↦ time_rates_force_corr_aux_dsupp hKcl hzω b ht
  have hOmDc : ∀ b, tsupport (OmD b) ⊆ Kc := fun b ↦ time_rates_force_corr_aux_dsupp hKcl hzOm b ht
  have hKcpt : IsCompact (Metric.closedBall (0 : R2) ρK) := isCompact_closedBall _ _
  have hcpt : ∀ {f : R2 → ℝ}, tsupport f ⊆ Kc → HasCompactSupport f := fun hf ↦
    IsCompact.of_isClosed_subset hKcpt (isClosed_tsupport _)
      ((hf.trans hKcball).trans Metric.ball_subset_closedBall)
  have hOmU : ∀ b, OmD b = fun y ↦ pd 0 (UD b 1) y - pd 1 (UD b 0) y := by
    intro b; funext y
    have heq : Set.EqOn (fun s ↦ B.Om s y) (fun s ↦
        pd 0 (fun z ↦ B.U s z 1) y - pd 1 (fun z ↦ B.U s z 0) y)
        (Icc B.tIn B.τ) := fun s hs ↦ hwf.Om_eq s hs y
    have h0 : ContDiffWithinAt ℝ b (fun s ↦ pd 0 (fun z ↦ B.U s z 1) y) (Icc B.tIn B.τ) t :=
      hsl (timeRows_parA_aux_pdw _ (hUis 1) [0]) y b
    have h1 : ContDiffWithinAt ℝ b (fun s ↦ pd 1 (fun z ↦ B.U s z 0) y) (Icc B.tIn B.τ) t :=
      hsl (timeRows_parA_aux_pdw _ (hUis 0) [1]) y b
    refine (iteratedDerivWithin_congr heq ht).trans
      ((iteratedDerivWithin_sub ht hUq h0 h1).trans ?_)
    rw [← timeRows_recip_aux_comm hτ 0 b _ (hUis 1) t ht y,
      ← timeRows_recip_aux_comm hτ 1 b _ (hUis 0) t ht y]
  have hOms : EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.Om s y) :=
    ((timeRows_parA_aux_pdw _ (hUis 1) [0]).sub (timeRows_parA_aux_pdw _ (hUis 0) [1])).congr
      fun z hz ↦ hwf.Om_eq z.1 (mem_prod.1 hz).1 z.2
  have hOmDs : ∀ b, ContDiff ℝ ∞ (OmD b) := fun b ↦ timeRows_mul_fun_aux_xsmooth hτ _ hOms b t ht
  have huDeq : ∀ b (i : Fin 2), uD b i = fun x ↦ biotSavart (ωD b) x i := by
    intro b i; funext x
    have hsuppω : ∀ s ∈ Icc B.tIn B.τ, tsupport (omegaLayer Pr p R Nprev s) ⊆
        Metric.closedBall 0 ρK := fun s hs ↦
      (closure_minimal (fun x hx ↦ by_contra fun h' ↦
        (Function.mem_support.mp hx) (hzω s hs x h')) hKcl).trans
        (hKcball.trans Metric.ball_subset_closedBall)
    exact (biotSavart_iteratedDerivWithin_comm hτ (fun s y ↦
        omegaLayer Pr p R Nprev s y) hωLs ρK hsuppω b).2 t ht x i
  set Q : ℝ := U ^ 4 * p.N ^ (mβ + 3) with hQ
  have hUNQ : ∀ k ≤ mβ + 3, ∀ i ≤ 4, U ^ i * p.N ^ k ≤ Q := fun k hk i hi ↦ by
    rw [hQ]; exact mul_le_mul (pow_le_pow_right₀ hU1 hi) (pow_le_pow_right₀ hN1 hk) (by positivity)
        (by positivity)
  have hQU : U ≤ Q := by simpa using hUNQ 0 (by omega) 1 (by omega)
  have hU3 : U ^ 3 ≤ Q := by simpa using hUNQ 0 (by omega) 3 (by omega)
  have hU4Q : U ^ 4 ≤ Q := by simpa using hUNQ 0 (by omega) 4 le_rfl
  have hQ2 : 2 ≤ Q := hU2.trans hQU
  have hQ1 : 1 ≤ Q := by linarith only [hQ2]
  have hQ0 : 0 ≤ Q := by linarith only [hQ2]
  have h2mQ : 2 * 2 ^ m ≤ Q := by
    rw [← pow_succ']; exact ((pow_le_pow_right₀ (by norm_num) (by omega)).trans h2U).trans hQU
  have h2j : (2 : ℝ) ^ j' ≤ Q :=
    ((pow_le_pow_right₀ (by norm_num) (by omega)).trans h2U).trans hQU
  have h4U : 4 * U ^ 2 ≤ Q := calc
    4 * U ^ 2 ≤ U ^ 2 * U ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hU2]) (by positivity)
    _ = U ^ 4 := by ring
    _ ≤ Q := hU4Q
  clear_value Q
  have hLb : ∀ b, L ^ b ≤ Lr ^ b := fun b ↦ pow_le_pow_left₀ hL0 hLLr b
  have hcnmax : ∀ {k : ℕ} {g : R2 → ℝ} {r : ℝ}, Analysis.cnorm k g ≤ ENNReal.ofReal r → 0 ≤ r →
      Analysis.cnorm k g ≠ ⊤ ∧ Analysis.cn k g ≤ r := fun h hr ↦ by
    obtain ⟨h1, h2⟩ := corrector_residual_small_cnmax_aux h; exact ⟨h1, h2.trans (max_le le_rfl hr)⟩
  have hTcQ : Tc ≤ Q := by
    rw [hTc]
    exact (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hN1
      (by simp))).trans (by simpa using hUNQ 1 (by omega) 3 (by omega))
  have hThDb : ∀ b ≤ j', Analysis.cnorm (m + 1) (ThD b) ≠ ⊤ ∧ Analysis.cn (m + 1) (ThD b) ≤
      Q ^ 1 * Lr ^ b := by
    intro b hb
    obtain ⟨h1, h2⟩ := hcnmax (hBT.dtThG b (hb.trans hj') t ht (m + 1) (hmk 1 (by omega)))
        (by positivity)
    refine ⟨h1, h2.trans ?_⟩
    rw [pow_one]
    exact mul_le_mul ((hPU (m + 1 + 1) (by omega)).trans hQU) (hLb b) (pow_nonneg hL0 _) hQ0
  have hNnat : ∀ k : ℕ, p.N ^ ((k : ℕ) : ℝ) = p.N ^ k := fun k ↦ Real.rpow_natCast _ _
  have hθDb : ∀ b ≤ j', Analysis.cnorm (m + 1) (θD b) ≠ ⊤ ∧ Analysis.cn (m + 1) (θD b) ≤
      Q ^ 1 * Lr ^ b := by
    intro b hb
    have hC0 := hCf0 (b + (m + 1))
    have hl0 := Real.rpow_nonneg hlog0 (Cf (b + (m + 1)))
    obtain ⟨h1, h2⟩ := hcnmax
      (hT5 p hpβ hpNf R K Nprev hG hH hA j L hBT hNL b (by omega) (m + 1) t ht).1 (by positivity)
    refine ⟨h1, h2.trans ?_⟩
    rw [hNnat, pow_one]
    have h3 : Cf (b + (m + 1)) * Real.log p.N ^ Cf (b + (m + 1)) ≤ U := hCfU _ (by omega)
    have h4 : p.N ^ (b + (m + 1)) ≤ p.N ^ (mβ + 1) := pow_le_pow_right₀ hN1 (by omega)
    have h5 : U ^ 1 * p.N ^ (mβ + 1) ≤ Q := hUNQ (mβ + 1) (by omega) 1 (by omega)
    calc _ = (Cf (b + (m + 1)) * Real.log p.N ^ Cf (b + (m + 1))) * p.thetaPark *
          p.N ^ (b + (m + 1)) * L ^ b := by ring
      _ ≤ U * 1 * p.N ^ (mβ + 1) * Lr ^ b := by gcongr
      _ = U ^ 1 * p.N ^ (mβ + 1) * Lr ^ b := by ring
      _ ≤ Q * Lr ^ b := by gcongr
  have hωDb : ∀ b ≤ j', ∀ d ≤ 1, Analysis.cnorm (m + d) (ωD b) ≠ ⊤ ∧ Analysis.cn (m + d) (ωD b) ≤
      Q ^ 1 * Lr ^ b := by
    intro b hb d hd
    have hC0 := hCf0 (b + (m + d))
    have hl0 := Real.rpow_nonneg hlog0 (Cf (b + (m + d)))
    obtain ⟨h1, h2⟩ := hcnmax
      (hT5 p hpβ hpNf R K Nprev hG hH hA j L hBT hNL b (by omega) (m + d) t ht).2 (by positivity)
    refine ⟨h1, h2.trans ?_⟩
    rw [hNnat, pow_one]
    have h3 : Cf (b + (m + d)) * Real.log p.N ^ Cf (b + (m + d)) ≤ U := hCfU _ (by omega)
    have h4 : p.N * p.N ^ (b + (m + d)) ≤ p.N ^ (mβ + 2) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hN1 (by omega)
    have h5 : U ^ 2 * p.N ^ (mβ + 2) ≤ Q := hUNQ (mβ + 2) (by omega) 2 (by omega)
    calc _ = (Cf (b + (m + d)) * Real.log p.N ^ Cf (b + (m + d))) * B.nu κ p.N * p.thetaPark *
          p.N ^ (b + (m + d)) * L ^ b := by ring
      _ ≤ U * (p.N * U) * 1 * p.N ^ (b + (m + d)) * Lr ^ b := by gcongr
      _ = U ^ 2 * (p.N * p.N ^ (b + (m + d))) * Lr ^ b := by ring
      _ ≤ U ^ 2 * p.N ^ (mβ + 2) * Lr ^ b := by gcongr
      _ ≤ Q * Lr ^ b := by gcongr
  clear hT5
  have hUDb : ∀ b ≤ j', ∀ (i : Fin 2), ∀ d ≤ 2, Analysis.cnorm (m + d) (UD b i) ≠ ⊤ ∧
      Analysis.cn (m + d) (UD b i) ≤ Q ^ 1 * Lr ^ b := by
    intro b hb i d hd
    obtain ⟨h1, h2⟩ := hcnmax (hBT.dtUG b (hb.trans hj') t ht i (m + d) (hmk d (by omega)))
        (by positivity)
    refine ⟨h1, h2.trans ?_⟩
    rw [pow_one]
    exact mul_le_mul ((hPU (m + d + 1) (by omega)).trans hQU) (hLb b) (pow_nonneg hL0 _) hQ0
  have huDb : ∀ b ≤ j', ∀ (i : Fin 2), Analysis.cnorm m (uD b i) ≠ ⊤ ∧ Analysis.cn m (uD b i) ≤
      Q ^ 2 * Lr ^ b := by
    intro b hb i
    rw [huDeq b i]
    obtain ⟨-, hfin, hb'⟩ := corrector_residual_small_bs_aux hρK0 (hωDs b)
        ((hωDc b).trans hKcball) m i
    refine ⟨hfin, hb'.trans ?_⟩
    have h1 := (hωDb b hb 0 (by omega)).2
    rw [add_zero, pow_one] at h1
    calc 2 * ρK * Analysis.cn m (ωD b) ≤ Q * (Q * Lr ^ b) :=
          mul_le_mul (by rw [hρK]; linarith only [h4U, sq_nonneg U]) h1 (Analysis.cn_nonneg _ _) hQ0
      _ = Q ^ 2 * Lr ^ b := by ring
  have hOmDb : ∀ b ≤ j', Analysis.cnorm (m + 1) (OmD b) ≠ ⊤ ∧ Analysis.cn (m + 1) (OmD b) ≤
      Q ^ 2 * Lr ^ b := by
    intro b hb
    refine ⟨cnorm_ne_top_of_hasCompactSupport (hOmDs b) (hcpt (hOmDc b)), ?_⟩
    have h1 := fun i : Fin 2 ↦ hUDb b hb i 2 (by omega)
    obtain ⟨-, hf0, hp0⟩ := corrector_residual_small_pd_aux (m := m + 1) (h1 1).1 0
    obtain ⟨-, hf1, hp1⟩ := corrector_residual_small_pd_aux (m := m + 1) (h1 0).1 1
    have hs1 : ContDiff ℝ (m + 1) (pd 1 (UD b 0)) :=
      (contDiff_top_partialDeriv (i := 1) (hUDs b 0)).of_le (hle _)
    rw [hOmU b, show (fun y ↦ pd 0 (UD b 1) y - pd 1 (UD b 0) y) = fun y ↦
        pd 0 (UD b 1) y + (-1) * pd 1 (UD b 0) y by funext y; ring]
    refine (Analysis.cn_add_le ((contDiff_top_partialDeriv (i := 0) (hUDs b 1)).of_le (hle _))
      (contDiff_const.mul hs1) hf0 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (corrector_residual_small_cmul_aux hf1 (-1)))).trans ?_
    rw [Analysis.cn_smul, abs_neg, abs_one, one_mul]
    exact corrector_residual_small_Uadd_aux hQ2 hLr1 (hp0.trans (h1 1).2) (hp1.trans (h1 0).2)
  have hΩp : ∀ s y, omegaPieces Pr p R Nprev s y = omegaLayer Pr p R Nprev s y -
      cfun s * Pr.χc y := by
    intro s y; simp only [omegaLayer, hcfun]; ring
  set OP : ℕ → R2 → ℝ := fun b y ↦
      iteratedDerivWithin b (fun s ↦ B.Om s y + omegaPieces Pr p R Nprev s y)
    (Icc B.tIn B.τ) t
  have hOPeq : ∀ b, OP b = fun y ↦ OmD b y + (ωD b y + (-cD b) * Pr.χc y) := by
    intro b; funext y
    change iteratedDerivWithin b (fun s ↦ B.Om s y + omegaPieces Pr p R Nprev s y)
        (Icc B.tIn B.τ) t = _
    have hc1 : ContDiffWithinAt ℝ b cfun (Icc B.tIn B.τ) t := (hcS t ht).of_le (hle b)
    have hcχ1 : ContDiffWithinAt ℝ b (fun s ↦ cfun s * Pr.χc y) (Icc B.tIn B.τ) t :=
      hc1.mul contDiffWithinAt_const
    have e1 : (fun s ↦ B.Om s y + omegaPieces Pr p R Nprev s y) =
        ((fun s ↦ B.Om s y) + fun s ↦ omegaLayer Pr p R Nprev s y - cfun s * Pr.χc y) := by
      funext s; simp only [Pi.add_apply, hΩp]
    have e2 : (fun s ↦ omegaLayer Pr p R Nprev s y - cfun s * Pr.χc y) =
        ((fun s ↦ omegaLayer Pr p R Nprev s y) - fun s ↦ cfun s * Pr.χc y) := by rfl
    rw [e1, iteratedDerivWithin_add ht hUq (hsl hOms y b) ((hsl hωLs y b).sub hcχ1), e2,
        iteratedDerivWithin_sub ht hUq (hsl hωLs y b) hcχ1,
      iteratedDerivWithin_mul_const ht hUq hc1 _]
    simp only [hcD]; ring
  have hΩs : EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.Om s y + omegaPieces Pr p R Nprev s y) :=
    (hOms.add (hωLs.sub ((hcS.comp contDiffOn_fst (fun z hz ↦ (mem_prod.1 hz).1)).mul
      (Pr.hχc.smooth.comp_contDiffOn contDiffOn_snd)))).congr fun z _ ↦ by
      simp only [hΩp, Function.comp_apply]
  have hOPs : ∀ b, ContDiff ℝ ∞ (OP b) := fun b ↦ timeRows_mul_fun_aux_xsmooth hτ _ hΩs b t ht
  have hOPc : ∀ b, tsupport (OP b) ⊆ Kc := fun b ↦ by
    refine time_rates_force_corr_aux_dsupp hKcl (fun s hs x hx ↦ ?_) b ht
    have hχ0 : Pr.χc x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h)
    rw [hΩp, hzOm s hs x hx, hzω s hs x hx, hχ0]; ring
  have hOPb : ∀ b ≤ j', Analysis.cn (m + 1) (OP b) ≤ Q ^ 4 * Lr ^ b := by
    intro b hb
    obtain ⟨hcs, hcc, hcb'⟩ := time_rates_force_corr_aux_cmul (m + 1) Pr.hχc.smooth
      Pr.hχc.compact (-cD b) (hcχU (m + 1) (by omega))
    have h1 : Analysis.cn (m + 1) (fun y ↦ (-cD b) * Pr.χc y) ≤ Q ^ 2 * Lr ^ b := by
      refine hcb'.trans ?_
      rw [abs_neg]
      calc |cD b| * U ≤ (Q * Lr ^ b) * Q := mul_le_mul ((hcb b (by omega)).trans
            (mul_le_mul_of_nonneg_right hTcQ (pow_nonneg hLr0 _))) hQU hU0 (by positivity)
        _ = Q ^ 2 * Lr ^ b := by ring
    have h2 : Analysis.cn (m + 1) (ωD b) ≤ Q ^ 2 * Lr ^ b :=
      corrector_residual_small_Umono_aux hQ1 hLr1 (by norm_num) le_rfl (hωDb b hb 1 le_rfl).2
    have h3 : Analysis.cn (m + 1) (OmD b) ≤ Q ^ 3 * Lr ^ b :=
      corrector_residual_small_Umono_aux hQ1 hLr1 (by norm_num) le_rfl (hOmDb b hb).2
    rw [hOPeq b]
    refine (cn_add_le_of_hasCompactSupport (hOmDs b) (hcpt (hOmDc b)) ((hωDs b).add hcs)
      ((hcpt (hωDc b)).add hcc)).trans (corrector_residual_small_Uadd_aux hQ2 hLr1 h3 ?_)
    exact (cn_add_le_of_hasCompactSupport (hωDs b) (hcpt (hωDc b)) hcs hcc).trans
      (corrector_residual_small_Uadd_aux hQ2 hLr1 h2 h1)
  set W : ℕ → Fin 2 → R2 → ℝ :=
    fun b i x ↦ iteratedDerivWithin b (fun s ↦ B.U s x i + uLayer Pr p R Nprev s x i)
    (Icc B.tIn B.τ) t
  have hWeq : ∀ b i, W b i = fun x ↦ UD b i x + uD b i x := fun b i ↦ funext fun x ↦
    iteratedDerivWithin_add ht hUq (hsl (hUis i) x b) (hsl (huLs i) x b)
  have hWb : ∀ b ≤ j', ∀ (i : Fin 2), ContDiff ℝ ∞ (W b i) ∧ Analysis.cnorm m (W b i) ≠ ⊤ ∧
      Analysis.cn m (W b i) ≤ Q ^ 3 * Lr ^ b := by
    intro b hb i
    rw [hWeq b i]
    have h1 := hUDb b hb i 0 (by omega)
    rw [add_zero] at h1
    have h2 := huDb b hb i
    have hs1 := (hUDs b i).of_le (hle m)
    have hs2 := (huDs b i).of_le (hle m)
    refine ⟨(hUDs b i).add (huDs b i), ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1.1, h2.1⟩)
      (Analysis.cnorm_add_le hs1 hs2), (Analysis.cn_add_le hs1 hs2 h1.1 h2.1).trans
      (corrector_residual_small_Uadd_aux hQ2 hLr1
        (corrector_residual_small_Umono_aux hQ1 hLr1 (by norm_num) le_rfl h1.2) h2.2)⟩
  set Wv : ℕ → R2 → R2 := fun b x ↦ (W b 0 x) • e 0 + (W b 1 x) • e 1
  have hWvi : ∀ b (i : Fin 2), (fun x ↦ Wv b x i) = W b i := by
    intro b i; funext x
    fin_cases i
    · exact (e_comb_apply _ _).1
    · exact (e_comb_apply _ _).2
  set G : ℕ → R2 → ℝ := fun b x ↦ W b 0 x * pd 0 Pr.χc x + W b 1 x * pd 1 Pr.χc x +
      advect (corrVel Pr) (OP b) x with hG
  have hGeq : ∀ b, G b = fun x ↦ advect (Wv b) Pr.χc x + advect (corrVel Pr) (OP b) x := by
    intro b; funext x
    simp only [hG, advect]
    rw [show Wv b x 0 = W b 0 x from congrFun (hWvi b 0) x, show Wv b x 1 =
        W b 1 x from congrFun (hWvi b 1) x]
  have hGb : ∀ b ≤ j', ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b) ∧
      Analysis.cn m (G b) ≤ Q ^ 7 * Lr ^ b := by
    intro b hb
    rw [hGeq b]
    obtain ⟨a1, a2, a3⟩ := time_rates_force_corr_aux_adv m (Wv b) _
      (fun i ↦ by rw [hWvi b i]; exact hWb b hb i) Pr.hχc.smooth Pr.hχc.compact
      (hcχU (m + 1) (by omega))
    obtain ⟨b1, b2, b3⟩ := time_rates_force_corr_aux_adv m (corrVel Pr) _ hcVi (hOPs b)
        (hcpt (hOPc b)) (hOPb b hb)
    have ha : 2 * (2 ^ m * (Q ^ 3 * Lr ^ b) * U) ≤ Q ^ 5 * Lr ^ b := calc
      _ = (2 * 2 ^ m) * U * (Q ^ 3 * Lr ^ b) := by ring
      _ ≤ Q * Q * (Q ^ 3 * Lr ^ b) := by gcongr
      _ = Q ^ 5 * Lr ^ b := by ring
    have hb' : 2 * (2 ^ m * U ^ 3 * (Q ^ 4 * Lr ^ b)) ≤ Q ^ 6 * Lr ^ b := calc
      _ = (2 * 2 ^ m) * U ^ 3 * (Q ^ 4 * Lr ^ b) := by ring
      _ ≤ Q * Q * (Q ^ 4 * Lr ^ b) := by gcongr
      _ = Q ^ 6 * Lr ^ b := by ring
    exact ⟨a1.add b1, a2.add b2, (cn_add_le_of_hasCompactSupport a1 a2 b1 b2).trans
      (corrector_residual_small_Uadd_aux hQ2 hLr1 (corrector_residual_small_Umono_aux hQ1 hLr1
        (by norm_num) le_rfl (a3.trans ha)) (b3.trans hb'))⟩
  set H : R2 → ℝ := fun x ↦ cD (j' + 1) * Pr.χc x +
    ∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * cD a * G (j' - a) x with hH
  have hHdata : ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      Analysis.cn m H ≤ Q ^ 9 * Tc * Lr ^ (j' + 1) := by
    obtain ⟨c1, c2, c3⟩ := time_rates_force_corr_aux_cmul m Pr.hχc.smooth Pr.hχc.compact
        (cD (j' + 1)) (hcχU m (by omega))
    obtain ⟨s1, s2, -, s4⟩ := cn_leibniz_sum_le m j' cD (fun a ↦ Tc * Lr ^ a)
      (fun a ha ↦ hcb a (by omega)) G (fun b hb ↦ (hGb b hb).1) (fun b hb ↦ (hGb b hb).2.1)
      (fun b ↦ Q ^ 7 * Lr ^ b) fun b hb ↦ (hGb b hb).2.2
    have hconv := time_rates_force_corr_aux_conv j' (fun a ↦ Tc * Lr ^ a)
      (fun b ↦ Q ^ 7 * Lr ^ b) Tc (Q ^ 7) Lr hTc0 hLr0 (fun b _ ↦ by positivity)
      (fun a _ ↦ le_rfl) (fun b _ ↦ le_rfl)
    refine ⟨c1.add s1, c2.add s2, (cn_add_le_of_hasCompactSupport c1 c2 s1 s2).trans ?_⟩
    have hA : |cD (j' + 1)| * U ≤ Q ^ 8 * Tc * Lr ^ (j' + 1) := calc
      _ ≤ (Tc * Lr ^ (j' + 1)) * Q := mul_le_mul (hcb (j' + 1) le_rfl) hQU hU0 (by positivity)
      _ = Q ^ 1 * Tc * Lr ^ (j' + 1) := by ring
      _ ≤ Q ^ 8 * Tc * Lr ^ (j' + 1) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ1 (by norm_num)) hTc0) (by positivity)
    have hB : 2 ^ j' * Tc * Q ^ 7 * Lr ^ j' ≤ Q ^ 8 * Tc * Lr ^ (j' + 1) := calc
      _ = 2 ^ j' * Q ^ 7 * Tc * (Lr ^ j' * 1) := by ring
      _ ≤ Q * Q ^ 7 * Tc * (Lr ^ j' * Lr) := by gcongr
      _ = Q ^ 8 * Tc * Lr ^ (j' + 1) := by ring
    calc _ ≤ Q ^ 8 * Tc * Lr ^ (j' + 1) + Q ^ 8 * Tc * Lr ^ (j' + 1) :=
          add_le_add (c3.trans hA) ((s4.trans hconv).trans hB)
      _ = 2 * (Q ^ 8 * Tc * Lr ^ (j' + 1)) := by ring
      _ ≤ Q * (Q ^ 8 * Tc * Lr ^ (j' + 1)) := mul_le_mul_of_nonneg_right hQ2 (by positivity)
      _ = Q ^ 9 * Tc * Lr ^ (j' + 1) := by ring
  have hHsupp : tsupport H ⊆ Metric.ball (0 : R2) ρK := by
    refine (closure_minimal (fun x hx ↦ by_contra fun h' ↦
        (Function.mem_support.mp hx) ?_) hKcl).trans hKcball
    have hχ0 : Pr.χc x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ h' (Or.inr h)
    have hχs : x ∉ tsupport Pr.χc := fun h ↦ h' (Or.inr h)
    have hpd : ∀ i : Fin 2, pd i Pr.χc x = 0 := fun i ↦ by
      have hx' : x ∉ tsupport (fderiv ℝ Pr.χc) := fun h ↦ hχs (tsupport_fderiv_subset ℝ h)
      have h0 := image_eq_zero_of_notMem_tsupport hx'
      change fderiv ℝ Pr.χc x (e i) = 0
      rw [h0]; rfl
    have hG0 : ∀ b, G b x = 0 := fun b ↦ by
      have hadv : advect (corrVel Pr) (OP b) x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        h' (hOPc b (corrector_residual_small_tsadv_aux _ _ h))
      simp only [hG, hpd, hadv, mul_zero, add_zero]
    simp only [hH, hχ0, hG0, mul_zero, zero_add, Finset.sum_const_zero]
  set F : ℕ → R2 → ℝ := fun b y ↦
      iteratedDerivWithin b (fun s ↦ B.Th s y + thetaLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t
  have hFeq : ∀ b, F b = fun y ↦ ThD b y + θD b y := fun b ↦ funext fun y ↦
    iteratedDerivWithin_add ht hUq (hsl hThs y b) (hsl hθLs y b)
  have hFdata : ∀ b ≤ j', ContDiff ℝ ∞ (F b) ∧ HasCompactSupport (F b) ∧ Analysis.cn (m + 1) (F b) ≤
      Q ^ 2 * Lr ^ b := by
    intro b hb
    rw [hFeq b]
    exact ⟨(hThDs b).add (hθDs b), (hcpt (hThDc b)).add (hcpt (hθDc b)),
      (cn_add_le_of_hasCompactSupport (hThDs b) (hcpt (hThDc b)) (hθDs b) (hcpt (hθDc b))).trans
        (corrector_residual_small_Uadd_aux hQ2 hLr1 (hThDb b hb).2 (hθDb b hb).2)⟩
  obtain ⟨_, _, θ3, θ4⟩ := time_rates_force_corr_aux_thsum m j' (corrVel Pr) (U ^ 3) hcVi cD
    (fun a ↦ Tc * Lr ^ a) (fun a ha ↦ hcb a (by omega)) F (fun b hb ↦ (hFdata b hb).1)
    (fun b hb ↦ (hFdata b hb).2.1) (fun b ↦ Q ^ 2 * Lr ^ b) (fun b hb ↦ (hFdata b hb).2.2)
  have hθB : Analysis.cn m (fun x ↦ ∑ a ∈ Finset.range (j' + 1),
      (j'.choose a : ℝ) * cD a * advect (corrVel Pr) (F (j' - a)) x) ≤
      Q ^ 5 * Tc * Lr ^ (j' + 1) := by
    refine θ4.trans ?_
    have hconv := time_rates_force_corr_aux_conv j' (fun a ↦ Tc * Lr ^ a) (fun b ↦
        2 * (2 ^ m * U ^ 3 * (Q ^ 2 * Lr ^ b)))
      Tc (2 * 2 ^ m * U ^ 3 * Q ^ 2) Lr hTc0 hLr0 (fun b _ ↦ by positivity) (fun a _ ↦ le_rfl)
      (fun b _ ↦ le_of_eq (by ring))
    refine hconv.trans ?_
    calc 2 ^ j' * Tc * (2 * 2 ^ m * U ^ 3 * Q ^ 2) * Lr ^ j' =
          2 ^ j' * (2 * 2 ^ m) * U ^ 3 * Q ^ 2 * Tc * (Lr ^ j' * 1) := by ring
      _ ≤ Q * Q * Q * Q ^ 2 * Tc * (Lr ^ j' * Lr) := by gcongr
      _ = Q ^ 5 * Tc * Lr ^ (j' + 1) := by ring
  have hWs : ∀ i : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s y ↦
      B.U s y i + uLayer Pr p R Nprev s y i) :=
    fun i ↦ (hUis i).add (huLs i)
  have hFs : EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.Th s y + thetaLayer Pr p R Nprev s y) :=
    hThs.add hθLs
  have hidTh :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ corrResTh Pr p R Nprev s x) (Icc B.tIn B.τ) t) =
      fun x ↦ ∑ a ∈ Finset.range (j' + 1),
        (j'.choose a : ℝ) * cD a * advect (corrVel Pr) (F (j' - a)) x :=
    funext fun x ↦ time_rates_force_corr_aux_idTh p R Pr Nprev hτ ht j' x hcS hFs
  have hidOm :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        corrResOm Pr p R Nprev s x) (Icc B.tIn B.τ) t) = H :=
    funext fun x ↦ time_rates_force_corr_aux_idOm p R Pr Nprev hτ ht j' x hcS hΩs hWs
  rw [hidTh, hidOm]
  clear hidTh hidOm hFs hΩs hWs hOms hGb hOPb hOPc hOPs hOPeq hWb hWeq hWvi hGeq hFdata hFeq hOmDb
      hOmU huDeq huDb hUDb hωDb hθDb hThDb
    hThDc hθDc hωDc hOmDc hThDs hθDs hωDs hUDs huDs hOmDs hzTh hzOm hzθ hzω hθLs hωLs huLs hThs hUis
  have hbs := fun i : Fin 2 ↦ corrector_residual_small_bs_aux hρK0 hHdata.1 hHsupp m i
  have hH0 : 0 ≤ Analysis.cn m H := Analysis.cn_nonneg _ _
  have hvel : velCnorm m (biotSavart H) ≤
      ENNReal.ofReal (2 * ρK * Analysis.cn m H + 2 * ρK * Analysis.cn m H) := by
    unfold velCnorm
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hbs 0).1 (hbs 1).1
  have hωle : 2 * ρK * Analysis.cn m H + 2 * ρK * Analysis.cn m H ≤
      Q ^ 10 * Tc * Lr ^ (j' + 1) := calc
    _ = (4 * ρK) * Analysis.cn m H := by ring
    _ ≤ Q * (Q ^ 9 * Tc * Lr ^ (j' + 1)) :=
        mul_le_mul (by rw [hρK]; exact h4U) hHdata.2.2 hH0 hQ0
    _ = Q ^ 10 * Tc * Lr ^ (j' + 1) := by ring
  have htot : Q ^ 5 * Tc * Lr ^ (j' + 1) + (2 * ρK * Analysis.cn m H + 2 * ρK * Analysis.cn m H) ≤
      (U ^ 4 * p.N ^ (mβ + 3)) ^ 11 * (U ^ 3 * p.N * p.N ^ (-((20 * mβ + 200 : ℕ) : ℝ))) *
        Lr ^ (j' + 1) := by
    rw [← hK', ← hTc, ← hQ]
    have h1 : Q ^ 5 * Tc * Lr ^ (j' + 1) ≤ Q ^ 10 * Tc * Lr ^ (j' + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ1 (by norm_num)) hTc0) (pow_nonneg hLr0 _)
    calc _ ≤ Q ^ 10 * Tc * Lr ^ (j' + 1) + Q ^ 10 * Tc * Lr ^ (j' + 1) := add_le_add h1 hωle
      _ = 2 * (Q ^ 10 * Tc * Lr ^ (j' + 1)) := by ring
      _ ≤ Q * (Q ^ 10 * Tc * Lr ^ (j' + 1)) := mul_le_mul_of_nonneg_right hQ2 (by positivity)
      _ = Q ^ 11 * Tc * Lr ^ (j' + 1) := by ring
  refine (add_le_add ((ENNReal.ofReal_toReal θ3).symm.trans_le
    (ENNReal.ofReal_le_ofReal hθB)) hvel).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (time_rates_force_corr_aux_final mβ j' U p.N L Lr _ hjm hU2
    hNe hUE hL1 hLLr hLrLU htot)

/-- The largest space order `m₀ + 2 + (M + 1)(2M + 2)` of the background rows `BgTimeData`, written
in terms of `β`. -/
@[expose] def kmaxβ (β : ℝ) : ℕ := (Nat.floor (1 / (8 * β)) - 10) + 2 + (Nat.ceil (1 / β ^ 2) + 1) *
    (2 * Nat.ceil (1 / β ^ 2) + 2)

/-- The dyadic values `(1/80) / 2^i` for `i ≤ ⌊log₂(1/(80β))⌋ + 1`, the values of the halving rule
from `1/80` down to `β` and one step past it. -/
@[expose] def halvingChain (β : ℝ) : Finset ℝ :=
  (Finset.range (Nat.floor (Real.logb 2 ((1 / 80) / β)) + 2)).image (fun i : ℕ ↦
    (1 / 80 : ℝ) / 2 ^ i)

/-- The constants of the time rows of the layer fields (`nthrRates_spec`) at the exponent `β'`, with
gauge exponent `Cg β'`. -/
@[expose] def CfAt (Pr : Profiles) (Cg : ℝ → ℝ) (β' : ℝ) : ℕ → ℝ :=
  Classical.choose (nthrRates_spec Pr β' (Cg β'))

/-- The exponent of `log N` in the regularity statements at time order `n` and exponent `β`: a sum
of `4 Cg β + 8/β + 8`, the square `(n + kmaxβ β + 3)^2`, and the field constants `CfAt` of every
value of `halvingChain β` up to order `n + kmaxβ β + 1`. -/
@[expose] def Ereg (Pr : Profiles) (Cg : ℝ → ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  4 * Cg β + 8 / β + 8 + ((n : ℝ) + (kmaxβ β : ℝ) + 3) ^ 2 +
    ∑ β' ∈ halvingChain β, ∑ i ∈ Finset.range (n + kmaxβ β + 2), CfAt Pr Cg β' i

/-- The polynomial factor `(n + kmaxβ β + 2)^4` of the regularity statements at time order `n` and
exponent `β`. -/
@[expose] def Kreg (n : ℕ) (β : ℝ) : ℝ := ((n : ℝ) + (kmaxβ β : ℝ) + 2) ^ 4

end Layer
end BoussinesqBlowup

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Layer.Propagator

import BoussinesqBlowup.Original.Layer.Regularity.RecipeReg
public import BoussinesqBlowup.Original.TowerEstimates.Reduced
import CAS.CEGA
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Rat.Cast.OfScientific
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
# Lemmas for the free window

The pieces that `Window.lean` assembles into the gain of the free window: the amplitude system of a
layer read off its recipe (`lever_shear_zero_on_window_aux_ode`), comparison and positivity
arguments for scalar differential inequalities, the stretching estimate of a transported covector
under a hold (`window_transport_estimates`), the geometric sums of a ladder of flat values
(`geometric_ladder_sums`), the jet budget of the window (`window_jet_budget`), and the algebra and
the numerical brackets behind `child_sweep_band` and `child_coeff_band`.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral Filter Topology
open scoped InnerProductSpace Topology

namespace BoussinesqBlowup
namespace Tower
namespace WindowKit
open Layer

/-- A vector whose tilt from the vertical is zero has vanishing first coordinate. -/
theorem lever_shear_zero_on_window_aux_vertical (v : R2)
    (h : Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I) = 0) : v 0 = 0 := by
  rw [Complex.arg_eq_zero_iff] at h
  obtain ⟨-, him⟩ := h
  have him' : ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I).im = -(v 0) := by norm_num
  rw [him'] at him
  linarith

/-- The torque coefficient `b` of a recipe matching layer `m` is the first coordinate of its unit
frequency wave vector. -/
theorem lever_shear_zero_on_window_aux_b {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (m : ℕ) (hm : 1 ≤ m)
    (τ' t' : ℝ) (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hR : T.IsKinOn m τ' R)
    (ht : t' ∈ Icc (T.tIn m) τ') :
    R.b t' = (T.xiN m t') 0 := by
  have hm0 : m ≠ 0 := by omega
  have hX : Analysis.Poly.eval (R.Xt t') = T.X m t' := by
    funext x; exact hR.X_eq t' ht x
  have hxiN : R.xiN t' = T.xiN m t' := by
    rw [TowerData.xiN, ite_eq_right hm0, RecipeKin.xiN, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  rw [← hxiN]; rfl

/-- The growth and `whatD` of layer `m` solve the amplitude system `growth' = σ a whatD`,
`whatD' = σ b growth` within the stage, with the coefficients of any matching recipe. -/
theorem lever_shear_zero_on_window_aux_ode {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (m : ℕ) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hR : T.IsKinOn m τ' R) (hτ : T.tIn m ≤ τ') :
    ∀ t ∈ Icc (T.tIn m) τ',
      HasDerivWithinAt (T.growth m) ((T.bg m τ').sigma κ * R.a t * T.whatD m t)
        (Icc (T.tIn m) τ') t ∧
      HasDerivWithinAt (T.whatD m) ((T.bg m τ').sigma κ * R.b t * T.growth m t)
        (Icc (T.tIn m) τ') t := by
  intro t ht
  have hJ : Icc (T.bg m τ').tIn (T.bg m τ').τ = Icc (T.tIn m) τ' := rfl
  have hsJ : T.tIn m ∈ Icc (T.tIn m) τ' := ⟨le_rfl, hτ⟩
  have heqn := R.prop.eqn (T.tIn m) (by rw [hJ]; exact hsJ) t (by rw [hJ]; exact ht)
  rw [hJ] at heqn
  have hReq : ∀ s ∈ Icc (T.tIn m) τ', R.Rhat s (T.tIn m) = T.Rhat m s (T.tIn m) :=
    fun s hs ↦ hR.Rhat_eq (T.tIn m) hsJ s hs
  have h1 : HasDerivWithinAt (fun τ ↦ T.Rhat m τ (T.tIn m))
      ((((T.bg m τ').sigma κ • ampGen (R.a t) (R.b t)).comp (T.Rhat m t (T.tIn m))))
        (Icc (T.tIn m) τ') t := by
    rw [← hReq t ht]
    exact heqn.congr_of_mem (fun τ hτ ↦ (hReq τ hτ).symm) ht
  have hvec : HasDerivWithinAt (fun τ ↦ T.Rhat m τ (T.tIn m) (e 0))
      ((((T.bg m τ').sigma κ • ampGen (R.a t) (R.b t)).comp (T.Rhat m t (T.tIn m))) (e 0))
        (Icc (T.tIn m) τ') t := by
    simpa using h1.clm_apply (hasDerivWithinAt_const t _ (e 0))
  constructor
  · have h := Tower.hasDerivWithinAt_apply_coord hvec 0
    refine h.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).1, mul_assoc]
    rfl
  · have h := Tower.hasDerivWithinAt_apply_coord hvec 1
    refine h.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).2, mul_assoc]
    rfl

/-- A continuous function with nonnegative derivative inside an interval is at least its value at
the left end. -/
theorem window_transport_estimates_aux_mono (F F' : ℝ → ℝ) (t0 s : ℝ)
    (hF : ContinuousOn F (Icc t0 s))
    (hd : ∀ t ∈ Ioo t0 s, HasDerivAt F (F' t) t) (hnn : ∀ t ∈ Ioo t0 s, 0 ≤ F' t) :
    ∀ t ∈ Icc t0 s, F t0 ≤ F t := by
  intro t ht
  have hmono : MonotoneOn F (Icc t0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t0 s) hF ?_ ?_
    · rw [interior_Icc]; exact fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro u hu; rw [(hd u hu).deriv]; exact hnn u hu
  exact hmono (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1

/-- A positive start and `f' ≥ -L f` wherever `f > 0` keep `f` positive on the whole interval. -/
private theorem window_transport_estimates_aux_pos (f f' : ℝ → ℝ) (t0 t1 L : ℝ)
    (hf : ContinuousOn f (Icc t0 t1)) (hd : ∀ t ∈ Ioo t0 t1, HasDerivAt f (f' t) t)
    (h0 : 0 < f t0) (hL : 0 ≤ L)
    (hbd : ∀ t ∈ Ioo t0 t1, 0 < f t → -(L * f t) ≤ f' t) : ∀ t ∈ Icc t0 t1, 0 < f t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₂, ht₂, hft₂⟩ := hcon
  set Z : Set ℝ := Icc t0 t1 ∩ f ⁻¹' (Iic 0) with hZ
  have hZclosed : IsClosed Z := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZne : Z.Nonempty := ⟨t₂, ht₂, hft₂⟩
  have hZbdd : BddBelow Z := ⟨t0, fun t ht ↦ ht.1.1⟩
  set s := sInf Z with hs
  obtain ⟨⟨h0s, hs1⟩, hfs⟩ := hZclosed.csInf_mem hZne hZbdd
  have hfs' : f s ≤ 0 := hfs
  have hbefore : ∀ t ∈ Ico t0 s, 0 < f t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hmem : t ∈ Z := ⟨⟨ht.1, ht.2.le.trans hs1⟩, hle⟩
    exact absurd (csInf_le hZbdd hmem) (not_le.mpr ht.2)
  have hspos : t0 < s := by grind
  set c := f t0 * Real.exp (-(L * (s - t0))) with hc
  have hcpos : 0 < c := mul_pos h0 (Real.exp_pos _)
  have hclaim : ∀ s' ∈ Ioo t0 s, c ≤ f s' := by
    intro s' hs'
    have hposI : ∀ t ∈ Icc t0 s', 0 < f t := fun t ht ↦ hbefore t ⟨ht.1, lt_of_le_of_lt ht.2 hs'.2⟩
    have hsub : Icc t0 s' ⊆ Icc t0 t1 := Icc_subset_Icc_right (hs'.2.le.trans hs1)
    have hF := window_transport_estimates_aux_mono (fun t ↦ Real.log (f t) + L * t)
      (fun t ↦ f' t / f t + L) t0 s'
      (((hf.mono hsub).log fun t ht ↦ (hposI t ht).ne').add
        (continuousOn_const.mul continuousOn_id))
      (fun t ht ↦ ((hd t ⟨ht.1, ht.2.trans (hs'.2.trans_le hs1)⟩).log
        (hposI t (Ioo_subset_Icc_self ht)).ne').add (by simpa using (hasDerivAt_id t).const_mul L))
      (fun t ht ↦ by
        have hft := hposI t (Ioo_subset_Icc_self ht)
        have := hbd t ⟨ht.1, ht.2.trans (hs'.2.trans_le hs1)⟩ hft
        have : -L ≤ f' t / f t := by rw [le_div_iff₀ hft]; linarith
        linarith)
      s' (right_mem_Icc.2 hs'.1.le)
    have hfs'pos := hposI s' (right_mem_Icc.2 hs'.1.le)
    have hlog : Real.log (f t0) - L * (s - t0) ≤ Real.log (f s') := by cas
    calc c = Real.exp (Real.log (f t0) - L * (s - t0)) := by
          rw [hc, Real.exp_sub, Real.exp_log h0, Real.exp_neg, div_eq_mul_inv]
      _ ≤ Real.exp (Real.log (f s')) := Real.exp_le_exp.2 hlog
      _ = f s' := Real.exp_log hfs'pos
  have hcont : ContinuousWithinAt f (Icc t0 t1) s := hf s ⟨h0s, hs1⟩
  have hev : ∀ᶠ t in 𝓝[Icc t0 t1] s, f t < c :=
    hcont (Iio_mem_nhds (lt_of_le_of_lt hfs' hcpos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδp⟩ := hev
  set t₃ := max (s - δ / 2) ((t0 + s) / 2)
  have ht₃lt : t₃ < s := max_lt (by linarith) (by linarith)
  have ht₃gt : t0 < t₃ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hdist : dist t₃ s < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    have : s - δ / 2 ≤ t₃ := le_max_left _ _
    linarith
  have h1 := hδp hdist ⟨ht₃gt.le, ht₃lt.le.trans hs1⟩
  have h2 := hclaim t₃ ⟨ht₃gt, ht₃lt⟩
  linarith

/-- Stretching under a hold: a covector transported by `D + E`, with `D` holding the vertical
(`(D e_0)_1 = 0`) and a vertical stretching rate bounded by `a₁ ζ + b₁`, has its components and the
slope of its direction controlled in terms of the integrals of `ζ` and of the error `E`. -/
theorem window_transport_estimates (D E : ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2) (y z ζ : ℝ → ℝ)
    (t0 t1 a₁ b₁ c₁ K : ℝ)
    (hξc : ContinuousOn ξ (Icc t0 t1)) (hyc : ContinuousOn y (Icc t0 t1))
    (hzc : ContinuousOn z (Icc t0 t1))
    (hξ : ∀ t ∈ Ioo t0 t1, HasDerivAt ξ (-(ContinuousLinearMap.adjoint (D t + E t)) (ξ t)) t)
    (hy : ∀ t ∈ Ioo t0 t1, HasDerivAt y (-((D t) (e 1)) 1 * y t) t)
    (hz : ∀ t ∈ Ioo t0 t1, HasDerivAt z (ζ t) t)
    (hhold : ∀ t ∈ Ioo t0 t1, ((D t) (e 0)) 1 = 0)
    (hrate : ∀ t ∈ Ioo t0 t1, -b₁ ≤ -((D t) (e 1)) 1 ∧ -((D t) (e 1)) 1 ≤ a₁ * ζ t + b₁)
    (herr : ∀ t ∈ Ioo t0 t1, |((D t) (e 0)) 0 + ((D t) (e 1)) 1| + ‖E t‖ ≤ c₁)
    (hK : ∀ t ∈ Icc t0 t1, ‖ξ t‖ ≤ K * |ξ t 0|)
    (hb : 0 ≤ b₁) (hc : 0 ≤ c₁) (hK1 : 1 ≤ K)
    (hy0 : 0 < y t0) (hξ0 : 0 < ξ t0 0) :
    ∀ t ∈ Icc t0 t1, 0 < y t ∧ 0 < ξ t 0 ∧
      -(b₁ * (t - t0)) ≤ Real.log (y t / y t0) ∧ Real.log (y t / y t0) ≤ a₁ * (z t - z t0) +
        b₁ * (t - t0) ∧
      |Real.log ((ξ t 0 * y t) / (ξ t0 0 * y t0))| ≤ K * c₁ * (t - t0) := by
  have he0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
  have hlin : ∀ c s : ℝ, HasDerivAt (fun x : ℝ ↦ c * x) c s := fun c s ↦ by cas
  have hypos : ∀ t ∈ Icc t0 t1, 0 < y t :=
    window_transport_estimates_aux_pos y (fun t ↦ -((D t) (e 1)) 1 * y t) t0 t1 b₁ hyc hy hy0 hb
      (fun t ht hyt ↦ by nlinarith [(hrate t ht).1])
  set w : ℝ → ℝ := fun t ↦ ξ t 0 * y t with hw
  have hξ0d : ∀ t ∈ Ioo t0 t1, HasDerivAt (fun s ↦ ξ s 0)
      (-(((D t + E t) (e 0)) 0 * ξ t 0 + ((D t + E t) (e 0)) 1 * ξ t 1)) t := by
    intro t ht
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivAt t (hξ t ht)
    have hval : (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
        (-(ContinuousLinearMap.adjoint (D t + E t)) (ξ t)) =
        -(((D t + E t) (e 0)) 0 * ξ t 0 + ((D t + E t) (e 0)) 1 * ξ t 1) := by
      rw [map_neg]
      exact congrArg Neg.neg ((frame2D_facts_aux_adjoint_coord (D t + E t) (ξ t) 0).trans (by ring))
    rw [hval] at h
    exact h
  set w' : ℝ → ℝ := fun t ↦
    -(((D t + E t) (e 0)) 0 * ξ t 0 + ((D t + E t) (e 0)) 1 * ξ t 1) * y t +
      ξ t 0 * (-((D t) (e 1)) 1 * y t) with hw'
  have hwd : ∀ t ∈ Ioo t0 t1, HasDerivAt w (w' t) t := fun t ht ↦ (hξ0d t ht).mul (hy t ht)
  have hwc : ContinuousOn w (Icc t0 t1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp_continuousOn hξc).mul hyc
  have hw'eq : ∀ t ∈ Ioo t0 t1,
      w' t = -((((D t) (e 0)) 0 + ((D t) (e 1)) 1) * w t) -
        y t * (((E t) (e 0)) 0 * ξ t 0 + ((E t) (e 0)) 1 * ξ t 1) := by
    intro t ht
    have hh := hhold t ht
    simp only [hw', hw, add_apply, PiLp.add_apply]
    rw [hh]; ring
  have hEin : ∀ t ∈ Icc t0 t1, |((E t) (e 0)) 0 * ξ t 0 + ((E t) (e 0)) 1 * ξ t 1| ≤
      ‖E t‖ * (K * |ξ t 0|) := by
    intro t ht
    have h1 : ((E t) (e 0)) 0 * ξ t 0 + ((E t) (e 0)) 1 * ξ t 1 = inner ℝ ((E t) (e 0)) (ξ t) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    rw [h1]
    calc |inner ℝ ((E t) (e 0)) (ξ t)| ≤ ‖(E t) (e 0)‖ * ‖ξ t‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖E t‖ * 1 * ‖ξ t‖ := by
          gcongr; simpa [he0] using (E t).le_opNorm (e 0)
      _ ≤ ‖E t‖ * (K * |ξ t 0|) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left (hK t ht) (norm_nonneg _)
  have hbound : ∀ t ∈ Ioo t0 t1, 0 < w t → |w' t| ≤ K * c₁ * w t := by
    intro t ht hwt
    have htI := Ioo_subset_Icc_self ht
    have hyt := hypos t htI
    have hξt : 0 < ξ t 0 := lt_of_mul_lt_mul_right (by simpa [hw] using hwt) hyt.le
    have hE := hEin t htI
    rw [abs_of_pos hξt] at hE
    have htr := herr t ht
    have htr0 : 0 ≤ |((D t) (e 0)) 0 + ((D t) (e 1)) 1| := abs_nonneg _
    set tr := ((D t) (e 0)) 0 + ((D t) (e 1)) 1
    set S := ((E t) (e 0)) 0 * ξ t 0 + ((E t) (e 0)) 1 * ξ t 1
    have h1 : |w' t| ≤ |tr| * w t + y t * |S| := by
      rw [hw'eq t ht]
      calc |-(tr * w t) - y t * S| ≤ |-(tr * w t)| + |y t * S| := abs_sub _ _
        _ = |tr| * w t + y t * |S| := by
          rw [abs_neg, abs_mul tr (w t), abs_mul (y t) S, abs_of_pos hwt, abs_of_pos hyt]
    have h2 : y t * |S| ≤ K * ‖E t‖ * w t := by nlinarith
    have h3 : |tr| * w t ≤ K * |tr| * w t := by nlinarith [mul_nonneg htr0 hwt.le]
    calc |w' t| ≤ K * |tr| * w t + K * ‖E t‖ * w t := by linarith
      _ = K * (|tr| + ‖E t‖) * w t := by ring
      _ ≤ K * c₁ * w t := by
          apply mul_le_mul_of_nonneg_right _ hwt.le
          exact mul_le_mul_of_nonneg_left htr (by linarith)
  have hwpos : ∀ t ∈ Icc t0 t1, 0 < w t :=
    window_transport_estimates_aux_pos w w' t0 t1 (K * c₁) hwc hwd (mul_pos hξ0 hy0) (by positivity)
      (fun t ht hwt ↦ (abs_le.mp (hbound t ht hwt)).1)
  have hξpos : ∀ t ∈ Icc t0 t1, 0 < ξ t 0 := fun t ht ↦
    lt_of_mul_lt_mul_right (by simpa [hw] using hwpos t ht) (hypos t ht).le
  intro t ht
  have hsubI : Icc t0 t ⊆ Icc t0 t1 := Icc_subset_Icc_right ht.2
  have hsubO : Ioo t0 t ⊆ Ioo t0 t1 := Ioo_subset_Ioo_right ht.2
  have hyne : ∀ s ∈ Icc t0 t, y s ≠ 0 := fun s hs ↦ (hypos s (hsubI hs)).ne'
  have hwne : ∀ s ∈ Icc t0 t, w s ≠ 0 := fun s hs ↦ (hwpos s (hsubI hs)).ne'
  have hlyc : ContinuousOn (fun s ↦ Real.log (y s)) (Icc t0 t) := (hyc.mono hsubI).log hyne
  have hlwc : ContinuousOn (fun s ↦ Real.log (w s)) (Icc t0 t) := (hwc.mono hsubI).log hwne
  have hlyd : ∀ s ∈ Ioo t0 t, HasDerivAt (fun s ↦ Real.log (y s)) (-((D s) (e 1)) 1) s := by
    intro s hs
    have hys := hypos s (hsubI (Ioo_subset_Icc_self hs))
    exact ((hy s (hsubO hs)).log hys.ne').congr_deriv (by field_simp)
  have hlwd : ∀ s ∈ Ioo t0 t, HasDerivAt (fun s ↦ Real.log (w s)) (w' s / w s) s := fun s hs ↦
    (hwd s (hsubO hs)).log (hwpos s (hsubI (Ioo_subset_Icc_self hs))).ne'
  have htI : t ∈ Icc t0 t := right_mem_Icc.2 ht.1
  have hlow := window_transport_estimates_aux_mono (fun s ↦ Real.log (y s) + b₁ * s)
    (fun s ↦ -((D s) (e 1)) 1 + b₁) t0 t (hlyc.add (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (hlyd s hs).add (hlin b₁ s))
    (fun s hs ↦ by linarith [(hrate s (hsubO hs)).1]) t htI
  have hup := window_transport_estimates_aux_mono (fun s ↦ a₁ * z s + b₁ * s - Real.log (y s))
    (fun s ↦ a₁ * ζ s + b₁ - -((D s) (e 1)) 1) t0 t
    (((continuousOn_const.mul (hzc.mono hsubI)).add
      (continuousOn_const.mul continuousOn_id)).sub hlyc)
    (fun s hs ↦ (((hz s (hsubO hs)).const_mul a₁).add (hlin b₁ s)).sub (hlyd s hs))
    (fun s hs ↦ by linarith [(hrate s (hsubO hs)).2]) t htI
  have hwlo := window_transport_estimates_aux_mono (fun s ↦ Real.log (w s) + K * c₁ * s)
    (fun s ↦ w' s / w s + K * c₁) t0 t (hlwc.add (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (hlwd s hs).add (hlin (K * c₁) s))
    (fun s hs ↦ by
      have hws := hwpos s (hsubI (Ioo_subset_Icc_self hs))
      have hb := (abs_le.mp (hbound s (hsubO hs) hws)).1
      have : -(K * c₁) ≤ w' s / w s := by rw [le_div_iff₀ hws]; linarith
      linarith) t htI
  have hwhi := window_transport_estimates_aux_mono (fun s ↦ K * c₁ * s - Real.log (w s))
    (fun s ↦ K * c₁ - w' s / w s) t0 t ((continuousOn_const.mul continuousOn_id).sub hlwc)
    (fun s hs ↦ (hlin (K * c₁) s).sub (hlwd s hs))
    (fun s hs ↦ by
      have hws := hwpos s (hsubI (Ioo_subset_Icc_self hs))
      have hb := (abs_le.mp (hbound s (hsubO hs) hws)).2
      have : w' s / w s ≤ K * c₁ := by rw [div_le_iff₀ hws]; linarith
      linarith) t htI
  have hyt := hypos t ht
  have hwt := hwpos t ht
  refine ⟨hyt, hξpos t ht, ?_, ?_, ?_⟩
  · rw [Real.log_div hyt.ne' hy0.ne']; linarith
  · rw [Real.log_div hyt.ne' hy0.ne']; linarith
  · have hw0 : 0 < ξ t0 0 * y t0 := mul_pos hξ0 hy0
    rw [show ξ t 0 * y t = w t from rfl, show ξ t0 0 * y t0 = w t0 from rfl,
        Real.log_div hwt.ne' hw0.ne', abs_le]
    constructor <;> linarith

/-- If each term is at most `r` times the next and `r (1 + c) ≤ c`, every partial sum is at most `c`
times the next term. -/
private theorem geometric_ladder_sums_aux (B : ℕ → ℝ) (k : ℕ) (r c : ℝ) (hr : 0 ≤ r)
    (hB : ∀ i ≤ k, 0 ≤ B i)
    (hstep : ∀ i, 1 ≤ i → i ≤ k → B (i - 1) ≤ r * B i) (hc : r ≤ c) (hrc : r * (1 + c) ≤ c) :
    ∀ m, 1 ≤ m → m ≤ k → (∑ i ∈ Finset.range m, B i) ≤ c * B m := by
  intro m hm hmk
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one]
    have h := hstep 1 le_rfl hmk
    simp only [Nat.sub_self] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (hB 1 hmk))
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (by omega)
    have hs := hstep (m + 1) (by omega) hmk
    simp only [Nat.add_sub_cancel] at hs
    have hBm1 : 0 ≤ B (m + 1) := hB (m + 1) hmk
    calc (∑ i ∈ Finset.range m, B i) + B m ≤ c * B m + B m := by linarith
      _ = (1 + c) * B m := by ring
      _ ≤ (1 + c) * (r * B (m + 1)) := mul_le_mul_of_nonneg_left hs (by linarith)
      _ = r * (1 + c) * B (m + 1) := by ring
      _ ≤ c * B (m + 1) := mul_le_mul_of_nonneg_right hrc hBm1

/-- When each flat value is at least `1e10` times the previous one, the older values sum to at most
`1.1e-10 A k` and their square roots to at most `1.1e-5 sqrt (A (k - 1))`. -/
theorem geometric_ladder_sums (A : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) (hpos : ∀ i ≤ k, 0 < A i)
    (hρ : ∀ i, 1 ≤ i → i ≤ k → (1e10 : ℝ) * A (i - 1) ≤ A i) :
    (∑ i ∈ Finset.range k, A i) ≤ 1.1e-10 * A k ∧
    (∑ i ∈ Finset.range (k - 1), Real.sqrt (A i)) ≤ 1.1e-5 * Real.sqrt (A (k - 1)) := by
  have hstepA : ∀ i, 1 ≤ i → i ≤ k → A (i - 1) ≤ 1e-10 * A i := fun i hi hik ↦ by
    linarith only [hρ i hi hik]
  have hA0 : ∀ i ≤ k, 0 ≤ A i := fun i hi ↦ (hpos i hi).le
  constructor
  · exact geometric_ladder_sums_aux A k 1e-10 1.1e-10 (by norm_num) hA0 hstepA (by norm_num)
        (by norm_num) k hk le_rfl
  · rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have : k - 1 = 0 := by omega
      rw [this, Finset.sum_range_zero]
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · have hstepS : ∀ i, 1 ≤ i → i ≤ k → Real.sqrt (A (i - 1)) ≤ 1e-5 * Real.sqrt (A i) := by
        intro i hi hik
        have h := hstepA i hi hik
        have h5 : Real.sqrt (1e-10 : ℝ) = 1e-5 := by norm_num
        calc Real.sqrt (A (i - 1)) ≤ Real.sqrt (1e-10 * A i) := Real.sqrt_le_sqrt h
          _ = 1e-5 * Real.sqrt (A i) := by rw [Real.sqrt_mul (by norm_num), h5]
      exact geometric_ladder_sums_aux (fun i ↦ Real.sqrt (A i)) k 1e-5 1.1e-5 (by norm_num)
        (fun i _ ↦ Real.sqrt_nonneg _) hstepS (by norm_num) (by norm_num) (k - 1)
          (by omega) (by omega)

/-- On either branch of the schedule, a jet error `ε ≤ 2.7e-4 ψ0^2` satisfies `ε sqrt ρ ≤ 1e-5`, and
the tilt `ψ0` lies in `(0, 1e-3]`. -/
theorem window_jet_budget (ε ψ₀ ρ frakA frakAm : ℝ) (hε : ε ≤ 2.7e-4 * ψ₀ ^ 2)
    (h : (0 < frakA ∧ Real.exp (-1e-6) * frakA ≤ frakAm ∧ (1e10 : ℝ) ≤ ρ ∧
          ψ₀ = 55.2 * frakA ^ (1 / 3 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) * frakAm ^ (-(1 / 3 : ℝ))) ∨
         (Real.exp (-1e-6) * 1e5 * ρ ≤ frakAm ∧ (2.8e23 : ℝ) ≤ ρ ∧
          ψ₀ = 0.45 / Real.sqrt 2 * frakAm ^ (-(1 / 3 : ℝ)))) :
    ε * Real.sqrt ρ ≤ 1e-5 ∧ 0 < ψ₀ ∧ ψ₀ ≤ 1e-3 := by
  have he : 1 - 1e-6 ≤ Real.exp (-1e-6) := by have := Real.add_one_le_exp (-1e-6 : ℝ); linarith
  rcases h with ⟨hA, hAm, hρ, hψ⟩ | ⟨hAm, hρ, hψ⟩
  · have hρ0 : 0 < ρ := by linarith
    have hAm0 : 0 < frakAm := by nlinarith
    have hratio : frakA / frakAm ≤ 1.01 := by
      rw [div_le_iff₀ hAm0]
      have : (1 - 1e-6) * frakA ≤ frakAm := (mul_le_mul_of_nonneg_right he hA.le).trans hAm
      nlinarith
    set u : ℝ := frakA ^ (1 / 3 : ℝ) * frakAm ^ (-(1 / 3 : ℝ)) with hu
    have hu_eq : u = (frakA / frakAm) ^ (1 / 3 : ℝ) := by
      rw [hu, Real.rpow_neg hAm0.le, Real.div_rpow hA.le hAm0.le]; ring
    have hu0 : 0 < u := by
      rw [hu]; exact mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hAm0 _)
    have hu1 : u ≤ 1.01 := by
      rw [hu_eq]
      calc (frakA / frakAm) ^ (1 / 3 : ℝ) ≤ (1.01 : ℝ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (div_nonneg hA.le hAm0.le) hratio (by norm_num)
        _ ≤ (1.01 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1.01 := Real.rpow_one _
    set s : ℝ := Real.sqrt ρ with hs
    have hs5 : 1e5 ≤ s := by rw [hs, Real.le_sqrt' (by norm_num)]; norm_num; linarith
    have hs0 : 0 < s := by linarith
    have hρhalf : ρ ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
      rw [Real.rpow_neg hρ0.le, ← Real.sqrt_eq_rpow, hs]
    have hψ' : ψ₀ = 55.2 * u * s⁻¹ := by rw [hψ, hρhalf, hu]; ring
    have hsinv : s⁻¹ ≤ 1e-5 := by
      rw [inv_le_comm₀ hs0 (by norm_num)]; norm_num; linarith [hs5]
    have hsinv0 : 0 < s⁻¹ := inv_pos.2 hs0
    have hψpos : 0 < ψ₀ := by rw [hψ']; positivity
    refine ⟨?_, hψpos, ?_⟩
    · have h1 : ε * s ≤ 2.7e-4 * ψ₀ ^ 2 * s := mul_le_mul_of_nonneg_right hε hs0.le
      have h2 : ψ₀ ^ 2 * s = 55.2 ^ 2 * u ^ 2 * s⁻¹ := by grind
      have hu2 : u ^ 2 ≤ 1.0201 := by nlinarith
      calc ε * s ≤ 2.7e-4 * ψ₀ ^ 2 * s := h1
        _ = 2.7e-4 * (55.2 ^ 2 * u ^ 2 * s⁻¹) := by rw [mul_assoc, h2]
        _ ≤ 2.7e-4 * (55.2 ^ 2 * 1.0201 * 1e-5) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hu2 (by norm_num)) hsinv hsinv0.le
                (by positivity)
        _ ≤ 1e-5 := by norm_num
    · calc ψ₀ = 55.2 * u * s⁻¹ := hψ'
        _ ≤ 55.2 * 1.01 * 1e-5 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hu1 (by norm_num)) hsinv hsinv0.le
                (by positivity)
        _ ≤ 1e-3 := by norm_num
  · have hρ0 : 0 < ρ := by linarith
    have hρ1 : 1 ≤ ρ := by linarith
    set c : ℝ := Real.exp (-1e-6) * 1e5 with hc
    have hc8 : 8 ≤ c := by rw [hc]; nlinarith
    have hc0 : 0 < c := by linarith
    have hcρ : c * ρ ≤ frakAm := by rw [hc]; exact hAm
    have hcρ0 : 0 < c * ρ := mul_pos hc0 hρ0
    have hAm0 : 0 < frakAm := lt_of_lt_of_le hcρ0 hcρ
    have hcρ27 : (1e27 : ℝ) ≤ c * ρ := by nlinarith
    set w : ℝ := frakAm ^ (-(1 / 3 : ℝ)) with hw
    have hw0 : 0 < w := by rw [hw]; exact Real.rpow_pos_of_pos hAm0 _
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hcoef : 0.45 / Real.sqrt 2 ≤ 0.45 :=
      div_le_self (by norm_num) (Real.one_le_sqrt.2 (by norm_num))
    have hcoef0 : 0 < 0.45 / Real.sqrt 2 := div_pos (by norm_num) hsq2
    have hψpos : 0 < ψ₀ := by rw [hψ]; exact mul_pos hcoef0 hw0
    have h27 : (1e27 : ℝ) ^ (-(1 / 3 : ℝ)) = 1e-9 := by norm_num
    have hw9 : w ≤ 1e-9 := by
      calc w ≤ (c * ρ) ^ (-(1 / 3 : ℝ)) := by
            rw [hw]; exact Real.rpow_le_rpow_of_nonpos hcρ0 hcρ (by norm_num)
        _ ≤ (1e27 : ℝ) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hcρ27 (by norm_num)
        _ = 1e-9 := h27
    refine ⟨?_, hψpos, ?_⟩
    · have hψ2 : ψ₀ ^ 2 = 0.10125 * w ^ 2 := by grind
      have hw2 : w ^ 2 = frakAm ^ (-(2 / 3 : ℝ)) := by
        rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hAm0.le]; norm_num
      have hw2le : w ^ 2 ≤ (c * ρ) ^ (-(2 / 3 : ℝ)) := by
        rw [hw2]; exact Real.rpow_le_rpow_of_nonpos hcρ0 hcρ (by norm_num)
      have hsplit : (c * ρ) ^ (-(2 / 3 : ℝ)) * Real.sqrt ρ =
          c ^ (-(2 / 3 : ℝ)) * ρ ^ (-(1 / 6 : ℝ)) := by
        rw [Real.mul_rpow hc0.le hρ0.le, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hρ0]
        norm_num
      have hρ16 : ρ ^ (-(1 / 6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by norm_num)
      have h8 : (8 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / 4 := by norm_num
      have hc23 : c ^ (-(2 / 3 : ℝ)) ≤ 1 / 4 := by
        rw [← h8]; exact Real.rpow_le_rpow_of_nonpos (by norm_num) hc8 (by norm_num)
      have hkey : w ^ 2 * Real.sqrt ρ ≤ 1 / 4 := by
        calc w ^ 2 * Real.sqrt ρ ≤ (c * ρ) ^ (-(2 / 3 : ℝ)) * Real.sqrt ρ :=
              mul_le_mul_of_nonneg_right hw2le (Real.sqrt_nonneg _)
          _ = c ^ (-(2 / 3 : ℝ)) * ρ ^ (-(1 / 6 : ℝ)) := hsplit
          _ ≤ 1 / 4 * 1 := mul_le_mul hc23 hρ16 (Real.rpow_nonneg hρ0.le _) (by norm_num)
          _ = 1 / 4 := by ring
      calc ε * Real.sqrt ρ ≤ 2.7e-4 * ψ₀ ^ 2 * Real.sqrt ρ :=
            mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _)
        _ = 2.7e-4 * 0.10125 * (w ^ 2 * Real.sqrt ρ) := by rw [hψ2]; ring
        _ ≤ 2.7e-4 * 0.10125 * (1 / 4) := mul_le_mul_of_nonneg_left hkey (by norm_num)
        _ ≤ 1e-5 := by norm_num
    · calc ψ₀ = 0.45 / Real.sqrt 2 * w := hψ
        _ ≤ 0.45 * 1e-9 := mul_le_mul hcoef hw9 hw0.le (by norm_num)
        _ ≤ 1e-3 := by norm_num

/-- The unit frequency wave vector of layer `m` is transported by the dual of its background
gradient and starts at the seed direction of the background. -/
theorem child_sweep_band_aux_xiN_deriv {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (m : ℕ) (hm : 1 ≤ m)
    (τ' : ℝ) (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hR : T.IsKinOn m τ' R)
    (hwf : (T.bg m τ').WellFormed) :
    (∀ t ∈ Icc (T.tIn m) τ', HasDerivWithinAt (T.xiN m)
      (-(ContinuousLinearMap.adjoint ((T.bg m τ').D t) (T.xiN m t))) (Icc (T.tIn m) τ') t) ∧
    T.xiN m (T.tIn m) = (T.bg m τ').seedDir := by
  have hM := Evolution.reg_solOp_size_aux_M (T.P m)
  have hm0 : m ≠ 0 := by omega
  have hJ : Icc (T.bg m τ').tIn (T.bg m τ').τ = Icc (T.tIn m) τ' := rfl
  have hxiR : ∀ t ∈ Icc (T.tIn m) τ', R.xiN t = T.xiN m t := by
    intro t ht
    have hX : Analysis.Poly.eval (R.Xt t) = T.X m t := by funext x; exact hR.X_eq t ht x
    rw [TowerData.xiN, ite_eq_right hm0, RecipeKin.xiN, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have htr := xiN_eq_adjoint_propagator (T.bg m τ') hwf (T.P m).M hM R.Xt R.phase R.Phi R.flow
  have heq : ∀ t ∈ Icc (T.tIn m) τ', T.xiN m t =
      ContinuousLinearMap.adjoint (R.Phi (T.bg m τ').tIn t) (T.bg m τ').seedDir := by
    intro t ht
    rw [← hxiR t ht]
    exact htr t (by rw [hJ]; exact ht)
  constructor
  · intro t ht
    have hd := hasDerivWithinAt_adjoint_propagator (T.bg m τ') hwf R.Phi R.flow
        (T.bg m τ').seedDir t
      (by rw [hJ]; exact ht)
    rw [linField_jacobianAtZero_U (T.bg m τ') hwf t (by rw [hJ]; exact ht), ← heq t ht, hJ] at hd
    exact hd.congr_of_mem (fun s hs ↦ heq s hs) ht
  · have h0 : T.tIn m ∈ Icc (T.tIn m) τ' := ⟨le_rfl, le_of_lt hwf.tIn_lt⟩
    rw [← hxiR _ h0]
    exact xiN_tIn_eq_seedDir (T.bg m τ') (T.P m).M hM R.Xt R.phase

/-- When `xiN k t` is vertical, `Strue k t` is the second coordinate of `Dlt k t (e 0)` minus
`deriv ψ t`. -/
theorem Strue_eq_of_xiN_eq_smul {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ) (t y : ℝ)
    (hy : y ≠ 0) (hvert : T'.xiN k t = y • e 1) :
    T'.Strue k t = ((T'.Dlt k t) (e 0)) 1 - deriv T'.ψ t := by
  have hp1 : perp (y • (e 1 : R2)) = -(y • e 0) := by
    ext i; fin_cases i <;> simp [perp, e]
  have hp0 : perp (-(y • (e 0 : R2))) = -(y • e 1) := by
    ext i; fin_cases i <;> simp [perp, e]
  have hn : ‖T'.xiN k t‖ ^ 2 = y ^ 2 := by
    rw [hvert, norm_smul, Real.norm_eq_abs]; simp [e, sq_abs]
  have hinner : inner ℝ (e 1 : R2) ((T'.Dlt k t) (e 0)) = ((T'.Dlt k t) (e 0)) 1 := by
    simp [e, EuclideanSpace.inner_single_left]
  have h11 : inner ℝ (e 1 : R2) (e 1) = 1 := by simp [e]
  have key : inner ℝ (T'.xiN k t) ((T'.Dlt k t) (perp (T'.xiN k t)) -
      deriv T'.ψ t • perp (perp (T'.xiN k t))) =
      -(y ^ 2 * ((T'.Dlt k t) (e 0)) 1) + deriv T'.ψ t * y ^ 2 := by
    rw [hvert, hp1, hp0]
    simp only [map_neg, map_smul, smul_neg, sub_neg_eq_add, inner_add_right, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, hinner, h11]
    ring
  unfold TowerData.Strue
  rw [key, hn]
  field_simp
  ring

/-- Under the window law at a time where the parent's wave vector is vertical, the background
gradient holds the vertical, `(Dlt k e_0)_1 = 0`, and `ψ' = -Strue k`. -/
theorem child_sweep_band_aux_hold {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ) (a b t : ℝ)
    (hlaw : HasDerivWithinAt T'.ψ (-(T'.Strue k t)) (Icc a b) t) (ht : t ∈ Ioo a b)
    (y : ℝ) (hy : y ≠ 0)
    (hvert : T'.xiN k t = y • e 1) :
    ((T'.Dlt k t) (e 0)) 1 = 0 ∧ deriv T'.ψ t = -(T'.Strue k t) := by
  have hd : HasDerivAt T'.ψ (-(T'.Strue k t)) t := hlaw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hderiv : deriv T'.ψ t = -(T'.Strue k t) := hd.deriv
  refine ⟨?_, hderiv⟩
  rw [Strue_eq_of_xiN_eq_smul T' k t y hy hvert] at hderiv
  linarith

/-- The stirrer velocity is differentiable at the origin. -/
private theorem child_sweep_band_aux_uSt_diff {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (t : ℝ) :
    DifferentiableAt ℝ (T.uSt t) 0 := by
  have hev : T.uSt t =ᶠ[nhds 0] ⇑((deriv T.ψ t) • Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, TowerData.uSt,
      TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  exact ((deriv T.ψ t) • Jop).differentiableAt.congr_of_eventuallyEq hev

/-- The background gradient of layer `k + 1` is that of layer `k` plus the gradient of layer `k` at
the origin. -/
theorem child_sweep_band_aux_D_split {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (k : ℕ) (τ₁ τ₂ t : ℝ)
    (h1 : t ≤ τ₁) (h2 : t ≤ τ₂) (hu : ∀ i ≤ k, DifferentiableAt ℝ (T.uL i t) 0) :
    (T.bg (k + 1) τ₁).D t = (T.bg k τ₂).D t + fderiv ℝ (T.uL k t) 0 ∧
    (T.bg k τ₂).D t = T.Dlt k t := by
  have hst := child_sweep_band_aux_uSt_diff T t
  have hUk : (T.bg k τ₂).U t = fun x ↦ T.uSt t x + ∑ i ∈ Finset.range k, T.uL i t x := by
    funext x; simp [TowerData.bg, TowerData.Ult, min_eq_left h2]
  have hUk1 : (T.bg (k + 1) τ₁).U t =
      fun x ↦ (T.uSt t x + ∑ i ∈ Finset.range k, T.uL i t x) + T.uL k t x := by
    funext x; simp [TowerData.bg, TowerData.Ult, min_eq_left h1, Finset.sum_range_succ, add_assoc]
  have hUk' : T.Dlt k t = fderiv ℝ (fun x ↦ T.uSt t x + ∑ i ∈ Finset.range k, T.uL i t x) 0 := by
    simp only [TowerData.Dlt, Background.D]
    congr 1
    funext x; simp [TowerData.bg, TowerData.Ult]
  have hdu : ∀ i ∈ Finset.range k, DifferentiableAt ℝ (T.uL i t) 0 :=
    fun i hi ↦ hu i (Finset.mem_range.1 hi).le
  have hdsum : DifferentiableAt ℝ (fun x ↦ T.uSt t x + ∑ i ∈ Finset.range k, T.uL i t x) 0 :=
    hst.add (by fun_prop)
  constructor
  · simp only [Background.D]
    rw [hUk1, hUk, fderiv_fun_add hdsum (hu k le_rfl)]
  · simp only [Background.D]
    rw [hUk, hUk']

/-- The entries of the class M model gradient `TowerEstimates.TowerData.DM` of the older layers, in
terms of their vorticities and unit wave vectors. -/
theorem child_sweep_band_aux_DM_entries {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (i : ℕ) (t : ℝ) :
    (TowerEstimates.TowerData.DM T i t (e 1)) 1 =
        ∑ i' ∈ Finset.range i, T.Omega i' t * ((unitVec (T.xi i' t)) 0 * (unitVec (T.xi i' t)) 1) ∧
    (TowerEstimates.TowerData.DM T i t (e 0)) 0 + (TowerEstimates.TowerData.DM T i t (e 1)) 1 = 0 ∧
    (TowerEstimates.TowerData.DM T i t (e 1)) 0 =
        -(deriv T.ψ t) - ∑ i' ∈ Finset.range i, T.Omega i' t * (unitVec (T.xi i' t)) 1 ^ 2 ∧
    (TowerEstimates.TowerData.DM T i t (e 0)) 0 =
        -∑ i' ∈ Finset.range i, T.Omega i' t * ((unitVec (T.xi i' t)) 0 * (unitVec (T.xi i' t)) 1) ∧
    (TowerEstimates.TowerData.DM T i t (e 0)) 1 = deriv T.ψ t + ∑ i' ∈ Finset.range i,
      T.Omega i' t * (unitVec (T.xi i' t)) 0 ^ 2 := by
  have hJ0 : Jop (e 0) = (e 1 : R2) := by
    ext j; fin_cases j <;> simp [Jop, e, EuclideanSpace.inner_single_left]
  have hJ1 : Jop (e 1) = -(e 0 : R2) := by
    ext j; fin_cases j <;> simp [Jop, e, EuclideanSpace.inner_single_left]
  have hP : ∀ (v : R2) (j : Fin 2), (ContinuousLinearMap.smulRight (innerSL ℝ v) (perp v)) (e j) =
      (v j) • perp v := by
    intro v j
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    simp [e, EuclideanSpace.inner_single_right]
  have hDM : ∀ j l : Fin 2, (TowerEstimates.TowerData.DM T i t (e j)) l =
      deriv T.ψ t * (Jop (e j) : R2) l +
        ∑ i' ∈ Finset.range i, T.Omega i' t *
          ((unitVec (T.xi i' t)) j * (perp (unitVec (T.xi i' t))) l) := by
    intro j l
    simp only [TowerEstimates.TowerData.DM, classMGradient,
        TowerEstimates.TowerData.OmegaS, add_apply,
      smul_apply, sum_apply, hP, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    congr 1
    simp
  have hperp0 : ∀ v : R2, (perp v) 0 = -(v 1) := fun v ↦ by simp [perp, e]
  have hperp1 : ∀ v : R2, (perp v) 1 = v 0 := fun v ↦ by simp [perp, e]
  have h00 : (Jop (e 0) : R2) 0 = 0 := by rw [hJ0]; simp [e]
  have h01 : (Jop (e 0) : R2) 1 = 1 := by rw [hJ0]; simp [e]
  have h10 : (Jop (e 1) : R2) 0 = -1 := by rw [hJ1]; simp [e]
  have h11 : (Jop (e 1) : R2) 1 = 0 := by rw [hJ1]; simp [e]
  simp only [hDM, h00, h01, h10, h11, hperp0, hperp1, mul_zero, zero_add, mul_one, mul_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun i' _ ↦ by ring
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i' _ ↦ by ring
  · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i' _ ↦ by ring)
  · rw [← Finset.sum_neg_distrib]
  · exact congrArg _ (Finset.sum_congr rfl fun i' _ ↦ by ring)

/-- The pairings of `ξ` and `ξ^⊥` with the coordinate vectors, and `‖ξ‖^2` in coordinates. -/
theorem child_sweep_band_aux_frame (ξ : R2) :
    inner ℝ (perp ξ) (e 1) = ξ 0 ∧ inner ℝ ξ (e 1) = ξ 1 ∧
    inner ℝ (perp ξ) (e 0) = -(ξ 1) ∧ inner ℝ ξ (e 0) = ξ 0 ∧ ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, normSq_coord ξ⟩ <;>
    simp [perp, e, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_right]

/-- A nonzero vector with zero tilt from the vertical points straight up. -/
theorem child_sweep_band_aux_vertical (v : R2) (hv : v ≠ 0)
    (h : Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I) = 0) : v 0 = 0 ∧ 0 < v 1 := by
  have h0 := lever_shear_zero_on_window_aux_vertical v h
  have hre : 0 ≤ ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I).re :=
    (Complex.arg_eq_zero_iff.1 h).1
  norm_num at hre
  refine ⟨h0, lt_of_le_of_ne hre ?_⟩
  intro h1
  apply hv
  ext i
  fin_cases i
  · exact h0
  · exact h1.symm

/-- The coordinates of `Lᵀ v` are the pairings of `v` with the columns of `L`. -/
theorem child_sweep_band_aux_adj (L : R2 →L[ℝ] R2) (v : R2) (i : Fin 2) :
    (ContinuousLinearMap.adjoint L v) i = inner ℝ (L (e i)) v := by
  rw [frame2D_facts_aux_adjoint_coord, inner_coord]; ring

/-- A unit vector is `(-sin τ, cos τ)` with `τ` its tilt from the vertical. -/
theorem child_sweep_band_aux_trig (v : R2) (hv : ‖v‖ = 1) :
    v 1 = Real.cos (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) ∧
    v 0 = -Real.sin (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) := by
  set w : ℂ := (⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I with hw
  have hre : w.re = v 1 := by simp [hw, Complex.mul_re]
  have him : w.im = -(v 0) := by simp [hw, Complex.mul_im]
  have hn : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := (child_sweep_band_aux_frame v).2.2.2.2
    rw [hv] at this; linarith
  have habs : ‖w‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
    rw [show v 1 ^ 2 + (-(v 0)) ^ 2 = 1 by nlinarith]
    exact Real.sqrt_one
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at habs; exact zero_ne_one habs
  constructor
  · have := Complex.cos_arg hw0
    rw [habs, hre, div_one] at this
    exact this.symm
  · have := Complex.sin_arg w
    rw [habs, him, div_one] at this
    linarith

/-- For a tilt `τ ∈ [0, 0.00312]` and a slope `z ∈ [-Z, 1]`, the sweep bracket
`v_1^2 - v_0^2 - 2 z v_0 v_1` lies in `[1 - 2 τ^2 - 2 τ Z, 1 + 2 τ]`. -/
theorem child_sweep_band_aux_bracket (τ z Z v0 v1 : ℝ) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 0.00312) (hZ : 0 ≤ Z)
    (hz : -Z ≤ z) (hz1 : z ≤ 1) (hv1 : v1 = Real.cos τ) (hv0 : v0 = -Real.sin τ) :
    1 - 2 * τ ^ 2 - 2 * τ * Z ≤ v1 ^ 2 - v0 ^ 2 - 2 * z * (v0 * v1) ∧
    v1 ^ 2 - v0 ^ 2 - 2 * z * (v0 * v1) ≤ 1 + 2 * τ := by
  have e1 : v1 ^ 2 - v0 ^ 2 - 2 * z * (v0 * v1) =
      (Real.cos τ ^ 2 - Real.sin τ ^ 2) + 2 * z * (Real.sin τ * Real.cos τ) := by
        rw [hv1, hv0]; ring
  rw [e1]
  have hs0 : 0 ≤ Real.sin τ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hτ0 (by linarith [Real.pi_gt_three])
  have hs1 : Real.sin τ ≤ τ := Real.sin_le hτ0
  have hc1 : Real.cos τ ≤ 1 := Real.cos_le_one τ
  have hc0 : 0 ≤ Real.cos τ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hpy : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
  have hsc : Real.sin τ * Real.cos τ ≤ τ := by nlinarith
  have hsc0 : 0 ≤ Real.sin τ * Real.cos τ := mul_nonneg hs0 hc0
  have h1 : Real.sin τ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hs0 hs1 2
  constructor
  · have h2 : -Z * (Real.sin τ * Real.cos τ) ≤ z * (Real.sin τ * Real.cos τ) :=
      mul_le_mul_of_nonneg_right hz hsc0
    have h3 : Z * (Real.sin τ * Real.cos τ) ≤ Z * τ := mul_le_mul_of_nonneg_left hsc hZ
    nlinarith
  · have h2 : z * (Real.sin τ * Real.cos τ) ≤ 1 * (Real.sin τ * Real.cos τ) :=
      mul_le_mul_of_nonneg_right hz1 hsc0
    nlinarith

/-- When the wave vector of layer `m + 1` is vertical and upward, the angle `delta m` is the tilt of
layer `m`. -/
theorem child_sweep_band_aux_delta {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (m : ℕ) (t y : ℝ)
    (hy : 0 < y) (hxi : T.xiN (m + 1) t = y • e 1) : T.delta m t = T.tauTilt m t := by
  unfold TowerData.delta TowerData.tauTilt
  have hz : T.zc (m + 1) t = (y : ℂ) * Complex.I := by
    unfold TowerData.zc
    rw [hxi]
    apply Complex.ext <;> simp [e]
  rw [hz, map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm (T.zc m t) (y : ℂ), mul_assoc]
  exact Complex.arg_real_mul _ hy

/-- Towers that agree up to stage `k` have the same wave vectors, amplitudes, growths, gradient
sizes, frequencies, flat values, rates and parking times for the layers up to `k`. -/
theorem child_sweep_band_aux_agree {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (ha : T.AgreesUpTo T' k) (hmono : StrictMonoOn T.t {i | i ≤ k}) :
    ∀ i ≤ k, (∀ t' ≤ T.t k, T'.xiN i t' = T.xiN i t' ∧ T'.xi i t' = T.xi i t' ∧
      T'.Theta i t' = T.Theta i t' ∧
      T'.growth i t' = T.growth i t' ∧ T'.Agrad i t' = T.Agrad i t') ∧
      T'.N i = T.N i ∧ T'.Aflat i = T.Aflat i ∧ T'.sigmaFlat i = T.sigmaFlat i ∧
      T'.frakA i = T.frakA i ∧
      T'.t i = T.t i := by
  intro i hi
  have hmem : ∀ j, j ≤ k → j ∈ {i : ℕ | i ≤ k} := fun j hj ↦ hj
  have hti : T.t i ≤ T.t k := hmono.monotoneOn (hmem i hi) (hmem k le_rfl) hi
  have hN : ∀ j ≤ k, T'.N j = T.N j := by
    intro j hj
    unfold TowerData.N
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp [ha.base]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), (ha.params j hj).1]
  have htIn : T'.tIn i = T.tIn i := by
    unfold TowerData.tIn
    exact (ha.times (i - 1) (by omega)).1
  have htIn_le : T.tIn i ≤ T.t k := by
    unfold TowerData.tIn
    exact hmono.monotoneOn (hmem (i - 1) (by omega)) (hmem k le_rfl) (by omega)
  have hxiN : ∀ t' ≤ T.t k, T'.xiN i t' = T.xiN i t' := by
    intro t' ht'
    unfold TowerData.xiN
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [ha.control t' ht']
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), (ha.fields i hi t' ht').2.2.2]
  have hgrowth : ∀ t' ≤ T.t k, T'.growth i t' = T.growth i t' := by
    intro t' ht'
    unfold TowerData.growth
    rw [htIn, (ha.kin i hi (T.tIn i) htIn_le t' ht').2]
  have hramp : ∀ t', T'.ramp i t' = T.ramp i t' := by
    intro t'
    unfold TowerData.ramp
    rw [hN (i - 1) (by omega), htIn]
  have hTheta : ∀ t' ≤ T.t k, T'.Theta i t' = T.Theta i t' := by
    intro t' ht'
    unfold TowerData.Theta
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [ha.base]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hramp,
          hgrowth t' ht', (ha.params i hi).1]
  have hxi : ∀ t' ≤ T.t k, T'.xi i t' = T.xi i t' := by
    intro t' ht'; unfold TowerData.xi; rw [hN i hi, hxiN t' ht']
  have hAgrad : ∀ t' ≤ T.t k, T'.Agrad i t' = T.Agrad i t' := by
    intro t' ht'; unfold TowerData.Agrad; rw [hTheta t' ht', hxi t' ht']
  have ht : T'.t i = T.t i := (ha.times i hi).1
  have hAflat : T'.Aflat i = T.Aflat i := by
    unfold TowerData.Aflat; rw [ht, hAgrad _ hti]
  refine ⟨fun t' ht' ↦ ⟨hxiN t' ht', hxi t' ht', hTheta t' ht', hgrowth t' ht', hAgrad t' ht'⟩,
      hN i hi, hAflat,
    ?_, ?_, ht⟩
  · unfold TowerData.sigmaFlat; rw [hAflat]
  · unfold TowerData.frakA; rw [hAflat]

/-- In a tower at stage `k`, `κ > 0`, the base flat value is `A0`, and `κ Aflat 0 ≥ 1e5`. -/
theorem child_sweep_band_aux_kappa {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (Cg : ℝ → ℝ)
    (hS : T.State Cg k) : 0 < κ ∧ T.Aflat 0 = T.base.A0 ∧ (1e5 : ℝ) ≤ κ * T.Aflat 0 := by
  have hb := hS.1.S7_base
  have hA0 := T.base.A0_ge
  have hN0 := T.base.N0_pos
  have hAflat0 : T.Aflat 0 = T.base.A0 := by
    have hf : ‖frameE2 (T.ψ (T.t 0))‖ = 1 := by
      have h5 := (child_sweep_band_aux_frame (frameE2 (T.ψ (T.t 0)))).2.2.2.2
      have h2 : ‖frameE2 (T.ψ (T.t 0))‖ ^ 2 = 1 := by
        rw [h5]; simp [frameE2, e]
      nlinarith [norm_nonneg (frameE2 (T.ψ (T.t 0)))]
    have hT : T.Theta 0 (T.t 0) = -(T.base.A0 / T.base.N0) := by rfl
    have hx : T.xi 0 (T.t 0) = T.base.N0 • frameE2 (T.ψ (T.t 0)) := by rfl
    unfold TowerData.Aflat TowerData.Agrad
    rw [hT, hx, norm_smul, hf, mul_one, Real.norm_eq_abs, abs_of_pos hN0, abs_neg, abs_div,
        abs_of_pos (by linarith),
      abs_of_pos hN0]
    field_simp
  refine ⟨?_, hAflat0, by rw [hAflat0]; exact hb⟩
  by_contra hκ
  push Not at hκ
  have : κ * T.base.A0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ (by linarith)
  linarith

/-- The derivative of a slope `ξ_1 / ξ_0` under `ξ' = -Mᵀ ξ`, written in the entries of `M`. -/
private theorem child_sweep_band_aux_alg (a b c d ξ0 ξ1 : ℝ) (h : ξ0 ≠ 0) :
    ((-(c * ξ0 + d * ξ1)) * ξ0 - ξ1 * (-(a * ξ0 + b * ξ1))) / ξ0 ^ 2 =
      -c - (ξ1 / ξ0) * d + (ξ1 / ξ0) * a + (ξ1 / ξ0) ^ 2 * b := by grind

/-- The sweep bracket is at most `1 + Z` in size for a vector in the unit disc and `|z| ≤ Z`. -/
theorem child_sweep_band_aux_brbound (v0 v1 z Z : ℝ) (hv : v0 ^ 2 + v1 ^ 2 ≤ 1) (hz : |z| ≤ Z) :
    |v1 ^ 2 - v0 ^ 2 - 2 * z * (v0 * v1)| ≤ 1 + Z := by
  have h1 : |v1 ^ 2 - v0 ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg v0, sq_nonneg v1]
  have h2 : |v0 * v1| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v0 + v1), sq_nonneg (v0 - v1)]
  have h3 : |2 * z * (v0 * v1)| ≤ Z := by
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg z, abs_nonneg (v0 * v1)]
  calc |v1 ^ 2 - v0 ^ 2 - 2 * z * (v0 * v1)| ≤ |v1 ^ 2 - v0 ^ 2| +
        |2 * z * (v0 * v1)| := abs_sub _ _
    _ ≤ 1 + Z := add_le_add h1 h3

/-- If `Ω ≥ 2.1199 σ`, the bracket lies in `[0.9937, 1.0063]` and `|R| ≤ 1e-4 σ`, then `Ω br + R`
lies within `1%` of `Ω`. -/
theorem child_sweep_band_aux_final1 (Ω σ br R : ℝ) (hσ : 0 ≤ σ) (hΩ : 2.1199 * σ ≤ Ω)
    (hbr1 : 0.9937 ≤ br) (hbr2 : br ≤ 1.0063) (hR : |R| ≤ 1e-4 * σ) :
    0.99 * Ω ≤ Ω * br + R ∧ Ω * br + R ≤ 1.01 * Ω := by
  obtain ⟨hR1, hR2⟩ := abs_le.1 hR
  constructor <;> nlinarith

/-- If `Ω ≥ 2.1199 σ`, the bracket is at least `0.98` and `|R| ≤ 2e-4 σ`, then `Ω br + R ≥ 0`. -/
theorem child_sweep_band_aux_final2 (Ω σ br R : ℝ) (hσ : 0 ≤ σ) (hΩ : 2.1199 * σ ≤ Ω)
    (hbr1 : 0.98 ≤ br) (hR : |R| ≤ 2e-4 * σ) : 0 ≤ Ω * br + R := by
  obtain ⟨hR1, _⟩ := abs_le.1 hR
  nlinarith

/-- The slope rate split into the model shear part `V1 - V0 - 2 z S` and the remainder entries. -/
private theorem child_sweep_band_aux_decomp
    (a b c d m00 m01 m10 m11 r00 r01 r10 r11 q00 q01 q10 q11 ψd S V0 V1 z : ℝ)
    (ha : a = m00 + r00 + q00) (hc : c = m01 + r01 + q01) (hd : d = m11 + r11 + q11) (hb : b = q10)
    (hhold : m10 + r10 = 0) (hm11 : m11 = S) (hm01 : m01 = -ψd - V1) (hm00 : m00 = -S)
    (hm10 : m10 = ψd + V0) :
    -c - z * d + z * a + z ^ 2 * b =
      (V1 - V0 - 2 * z * S) + (-r10 - r01 - q01 - z * r11 - z * q11 + z * r00 +
        z * q00 + z ^ 2 * q10) := by
  grind

/-- The remainder of the slope rate is at most `(2 + 2 Z) Er + (1 + 2 Z + Z^2) Eq`. -/
private theorem child_sweep_band_aux_rest (r00 r01 r10 r11 q00 q01 q10 q11 z Z Er Eq : ℝ)
    (hZ : |z| ≤ Z) (hZ0 : 0 ≤ Z)
    (hr : |r00| ≤ Er ∧ |r01| ≤ Er ∧ |r10| ≤ Er ∧ |r11| ≤ Er)
    (hq : |q00| ≤ Eq ∧ |q01| ≤ Eq ∧ |q10| ≤ Eq ∧ |q11| ≤ Eq) :
    |-r10 - r01 - q01 - z * r11 - z * q11 + z * r00 + z * q00 + z ^ 2 * q10| ≤
      (2 + 2 * Z) * Er + (1 + 2 * Z + Z ^ 2) * Eq := by
  obtain ⟨h00, h01, h10, h11⟩ := hr
  obtain ⟨g00, g01, g10, g11⟩ := hq
  have hz2 : |z| ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (abs_nonneg z) hZ 2
  have e1 : |z * r11| ≤ Z * Er := by rw [abs_mul]; exact mul_le_mul hZ h11 (abs_nonneg _) hZ0
  have e2 : |z * q11| ≤ Z * Eq := by rw [abs_mul]; exact mul_le_mul hZ g11 (abs_nonneg _) hZ0
  have e3 : |z * r00| ≤ Z * Er := by rw [abs_mul]; exact mul_le_mul hZ h00 (abs_nonneg _) hZ0
  have e4 : |z * q00| ≤ Z * Eq := by rw [abs_mul]; exact mul_le_mul hZ g00 (abs_nonneg _) hZ0
  have e5 : |z ^ 2 * q10| ≤ Z ^ 2 * Eq := by
    rw [abs_mul, abs_pow]; exact mul_le_mul hz2 g10 (abs_nonneg _) (by positivity)
  have := abs_add_le (-r10 - r01 - q01 - z * r11 - z * q11 + z * r00 + z * q00) (z ^ 2 * q10)
  have := abs_add_le (-r10 - r01 - q01 - z * r11 - z * q11 + z * r00) (z * q00)
  have := abs_add_le (-r10 - r01 - q01 - z * r11 - z * q11) (z * r00)
  have := abs_sub (-r10 - r01 - q01 - z * r11) (z * q11)
  have := abs_sub (-r10 - r01 - q01) (z * r11)
  have := abs_sub (-r10 - r01) q01
  have := abs_sub (-r10) r01
  rw [abs_neg] at this
  nlinarith

/-- A landed layer whose clock is in `[2.12, 2.467]` and whose gradient size stays near its flat
value has vorticity between `2.1199 sigmaFlat` and `2.64 sigmaFlat`. -/
theorem child_sweep_band_aux_Omega {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (hκ : 0 < κ)
    (i : ℕ) (t : ℝ)
    (hA : 0 < T'.Aflat i) (hclock : T'.clock i t ∈ Icc (2.12 : ℝ) 2.467)
    (hgrad : Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad i (T'.t (i + 1)) / T'.Aflat i ∧
      T'.Agrad i (T'.t (i + 1)) / T'.Aflat i ≤ Real.exp 0.123) :
    |T'.Omega i t| ≤ 2.64 * T'.sigmaFlat i ∧ 2.1199 * T'.sigmaFlat i ≤ T'.Omega i t := by
  have hexp1 : Real.exp (0.123 / 2) ≤ 1.07 := by cega
  have hexp2 : (0.9999995 : ℝ) ≤ Real.exp (-(1e-6 : ℝ) / 2) := by cega
  obtain ⟨hg1, hg2⟩ := hgrad
  rw [div_le_iff₀ hA] at hg2
  rw [le_div_iff₀ hA] at hg1
  have hσ : 0 ≤ T'.sigmaFlat i := Real.sqrt_nonneg _
  have hsq : ∀ c : ℝ, Real.sqrt (κ * (Real.exp c * T'.Aflat i)) =
      Real.exp (c / 2) * T'.sigmaFlat i := by
    intro c
    unfold TowerData.sigmaFlat
    rw [show κ * (Real.exp c * T'.Aflat i) = Real.exp (c / 2) ^ 2 * (κ * T'.Aflat i) by
      rw [sq, ← Real.exp_add]; ring_nf]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  have hS2u : T'.sigmaS2 i ≤ 1.07 * T'.sigmaFlat i := by
    unfold TowerData.sigmaS2
    calc Real.sqrt (κ * T'.Agrad i (T'.t (i + 1))) ≤
          Real.sqrt (κ * (Real.exp 0.123 * T'.Aflat i)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg2 hκ.le)
      _ = Real.exp (0.123 / 2) * T'.sigmaFlat i := hsq 0.123
      _ ≤ 1.07 * T'.sigmaFlat i := mul_le_mul_of_nonneg_right hexp1 hσ
  have hS2l : 0.9999995 * T'.sigmaFlat i ≤ T'.sigmaS2 i := by
    unfold TowerData.sigmaS2
    calc 0.9999995 * T'.sigmaFlat i ≤ Real.exp (-(1e-6 : ℝ) / 2) * T'.sigmaFlat i :=
          mul_le_mul_of_nonneg_right hexp2 hσ
      _ = Real.sqrt (κ * (Real.exp (-(1e-6 : ℝ)) * T'.Aflat i)) := (hsq _).symm
      _ ≤ Real.sqrt (κ * T'.Agrad i (T'.t (i + 1))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg1 hκ.le)
  have hS2pos : 0 < T'.sigmaS2 i := by
    refine lt_of_lt_of_le ?_ hS2l
    have : 0 < T'.sigmaFlat i := Real.sqrt_pos.2 (mul_pos hκ hA)
    positivity
  have hΩeq : T'.Omega i t = T'.clock i t * T'.sigmaS2 i := by
    unfold TowerData.clock; field_simp
  obtain ⟨hc1, hc2⟩ := hclock
  rw [hΩeq, abs_mul, abs_of_pos hS2pos, abs_of_nonneg (le_trans (by norm_num) hc1)]
  constructor
  · calc T'.clock i t * T'.sigmaS2 i ≤ 2.467 * (1.07 * T'.sigmaFlat i) :=
          mul_le_mul hc2 hS2u hS2pos.le (by norm_num)
      _ ≤ 2.64 * T'.sigmaFlat i := by linarith
  · calc 2.1199 * T'.sigmaFlat i ≤ 2.12 * (0.9999995 * T'.sigmaFlat i) := by linarith
      _ ≤ T'.clock i t * T'.sigmaS2 i :=
        mul_le_mul hc1 hS2l (by positivity) (le_trans (by norm_num) hc1)

/-- The coordinates of `unitVec v` have squares summing to at most `1`. -/
theorem child_sweep_band_aux_unit_le (v : R2) : (unitVec v) 0 ^ 2 + (unitVec v) 1 ^ 2 ≤ 1 := by
  rw [← (child_sweep_band_aux_frame (unitVec v)).2.2.2.2]
  have : ‖unitVec v‖ ≤ 1 := by
    unfold unitVec
    rw [norm_smul, one_div, norm_inv, norm_norm]
    rcases eq_or_ne ‖v‖ 0 with h | h
    · rw [h]; simp
    · rw [inv_mul_cancel₀ h]
  nlinarith [norm_nonneg (unitVec v)]

/-- For a gradient that is the model gradient plus errors `Er` and `Ek`, the rate of the slope `z`
of a transported covector is the model shear part plus a remainder bounded as in
`child_sweep_band_aux_rest`. -/
theorem child_sweep_band_aux_abstract (Dc DM Er Ek : R2 →L[ℝ] R2) (ξ : R2)
    (z Z ψd S V0 V1 ErB EkB : ℝ)
    (hDc : Dc = DM + Er + Ek) (hhold : ((DM + Er) (e 0)) 1 = 0) (hz : ξ 1 / ξ 0 = z) (hξ0 : ξ 0 ≠ 0)
    (hm11 : (DM (e 1)) 1 = S) (hm01 : (DM (e 1)) 0 = -ψd - V1) (hm00 : (DM (e 0)) 0 = -S)
    (hm10 : (DM (e 0)) 1 = ψd + V0) (hEr : ‖Er‖ ≤ ErB) (hEk : ‖Ek‖ ≤ EkB) (hzZ : |z| ≤ Z)
    (hZ0 : 0 ≤ Z) :
    ∃ Rest : ℝ,
      ((-(ContinuousLinearMap.adjoint Dc ξ)) 1 * ξ 0 -
        ξ 1 * (-(ContinuousLinearMap.adjoint Dc ξ)) 0) / (ξ 0) ^ 2 =
        (V1 - V0 - 2 * z * S) + Rest ∧ |Rest| ≤ (2 + 2 * Z) * ErB + (1 + 2 * Z + Z ^ 2) * EkB := by
  have hentry : ∀ i j : Fin 2, (Dc (e j)) i = (DM (e j)) i + (Er (e j)) i + (Ek (e j)) i := by
    intro i j; rw [hDc]; simp only [add_apply, PiLp.add_apply]
  have hhold' : (DM (e 0)) 1 + (Er (e 0)) 1 = 0 := by cas
  have hb : (Dc (e 0)) 1 = (Ek (e 0)) 1 := by rw [hentry, hhold', zero_add]
  have hadj : ∀ i : Fin 2, (ContinuousLinearMap.adjoint Dc ξ) i = (Dc (e i)) 0 * ξ 0 +
      (Dc (e i)) 1 * ξ 1 := by
    intro i; rw [child_sweep_band_aux_adj, inner_coord]
  have hLHS : ((-(ContinuousLinearMap.adjoint Dc ξ)) 1 * ξ 0 -
      ξ 1 * (-(ContinuousLinearMap.adjoint Dc ξ)) 0) / (ξ 0) ^ 2 =
      -(Dc (e 1)) 0 - z * (Dc (e 1)) 1 + z * (Dc (e 0)) 0 + z ^ 2 * (Dc (e 0)) 1 := by
    rw [PiLp.neg_apply, PiLp.neg_apply, hadj 0, hadj 1, ← hz]
    exact child_sweep_band_aux_alg _ _ _ _ _ _ hξ0
  have hdec := child_sweep_band_aux_decomp ((Dc (e 0)) 0) ((Dc (e 0)) 1)
      ((Dc (e 1)) 0) ((Dc (e 1)) 1)
    ((DM (e 0)) 0) ((DM (e 1)) 0) ((DM (e 0)) 1) ((DM (e 1)) 1)
    ((Er (e 0)) 0) ((Er (e 1)) 0) ((Er (e 0)) 1) ((Er (e 1)) 1)
    ((Ek (e 0)) 0) ((Ek (e 1)) 0) ((Ek (e 0)) 1) ((Ek (e 1)) 1)
    ψd S V0 V1 z (hentry 0 0) (hentry 0 1) (hentry 1 1) hb hhold' hm11 hm01 hm00 hm10
  have hErb : ∀ i j : Fin 2, |(Er (e j)) i| ≤ ErB :=
    fun i j ↦ (abs_apply_e_le_opNorm Er i j).trans hEr
  have hEkb : ∀ i j : Fin 2, |(Ek (e j)) i| ≤ EkB :=
    fun i j ↦ (abs_apply_e_le_opNorm Ek i j).trans hEk
  have hRest := child_sweep_band_aux_rest ((Er (e 0)) 0) ((Er (e 1)) 0)
      ((Er (e 0)) 1) ((Er (e 1)) 1)
    ((Ek (e 0)) 0) ((Ek (e 1)) 0) ((Ek (e 0)) 1) ((Ek (e 1)) 1) z Z ErB EkB hzZ hZ0
    ⟨hErb 0 0, hErb 0 1, hErb 1 0, hErb 1 1⟩ ⟨hEkb 0 0, hEkb 0 1, hEkb 1 0, hEkb 1 1⟩
  exact ⟨_, by rw [hLHS, hdec], hRest⟩

/-- The temperature gradient, flat value, rate and entry time of the frozen background of layer `m`.
-/
theorem child_coeff_band_aux_bg {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (m : ℕ) (τ' t' : ℝ)
    (ht : t' ≤ τ') (hτ : T.tIn m ≤ τ') :
    (T.bg m τ').G t' = T.Glt m t' ∧ (T.bg m τ').Aflat = T.Aflat4 m ∧
    (T.bg m τ').sigma κ = Real.sqrt (κ * T.Aflat4 m) ∧ (T.bg m τ').tIn = T.tIn m := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp only [TowerData.Glt, Background.G, TowerData.bg, min_self, min_eq_left ht]
  · simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G,
        TowerData.bg, min_self,
      min_eq_left hτ]
  · simp only [Background.sigma, TowerData.Aflat4, TowerData.Glt, Background.Aflat,
        Background.G, TowerData.bg,
      min_self, min_eq_left hτ]

/-- The unit wave vector and the coefficients `a` and `b` of a recipe matching layer `m`, in terms
of the tower: `b = ξ_0` and `a = -⟨ξ^⊥, G⟩ / (‖ξ‖^2 Aflat4)`. -/
theorem child_coeff_band_aux_coef {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (m : ℕ)
    (hm : 1 ≤ m) (τ' t' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hR : T.IsKinOn m τ' R) (ht : t' ∈ Icc (T.tIn m) τ') :
    R.xiN t' = T.xiN m t' ∧ R.b t' = (T.xiN m t') 0 ∧
    R.a t' = -(inner ℝ (perp (T.xiN m t')) (T.Glt m t')) / (‖T.xiN m t'‖ ^ 2 * T.Aflat4 m) := by
  have hm0 : m ≠ 0 := by omega
  have hX : Analysis.Poly.eval (R.Xt t') = T.X m t' := by
    funext x; exact hR.X_eq t' ht x
  have hxiN : R.xiN t' = T.xiN m t' := by
    rw [TowerData.xiN, ite_eq_right hm0, RecipeKin.xiN, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  obtain ⟨hG, hA, -, -⟩ := child_coeff_band_aux_bg T m τ' t' ht.2 (ht.1.trans ht.2)
  refine ⟨hxiN, ?_, ?_⟩
  · rw [← hxiN]; rfl
  · change Layer.aCoef (T.bg m τ') R.Xt t' = _
    unfold Layer.aCoef
    rw [hG, hA]
    change -(inner ℝ (perp (R.xiN t')) (T.Glt m t')) / (‖R.xiN t'‖ ^ 2 * T.Aflat4 m) = _
    rw [hxiN]

/-- The numerical bracket of `child_coeff_band`: with `P`, `Q`, `ρ1` and `s` near `1`, the two
coefficient ratios lie in `[0.999, 1.015]` and `[0.992, 1.001]`. -/
theorem child_coeff_band_aux_arith (σk P Q ρ1 s : ℝ) (hσ : 0 < σk) (hP1 : 1 - 1.4e-5 ≤ P)
    (hP2 : P ≤ 1.00639)
    (hQ1 : 1 - 1.4e-5 ≤ Q) (hQ2 : Q ≤ 1.000015) (hρ1 : |ρ1| ≤ 5.4e-9) (hs1 : 1 - 4e-9 ≤ s)
    (hs2 : s ≤ 1 + 4e-9) :
    0.999 * σk ≤ σk * (P ^ 2 * (1 + ρ1) / (Q * s)) ∧
    σk * (P ^ 2 * (1 + ρ1) / (Q * s)) ≤ 1.015 * σk ∧
    0.992 * σk ≤ σk * (s * Q / P) ∧ σk * (s * Q / P) ≤ 1.001 * σk := by
  have hX1 : 0.999 ≤ P ^ 2 * (1 + ρ1) / (Q * s) := by cega
  have hX2 : P ^ 2 * (1 + ρ1) / (Q * s) ≤ 1.015 := by cega
  have hY1 : 0.992 ≤ s * Q / P := by cega
  have hY2 : s * Q / P ≤ 1.001 := by cega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Bounds on `log x` give `1 - L ≤ x` and `x (1 - U) ≤ 1`. -/
theorem child_coeff_band_aux_expb (x L U : ℝ) (hx : 0 < x) (hlo : -L ≤ Real.log x)
    (hhi : Real.log x ≤ U)
    (hU : U < 1) : 1 - L ≤ x ∧ x * (1 - U) ≤ 1 := by
  have h1 : Real.exp (Real.log x) = x := Real.exp_log hx
  constructor
  · have := Real.add_one_le_exp (-L)
    have h2 : Real.exp (-L) ≤ Real.exp (Real.log x) := Real.exp_le_exp.2 hlo
    linarith
  · have := Real.add_one_le_exp (-U)
    have h2 : Real.exp (Real.log x) ≤ Real.exp U := Real.exp_le_exp.2 hhi
    have h3 : Real.exp U * Real.exp (-U) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos U, Real.exp_pos (-U)]

/-- The algebraic identity that rewrites the coefficients of the child in terms of the parent's
gradient and the stretch ratios. -/
theorem child_coeff_band_aux_ident (κ A0 c y y0 ξ0 ξ1 Nn Af4 : ℝ) (hκ : 0 < κ)
    (hc : 0 < c)
    (hy : 0 < y) (hy0 : 0 < y0) (hξ0 : 0 < ξ0) (hAf4 : 0 < Af4) (hA0c : A0 = c * y0) :
    Real.sqrt (κ * Af4) * (Nn / ((ξ0 ^ 2 + ξ1 ^ 2) * Af4)) * (1 + (ξ1 / ξ0) ^ 2) =
      Real.sqrt (κ * A0) * ((y / y0) ^ 2 * (1 + (Nn - c * y * ξ0) / (c * y * ξ0)) /
        (ξ0 * y / y0 * Real.sqrt (Af4 / A0))) ∧
    Real.sqrt (κ * Af4) * ξ0 =
      Real.sqrt (κ * A0) * (Real.sqrt (Af4 / A0) * (ξ0 * y / y0) / (y / y0)) := by
  have hA0 : 0 < A0 := by aesop
  set s := Real.sqrt (Af4 / A0)
  have hs0 : 0 < s := Real.sqrt_pos.2 (div_pos hAf4 hA0)
  have hs2 : s ^ 2 = Af4 / A0 := Real.sq_sqrt (div_pos hAf4 hA0).le
  have hAf4' : Af4 = A0 * s ^ 2 := by rw [hs2]; field_simp
  have hsq : Real.sqrt (κ * Af4) = Real.sqrt (κ * A0) * s := by
    rw [hAf4', show κ * (A0 * s ^ 2) = (κ * A0) * s ^ 2 by ring, Real.sqrt_mul (mul_pos hκ hA0).le,
      Real.sqrt_sq hs0.le]
  constructor
  · rw [hsq, hAf4', hA0c]
    field_simp
    ring
  · rw [hsq]
    field_simp

/-- From the log bounds on the stretch ratios `P` and `Q` and the closeness of the gradient
readings, the ratios and the relative errors lie in the brackets used by
`child_coeff_band_aux_arith`. -/
theorem child_coeff_band_aux_sizes (A A0 ξ0 nrm Nn Af4 P Q : ℝ) (hA0 : 0 < A0)
    (hξ0 : 0 < ξ0) (hP : 0 < P)
    (hQ : 0 < Q) (hA1 : Real.exp (-(1e-6 : ℝ)) * A0 ≤ A) (hG1 : |Nn - A * ξ0| ≤ nrm * (3.8e-9 * A0))
    (hnrm : nrm ≤ 1.4143 * ξ0) (hG2 : |Af4 - A0| ≤ 3.8e-9 * A0)
    (hlo : -(1.4e-5 : ℝ) ≤ Real.log P) (hhi : Real.log P ≤ 0.00634) (hq : |Real.log Q| ≤ 1.4e-5) :
    1 - 1.4e-5 ≤ P ∧ P ≤ 1.00639 ∧ 1 - 1.4e-5 ≤ Q ∧ Q ≤ 1.000015 ∧
    |(Nn - A * ξ0) / (A * ξ0)| ≤ 5.4e-9 ∧
    1 - 4e-9 ≤ Real.sqrt (Af4 / A0) ∧ Real.sqrt (Af4 / A0) ≤ 1 + 4e-9 ∧ 0 < Af4 := by
  have hexp : Real.exp (-(1e-6 : ℝ)) ≥ 1 - 1e-6 := by
    have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
  have hA : 0 < A := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hA0) hA1
  have hAξ : 0 < A * ξ0 := mul_pos hA hξ0
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨hP1, hP2'⟩ := child_coeff_band_aux_expb P 1.4e-5 0.00634 hP hlo hhi (by norm_num)
  obtain ⟨hQ1, hQ2'⟩ := child_coeff_band_aux_expb Q 1.4e-5 1.4e-5 hQ hq1 hq2 (by norm_num)
  obtain ⟨g1, g2⟩ := abs_le.1 hG2
  have hAf4 : 0 < Af4 := by linarith
  refine ⟨hP1, by nlinarith, hQ1, by nlinarith, ?_, ?_, ?_, hAf4⟩
  · rw [abs_div, abs_of_pos hAξ, div_le_iff₀ hAξ]
    refine hG1.trans ?_
    have h0 := mul_le_mul_of_nonneg_right hexp hA0.le
    have h2 : nrm * (3.8e-9 * A0) ≤ (1.4143 * ξ0) * (3.8e-9 * (1.0000011 * A)) :=
      mul_le_mul hnrm (by nlinarith) (by positivity) (by positivity)
    nlinarith
  · have hq' : (1 - 4e-9) ^ 2 ≤ Af4 / A0 := by rw [le_div_iff₀ hA0]; norm_num; linarith
    calc (1 - 4e-9 : ℝ) = Real.sqrt ((1 - 4e-9) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Af4 / A0) := Real.sqrt_le_sqrt hq'
  · have hq' : Af4 / A0 ≤ (1 + 4e-9) ^ 2 := by rw [div_le_iff₀ hA0]; norm_num; linarith
    calc Real.sqrt (Af4 / A0) ≤ Real.sqrt ((1 + 4e-9) ^ 2) := Real.sqrt_le_sqrt hq'
      _ = 1 + 4e-9 := Real.sqrt_sq (by norm_num)

end WindowKit
end Tower
end BoussinesqBlowup

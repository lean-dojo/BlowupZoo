/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip

public import BoussinesqBlowup.Original.Evolution.Tower
public import BoussinesqBlowup.Original.Layer.Regularity.RawCongr
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The tower fields of a recorded history

A stage run records its tower `T'` layer by layer, and the abstract tower field reads back the same
layers. A path `h` whose coordinates are the stirrer angle, base vorticity, phase jets and
propagators of `T'` has the same backgrounds and layer fields as `T'` (`history_fields`, and
`history_fields_of_runSmooth`, which takes its smoothness hypothesis in a form that a run supplies).
Derivatives glue at a junction point (`glue_hasDerivAt`, `glue_hasDerivWithinAt_Icc`), a solution
`Y` of `Y' = A Y` with invertible values gives the propagator `Y t ∘ (Y s)⁻¹` of `A`
(`oneTime_propagator`), and the base vorticity driven by the stirrer angle `g` is `c ∫₀^s sin g`
(`Om0_of_ode`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer

variable (F : Frame) (κ : ℝ) (Pr : Profiles)

/-- A function equal to `g` left of `a` and to `h` right of `a`, where `g` and `h` meet at `a` with
the same one-sided derivative `d`, has derivative `d` at `a`. -/
theorem glue_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g h u : ℝ → F) (a : ℝ)
    (d : F) (hg : HasDerivWithinAt g d (Iic a) a) (hh : HasDerivWithinAt h d (Ici a) a)
    (hga : g a = h a)
    (hul : ∀ t ≤ a, u t = g t) (hur : ∀ t, a ≤ t → u t = h t) : HasDerivAt u d a := by
  have h1 : HasDerivWithinAt u d (Iic a) a :=
    hg.congr (fun t ht ↦ hul t ht) (hul a le_rfl)
  have h2 : HasDerivWithinAt u d (Ici a) a :=
    hh.congr (fun t ht ↦ hur t ht) (by rw [hul a le_rfl, hga])
  have h3 := h1.union h2
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3

/-- If `Y' = A Y` on `[a, b]` with `Y t` invertible, then `Y t ∘ (Y s)⁻¹` is the propagator of `A`,
and these propagators compose: `Φ(s, t) Φ(t, u) = Φ(s, u)`. -/
theorem oneTime_propagator (A Y : ℝ → (R2 →L[ℝ] R2)) (a b : ℝ)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y ((A t).comp (Y t)) (Icc a b) t)
    (hU : ∀ t ∈ Icc a b, IsUnit (Y t)) :
    IsLinPropagator A (Icc a b) (fun t s ↦ (Y t).comp (Ring.inverse (Y s))) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
      ((Y s).comp (Ring.inverse (Y t))).comp ((Y t).comp (Ring.inverse (Y u))) =
        (Y s).comp (Ring.inverse (Y u))) := by
  have hinv : ∀ t ∈ Icc a b, (Ring.inverse (Y t)).comp (Y t) = ContinuousLinearMap.id ℝ R2 := by
    intro t ht
    have := Ring.inverse_mul_cancel (Y t) (hU t ht)
    rwa [ContinuousLinearMap.mul_def] at this
  have hinv' : ∀ t ∈ Icc a b, (Y t).comp (Ring.inverse (Y t)) = ContinuousLinearMap.id ℝ R2 := by
    intro t ht
    have := Ring.mul_inverse_cancel (Y t) (hU t ht)
    rwa [ContinuousLinearMap.mul_def] at this
  refine ⟨⟨fun s hs ↦ hinv' s hs, fun s _ t ht ↦ ?_⟩, fun s _ t ht u _ ↦ ?_⟩
  · have h := (hY t ht).clm_comp (hasDerivWithinAt_const t (Icc a b) (Ring.inverse (Y s)))
    simpa [ContinuousLinearMap.comp_assoc] using h
  · rw [ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc (Ring.inverse (Y t)), hinv t ht,
      ContinuousLinearMap.id_comp]

/-- `(s, t) ↦ Y s ∘ (Y t)⁻¹` is continuous on `[a, b]²` when `Y` is continuous with invertible
values. -/
theorem oneTime_propagator_continuousOn (Y : ℝ → (R2 →L[ℝ] R2)) (a b : ℝ)
    (hYc : ContinuousOn Y (Icc a b))
    (hU : ∀ t ∈ Icc a b, IsUnit (Y t)) :
    ContinuousOn (fun z : ℝ × ℝ ↦ (Y z.1).comp (Ring.inverse (Y z.2))) (Icc a b ×ˢ Icc a b) := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ Y z.1) (Icc a b ×ˢ Icc a b) :=
    hYc.comp continuousOn_fst fun z hz ↦ hz.1
  have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ Ring.inverse (Y z.2)) (Icc a b ×ˢ Icc a b) :=
    inverse_continuousOn.comp (hYc.comp continuousOn_snd fun z hz ↦ hz.2) fun z hz ↦ hU z.2 hz.2
  exact h1.clm_comp h2

/-- If `q' = c sin g` on `[t₀, T₁]` and `q(t₀) = c ∫₀^t₀ sin g`, then `q(s) = c ∫₀^s sin g` on
`[t₀, T₁]`. This is the formula for the base vorticity driven by the stirrer angle `g`. -/
theorem Om0_of_ode (g q : ℝ → ℝ) (c t₀ T₁ : ℝ) (h0 : 0 ≤ t₀)
    (hg : ContinuousOn g (Icc 0 T₁)) (hq0 : q t₀ = c * ∫ τ in (0 : ℝ)..t₀, Real.sin (g τ))
    (hq : ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt q (c * Real.sin (g t)) (Icc t₀ T₁) t) :
    ∀ s ∈ Icc t₀ T₁, q s = c * ∫ τ in (0 : ℝ)..s, Real.sin (g τ) := by
  have hsg : ContinuousOn (fun τ ↦ Real.sin (g τ)) (Icc 0 T₁) :=
    Real.continuous_sin.comp_continuousOn hg
  set P : ℝ → ℝ := fun s ↦ c * ∫ τ in (0 : ℝ)..s, Real.sin (g τ) with hP
  have hPder : ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt P (c * Real.sin (g t)) (Icc t₀ T₁) t := by
    intro t ht
    have hint : ∀ u ∈ Icc 0 T₁, IntervalIntegrable (fun τ ↦ Real.sin (g τ)) volume 0 u := fun u hu ↦
      (hsg.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)).intervalIntegrable
    have ht0 : t ∈ Icc 0 T₁ := ⟨h0.trans ht.1, ht.2⟩
    have hcw : ContinuousWithinAt (fun τ ↦ Real.sin (g τ)) (Icc 0 T₁) t := hsg t ht0
    have hmeas : StronglyMeasurableAtFilter (fun τ ↦ Real.sin (g τ)) (𝓝[Icc 0 T₁] t) volume :=
      hsg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have : Fact (t ∈ Icc 0 T₁) := ⟨ht0⟩
    have h1 : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (g τ)) (Real.sin (g t))
        (Icc 0 T₁) t :=
      intervalIntegral.integral_hasDerivWithinAt_right (hint t ht0) hmeas hcw
    exact (h1.const_mul c).mono (Icc_subset_Icc_left h0)
  intro s hs
  have hqc : ContinuousOn q (Icc t₀ T₁) := fun t ht ↦ (hq t ht).continuousWithinAt
  have hPc : ContinuousOn P (Icc t₀ T₁) := fun t ht ↦ (hPder t ht).continuousWithinAt
  have key := constant_of_has_deriv_right_zero (f := fun t ↦ q t - P t) (a := t₀)
      (b := T₁) (hqc.sub hPc)
    (fun t ht ↦ by
      have h := (hq t (Ico_subset_Icc_self ht)).sub (hPder t (Ico_subset_Icc_self ht))
      rw [sub_self] at h
      exact h.mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    s hs
  have hPt₀ : q t₀ - P t₀ = 0 := by rw [hq0]; simp [hP]
  simp only [hPt₀, sub_eq_zero] at key
  exact key

/-- A kinematic recipe for layer `m` of `T'` can be moved to any parameters `p` equal to `T'.P m`,
keeping its phase, Jacobian, propagator and the layer it builds. -/
private theorem kinWitness_transport {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (m : ℕ)
    (τ : ℝ) (p : LayerParams) (hp : T'.P m = p) (Nn : ℝ) (R : RecipeKin κ (T'.P m).M (T'.bg m τ))
    (hK : T'.IsKinOn m τ R)
    (hre : ∀ t' ∈ Icc (T'.tIn m) τ, ∀ x, T'.θL m t' x = Layer.thetaLayer Pr (T'.P m) R Nn t' x ∧
      T'.omL m t' x = Layer.omegaLayer Pr (T'.P m) R Nn t' x ∧
      T'.uL m t' x = Layer.uLayer Pr (T'.P m) R Nn t' x) :
    ∃ R₁ : RecipeKin κ p.M (T'.bg m τ), (∀ t' ∈ Icc (T'.tIn m) τ, ∀ x, R₁.X t' x = T'.X m t' x) ∧
      (∀ s ∈ Icc (T'.tIn m) τ, ∀ t' ∈ Icc (T'.tIn m) τ, R₁.Phi t' s = T'.Phi m t' s) ∧
      (∀ s ∈ Icc (T'.tIn m) τ, ∀ t' ∈ Icc (T'.tIn m) τ, R₁.Rhat t' s = T'.Rhat m t' s) ∧
      ∀ t' ∈ Icc (T'.tIn m) τ, ∀ x, T'.θL m t' x = Layer.thetaLayer Pr p R₁ Nn t' x ∧
        T'.omL m t' x = Layer.omegaLayer Pr p R₁ Nn t' x ∧
        T'.uL m t' x = Layer.uLayer Pr p R₁ Nn t' x := by
  subst hp
  exact ⟨R, hK.X_eq, hK.Phi_eq, hK.Rhat_eq, hre⟩

/-- Layer `0` of the tower field on `Z` is the base layer of `T'` at every time `s ≥ 0` where `Z`
has the stirrer angle and base vorticity of `T'`. -/
theorem baseLF_eq_base (T' : Tower.TowerData κ Pr) (Z : ℝ → E F) (hB' : T'.BaseOK)
    (hbase : F.base = T'.base) (s : ℝ) (hs : 0 ≤ s) (hψ : (Z s).1 = T'.ψ s)
    (hOm0 : (Z s).2.1 = T'.Om0 s) :
    (fieldOf F κ Pr Z 0).th s = T'.θL 0 s ∧ (fieldOf F κ Pr Z 0).om s = T'.omL 0 s ∧
      (fieldOf F κ Pr Z 0).u s = T'.uL 0 s := by
  have h0 := (fieldOf_succ F κ Pr Z 0 (Nat.succ_pos _)).2.1
  rw [h0]
  have hxi : T'.xi 0 s = F.base.N0 • frameE2 (T'.ψ s) := by
    simp only [Tower.TowerData.xi, Tower.TowerData.N, Tower.TowerData.xiN, ite_true, hbase]
  have hbp : T'.basePsi s = fun x ↦
      -(T'.Om0 s / F.base.N0 ^ 2) * Real.cos (inner ℝ (F.base.N0 • frameE2 (T'.ψ s)) x) *
      Pr.χ0 (Tower.rot (-(T'.ψ s)) x) := by
    funext x; rw [Tower.TowerData.basePsi, hxi, hbase]
  have hu : T'.uL 0 s = fun x ↦ perpGrad (T'.basePsi s) x := funext fun x ↦ hB'.u0 s hs x
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · rw [hB'.theta0 s hs x, hxi, ← hbase]
    simp only [baseLF, ψOf, hψ]
  · rw [hB'.om0 s hs x, hu, hbp]
    simp only [baseLF, ψOf, Om0Of, hψ, hOm0]
  · rw [hB'.u0 s hs x, hbp]
    simp only [baseLF, ψOf, Om0Of, hψ, hOm0]

/-- The raw layer does not see a stirring flow added to the background. Suppose `B'` has the start,
frame, initial phase and temperature of `B0`, and its velocity and vorticity are those of `B0` plus
`a(s) ∇^⊥H` and `a(s) ΔH` on `[tIn, t₀]`. If the kinematic data agree, then the raw layer over `B0`
is the layer of the recipe `R₁` over `B'` there. -/
theorem raw_chain_congr (p : LayerParams) (N t₀ : ℝ) (B0 B' : Background) (D : KinData p.M)
    (R₁ : RecipeKin κ p.M B') (a : ℝ → ℝ) (htIn : B0.tIn = B'.tIn) (hfr : B0.frame = B'.frame)
    (hXin : B0.Xin = B'.Xin) (hle : B0.tIn ≤ t₀) (hTh : ∀ s ∈ Icc B0.tIn t₀, B0.Th s = B'.Th s)
    (hU : ∀ s ∈ Icc B0.tIn t₀, (fun x ↦ B0.U s x + a s • perpGrad Pr.H x) = B'.U s)
    (hOm : ∀ s ∈ Icc B0.tIn t₀, (fun x ↦ B0.Om s x + a s * lap Pr.H x) = B'.Om s)
    (hsm : ∀ s ∈ Icc B0.tIn t₀, ContDiff ℝ ∞ (B0.U s) ∧ ContDiff ℝ ∞ (B0.Om s))
    (hD : KinAgree B0.tIn D R₁.kd t₀) :
    ∀ s ∈ Icc B0.tIn t₀, (Raw.thetaLayer Pr p B0 κ D N s = fun x ↦ Layer.thetaLayer Pr p R₁ N s x) ∧
      (Raw.omegaLayer Pr p B0 κ D N s = fun x ↦ Layer.omegaLayer Pr p R₁ N s x) ∧
      Raw.uLayer Pr p B0 κ D N s = Layer.uLayer Pr p R₁ N s := by
  set cl : ℝ → ℝ := fun s ↦ max B0.tIn (min s t₀) with hcl
  have hcl_mem : ∀ s, cl s ∈ Icc B0.tIn t₀ := fun s ↦
    ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩
  have hcl_id : ∀ s ∈ Icc B0.tIn t₀, cl s = s := fun s hs ↦ by
    simp only [hcl, min_eq_left hs.2, max_eq_right hs.1]
  let Bc : Background := ⟨B0.tIn, B0.τ, B0.ψ, fun s ↦ B0.U (cl s), fun s ↦
      B0.Th (cl s), fun s ↦ B0.Om (cl s),
    B0.frame, B0.Xin, B0.hXin⟩
  let Bs : Background := ⟨B0.tIn, B0.τ, B0.ψ, fun s x ↦ B0.U (cl s) x + a s • perpGrad Pr.H x,
    fun s ↦ B0.Th (cl s), fun s x ↦ B0.Om (cl s) x + a s * lap Pr.H x, B0.frame, B0.Xin, B0.hXin⟩
  have h1 := raw_fields_congr Pr p κ N B0 Bc D D t₀ ⟨rfl, rfl, rfl, fun s hs ↦ by
    change B0.Th s = B0.Th (cl s) ∧ B0.U s = B0.U (cl s) ∧ B0.Om s = B0.Om (cl s)
    rw [hcl_id s hs]; exact ⟨rfl, rfl, rfl⟩⟩ ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩ hle
  have h2 :=
    (steering_invisible Pr p κ N Bc Bs D a rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun s ↦ hsm (cl s) (hcl_mem s))).2
  have h3 := raw_fields_congr Pr p κ N Bs B' D R₁.kd t₀ ⟨htIn, hfr, hXin, fun s hs ↦ by
    refine ⟨?_, ?_, ?_⟩
    · change B0.Th (cl s) = B'.Th s; rw [hcl_id s hs]; exact hTh s hs
    · change (fun x ↦ B0.U (cl s) x + a s • perpGrad Pr.H x) =
          B'.U s; rw [hcl_id s hs]; exact hU s hs
    · change (fun x ↦ B0.Om (cl s) x + a s * lap Pr.H x) =
          B'.Om s; rw [hcl_id s hs]; exact hOm s hs⟩ hD hle
  intro s hs
  obtain ⟨a1, -, -, a4, a5⟩ := h1 s hs
  obtain ⟨b1, -, -, b4, b5⟩ := h2 s
  obtain ⟨c1, -, -, c4, c5⟩ := h3 s hs
  refine ⟨?_, ?_, ?_⟩
  · rw [a1, b1, c1]; funext x; exact (thetaLayer_kd Pr p R₁ N s x).symm
  · rw [a4, b4, c4]; funext x; exact (omegaLayer_kd Pr p R₁ N s x).symm
  · rw [a5, b5, c5]; exact (uLayer_kd Pr p R₁ N s).symm

/-- Up to layer `L`, the backgrounds and fields that the frame builds from the path `h` are those
of the recorded tower `T'`, provided each background is smooth once the layers below it agree. -/
theorem history_fields_upTo (T' : Tower.TowerData κ Pr) (t₀ : ℝ) (h : ℝ → E F) (L : ℕ)
    (hL : L ≤ F.k + 1) (hB' : T'.BaseOK)
    (hbase : F.base = T'.base) (hP : ∀ m, 1 ≤ m → m ≤ F.k → F.P m = T'.P m)
    (htIn : ∀ m, 1 ≤ m → m ≤ L → F.tIn m = T'.tIn m)
    (hfr : ∀ m, 1 ≤ m → m ≤ L → F.frame m = T'.frameAt m)
    (ht0 : 0 ≤ F.tIn 1) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hle : ∀ m, m ≤ L → F.tIn m ≤ t₀)
    (hψ : ∀ s ∈ Icc 0 t₀, (h s).1 = T'.ψ s) (hOm0 : ∀ s ∈ Icc 0 t₀, (h s).2.1 = T'.Om0 s)
    (hXt : ∀ (i : Fin (F.k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₀,
      ((h s).2.2 i).1 = Analysis.jet (F.P (i.val + 1)).M
        (T'.X (i.val + 1) (max s (F.tIn (i.val + 1)))))
    (hY : ∀ (i : Fin (F.k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₀,
      ((h s).2.2 i).2.1 = T'.Phi (i.val + 1) (max s (F.tIn (i.val + 1))) (F.tIn (i.val + 1)))
    (hYR : ∀ (i : Fin (F.k + 1)), i.val + 1 ≤ L → ∀ s ∈ Icc 0 t₀,
      ((h s).2.2 i).2.2 = T'.Rhat (i.val + 1) (max s (F.tIn (i.val + 1))) (F.tIn (i.val + 1)))
    (hkin : ∀ m, 1 ≤ m → m ≤ L → m ≤ F.k → ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₀),
      T'.IsKinOn m t₀ R ∧
      ∀ t' ∈ Icc (T'.tIn m) t₀, ∀ x,
        T'.θL m t' x = Layer.thetaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.omL m t' x = Layer.omegaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.uL m t' x = Layer.uLayer Pr (T'.P m) R (T'.N (m - 1)) t' x)
    (hcocy : ∀ m, 1 ≤ m → m ≤ L → m ≤ F.k → ∀ s ∈ Icc (T'.tIn m) t₀, ∀ t' ∈ Icc (T'.tIn m) t₀,
      IsUnit (T'.Phi m s (T'.tIn m)) ∧
      T'.Phi m t' s = (T'.Phi m t' (T'.tIn m)).comp (Ring.inverse (T'.Phi m s (T'.tIn m))) ∧
      IsUnit (T'.Rhat m s (T'.tIn m)) ∧
      T'.Rhat m t' s = (T'.Rhat m t' (T'.tIn m)).comp (Ring.inverse (T'.Rhat m s (T'.tIn m))))
    (hsm : ∀ (i : Fin (F.k + 1)), i.val + 1 ≤ L →
      (∀ j, j < i.val + 1 → ∀ s ∈ Icc (F.tIn (i.val + 1)) t₀,
        (fieldOf F κ Pr h j).th s = T'.θL j s ∧ (fieldOf F κ Pr h j).om s = T'.omL j s ∧
        (fieldOf F κ Pr h j).u s = T'.uL j s) → ∀ t ∈ Icc (F.tIn (i.val + 1)) t₀,
      (∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr h (i.val + 1)).U t x q)) ∧
        ContDiff ℝ ∞ ((bg0 F κ Pr h (i.val + 1)).Om t)) :
    ∀ n, n + 1 ≤ L →
      (∀ s ∈ Icc (F.tIn (n + 1)) t₀,
        (bg0 F κ Pr h (n + 1)).Th s = T'.Thlt (n + 1) s ∧
        (fun x ↦ (bg0 F κ Pr h (n + 1)).U s x + deriv T'.ψ s • perpGrad Pr.H x) = T'.Ult (n + 1) s ∧
        (fun x ↦ (bg0 F κ Pr h (n + 1)).Om s x + deriv T'.ψ s * lap Pr.H x) = T'.Omlt (n + 1) s) ∧
      (n + 1 ≤ F.k → ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
        (fieldOf F κ Pr h (n + 1)).th s = T'.θL (n + 1) s ∧ (fieldOf F κ Pr h (n + 1)).om s =
          T'.omL (n + 1) s ∧
        (fieldOf F κ Pr h (n + 1)).u s = T'.uL (n + 1) s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hn' : n < F.k + 1 := by omega
  have hfields : ∀ i, i < n + 1 → ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
      (fieldOf F κ Pr h i).th s = T'.θL i s ∧ (fieldOf F κ Pr h i).om s = T'.omL i s ∧
      (fieldOf F κ Pr h i).u s = T'.uL i s := by
    intro i hi s hs
    have hs0 : 0 ≤ s := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs.1)
    rcases i with _ | j
    · exact baseLF_eq_base F κ Pr T' h hB' hbase s
        hs0 (hψ s ⟨hs0, hs.2⟩) (hOm0 s ⟨hs0, hs.2⟩)
    · exact (ih j (by omega) (by omega)).2 (by omega) s
          ⟨(hmono (j + 1) (n + 1) (by omega)).trans hs.1, hs.2⟩
  obtain ⟨hf1, -, hTh, hU, hOm⟩ := fieldOf_succ F κ Pr h n hn'
  have hbg : ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
      (bg0 F κ Pr h (n + 1)).Th s = T'.Thlt (n + 1) s ∧
      (fun x ↦ (bg0 F κ Pr h (n + 1)).U s x + deriv T'.ψ s • perpGrad Pr.H x) = T'.Ult (n + 1) s ∧
      (fun x ↦ (bg0 F κ Pr h (n + 1)).Om s x + deriv T'.ψ s * lap Pr.H x) = T'.Omlt (n + 1) s := by
    intro s hs
    refine ⟨?_, ?_, ?_⟩
    · funext x; rw [hTh s x]
      change _ = ∑ i ∈ Finset.range (n + 1), T'.θL i s x
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(hfields i (Finset.mem_range.1 hi) s hs).1]
    · funext x; rw [hU s x]
      change _ = T'.uSt s x + ∑ i ∈ Finset.range (n + 1), T'.uL i s x
      rw [add_comm]; unfold Tower.TowerData.uSt
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ by
        rw [(hfields i (Finset.mem_range.1 hi) s hs).2.2])
    · funext x; rw [hOm s x]
      change _ = T'.omSt s x + ∑ i ∈ Finset.range (n + 1), T'.omL i s x
      rw [add_comm]; unfold Tower.TowerData.omSt
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ by
        rw [(hfields i (Finset.mem_range.1 hi) s hs).2.1])
  refine ⟨hbg, fun hnk s hs ↦ ?_⟩
  obtain ⟨R, hK, hre⟩ := hkin (n + 1) (by omega) hn hnk
  have hp : T'.P (n + 1) = F.P (n + 1) := (hP (n + 1) (by omega) hnk).symm
  obtain ⟨R₁, hX1, hPhi1, hRhat1, hre1⟩ :=
    kinWitness_transport T' (n + 1) t₀ (F.P (n + 1)) hp (T'.N (n + 1 - 1)) R hK hre
  have htn : F.tIn (n + 1) = T'.tIn (n + 1) := htIn (n + 1) (by omega) hn
  have hsI : s ∈ Icc (T'.tIn (n + 1)) t₀ := ⟨htn ▸ hs.1, hs.2⟩
  have hN : F.Nof n = T'.N (n + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    unfold Frame.Nof Tower.TowerData.N
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, ite_eq_left h0, hbase]
    · rw [ite_eq_right h0, ite_eq_right h0, hP n (by omega) (by omega)]
  have hD : KinAgree (bg0 F κ Pr h (n + 1)).tIn (kinOf F h ⟨n, hn'⟩) R₁.kd t₀ := by
    refine ⟨fun s' hs' ↦ ?_, fun s' hs' s'' hs'' ↦ ⟨?_, ?_⟩⟩
    · have hs'I : s' ∈ Icc (T'.tIn (n + 1)) t₀ := ⟨htn ▸ hs'.1, hs'.2⟩
      have hs'0 : 0 ≤ s' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs'.1)
      have hXfun : T'.X (n + 1) s' = Analysis.Poly.eval (R₁.Xt s') := by
        funext x; rw [← hX1 s' hs'I x]; rfl
      change XtOf F h ⟨n, hn'⟩ s' = R₁.Xt s'
      unfold XtOf
      rw [hXt ⟨n, hn'⟩ hn s' ⟨hs'0, hs'.2⟩]
      change Analysis.jet (F.P (n + 1)).M (T'.X (n + 1) (max s' (F.tIn (n + 1)))) = R₁.Xt s'
      rw [max_eq_left (show F.tIn (n + 1) ≤ s' from hs'.1), hXfun, Analysis.D3_1_jet_eval]
    · have hs'I : s' ∈ Icc (T'.tIn (n + 1)) t₀ := ⟨htn ▸ hs'.1, hs'.2⟩
      have hs'0 : 0 ≤ s' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs'.1)
      have hs''I : s'' ∈ Icc (T'.tIn (n + 1)) t₀ := ⟨htn ▸ hs''.1, hs''.2⟩
      have hs''0 : 0 ≤ s'' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs''.1)
      change (YOf F h ⟨n, hn'⟩ s').comp (Ring.inverse (YOf F h ⟨n, hn'⟩ s'')) = R₁.Phi s' s''
      unfold YOf
      rw [hY ⟨n, hn'⟩ hn s' ⟨hs'0, hs'.2⟩, hY ⟨n, hn'⟩ hn s'' ⟨hs''0, hs''.2⟩]
      change (T'.Phi (n + 1) (max s' (F.tIn (n + 1))) (F.tIn (n + 1))).comp
          (Ring.inverse (T'.Phi (n + 1) (max s'' (F.tIn (n + 1))) (F.tIn (n + 1)))) = R₁.Phi s' s''
      rw [max_eq_left (show F.tIn (n + 1) ≤ s' from hs'.1),
          max_eq_left (show F.tIn (n + 1) ≤ s'' from hs''.1), hPhi1 s'' hs''I s' hs'I, htn]
      exact ((hcocy (n + 1) (by omega) hn hnk s'' hs''I s' hs'I).2.1).symm
    · have hs'I : s' ∈ Icc (T'.tIn (n + 1)) t₀ := ⟨htn ▸ hs'.1, hs'.2⟩
      have hs'0 : 0 ≤ s' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs'.1)
      have hs''I : s'' ∈ Icc (T'.tIn (n + 1)) t₀ := ⟨htn ▸ hs''.1, hs''.2⟩
      have hs''0 : 0 ≤ s'' := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs''.1)
      change (YROf F h ⟨n, hn'⟩ s').comp (Ring.inverse (YROf F h ⟨n, hn'⟩ s'')) = R₁.Rhat s' s''
      unfold YROf
      rw [hYR ⟨n, hn'⟩ hn s' ⟨hs'0, hs'.2⟩, hYR ⟨n, hn'⟩ hn s'' ⟨hs''0, hs''.2⟩]
      change (T'.Rhat (n + 1) (max s' (F.tIn (n + 1))) (F.tIn (n + 1))).comp
          (Ring.inverse (T'.Rhat (n + 1) (max s'' (F.tIn (n + 1))) (F.tIn (n + 1)))) =
            R₁.Rhat s' s''
      rw [max_eq_left (show F.tIn (n + 1) ≤ s' from hs'.1),
          max_eq_left (show F.tIn (n + 1) ≤ s'' from hs''.1), hRhat1 s'' hs''I s' hs'I, htn]
      exact ((hcocy (n + 1) (by omega) hn hnk s'' hs''I s' hs'I).2.2.2).symm
  have hchain := raw_chain_congr κ Pr (F.P (n + 1)) (T'.N (n + 1 - 1)) t₀ (bg0 F κ Pr h (n + 1))
    (T'.bg (n + 1) t₀) (kinOf F h ⟨n, hn'⟩) R₁ (deriv T'.ψ) htn (hfr (n + 1) (by omega) hn) rfl
      (hle (n + 1) hn)
    (fun s' hs' ↦ by
      rw [(hbg s' hs').1]; change _ = T'.Thlt (n + 1) (min s' t₀); rw [min_eq_left hs'.2])
    (fun s' hs' ↦ by
      rw [(hbg s' hs').2.1]; change _ = T'.Ult (n + 1) (min s' t₀); rw [min_eq_left hs'.2])
    (fun s' hs' ↦ by
      rw [(hbg s' hs').2.2]; change _ = T'.Omlt (n + 1) (min s' t₀); rw [min_eq_left hs'.2])
    (fun s' hs' ↦ ⟨contDiff_euclidean.2 (hsm ⟨n, hn'⟩ hn hfields s' hs').1,
          (hsm ⟨n, hn'⟩ hn hfields s' hs').2⟩) hD
  obtain ⟨c1, c2, c3⟩ := hchain s hs
  rw [hf1]
  refine ⟨?_, ?_, ?_⟩
  · change Raw.thetaLayer Pr (F.P (n + 1)) (bg0 F κ Pr h (n + 1)) κ (kinOf F h ⟨n, hn'⟩)
        (F.Nof n) s = _
    rw [hN, c1]; funext x; exact ((hre1 s hsI x).1).symm
  · change Raw.omegaLayer Pr (F.P (n + 1)) (bg0 F κ Pr h (n + 1)) κ (kinOf F h ⟨n, hn'⟩)
        (F.Nof n) s = _
    rw [hN, c2]; funext x; exact ((hre1 s hsI x).2.1).symm
  · change Raw.uLayer Pr (F.P (n + 1)) (bg0 F κ Pr h (n + 1)) κ (kinOf F h ⟨n, hn'⟩) (F.Nof n) s = _
    rw [hN, c3]; funext x; exact ((hre1 s hsI x).2.2).symm

/-- The tower field reads back a recorded tower. Let the path `h` carry the stirrer angle, base
vorticity, phase jets and propagators of `T'` up to `t₀`, with layers given by kinematic recipes,
cocycle propagators and smooth backgrounds. Then each background of the frame, plus the stirring
flow `ψ' ∇^⊥H` in velocity and `ψ' ΔH` in vorticity, is the background of `T'`, and each layer field
equals the layer of `T'`. -/
theorem history_fields (T' : Tower.TowerData κ Pr) (t₀ : ℝ) (h : ℝ → E F) (hB' : T'.BaseOK)
    (hbase : F.base = T'.base) (hP : ∀ m, 1 ≤ m → m ≤ F.k → F.P m = T'.P m)
    (htIn : ∀ m, 1 ≤ m → m ≤ F.k + 1 → F.tIn m = T'.tIn m)
    (hfr : ∀ m, 1 ≤ m → m ≤ F.k + 1 → F.frame m = T'.frameAt m)
    (ht0 : 0 ≤ F.tIn 1) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hle : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t₀)
    (hψ : ∀ s ∈ Icc 0 t₀, (h s).1 = T'.ψ s) (hOm0 : ∀ s ∈ Icc 0 t₀, (h s).2.1 = T'.Om0 s)
    (hXt : ∀ (i : Fin (F.k + 1)), ∀ s ∈ Icc 0 t₀,
      ((h s).2.2 i).1 = Analysis.jet (F.P (i.val + 1)).M
        (T'.X (i.val + 1) (max s (F.tIn (i.val + 1)))))
    (hY : ∀ (i : Fin (F.k + 1)), ∀ s ∈ Icc 0 t₀,
      ((h s).2.2 i).2.1 = T'.Phi (i.val + 1) (max s (F.tIn (i.val + 1))) (F.tIn (i.val + 1)))
    (hYR : ∀ (i : Fin (F.k + 1)), ∀ s ∈ Icc 0 t₀,
      ((h s).2.2 i).2.2 = T'.Rhat (i.val + 1) (max s (F.tIn (i.val + 1))) (F.tIn (i.val + 1)))
    (hkin : ∀ m, 1 ≤ m → m ≤ F.k → ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₀), T'.IsKinOn m t₀ R ∧
      ∀ t' ∈ Icc (T'.tIn m) t₀, ∀ x,
        T'.θL m t' x = Layer.thetaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.omL m t' x = Layer.omegaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.uL m t' x = Layer.uLayer Pr (T'.P m) R (T'.N (m - 1)) t' x)
    (hcocy : ∀ m, 1 ≤ m → m ≤ F.k → ∀ s ∈ Icc (T'.tIn m) t₀, ∀ t' ∈ Icc (T'.tIn m) t₀,
      IsUnit (T'.Phi m s (T'.tIn m)) ∧
      T'.Phi m t' s = (T'.Phi m t' (T'.tIn m)).comp (Ring.inverse (T'.Phi m s (T'.tIn m))) ∧
      IsUnit (T'.Rhat m s (T'.tIn m)) ∧
      T'.Rhat m t' s = (T'.Rhat m t' (T'.tIn m)).comp (Ring.inverse (T'.Rhat m s (T'.tIn m))))
    (hsm : ∀ (i : Fin (F.k + 1)), ∀ t ∈ Icc (F.tIn (i.val + 1)) t₀,
      (∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦ (bg0 F κ Pr h (i.val + 1)).U t x q)) ∧
        ContDiff ℝ ∞ ((bg0 F κ Pr h (i.val + 1)).Om t)) :
    ∀ n, n + 1 ≤ F.k + 1 →
      (∀ s ∈ Icc (F.tIn (n + 1)) t₀,
        (bg0 F κ Pr h (n + 1)).Th s = T'.Thlt (n + 1) s ∧
        (fun x ↦ (bg0 F κ Pr h (n + 1)).U s x + deriv T'.ψ s • perpGrad Pr.H x) = T'.Ult (n + 1) s ∧
        (fun x ↦ (bg0 F κ Pr h (n + 1)).Om s x + deriv T'.ψ s * lap Pr.H x) = T'.Omlt (n + 1) s) ∧
      (n + 1 ≤ F.k → ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
        (fieldOf F κ Pr h (n + 1)).th s = T'.θL (n + 1) s ∧ (fieldOf F κ Pr h (n + 1)).om s =
          T'.omL (n + 1) s ∧
        (fieldOf F κ Pr h (n + 1)).u s = T'.uL (n + 1) s) := by
  exact history_fields_upTo F κ Pr T' t₀ h (F.k + 1) le_rfl hB' hbase hP htIn hfr ht0
      hmono hle hψ hOm0
    (fun i _ ↦ hXt i) (fun i _ ↦ hY i) (fun i _ ↦ hYR i) (fun m h1 _ h2 ↦ hkin m h1 h2)
    (fun m h1 _ h2 ↦ hcocy m h1 h2)
    fun i _ _ ↦ hsm i

/-- `history_fields` with the smoothness hypothesis on the recorded layers of `T'` instead of on the
backgrounds of the frame. -/
theorem history_fields_of_runSmooth (T' : Tower.TowerData κ Pr) (t₀ : ℝ) (h : ℝ → E F)
    (hB' : T'.BaseOK)
    (hbase : F.base = T'.base) (hP : ∀ m, 1 ≤ m → m ≤ F.k → F.P m = T'.P m)
    (htIn : ∀ m, 1 ≤ m → m ≤ F.k + 1 → F.tIn m = T'.tIn m)
    (hfr : ∀ m, 1 ≤ m → m ≤ F.k + 1 → F.frame m = T'.frameAt m)
    (ht0 : 0 ≤ F.tIn 1) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hle : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t₀)
    (hψ : ∀ s ∈ Icc 0 t₀, (h s).1 = T'.ψ s) (hOm0 : ∀ s ∈ Icc 0 t₀, (h s).2.1 = T'.Om0 s)
    (hXt : ∀ (i : Fin (F.k + 1)), ∀ s ∈ Icc 0 t₀,
      ((h s).2.2 i).1 = Analysis.jet (F.P (i.val + 1)).M
        (T'.X (i.val + 1) (max s (F.tIn (i.val + 1)))))
    (hY : ∀ (i : Fin (F.k + 1)), ∀ s ∈ Icc 0 t₀,
      ((h s).2.2 i).2.1 = T'.Phi (i.val + 1) (max s (F.tIn (i.val + 1))) (F.tIn (i.val + 1)))
    (hYR : ∀ (i : Fin (F.k + 1)), ∀ s ∈ Icc 0 t₀,
      ((h s).2.2 i).2.2 = T'.Rhat (i.val + 1) (max s (F.tIn (i.val + 1))) (F.tIn (i.val + 1)))
    (hkin : ∀ m, 1 ≤ m → m ≤ F.k → ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₀), T'.IsKinOn m t₀ R ∧
      ∀ t' ∈ Icc (T'.tIn m) t₀, ∀ x,
        T'.θL m t' x = Layer.thetaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.omL m t' x = Layer.omegaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.uL m t' x = Layer.uLayer Pr (T'.P m) R (T'.N (m - 1)) t' x)
    (hcocy : ∀ m, 1 ≤ m → m ≤ F.k → ∀ s ∈ Icc (T'.tIn m) t₀, ∀ t' ∈ Icc (T'.tIn m) t₀,
      IsUnit (T'.Phi m s (T'.tIn m)) ∧
      T'.Phi m t' s = (T'.Phi m t' (T'.tIn m)).comp (Ring.inverse (T'.Phi m s (T'.tIn m))) ∧
      IsUnit (T'.Rhat m s (T'.tIn m)) ∧
      T'.Rhat m t' s = (T'.Rhat m t' (T'.tIn m)).comp (Ring.inverse (T'.Rhat m s (T'.tIn m))))
    (hsmRun : ∀ i, i ≤ F.k → ∀ s ∈ Icc (F.tIn i) t₀, 0 ≤ s → ContDiff ℝ ∞ (T'.uL i s) ∧
      ContDiff ℝ ∞ (T'.omL i s)) :
    ∀ n, n + 1 ≤ F.k + 1 →
      (∀ s ∈ Icc (F.tIn (n + 1)) t₀,
        (bg0 F κ Pr h (n + 1)).Th s = T'.Thlt (n + 1) s ∧
        (fun x ↦ (bg0 F κ Pr h (n + 1)).U s x + deriv T'.ψ s • perpGrad Pr.H x) = T'.Ult (n + 1) s ∧
        (fun x ↦ (bg0 F κ Pr h (n + 1)).Om s x + deriv T'.ψ s * lap Pr.H x) = T'.Omlt (n + 1) s) ∧
      (n + 1 ≤ F.k → ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
        (fieldOf F κ Pr h (n + 1)).th s = T'.θL (n + 1) s ∧ (fieldOf F κ Pr h (n + 1)).om s =
          T'.omL (n + 1) s ∧
        (fieldOf F κ Pr h (n + 1)).u s = T'.uL (n + 1) s) := by
  exact history_fields_upTo F κ Pr T' t₀ h (F.k + 1) le_rfl hB' hbase hP htIn hfr ht0
      hmono hle hψ hOm0
    (fun i _ ↦ hXt i) (fun i _ ↦ hY i) (fun i _ ↦ hYR i) (fun m h1 _ h2 ↦ hkin m h1 h2)
    (fun m h1 _ h2 ↦ hcocy m h1 h2)
    fun i _ hfields s' hs' ↦ by
      have hi := i.isLt
      obtain ⟨-, -, -, hU, hOm⟩ := fieldOf_succ F κ Pr h i.val hi
      have hs'0 : 0 ≤ s' := ht0.trans ((hmono 1 (i.val + 1) (by omega)).trans hs'.1)
      have hsub : ∀ j ∈ Finset.range (i.val + 1), s' ∈ Icc (F.tIn j) t₀ := fun j hj ↦
        ⟨(hmono j (i.val + 1) (by have := Finset.mem_range.1 hj; omega)).trans hs'.1, hs'.2⟩
      refine ⟨contDiff_euclidean.1 ?_, ?_⟩
      · have : (bg0 F κ Pr h (i.val + 1)).U s' = fun x ↦ ∑ j ∈ Finset.range (i.val + 1),
            T'.uL j s' x := by
          funext x; rw [hU s' x]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [(hfields j (Finset.mem_range.1 hj) s' hs').2.2]
        rw [this]
        exact ContDiff.sum fun j hj ↦
            (hsmRun j (by have := Finset.mem_range.1 hj; omega) s' (hsub j hj) hs'0).1
      · have : (bg0 F κ Pr h (i.val + 1)).Om s' = fun x ↦ ∑ j ∈ Finset.range (i.val + 1),
            T'.omL j s' x := by
          funext x; rw [hOm s' x]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [(hfields j (Finset.mem_range.1 hj) s' hs').2.1]
        rw [this]
        exact ContDiff.sum fun j hj ↦
            (hsmRun j (by have := Finset.mem_range.1 hj; omega) s' (hsub j hj) hs'0).2

/-- Gluing derivatives on `[a, c]` and `[c, b]`. If `g` and `h` meet at `c` with equal derivatives
there and `u` is `g` up to `c` and `h` after it, then `u` has derivative `g'` or `h'` within
`[a, b]` on the matching side. -/
theorem glue_hasDerivWithinAt_Icc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g h u : ℝ → V)
    (g' h' : ℝ → V) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hg : ∀ t ∈ Icc a c, HasDerivWithinAt g (g' t) (Icc a c) t)
    (hh : ∀ t ∈ Icc c b, HasDerivWithinAt h (h' t) (Icc c b) t)
    (hgc : g c = h c) (hder : g' c = h' c) (hul : ∀ t ≤ c, u t = g t)
    (hur : ∀ t, c < t → u t = h t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt u (if t ≤ c then g' t else h' t) (Icc a b) t := by
  have hur' : ∀ t, c ≤ t → u t = h t := fun t ht ↦ by grind
  intro t ht
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    have h1 : HasDerivWithinAt g (g' t) (Icc a b) t :=
      (hg t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Iio c, Iio_mem_nhds hlt, fun y hy ↦
          ⟨hy.2.1, le_of_lt hy.1⟩⟩)
    refine h1.congr_of_eventuallyEq ?_ (hul t hlt.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with y hy using hul
        y (le_of_lt hy)
  · rw [ite_eq_left le_rfl]
    have h1 : HasDerivWithinAt u (g' t) (Icc a t) t :=
      (hg t ⟨hac, le_rfl⟩).congr (fun y hy ↦ hul y hy.2) (hul t le_rfl)
    have h2 : HasDerivWithinAt u (g' t) (Icc t b) t := by
      rw [hder]; exact (hh t ⟨le_rfl, hcb⟩).congr (fun y hy ↦ hur' y hy.1) (hur' t le_rfl)
    have h3 := h1.union h2
    rwa [Icc_union_Icc_eq_Icc hac hcb] at h3
  · rw [ite_eq_right (not_le.2 hgt)]
    have h1 : HasDerivWithinAt h (h' t) (Icc a b) t :=
      (hh t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Ioi c, Ioi_mem_nhds hgt, fun y hy ↦
          ⟨le_of_lt hy.1, hy.2.2⟩⟩)
    refine h1.congr_of_eventuallyEq ?_ (hur t hgt)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with y hy using hur y hy

end Tower
end Evolution
end BoussinesqBlowup
end

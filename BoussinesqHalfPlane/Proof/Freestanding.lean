/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqBlowup.Boundary.Interfaces.Statements

/-!
# The half-plane statement over Mathlib

`Boussinesq.BoundaryBlowup.FiniteTimeBlowup` is formulated with the definitions of PDEAtlas and of
`BoussinesqBlowup/Boundary/Interfaces`. This module unfolds them. `Freestanding` is the same
statement written with Mathlib only, word for word that of the Comparator challenge
`ComparatorChallenges/BoussinesqHalfPlane.lean`, and `freestanding_iff` proves that the two are
equivalent. No blowup is proved here.

The differences in form are: the velocity `U` has a name; `U₂ = 0` on the wall is stated, although
it follows from `Ψ = 0`; finite energy is the integrability of `|U|²` in place of membership in
`L²`; boundedness of the vorticity and its growth are stated with real constants in place of the
supremum as an extended real.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoussinesqHalfPlane

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "basisVec" =>
  fun i : Fin 2 => (EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin 2))

/-- Finite-time blowup for the unforced inviscid Boussinesq equations in the upper half-plane,
written over Mathlib. The clauses are explained at `BoussinesqHalfPlane.unforced_blowup`. -/
def Freestanding : Prop :=
  ∃ (ω₀ θ₀ : E → ℝ) (T : ℝ) (Ω Θ Ψ : E → ℝ → ℝ) (U : E → ℝ → E),
    ContDiff ℝ ∞ ω₀ ∧ ContDiff ℝ ∞ θ₀ ∧ HasCompactSupport ω₀ ∧ HasCompactSupport θ₀ ∧
    (∀ x y : E, 0 ≤ x 1 → y 0 = -x 0 → y 1 = x 1 → ω₀ y = -ω₀ x ∧ θ₀ y = θ₀ x) ∧
    (∀ x : E, 0 ≤ x 1 → x 0 = 0 → θ₀ x = 0) ∧
    0 < T ∧ (∀ x : E, 0 ≤ x 1 → Ω x 0 = ω₀ x ∧ Θ x 0 = θ₀ x) ∧
    ContDiffOn ℝ 1 (fun z : E × ℝ => Ω z.1 z.2) (univ ×ˢ Ico 0 T) ∧
    ContDiffOn ℝ 1 (fun z : E × ℝ => Θ z.1 z.2) (univ ×ˢ Ico 0 T) ∧
    (∀ t ∈ Ico 0 T, ∀ x : E, DifferentiableAt ℝ (Ω x) t ∧ DifferentiableAt ℝ (Θ x) t) ∧
    (∀ t ∈ Ico 0 T, ContDiff ℝ 2 (fun x => Ψ x t) ∧
      ContDiffOn ℝ ∞ (fun x => Ω x t) {x | 0 ≤ x 1} ∧
      ContDiffOn ℝ ∞ (fun x => Θ x t) {x | 0 ≤ x 1}) ∧
    (∀ t ∈ Ico 0 T, ∀ x : E,
      U x t 0 = -fderiv ℝ (fun y => Ψ y t) x (basisVec 1) ∧
      U x t 1 = fderiv ℝ (fun y => Ψ y t) x (basisVec 0)) ∧
    (∀ t ∈ Ico 0 T, ∀ x : E, 0 < x 1 →
      -(∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ (fun z => Ψ z t) y (basisVec i)) x (basisVec i)) =
        Ω x t ∧
      deriv (Ω x) t + fderiv ℝ (fun y => Ω y t) x (U x t) =
        fderiv ℝ (fun y => Θ y t) x (basisVec 0) ∧
      deriv (Θ x) t + fderiv ℝ (fun y => Θ y t) x (U x t) = 0) ∧
    (∀ t ∈ Ico 0 T, ∀ x : E, x 1 = 0 → Ψ x t = 0 ∧ U x t 1 = 0) ∧
    (∀ t ∈ Ico 0 T, IntegrableOn (fun x => ‖U x t‖^2) {x | 0 < x 1} ∧
      ∃ K : ℝ, ∀ x : E, 0 < x 1 → |Ω x t| ≤ K) ∧
    ∀ K : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : E, 0 < x 1 ∧ K < |Ω x t|

open Boussinesq Boussinesq.BoundaryBlowup

/-- The statement over Mathlib is equivalent to the proposition of the zoo. -/
theorem freestanding_iff : Freestanding ↔ FiniteTimeBlowup := by
  constructor
  · rintro ⟨ω₀,θ₀,T,Ω,Θ,Ψ,U,a,b,c,d,sym,axis,hT,ini,r,q,dt,reg,vel,eq,wall,each,lim⟩
    have hU (t : ℝ) (ht : t ∈ Ico 0 T) (x : E) :
        U x t = IncompressibleFlow.planarStreamVelocity (fun y => Ψ y t) x := by
      ext i
      fin_cases i
      · exact (vel t ht x).1
      · exact (vel t ht x).2
    refine ⟨ω₀,θ₀,a,b,c,d,⟨fun x hx => (sym x _ hx (by simp) (by simp)).1,
      fun x hx => (sym x _ hx (by simp) (by simp)).2,fun x h0 hx => axis x hx h0⟩,T,hT,⟨Ω,Θ,Ψ⟩,
      ⟨⟨r,q,fun {x t} ht => (dt t ht x).1,fun {x t} ht => (dt t ht x).2,
        fun {t} ht => (reg t ht).1⟩,?_,?_,?_,?_⟩,ini,?_,?_⟩
    · intro x t hx ht
      have h := (eq t ht x hx).2.1
      rw [hU t ht] at h
      exact h
    · intro x t hx ht
      have h := (eq t ht x hx).2.2
      rw [hU t ht] at h
      exact h
    · exact fun x t hx ht => (eq t ht x hx).1
    · exact fun x t ht => (wall t ht _ (by simp)).1
    · intro t ht
      obtain ⟨i,K,hK⟩ := each t ht
      refine ⟨?_,?_,(reg t ht).2⟩
      · simp only [hU t ht] at i
        exact (memLp_two_iff_integrable_sq_norm
          (IncompressibleFlow.contDiff_planarStreamVelocity (m := 0) _
            ((reg t ht).1.of_le (by norm_num))).continuous.aestronglyMeasurable).mpr i
      · refine lt_of_le_of_lt (iSup₂_le (a := ENNReal.ofReal K) fun x hx => ?_)
          ENNReal.ofReal_lt_top
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hK x hx)
    · refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun K => ?_
      filter_upwards [lim K] with t ht
      obtain ⟨x,hx,k⟩ := ht
      refine lt_of_lt_of_le ?_ (le_iSup₂
        (f := fun (y : E) (_ : y ∈ upperHalfPlane) => ‖Ω y t‖ₑ) x hx)
      rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg K.val_nonneg).mpr k
  · rintro ⟨ω₀,θ₀,a,b,c,d,sym,T,hT,sol,cl,ini,each,lim⟩
    have half (x : E) : x ∈ upperHalfPlane ↔ 0 < x 1 := by
      rw [upperHalfPlane_eq_halfSpaceUpper]
      simp [SobolevSpace.HalfSpace.upper,PDE.Common.lastIndex]
    have refl (x y : E) (h0 : y 0 = -x 0) (h1 : y 1 = x 1) :
        y = PDE.Common.coordinateReflection (0 : Fin 2) x := by
      ext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    have wall (x : E) (h : x 1 = 0) : x = horizontalBoundaryPoint (x 0) := by
      ext i
      fin_cases i
      · simp
      · simpa using h
    refine ⟨ω₀,θ₀,T,sol.vorticity,sol.temperature,sol.streamFunction,vorticityStreamVelocity sol,
      a,b,c,d,?_,?_,hT,ini,cl.regularity.vorticity_contDiffOn,cl.regularity.temperature_contDiffOn,
      fun t ht x => ⟨cl.regularity.vorticity_differentiableAt_time ht,
        cl.regularity.temperature_differentiableAt_time ht⟩,
      fun t ht => ⟨cl.regularity.streamFunction_spatial_contDiff ht,(each t ht).2.2⟩,
      ?_,?_,?_,?_,?_⟩
    · intro x y hx h0 h1
      rw [refl x y h0 h1]
      exact ⟨sym.vorticity_odd x hx,sym.temperature_even x hx⟩
    · exact fun x hx h0 => sym.temperature_axis x h0 hx
    · intro t ht x
      constructor
      · exact IncompressibleFlow.planarStreamVelocity_apply_zero _ x
      · exact IncompressibleFlow.planarStreamVelocity_apply_one _ x
    · intro t ht x hx
      have hx' := (half x).mpr hx
      refine ⟨?_,cl.vorticity_equation hx' ht,cl.temperature_equation hx' ht⟩
      rw [← cl.streamFunction_equation hx' ht]
      rfl
    · intro t ht x hx
      rw [wall x hx]
      exact ⟨cl.zero_streamFunction_boundary _ ht,
        normalVelocity_eq_zero_on_horizontalBoundary_of_zeroStreamFunction sol _ cl.regularity
          cl.zero_streamFunction_boundary _ ht⟩
    · intro t ht
      have eq : upperHalfPlane = {x : E | 0 < x 1} := Set.ext half
      obtain ⟨i,j,-⟩ := each t ht
      rw [eq] at i j
      refine ⟨i.integrable_norm_pow (by norm_num),
        (supNormOn {x : E | 0 < x 1} fun x => sol.vorticity x t).toReal,fun x hx => ?_⟩
      have k : ‖sol.vorticity x t‖ₑ ≤ supNormOn {x : E | 0 < x 1} fun x => sol.vorticity x t :=
        le_iSup₂ (f := fun (x : E) (_ : x ∈ {x : E | 0 < x 1}) => ‖sol.vorticity x t‖ₑ) x hx
      simpa using ENNReal.toReal_mono j.ne k
    · intro K
      filter_upwards [lim.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := |K|)))] with t ht
      obtain ⟨x,hx⟩ := lt_iSup_iff.mp ht
      obtain ⟨hx,k⟩ := lt_iSup_iff.mp hx
      refine ⟨x,(half x).mp hx,(le_abs_self K).trans_lt ?_⟩
      rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at k
      exact k

end BoussinesqHalfPlane

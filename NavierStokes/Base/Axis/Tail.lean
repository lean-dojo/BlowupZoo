/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Slow.Residual.Matching

/-!
# Regular finite tail coefficients at the symmetry axis

The finite residual of Section 5.3 of the paper. The radial flux is `V_n = X β_n`, as in (5.2),
and substituting this identity into the finite transport and pressure tails cancels every factor
of `X`. The resulting coefficient functions contain no division by `X`, and their finite indices
and powers of `q` are unchanged.

## Main definitions

* `regularTransportTerm`, `regularPressureTerm`: the tail coefficients without division by `X`.

## Main results

* `regularTransportTerm_smoothOn`, `regularPressureTerm_smoothOn`: the coefficients are smooth.
* `transportTerm_eq_regular_on_nonnegative`, `pressureTerm_eq_regular_on_nonnegative`: they
  agree with the original tails off the axis.
* `angular_power_lower`, `axial_power_lower`, `radial_power_lower`: every retained power is at
  least `2 N h - 2`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 5.3, Step 1: the uncancelled products and the shifted viscous term of the
  truncation, with the radial flux `V_n = X β_n` of (5.2).
-/

noncomputable section

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NavierStokes.AxisTailRegularity

open SimilarityProfile (InnerPoint InnerProfile PhysicalPoint partialX Z)
open SlowExpansionResidual
open SlowResidualMatching

/-- The transport kernel after canceling the radial flux factor. -/
noncomputable def regularTransportKernel (h e α : ℝ)
    (beta u f : ℕ → InnerProfile) (w : InnerPoint) (i j : ℕ) : ℝ :=
  beta i w * (w.1 * partialX (f j) w + α * f j w) +
    u i w * Z h (e + slowOrder h j) (f j) w

/-- The radial transport kernel divided by its factor `X`. -/
noncomputable def regularRadialKernel (h : ℝ)
    (beta u : ℕ → InnerProfile) (w : InnerPoint) (i j : ℕ) : ℝ :=
  beta i w * (beta j w / 2 + w.1 * partialX (beta j) w) +
    u i w * Z h (slowOrder h j - 1) (beta j) w

/-- Same omitted pairs and final viscosity term as the original transport tail. -/
noncomputable def regularTransportTerm (N : ℕ) (h e α : ℝ)
    (beta u f : ℕ → InnerProfile) : TailIndex → InnerProfile
  | none => fun w ↦ -Z2 h (e + slowOrder h N) (f N) w
  | some ij => fun w ↦ regularTransportKernel h e α beta u f w ij.1 ij.2

/-- Each original radial pressure coefficient divided by `2X`, with the
factor canceled before evaluation.  In particular this defines its smooth
extension at `X = 0`, rather than using total division there. -/
noncomputable def regularPressureTerm (N : ℕ) (h C : ℝ)
    (phi u beta : ℕ → InnerProfile) : PressureIndex → InnerProfile
  | Sum.inl none => fun w ↦ -Z2 h (slowOrder h N - 1) (beta N) w / 2
  | Sum.inl (some ij) => fun w ↦ regularRadialKernel h beta u w ij.1 ij.2 / 2
  | Sum.inr none => fun w ↦ AxisSourceRegularity.omegaDivX h u beta N w / 2
  | Sum.inr (some ij) => fun w ↦ -(C⁻¹ ^ 2) * (phi ij.1 w * phi ij.2 w)

/-- Both indices of a transport tail pair are at most `N`. -/
private theorem tail_pair_indices {N : ℕ} {ij : ℕ × ℕ}
    (hij : some ij ∈ transportIndices N) : ij.1 ≤ N ∧ ij.2 ≤ N := by
  have hp := ((mem_transportIndices_some N ij).mp hij).1
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).1),
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).2)⟩

/-- Each regular transport tail term of smooth profiles is smooth on an open set where `L ≠ 0`. -/
theorem regularTransportTerm_smoothOn {O : Set InnerPoint} (hO : IsOpen O)
    (N : ℕ) (h e α : ℝ) (beta u f : ℕ → InnerProfile)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hu : ∀ j ≤ N, ContDiffOn ℝ ∞ (u j) O)
    (hf : ∀ j ≤ N, ContDiffOn ℝ ∞ (f j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0)
    {i : TailIndex} (hi : i ∈ transportIndices N) :
    ContDiffOn ℝ ∞ (regularTransportTerm N h e α beta u f i) O := by
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  cases i with
  | none =>
    exact (AxisSourceRegularity.Z2_smooth h (e + slowOrder h N)
      ((hf N le_rfl).contDiffAt (hO.mem_nhds hw)) (hL w hw)).neg
  | some ij =>
    obtain ⟨hiN, hjN⟩ := tail_pair_indices hi
    have hfj := (hf ij.2 hjN).contDiffAt (hO.mem_nhds hw)
    exact (((hb ij.1 hiN).contDiffAt (hO.mem_nhds hw)).mul
      ((contDiffAt_fst.mul (AxisSourceRegularity.partialX_smooth hfj)).add
        (contDiffAt_const.mul hfj))).add (((hu ij.1 hiN).contDiffAt (hO.mem_nhds hw)).mul
          (AxisSourceRegularity.Z_smooth h (e + slowOrder h ij.2) hfj (hL w hw)))

/-- Each regular pressure tail term of smooth profiles is smooth on an open set where `L ≠ 0`. -/
theorem regularPressureTerm_smoothOn {O : Set InnerPoint} (hO : IsOpen O)
    (N : ℕ) (h C : ℝ) (phi u beta : ℕ → InnerProfile)
    (hp : ∀ j ≤ N, ContDiffOn ℝ ∞ (phi j) O)
    (hu : ∀ j ≤ N, ContDiffOn ℝ ∞ (u j) O)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0)
    {i : PressureIndex} (hi : i ∈ pressureIndices N) :
    ContDiffOn ℝ ∞ (regularPressureTerm N h C phi u beta i) O := by
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  have hba : ∀ j ≤ N, ContDiffAt ℝ ∞ (beta j) w :=
    fun j hj ↦ (hb j hj).contDiffAt (hO.mem_nhds hw)
  have hua : ∀ j ≤ N, ContDiffAt ℝ ∞ (u j) w :=
    fun j hj ↦ (hu j hj).contDiffAt (hO.mem_nhds hw)
  cases i with
  | inl i =>
    have hi' : i ∈ transportIndices N := by simpa [pressureIndices] using hi
    cases i with
    | none =>
      exact (AxisSourceRegularity.Z2_smooth h (slowOrder h N - 1)
        (hba N le_rfl) (hL w hw)).neg.div contDiffAt_const (by norm_num)
    | some ij =>
      obtain ⟨hiN, hjN⟩ := tail_pair_indices hi'
      have hbj := hba ij.2 hjN
      exact (((hba ij.1 hiN).mul ((hbj.div contDiffAt_const (by norm_num)).add
        (contDiffAt_fst.mul (AxisSourceRegularity.partialX_smooth hbj)))).add
          ((hua ij.1 hiN).mul (AxisSourceRegularity.Z_smooth h (slowOrder h ij.2 - 1) hbj
            (hL w hw)))).div contDiffAt_const (by norm_num)
  | inr i =>
    have hi' : i ∈ transportIndices N := by simpa [pressureIndices] using hi
    cases i with
    | none =>
      exact (AxisSourceRegularity.omegaDivX_smooth h u beta N w hua hba (hL w hw)).div
        contDiffAt_const (by norm_num)
    | some ij =>
      obtain ⟨hiN, hjN⟩ := tail_pair_indices hi'
      exact contDiffAt_const.mul (((hp ij.1 hiN).contDiffAt (hO.mem_nhds hw)).mul
        ((hp ij.2 hjN).contDiffAt (hO.mem_nhds hw)))

/-! ## Local identification with the coefficient functions -/

/-- Each transport tail term depends only on the germs of the profiles up to order `N`. -/
private theorem transportTerm_congr_germ (N : ℕ) (h e α : ℝ)
    {v u f v' u' f' : ℕ → InnerProfile} {w : InnerPoint}
    (hv : ∀ j ≤ N, v j =ᶠ[𝓝 w] v' j)
    (hu : ∀ j ≤ N, u j =ᶠ[𝓝 w] u' j)
    (hf : ∀ j ≤ N, f j =ᶠ[𝓝 w] f' j)
    {i : TailIndex} (hi : i ∈ transportIndices N) :
    transportTerm N h e α v u f i w = transportTerm N h e α v' u' f' i w := by
  cases i with
  | none => exact congrArg Neg.neg (Z2_congr_germ h (e + slowOrder h N) (hf N le_rfl))
  | some ij =>
    obtain ⟨hiN, hjN⟩ := tail_pair_indices hi
    have hfj := hf ij.2 hjN
    change transportKernel h e α v u f w ij.1 ij.2 = transportKernel h e α v' u' f' w ij.1 ij.2
    simp only [transportKernel, transportPair, (hv ij.1 hiN).eq_of_nhds, (hu ij.1 hiN).eq_of_nhds,
      hfj.eq_of_nhds, (partialX_congr_germ hfj).eq_of_nhds,
      (Z_congr_germ h (e + slowOrder h ij.2) hfj).eq_of_nhds]

/-- Each pressure tail term depends only on the germs of the profiles up to order `N`. -/
private theorem pressureTerm_congr_germ (N : ℕ) (h C : ℝ)
    {f g : SlowProfiles} {w : InnerPoint}
    (hv : ∀ j ≤ N, f.flux j =ᶠ[𝓝 w] g.flux j)
    (hu : ∀ j ≤ N, f.axial j =ᶠ[𝓝 w] g.axial j)
    (hp : ∀ j ≤ N, f.phi j =ᶠ[𝓝 w] g.phi j)
    {i : PressureIndex} (hi : i ∈ pressureIndices N) :
    pressureTerm N h C f i w = pressureTerm N h C g i w := by
  cases i with
  | inl i =>
    have hi' : i ∈ transportIndices N := by simpa [pressureIndices] using hi
    exact transportTerm_congr_germ N h 0 (-(1 / 2)) hv hu hv hi'
  | inr i =>
    have hi' : i ∈ transportIndices N := by simpa [pressureIndices] using hi
    cases i with
    | none => exact omegaCoefficient_congr_germ h N hv hu
    | some ij =>
      obtain ⟨hiN, hjN⟩ := tail_pair_indices hi'
      simp only [pressureTerm, (hp ij.1 hiN).eq_of_nhds, (hp ij.2 hjN).eq_of_nhds]

/-- Equality on the nonnegative part of an open set gives the needed germ
at every positive radial coordinate.  No negative-coordinate matching is used. -/
private theorem germ_of_nonnegative_eqOn {O : Set InnerPoint} (hO : IsOpen O)
    {f g : InnerProfile} (hfg : ∀ w ∈ O, 0 ≤ w.1 → f w = g w)
    {w : InnerPoint} (hw : w ∈ O) (hX : 0 < w.1) : f =ᶠ[𝓝 w] g := by
  have hx : ∀ᶠ y : InnerPoint in 𝓝 w, 0 < y.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hX
  filter_upwards [hO.mem_nhds hw, hx] with y hy hyX
  exact hfg y hy hyX.le

/-- At positive `X`, a transport tail term is regular when `V = X β` holds for `X ≥ 0` on an open
set. -/
theorem transportTerm_eq_regular_on_nonnegative {O : Set InnerPoint} (hO : IsOpen O)
    (N : ℕ) (h e α : ℝ) {v u f beta u' f' : ℕ → InnerProfile}
    (hv : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → v j w = w.1 * beta j w)
    (hu : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → u j w = u' j w)
    (hf : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f j w = f' j w)
    {w : InnerPoint} (hw : w ∈ O) (hX : 0 < w.1)
    {i : TailIndex} (hi : i ∈ transportIndices N) :
    transportTerm N h e α v u f i w = regularTransportTerm N h e α beta u' f' i w := by
  -- Only the local germs matter, so the flux may be replaced by `X β` near `w`.
  rw [transportTerm_congr_germ N h e α (v' := fun n ↦ AxisSourceRegularity.axisFactor (beta n))
    (u' := u') (f' := f') (fun j hj ↦ germ_of_nonnegative_eqOn hO (hv j hj) hw hX)
    (fun j hj ↦ germ_of_nonnegative_eqOn hO (hu j hj) hw hX)
    (fun j hj ↦ germ_of_nonnegative_eqOn hO (hf j hj) hw hX) hi]
  cases i with
  | none => rfl
  | some ij =>
    have hX' := hX.ne'
    change transportKernel h e α (fun n ↦ AxisSourceRegularity.axisFactor (beta n)) u' f' w
      ij.1 ij.2 = regularTransportKernel h e α beta u' f' w ij.1 ij.2
    simp only [transportKernel, transportPair, AxisSourceRegularity.axisFactor,
      regularTransportKernel]
    field_simp

/-- At positive `X`, a pressure tail term divided by `2X` is regular when `V = X β` holds for
`X ≥ 0` on an open set. -/
theorem pressureTerm_eq_regular_on_nonnegative {O : Set InnerPoint} (hO : IsOpen O)
    (N : ℕ) (h C : ℝ) {f : SlowProfiles} {phi u beta : ℕ → InnerProfile}
    (hv : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.flux j w = w.1 * beta j w)
    (hu : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.axial j w = u j w)
    (hp : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.phi j w = phi j w)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0)
    {w : InnerPoint} (hw : w ∈ O) (hX : 0 < w.1)
    {i : PressureIndex} (hi : i ∈ pressureIndices N) :
    pressureTerm N h C f i w / (2 * w.1) = regularPressureTerm N h C phi u beta i w := by
  have hbw : ∀ j ≤ N, ContDiffAt ℝ 2 (beta j) w := fun j hj ↦
    ((hb j hj).contDiffAt (hO.mem_nhds hw)).of_le
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le
  have hLw := hL w hw
  -- Only the local germs matter, so `f` may be replaced by the profiles with flux `X β`.
  rw [pressureTerm_congr_germ N h C (g := ofBeta phi u beta f.pressure)
    (fun j hj ↦ germ_of_nonnegative_eqOn hO (hv j hj) hw hX)
    (fun j hj ↦ germ_of_nonnegative_eqOn hO (hu j hj) hw hX)
    (fun j hj ↦ germ_of_nonnegative_eqOn hO (hp j hj) hw hX) hi]
  -- Every radial pressure branch has the factor `2X` before division.
  suffices hP : pressureTerm N h C (ofBeta phi u beta f.pressure) i w =
      2 * w.1 * regularPressureTerm N h C phi u beta i w by grind
  cases i with
  | inl i =>
    have hi' : i ∈ transportIndices N := by simpa [pressureIndices] using hi
    cases i with
    | none =>
      change -Z2 h (0 + slowOrder h N) (AxisSourceRegularity.axisFactor (beta N)) w = _
      rw [zero_add, show Z2 h (slowOrder h N) (AxisSourceRegularity.axisFactor (beta N)) w =
        w.1 * Z2 h (slowOrder h N - 1) (beta N) w from
          AxisSourceRegularity.Z2_axisFactor h (slowOrder h N) (hbw N le_rfl) hLw]
      simp only [regularPressureTerm]
      ring
    | some ij =>
      have hbj := (hbw ij.2 (tail_pair_indices hi').2).differentiableAt (by norm_num)
      change transportKernel h 0 (-(1 / 2))
        (fun n ↦ AxisSourceRegularity.axisFactor (beta n)) u
        (fun n ↦ AxisSourceRegularity.axisFactor (beta n)) w ij.1 ij.2 = _
      simp only [transportKernel, transportPair, zero_add]
      have hhalf : (-(1 / 2) : ℝ) * AxisSourceRegularity.axisFactor (beta ij.2) w / w.1 =
          -(AxisSourceRegularity.axisFactor (beta ij.2) w / (2 * w.1)) := by ring
      rw [hhalf, ← sub_eq_add_neg, AxisSourceRegularity.radial_advection_axisFactor hbj,
        AxisSourceRegularity.Z_axisFactor h (slowOrder h ij.2) hbj]
      simp only [regularPressureTerm, regularRadialKernel]
      ring
  | inr i =>
    cases i with
    | none =>
      change omegaCoefficient h (ofBeta phi u beta f.pressure) N w = _
      rw [omegaCoefficient_eq_omega]
      change AxisSourceRegularity.omega h u
        (fun n ↦ AxisSourceRegularity.axisFactor (beta n)) N w = _
      rw [AxisSourceRegularity.omega_axisFactor h u beta N w hbw hLw]
      simp only [regularPressureTerm]
      ring
    | some ij =>
      simp only [pressureTerm, ofBeta, regularPressureTerm]
      ring

/-! ## The same finite monomials, with regular inner coefficients -/

/-- Every angular transport tail power is at least `2 N h - 2`. -/
theorem angular_power_lower {h : ℝ} (hh : 0 ≤ h) (N : ℕ)
    {i : TailIndex} (hi : i ∈ transportIndices N) :
    2 * (N : ℝ) * h - 2 ≤ transportPower N h (angularExponent h) i := by
  have hb := common_tail_power_lower hh N
  exact hb.1 ▸ hb.2.1.trans (transportPower_lower hh N (angularExponent h) hi)

/-- Every axial transport tail power is at least `2 N h - 2`. -/
theorem axial_power_lower {h : ℝ} (hh : 0 ≤ h) (N : ℕ)
    {i : TailIndex} (hi : i ∈ transportIndices N) :
    2 * (N : ℝ) * h - 2 ≤ transportPower N h (axialExponent h) i := by
  have hb := common_tail_power_lower hh N
  exact hb.1 ▸ hb.2.2.trans (transportPower_lower hh N (axialExponent h) hi)

/-- Every radial pressure tail power, reduced by one, is at least `2 N h - 2`. -/
theorem radial_power_lower {h : ℝ} (hh : 0 ≤ h) (N : ℕ)
    {i : PressureIndex} (hi : i ∈ pressureIndices N) :
    2 * (N : ℝ) * h - 2 ≤ pressurePower N h i - 1 := by
  have hb := (common_tail_power_lower hh N).1
  have hp := pressurePower_lower hh N hi
  linarith

end NavierStokes.AxisTailRegularity

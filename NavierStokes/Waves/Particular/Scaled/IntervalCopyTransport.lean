/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Particular.Scaled.TangentTransport

/-!
# Copy transport from continuity on the anchored interval

Proposition 7.2 solves each copy of the tangent equation along the path of (6.21) with zero initial
data on the closed pulse interval. The Volterra constructor depends only on the coefficient and
converted forcing paths on this finite interval. Affine changes of time, covering powers and
amplitude rescalings transport the copy solve, velocity and pressure, given continuity of these
paths on the closed interval. The raw tangent data and the source need no continuation outside the
interval.

## Main results

* `copySolve_transport`, `copyVelocity_transport`, `copyPressure_transport`: the transport of
  the copy solve, velocity and pressure.
* `complexCopyVelocity_zeroEntry`: the transport of the complex copy velocity with zero entry
  data on `[0, L]`.
* `commonVelocity_zeroEntry`, `commonPressure_zeroEntry`: the transport of the periodized
  velocities and pressures.
-/

noncomputable section

namespace NavierStokes.IntervalCopyTransport

open Set Function Filter CommonCoverSolve TorusInverse ParticularWaveBounds
open CopySolveCompatibility ScaledTangentTransport
open scoped Topology ContDiff

section LinearPaths

variable {P Q V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ}

/-- The anchored solve satisfies its linear equation on the integration interval, given
continuity of its coefficient and forcing paths there. -/
private theorem anchoredSolve_hasDerivAt (d : LinearData P V E) (g : Geometry)
    (hab : a ≤ b) (copy : Frequency) (p : P) (Y : Plane)
    (hA : Continuous (fun s : Icc a b ↦ d.coefficientAlong g copy ((p, Y), s)))
    (hf : Continuous (fun s : Icc a b ↦ d.forcingAlong g copy ((p, Y), s)))
    (s : Icc a b) :
    HasDerivAt (d.anchoredSolve g hab copy (p, Y))
      (d.coefficientAlong g copy ((p, Y), s) (d.anchoredSolve g hab copy (p, Y) s) +
        d.forcingAlong g copy ((p, Y), s)) s := by
  have hd := ParametricODE.solutionExtension_hasDerivAt hab
    (d.coefficientPath g copy (p, Y)) 0 (d.forcingPath g copy (p, Y)) s
  simp only [LinearData.coefficientPath, LinearData.forcingPath,
    CompactSmoothFamily.family_apply (Icc a b) _ _ hA,
    CompactSmoothFamily.family_apply (Icc a b) _ _ hf] at hd
  exact hd

/-- Affine clock transport of the anchored solve, with continuity hypotheses on the reference
interval. -/
private theorem anchoredSolve_timeData (d : LinearData P V E) (g : Geometry)
    (shift rate : ℝ) (hrate : 0 < rate) (hab : a ≤ b)
    (copy : Frequency) (p : P) (Y : Plane)
    (hA : Continuous (fun s : Icc (shift + rate * a) (shift + rate * b) ↦
      d.coefficientAlong g copy ((p, Y), s)))
    (hf : Continuous (fun s : Icc (shift + rate * a) (shift + rate * b) ↦
      d.forcingAlong g copy ((p, Y), s)))
    {s : ℝ} (hs : s ∈ Icc a b) :
    (timeData d shift rate).anchoredSolve (timeGeometry g shift rate hrate.ne') hab copy (p, Y) s =
      d.anchoredSolve g (time_interval_mono shift hrate hab) copy (p, Y) (shift + rate * s) := by
  let clock : Icc a b → Icc (shift + rate * a) (shift + rate * b) := fun t ↦
    ⟨shift + rate * t, time_interval_mono shift hrate t.property.1,
      time_interval_mono shift hrate t.property.2⟩
  have hc : Continuous clock := by fun_prop
  have hAc : Continuous (fun t : Icc a b ↦
      (timeData d shift rate).coefficientAlong (timeGeometry g shift rate hrate.ne') copy
        ((p, Y), t)) := by
    simp only [coefficientAlong_timeData]
    exact (hA.comp hc).const_smul rate
  have hfc : Continuous (fun t : Icc a b ↦
      (timeData d shift rate).forcingAlong (timeGeometry g shift rate hrate.ne') copy
        ((p, Y), t)) := by
    simp only [forcingAlong_timeData]
    exact (hf.comp hc).const_smul rate
  let u := fun t ↦ d.anchoredSolve g (time_interval_mono shift hrate hab) copy (p, Y)
    (shift + rate * t)
  have hu (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt u
      ((timeData d shift rate).coefficientAlong (timeGeometry g shift rate hrate.ne') copy
        ((p, Y), t) (u t) +
        (timeData d shift rate).forcingAlong (timeGeometry g shift rate hrate.ne') copy
          ((p, Y), t)) t := by
    have ht' : shift + rate * t ∈ Icc (shift + rate * a) (shift + rate * b) :=
      ⟨time_interval_mono shift hrate ht.1, time_interval_mono shift hrate ht.2⟩
    have hold := anchoredSolve_hasDerivAt d g (time_interval_mono shift hrate hab)
      copy p Y hA hf ⟨shift + rate * t, ht'⟩
    have hclock : HasDerivAt (fun t : ℝ ↦ shift + rate * t) rate t := by cas
    simpa only [u, coefficientAlong_timeData, forcingAlong_timeData,
      _root_.smul_apply, smul_add, Function.comp_def] using hold.scomp t hclock
  refine (TangentODE.linear_solution_unique hab
    (fun s ↦ (timeData d shift rate).coefficientAlong (timeGeometry g shift rate hrate.ne') copy
      ((p, Y), s))
    (fun s ↦ (timeData d shift rate).forcingAlong (timeGeometry g shift rate hrate.ne') copy
      ((p, Y), s))
    (continuousOn_iff_continuous_domRestrict.mpr hAc) hu
    (fun s hs ↦ anchoredSolve_hasDerivAt _ _ hab copy p Y hAc hfc ⟨s, hs⟩) ?_ hs).symm
  rw [LinearData.anchoredSolve_initial]
  exact d.anchoredSolve_initial g _ copy (p, Y)

end LinearPaths

section TangentPaths

variable {P Q H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ}

/-- Under the tangent transport, the copy solve is the amplitude times the original copy solve at
the covered point. -/
private theorem copySolve_transport (t : TangentData P H) (parameter : Q → P)
    (g : Geometry) (hab : a ≤ b) (gap : ℕ)
    (shift rate amplitude normalScale : ℝ) (hrate : 0 < rate) (hnormal : normalScale ≠ 0)
    (q : Q) (copy : Frequency) (Y : Plane)
    (hA : Continuous (fun s : Icc (shift + rate * a) (shift + rate * b) ↦
      t.linearData.coefficientAlong g copy ((parameter q, coverPower gap Y), s)))
    (hf : Continuous (fun s : Icc (shift + rate * a) (shift + rate * b) ↦
      t.linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s)))
    (hslot : ((transportGeometry g gap shift rate hrate.ne').coordinates copy Y).2 ∈ Icc a b) :
    (transportTangent t parameter gap shift rate amplitude normalScale).linearData.copySolve
      (transportGeometry g gap shift rate hrate.ne') hab copy (q, Y) =
      amplitude • t.linearData.copySolve g (time_interval_mono shift hrate hab) copy
        (parameter q, coverPower gap Y) := by
  have he : (transportTangent t parameter gap shift rate amplitude normalScale).linearData.copySolve
      (transportGeometry g gap shift rate hrate.ne') hab copy (q, Y) =
      (transportData t.linearData parameter gap shift rate amplitude).copySolve
        (transportGeometry g gap shift rate hrate.ne') hab copy (q, Y) :=
    anchoredSolve_eq_of_sameInputs _ _ _ hab q
      (transportTangent_sameInputs t parameter gap shift rate amplitude normalScale hnormal q)
      copy Y _
  have hs : ((timeGeometry g shift rate hrate.ne').coordinates copy (coverPower gap Y)).2 ∈
      Icc a b := by
    simpa only [transportGeometry, coordinates_refine] using hslot
  rw [he]
  unfold transportData transportGeometry
  rw [copySolve_scaleSource, copySolve_transform]
  congr 1
  unfold LinearData.copySolve
  rw [anchoredSolve_timeData t.linearData g shift rate hrate hab copy (parameter q)
    (coverPower gap Y) hA hf hs]
  congr 1
  exact congrArg Prod.snd (coordinates_timeGeometry g shift rate hrate.ne' copy _)

/-- Under the tangent transport, the copy pressure scales by `rate · amplitude / normalScale` and
the frequency ratio; so does the real copy pressure, without the ratio. -/
private theorem copyPressure_transport (t : TangentData P H) (parameter : Q → P)
    (g : Geometry) (hab : a ≤ b) (gap : ℕ)
    (shift rate amplitude normalScale referenceFrequency frequency : ℝ)
    (hrate : 0 < rate) (hnormal : normalScale ≠ 0)
    (hreference : referenceFrequency ≠ 0) (hfrequency : frequency ≠ 0)
    (q : Q) (copy : Frequency) (Y : Plane)
    (hA : Continuous (fun s : Icc (shift + rate * a) (shift + rate * b) ↦
      t.linearData.coefficientAlong g copy ((parameter q, coverPower gap Y), s)))
    (hf : Continuous (fun s : Icc (shift + rate * a) (shift + rate * b) ↦
      t.linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s)))
    (hslot : ((transportGeometry g gap shift rate hrate.ne').coordinates copy Y).2 ∈ Icc a b) :
    copyPressure (transportTangent t parameter gap shift rate amplitude normalScale)
      (transportGeometry g gap shift rate hrate.ne') hab copy frequency (q, Y) =
      ((rate * amplitude / normalScale) * (referenceFrequency / frequency)) •
        copyPressure t g (time_interval_mono shift hrate hab) copy referenceFrequency
          (parameter q, coverPower gap Y) := by
  have hreal : copyPressureReal (transportTangent t parameter gap shift rate amplitude normalScale)
      (transportGeometry g gap shift rate hrate.ne') hab copy (q, Y) =
      (rate * amplitude / normalScale) * copyPressureReal t g
        (time_interval_mono shift hrate hab) copy (parameter q, coverPower gap Y) := by
    simp only [copyPressureReal]
    rw [copySolve_transport t parameter g hab gap shift rate amplitude normalScale hrate hnormal
      q copy Y hA hf hslot]
    simp only [transportTangent, nativePoint, coordinates_transport,
      _root_.smul_apply, map_smul, smul_smul]
    rw [mul_comm amplitude rate]
    exact NormalScaling.pressureCoefficient_rescale (H := H) _ _ _ _ _ rate amplitude hnormal
  have hr : (referenceFrequency : ℂ) ≠ 0 := by exact_mod_cast hreference
  have hk : (frequency : ℂ) ≠ 0 := by exact_mod_cast hfrequency
  have hs : (normalScale : ℂ) ≠ 0 := by exact_mod_cast hnormal
  simp only [copyPressure, hreal, Complex.ofReal_mul, Complex.ofReal_div, Complex.real_smul]
  field_simp

end TangentPaths

section ComplexPaths

variable {P Q : Type} {a b : ℝ}

/-- Under the tangent transport, the copy velocity scales by the amplitude. -/
private theorem copyVelocity_transport (t : TangentData P ℝ^3) (parameter : Q → P)
    (g : Geometry) (hab : a ≤ b) (gap : ℕ)
    (shift rate amplitude normalScale : ℝ) (hrate : 0 < rate) (hnormal : normalScale ≠ 0)
    (q : Q) (copy : Frequency) (Y : Plane)
    (hA : Continuous (fun s : Icc (shift + rate * a) (shift + rate * b) ↦
      t.linearData.coefficientAlong g copy ((parameter q, coverPower gap Y), s)))
    (hf : Continuous (fun s : Icc (shift + rate * a) (shift + rate * b) ↦
      t.linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s)))
    (hslot : ((transportGeometry g gap shift rate hrate.ne').coordinates copy Y).2 ∈ Icc a b) :
    copyVelocity (transportTangent t parameter gap shift rate amplitude normalScale)
      (transportGeometry g gap shift rate hrate.ne') hab copy (q, Y) =
      amplitude • copyVelocity t g (time_interval_mono shift hrate hab) copy
        (parameter q, coverPower gap Y) := by
  unfold copyVelocity
  rw [copySolve_transport t parameter g hab gap shift rate amplitude normalScale hrate hnormal
    q copy Y hA hf hslot, map_smul]

/-- Continuity on `[0, L]` gives continuity on the rescaled interval `[0 + rate · 0, 0 + rate · (L /
rate)]`. -/
private theorem continuous_zeroEntry_interval {E : Type*} [TopologicalSpace E]
    (L rate : ℝ) (hrate : rate ≠ 0) (F : ℝ → E)
    (hf : Continuous (fun s : Icc 0 L ↦ F s)) :
    Continuous (fun s : Icc (0 + rate * 0) (0 + rate * (L / rate)) ↦ F s) := by
  have h1 : (0 : ℝ) + rate * (L / rate) = L := by field_simp; simp
  rwa [mul_zero, add_zero, h1]

/-- Transport of the complex copy velocity with zero entry data from the reference interval
`[0, L]`, given continuity of the coefficient and the two converted forcing paths on that
interval. -/
theorem complexCopyVelocity_zeroEntry (t : TangentData P ℝ^3)
    (f : P × Plane → HarmonicCalculus.ComplexVector) (parameter : Q → P)
    (g : Geometry) (gap : ℕ) (L rate amplitude normalScale : ℝ)
    (hL : 0 < L) (hrate : 0 < rate) (hnormal : normalScale ≠ 0)
    (q : Q) (copy : Frequency) (Y : Plane)
    (hA : Continuous (fun s : Icc 0 L ↦
      t.linearData.coefficientAlong g copy ((parameter q, coverPower gap Y), s)))
    (hReal : Continuous (fun s : Icc 0 L ↦
      (realData t f).linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s)))
    (hImag : Continuous (fun s : Icc 0 L ↦
      (imagData t f).linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s)))
    (hslot : ((transportGeometry g gap 0 rate hrate.ne').coordinates copy Y).2 ∈ Icc 0 (L / rate)) :
    complexCopyVelocity (transportTangent t parameter gap 0 rate amplitude normalScale)
      (transportSource f parameter gap rate amplitude)
      (transportGeometry g gap 0 rate hrate.ne') (div_pos hL hrate).le copy (q, Y) =
      amplitude • complexCopyVelocity t f g hL.le copy (parameter q, coverPower gap Y) := by
  have hlen : rate * (L / rate) = L := by field_simp
  have hab := (div_pos hL hrate).le
  have hA' := continuous_zeroEntry_interval L rate hrate.ne'
    (fun s ↦ t.linearData.coefficientAlong g copy ((parameter q, coverPower gap Y), s)) hA
  have hReal' := continuous_zeroEntry_interval L rate hrate.ne'
    (fun s ↦ (realData t f).linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s))
    hReal
  have hImag' := continuous_zeroEntry_interval L rate hrate.ne'
    (fun s ↦ (imagData t f).linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s))
    hImag
  calc
    _ = amplitude • complexCopyVelocity t f g (time_interval_mono 0 hrate hab) copy
        (parameter q, coverPower gap Y) := by
      simp only [complexCopyVelocity, realData_transport, imagData_transport]
      rw [copyVelocity_transport (realData t f) parameter g hab gap 0 rate amplitude normalScale
          hrate hnormal q copy Y hA' hReal' hslot,
        copyVelocity_transport (imagData t f) parameter g hab gap 0 rate amplitude normalScale
          hrate hnormal q copy Y hA' hImag' hslot]
      simp only [smul_add, smul_comm Complex.I amplitude]
    _ = _ := congrArg (amplitude • ·) (interval_congr (fun a b hab ↦ complexCopyVelocity t f g
      (a := a) (b := b) hab copy (parameter q, coverPower gap Y)) _ _ (by ring)
      (by simpa only [zero_add] using hlen))

end ComplexPaths

section ForcingContinuity

variable {P V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

/-- The forcing of the real part is continuous along the copy path when the forcing map and the
source are. -/
theorem real_forcingAlong_continuous (t : TangentData P ℝ^3)
    (f : P × Plane → HarmonicCalculus.ComplexVector) (g : Geometry)
    (copy : Frequency) (p : P) (Y : Plane)
    (hB : Continuous (fun s : Icc a b ↦ t.linearData.forcingMap
      (p, ((g.coordinates copy Y).1, s))))
    (hf : Continuous (fun s : Icc a b ↦ f (p, g.path copy Y s))) :
    Continuous (fun s : Icc a b ↦ (realData t f).linearData.forcingAlong g copy ((p, Y), s)) :=
  hB.clm_apply (realPart.continuous.comp hf)

/-- The forcing of the imaginary part is continuous along the copy path when the forcing map and the
source are. -/
theorem imag_forcingAlong_continuous (t : TangentData P ℝ^3)
    (f : P × Plane → HarmonicCalculus.ComplexVector) (g : Geometry)
    (copy : Frequency) (p : P) (Y : Plane)
    (hB : Continuous (fun s : Icc a b ↦ t.linearData.forcingMap
      (p, ((g.coordinates copy Y).1, s))))
    (hf : Continuous (fun s : Icc a b ↦ f (p, g.path copy Y s))) :
    Continuous (fun s : Icc a b ↦ (imagData t f).linearData.forcingAlong g copy ((p, Y), s)) :=
  hB.clm_apply (imagPart.continuous.comp hf)

end ForcingContinuity

section Periodized

variable {P Q E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The periodization over the transported geometry is `scale` times the periodization of `G`
as soon as the copy identities hold where the reference cutoff is nonzero.
`commonVelocity_zeroEntry` and `commonPressure_zeroEntry` derive those identities from the
finite-path solve. -/
private theorem periodizedCopies_transport_of_nonzeroCutoff
    (g : Geometry) (parameter : Q → P) (gap : ℕ) (shift rate scale : ℝ)
    (hrate : rate ≠ 0) (cutoff : Plane → ℝ)
    (F : Frequency → Q × Plane → E) (G : Frequency → P × Plane → E)
    (q : Q) (Y : Plane)
    (hcopy : ∀ copy, cutoff (g.coordinates copy (coverPower gap Y)) ≠ 0 →
      F copy (q, Y) = scale • G copy (parameter q, coverPower gap Y)) :
    periodizedCopies (transportGeometry g gap shift rate hrate)
      (cutoff ∘ nativeTimeMap shift rate) F (q, Y) =
      scale • periodizedCopies g cutoff G (parameter q, coverPower gap Y) := by
  unfold periodizedCopies
  calc
    _ = ∑' copy : Frequency, scale •
        (cutoff (g.coordinates copy (coverPower gap Y)) • G copy
          (parameter q, coverPower gap Y)) := by
      apply tsum_congr
      intro copy
      simp only [Function.comp_apply, coordinates_transport]
      by_cases hz : cutoff (g.coordinates copy (coverPower gap Y)) = 0
      · simp only [hz, zero_smul, smul_zero]
      · rw [hcopy copy hz, smul_comm]
    _ = _ := tsum_const_smul'' scale

/-- At an active copy, the current slot time of the transported geometry lies in `[0, L / rate]`. -/
private theorem current_zeroEntry_slot (g : Geometry) (gap : ℕ) (L rate : ℝ)
    (hrate : 0 < rate) (cutoff : Plane → ℝ)
    (hcutoff : support cutoff ⊆ univ ×ˢ Icc 0 L) (copy : Frequency) (Y : Plane)
    (hactive : cutoff (g.coordinates copy (coverPower gap Y)) ≠ 0) :
    ((transportGeometry g gap 0 rate hrate.ne').coordinates copy Y).2 ∈ Icc 0 (L / rate) := by
  apply (current_slot_iff g gap 0 rate hrate copy Y 0 (L / rate)).mpr
  have hlen : rate * (L / rate) = L := by field_simp
  simpa only [mul_zero, zero_add, hlen] using (hcutoff hactive).2

/-- Equality of the periodized velocities. Only active copies need
continuous reference paths, and only on the interval `[0, L]`. -/
theorem commonVelocity_zeroEntry (t : TangentData P ℝ^3)
    (f : P × Plane → HarmonicCalculus.ComplexVector) (parameter : Q → P)
    (g : Geometry) (gap : ℕ) (L rate amplitude normalScale : ℝ)
    (hL : 0 < L) (hrate : 0 < rate) (hnormal : normalScale ≠ 0)
    (cutoff : Plane → ℝ) (hcutoff : support cutoff ⊆ univ ×ˢ Icc 0 L)
    (q : Q) (Y : Plane)
    (hA : ∀ copy, cutoff (g.coordinates copy (coverPower gap Y)) ≠ 0 →
      Continuous (fun s : Icc 0 L ↦
        t.linearData.coefficientAlong g copy ((parameter q, coverPower gap Y), s)))
    (hReal : ∀ copy, cutoff (g.coordinates copy (coverPower gap Y)) ≠ 0 →
      Continuous (fun s : Icc 0 L ↦
        (realData t f).linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s)))
    (hImag : ∀ copy, cutoff (g.coordinates copy (coverPower gap Y)) ≠ 0 →
      Continuous (fun s : Icc 0 L ↦
        (imagData t f).linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s))) :
    commonVelocity (transportTangent t parameter gap 0 rate amplitude normalScale)
      (transportSource f parameter gap rate amplitude)
      (transportGeometry g gap 0 rate hrate.ne') (div_pos hL hrate).le
      (cutoff ∘ nativeTimeMap 0 rate) (q, Y) =
      amplitude • commonVelocity t f g hL.le cutoff (parameter q, coverPower gap Y) := by
  unfold commonVelocity
  apply periodizedCopies_transport_of_nonzeroCutoff
  intro copy hactive
  exact complexCopyVelocity_zeroEntry t f parameter g gap L rate amplitude normalScale
    hL hrate hnormal q copy Y (hA copy hactive) (hReal copy hactive) (hImag copy hactive)
    (current_zeroEntry_slot g gap L rate hrate cutoff hcutoff copy Y hactive)

/-- Equality of the periodized pressures, with the same finite
reference paths and the inverse-frequency scaling. -/
theorem commonPressure_zeroEntry (t : TangentData P ℝ^3)
    (f : P × Plane → HarmonicCalculus.ComplexVector) (parameter : Q → P)
    (g : Geometry) (gap : ℕ) (L rate amplitude normalScale referenceFrequency frequency : ℝ)
    (hL : 0 < L) (hrate : 0 < rate) (hnormal : normalScale ≠ 0)
    (hreference : referenceFrequency ≠ 0) (hfrequency : frequency ≠ 0)
    (cutoff : Plane → ℝ) (hcutoff : support cutoff ⊆ univ ×ˢ Icc 0 L)
    (q : Q) (Y : Plane)
    (hA : ∀ copy, cutoff (g.coordinates copy (coverPower gap Y)) ≠ 0 →
      Continuous (fun s : Icc 0 L ↦
        t.linearData.coefficientAlong g copy ((parameter q, coverPower gap Y), s)))
    (hReal : ∀ copy, cutoff (g.coordinates copy (coverPower gap Y)) ≠ 0 →
      Continuous (fun s : Icc 0 L ↦
        (realData t f).linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s)))
    (hImag : ∀ copy, cutoff (g.coordinates copy (coverPower gap Y)) ≠ 0 →
      Continuous (fun s : Icc 0 L ↦
        (imagData t f).linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s))) :
    commonPressure (transportTangent t parameter gap 0 rate amplitude normalScale)
      (transportSource f parameter gap rate amplitude)
      (transportGeometry g gap 0 rate hrate.ne') (div_pos hL hrate).le
      (cutoff ∘ nativeTimeMap 0 rate) frequency (q, Y) =
      ((rate * amplitude / normalScale) * (referenceFrequency / frequency)) •
        commonPressure t f g hL.le cutoff referenceFrequency (parameter q, coverPower gap Y) := by
  unfold commonPressure
  apply periodizedCopies_transport_of_nonzeroCutoff
  intro copy hactive
  have hslot := current_zeroEntry_slot g gap L rate hrate cutoff hcutoff copy Y hactive
  have hlen : rate * (L / rate) = L := by field_simp
  have hab := (div_pos hL hrate).le
  have hA' := continuous_zeroEntry_interval L rate hrate.ne'
    (fun s ↦ t.linearData.coefficientAlong g copy ((parameter q, coverPower gap Y), s))
    (hA copy hactive)
  have hReal' := continuous_zeroEntry_interval L rate hrate.ne'
    (fun s ↦ (realData t f).linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s))
    (hReal copy hactive)
  have hImag' := continuous_zeroEntry_interval L rate hrate.ne'
    (fun s ↦ (imagData t f).linearData.forcingAlong g copy ((parameter q, coverPower gap Y), s))
    (hImag copy hactive)
  calc
    _ = ((rate * amplitude / normalScale) * (referenceFrequency / frequency)) •
        complexCopyPressure t f g (time_interval_mono 0 hrate hab) copy referenceFrequency
          (parameter q, coverPower gap Y) := by
      simp only [complexCopyPressure, realData_transport, imagData_transport]
      rw [copyPressure_transport (realData t f) parameter g hab gap 0 rate amplitude normalScale
          referenceFrequency frequency hrate hnormal hreference hfrequency q copy Y hA'
          hReal' hslot,
        copyPressure_transport (imagData t f) parameter g hab gap 0 rate amplitude normalScale
          referenceFrequency frequency hrate hnormal hreference hfrequency q copy Y hA'
          hImag' hslot]
      simp only [smul_add, Complex.real_smul]
      ring
    _ = _ := congrArg (((rate * amplitude / normalScale) * (referenceFrequency / frequency)) • ·)
      (interval_congr (fun a b hab ↦ complexCopyPressure t f g (a := a) (b := b) hab copy
        referenceFrequency (parameter q, coverPower gap Y)) _ _ (by ring)
        (by simpa only [zero_add] using hlen))

end Periodized

end NavierStokes.IntervalCopyTransport

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowLowPartStrip
public import NavierStokes.Unforced.CertCell.LocalModeIntegrable
public import NavierStokes.Unforced.FracCell.MeshDataAffineModes

/-!
# Modes of a time-periodic field on the rectangle of a cell: harmonic lift and integrability

A cell stores data of the cosine and sine harmonics in time of the perturbation, while the weak form
uses the complex mode of a label `ι`. `Breakdown.CertCell.CellCalculus.RowLow.Internal.lift_rect`
links the two on the rectangle `K.rect` of a cell, given `HarmonicLiftStatement`: almost everywhere
the mode is that of the cosine harmonic plus `i` times that of the sine harmonic. Most of the other
lemmas give the integrability of the modes on `K.rect`, which the later steps use.
`NavierStokes.Unforced.CertCell.RowLowPartCore` and
`NavierStokes.Unforced.CertCell.RowLowPartVolume` use these lemmas.

## Motivation

The row identity of the cell calculus writes the weak form of the linearized equation, tested
with a polynomial on one cell, as a linear functional of the finitely many data of the cell
(`Breakdown.CertCell.CellCalculus.RowLowPartStatement`). The data are made from the cosine and
sine harmonics in time of the perturbation; the weak form uses the complex mode of a label.
This module links the two on the rectangle of a cell and proves the integrability that the
later steps use. It serves the cell calculus of the cell layer (question `unforced`).

## The idea

A label `ι = (n, j)` stands for the angular index `n` and the time frequency
`labelTime ι = 2j - n`. For a field of period one in time, the mode of the label at a point
`(r, z)` of the half plane is the angular mode of index `n` of the cosine harmonic plus `i`
times that of the sine harmonic. `HarmonicLiftStatement` gives this at almost every point with
`r > 0`, and almost every point of the rectangle `[r₁, r₂] × [z₁, z₂]` of a cell has `r > 0`.
The two harmonics are fields that are locally of second order, so their velocity and gradient
modes are integrable on the rectangle, and the modes of the second derivative are integrable
with the weight `r`. The same is done for a pressure gradient of period one in time. For the
pressure mode two facts are recorded: a constant `e` subtracted from the potential subtracts
`e` times the mode of the constant one, and that mode vanishes when the angular wavenumber
`n m` is not zero. Last, the sum over all data of a cell layout is split into its eight
blocks; the row vector of a test polynomial vanishes on four of them.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.RowLow.Internal.lift_rect`: assume
  `HarmonicLiftStatement`. For every periodic field of second order `(v, G, H)`
  (`IsPeriodicSecondOrder`), every label `ι` and every cell box `K`, at almost every point of
  `K.rect` the modes `velAt m ι v`, `gradAt m ι G` and `slopeAt m ι H` equal the angular modes
  of index `ι.1` of the cosine harmonic plus `i` times those of the sine harmonic, both at the
  frequency `labelTime ι`.
* **all** `Breakdown.CertCell.CellCalculus.RowLow.Internal.pres_lift_rect`: the same for the
  modes `velAt m ι Pg` of a periodic pressure gradient `Pg` (`IsPeriodicPressure`), from
  `HarmonicPressureLiftStatement`.
* **all** `Breakdown.CertCell.CellCalculus.RowLow.Internal.gradAt_int`,
  `Breakdown.CertCell.CellCalculus.RowLow.Internal.velAt_int`,
  `Breakdown.CertCell.CellCalculus.RowLow.Internal.slopeAt_w_int`: under the hypotheses of the
  first item, `gradAt m ι G a b`, `velAt m ι v a` and `r · slopeAt m ι H a b c` are integrable
  on `K.rect`.
* **all** `Breakdown.CertCell.CellCalculus.RowLow.Internal.lw_gradAt_int`,
  `Breakdown.CertCell.CellCalculus.RowLow.Internal.lw_velAt_int`: the gradient and velocity
  modes times the weight `K.lineWeight r` of the cell basis are integrable on `K.rect`.
* **all** `Breakdown.CertCell.CellCalculus.RowLow.Internal.labelPressure_int`,
  `Breakdown.CertCell.CellCalculus.RowLow.Internal.presVel_w_int`: for a periodic pressure
  gradient, the pressure mode `labelPressure m ι Pg` is integrable on `K.rect`, and so is
  `r · velAt m ι Pg a` (the second needs `HarmonicPressureLiftStatement`).
* **general lemma** `Breakdown.CertCell.CellCalculus.RowLow.Internal.presMode_shift`,
  `Breakdown.CertCell.CellCalculus.RowLow.Internal.presMode_one`: for a gradient field `Q`,
  almost everywhere the mode of `potentialOf Q - e` is the mode of `potentialOf Q` minus `e`
  times the mode of the constant one; that mode is zero if `n m ≠ 0`.
* **general lemma** `Breakdown.CertCell.CellCalculus.RowLow.Internal.own_sum`: the sum over all data
  `d` of `ownRowVector L k freq φ d * u d` is the sum of four blocks: strain coefficients,
  velocity coefficients, gradient moments on the sides and pressure moments on the sides.

The other 9 public declarations are steps of these proofs: the split of a sum over all data
into eight blocks, inclusions and measurability of the rectangle, and the integrability of the
modes of one local field.

## Relations

The module uses the integrability of the modes of a local field of second order from
`NavierStokes.Unforced.CertCell.LocalModeIntegrable` and the modes of a potential from
`NavierStokes.Unforced.FracCell.MeshDataAffineModes`. Its lemmas are used by
`NavierStokes.Unforced.CertCell.RowLowPartSegment`,
`NavierStokes.Unforced.CertCell.RowLowPartVolume` and
`NavierStokes.Unforced.CertCell.RowLowPartCore`, which prove the row identity
(`Breakdown.CertCell.CellCalculus.rowLowPart_of_parts`), and by the assembly modules
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeafParts`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowResolved` and
`NavierStokes.Unforced.CertCell.AssemblyTopBoundCore`.

The module uses the shared lemmas `Breakdown.CertCell.CellCalculus.harmonicMode_label` of
`NavierStokes.Unforced.CertCell.CellCalculusStatements`, and `Breakdown.CertCell.even_label` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

`Breakdown.CertCell.CellCalculus.HarmonicLiftStatement` and
`Breakdown.CertCell.CellCalculus.HarmonicPressureLiftStatement` are hypotheses of these
lemmas. They are proved in `NavierStokes.Unforced.CertCell.HarmonicProfiles` and
`NavierStokes.Unforced.CertCell.HarmonicPressureLift`.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.CertCell.CellCalculus.RowLow.Internal

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

theorem datum_sum (L : CellLayout) (f : L.Datum → ℂ) :
    ∑ d, f d = (∑ i, f (Sum.inl i)) + (∑ i, f (Sum.inr (Sum.inl i))) + (∑ i, f (Sum.inr (Sum.inr (Sum.inl i))))
      + (∑ i, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
      + (∑ i, f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
      + (∑ i, f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))
      + (∑ i, f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))
      + (∑ i, f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))) := by
  simp only [CellLayout.Datum, CellDatum, Fintype.sum_sum_type]
  ring

/-- The sum over all data `d` of `ownRowVector L k freq φ d * u d` is the sum of four blocks. They
are the strain coefficients with `ownStrainRow`, the velocity coefficients with `ownVelocityRow`,
the gradient moments on the sides with `sideGradRow` and the pressure moments on the sides with
`sidePresRow`. -/
theorem own_sum (L : CellLayout) (k freq : ℝ) (φ : Fin 3 → CellPoly) (u : L.Datum → ℂ) :
    ∑ d, ownRowVector L k freq φ d * u d =
      (∑ i : L.modes × Fin 3 × Fin 3 × Fin (L.degCoef + 1) × Fin (L.degCoef + 1),
          ownStrainRow L k φ i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 * u (Sum.inl i))
      + (∑ i : L.modes × Fin 3 × Fin L.degCoef × Fin L.degCoef,
          ownVelocityRow L freq φ i.2.1 i.2.2.1 i.2.2.2 * u (Sum.inr (Sum.inl i)))
      + (∑ i : L.modes × Fin L.segCount × Fin 3 × Fin (L.degSide + 1),
          sideGradRow L φ i.2.1 i.2.2.1 i.2.2.2 * u (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
      + (∑ i : L.modes × Fin L.presCount × Fin L.degSide,
          sidePresRow L φ i.2.1 i.2.2 * u (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) := by
  rw [datum_sum]
  simp only [ownRowVector, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]

theorem rect_sub_strip {K : CellBox} (hK : IsCellBox K) : K.rect ⊆ Icc 0 K.r₂ ×ˢ Icc K.z₁ K.z₂ := by
  rintro p ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨hK.r_order.1.trans h1, h2⟩, h3⟩

theorem rect_sub_square {K : CellBox} (hK : IsCellBox K) : K.rect ⊆ Icc 0 (max K.r₂ K.z₂) ×ˢ Icc (-(max K.r₂ K.z₂)) (max K.r₂ K.z₂) := by
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨⟨hK.r_order.1.trans h1, h2.trans (le_max_left _ _)⟩, ?_, h4.trans (le_max_right _ _)⟩
  have := hK.z_order.1
  have : 0 ≤ max K.r₂ K.z₂ := (hK.z_order.1.trans hK.z_order.2.le).trans (le_max_right _ _)
  linarith

theorem third_weighted_int {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hL : IsLocalSecondOrderField v G H) (m : ℕ) (n : ℤ)
    (a b c : Fin 3) {K : CellBox} (hK : IsCellBox K) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * modeThird m n H a b c p) K.rect := by
  have h := Breakdown.FracInternal.MeshDataAffineModes.weighted_strip
    (loc_H hL.measurable_second hL.second_two)
    (Breakdown.FracInternal.MeshDataAffineModes.thirdKernel m n a b c)
    (Breakdown.FracInternal.MeshDataAffineModes.thirdKernel_cont m n a b c)
    (Breakdown.FracInternal.MeshDataAffineModes.thirdKernel_bound m n a b c)
    (Breakdown.FracInternal.MeshDataAffineModes.thirdKernel_per m n a b c) (max K.r₂ K.z₂)
  exact (h.mono_set (rect_sub_square hK)).congr_fun
    (fun p _ => by rw [Breakdown.FracInternal.MeshDataAffineModes.modeThird_k]) (CellCert.CellAnalysis.rect_meas K)

theorem grad_int {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hL : IsLocalSecondOrderField v G H) (m : ℕ) (n : ℤ)
    (a b : Fin 3) {K : CellBox} (hK : IsCellBox K) : IntegrableOn (gradMode m n G a b) K.rect :=
  ((localModeStripIntegrable m v G H hL n K.r₂ K.z₁ K.z₂).2 a b).mono_set (rect_sub_strip hK)

theorem vel_int {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hL : IsLocalSecondOrderField v G H) (m : ℕ) (n : ℤ)
    (a : Fin 3) {K : CellBox} (hK : IsCellBox K) :
    IntegrableOn (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) K.rect :=
  ((localModeStripIntegrable m v G H hL n K.r₂ K.z₁ K.z₂).1 a).mono_set (rect_sub_strip hK)

/-- If `HarmonicLiftStatement` holds, the modes of a periodic field of second order on a cell are
angular modes of its cosine and sine harmonics. Precisely, for `(v, G, H)` with
`IsPeriodicSecondOrder`, every label `ι` and every valid cell box `K`, at almost every point of
`K.rect` the modes `velAt m ι v`, `gradAt m ι G` and `slopeAt m ι H` equal the angular modes of
index `ι.1` of the cosine harmonic plus `i` times those of the sine harmonic, both at the frequency
`labelTime ι`. -/
theorem lift_rect (h1 : HarmonicLiftStatement) {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hv : IsPeriodicSecondOrder v G H) (m : ℕ) (ι : ℤ × ℤ)
    {K : CellBox} (hK : IsCellBox K) :
    ∀ᵐ p ∂(volume.restrict K.rect),
      (∀ a, velAt m ι v a p = modeVec m ι.1 (harmonicCos (labelTime ι) v) p.1 p.2 a
          + Complex.I * modeVec m ι.1 (harmonicSin (labelTime ι) v) p.1 p.2 a) ∧
      (∀ a b, gradAt m ι G a b p = gradMode m ι.1 (harmonicCos (labelTime ι) G) a b p
          + Complex.I * gradMode m ι.1 (harmonicSin (labelTime ι) G) a b p) ∧
      (∀ a b c, slopeAt m ι H a b c p = modeThird m ι.1 (harmonicCos (labelTime ι) H) a b c p
          + Complex.I * modeThird m ι.1 (harmonicSin (labelTime ι) H) a b c p) := by
  have h := (h1 m v G H hv (labelTime ι)).2.2 ι.1 (even_label ι)
  rw [harmonicMode_label] at h
  filter_upwards [ae_restrict_of_ae h, CellCert.CellAnalysis.ae_rect_pos _ hK] with p hp h0
  exact hp h0

/-- If `HarmonicPressureLiftStatement` holds, the modes `velAt m ι Pg` of a periodic pressure
gradient `Pg` are angular modes of its harmonics. Precisely, for `Pg` with `IsPeriodicPressure`,
every label `ι` and every valid cell box `K`, at almost every point of `K.rect` they equal the
angular modes of index `ι.1` of the cosine harmonic plus `i` times those of the sine harmonic, both
at the frequency `labelTime ι`. -/
theorem pres_lift_rect (h2 : HarmonicPressureLiftStatement) {Pg : ℝ → Space → Space} (hp : IsPeriodicPressure Pg)
    (m : ℕ) (ι : ℤ × ℤ) {K : CellBox} (hK : IsCellBox K) :
    ∀ᵐ p ∂(volume.restrict K.rect), ∀ a, velAt m ι Pg a p
      = modeVec m ι.1 (harmonicCos (labelTime ι) Pg) p.1 p.2 a
          + Complex.I * modeVec m ι.1 (harmonicSin (labelTime ι) Pg) p.1 p.2 a := by
  have h := h2 m Pg hp (labelTime ι) ι.1 (even_label ι)
  rw [harmonicMode_label] at h
  filter_upwards [ae_restrict_of_ae h, CellCert.CellAnalysis.ae_rect_pos _ hK] with p hp h0
  exact hp h0

section Lift

variable (h1 : HarmonicLiftStatement) {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hv : IsPeriodicSecondOrder v G H) (m : ℕ) (ι : ℤ × ℤ)
    {K : CellBox} (hK : IsCellBox K)

include h1 hv hK

theorem gradAt_int (a b : Fin 3) : IntegrableOn (gradAt m ι G a b) K.rect := by
  obtain ⟨hc, hs, -⟩ := h1 m v G H hv (labelTime ι)
  refine ((grad_int hc m ι.1 a b hK).add ((grad_int hs m ι.1 a b hK).const_mul Complex.I)).congr ?_
  filter_upwards [lift_rect h1 hv m ι hK] with p hp
  exact (hp.2.1 a b).symm

theorem velAt_int (a : Fin 3) : IntegrableOn (fun p => velAt m ι v a p) K.rect := by
  obtain ⟨hc, hs, -⟩ := h1 m v G H hv (labelTime ι)
  refine ((vel_int hc m ι.1 a hK).add ((vel_int hs m ι.1 a hK).const_mul Complex.I)).congr ?_
  filter_upwards [lift_rect h1 hv m ι hK] with p hp
  exact (hp.1 a).symm

theorem slopeAt_w_int (a b c : Fin 3) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * slopeAt m ι H a b c p) K.rect := by
  obtain ⟨hc, hs, -⟩ := h1 m v G H hv (labelTime ι)
  refine ((third_weighted_int hc m ι.1 a b c hK).add
    ((third_weighted_int hs m ι.1 a b c hK).const_mul Complex.I)).congr ?_
  filter_upwards [lift_rect h1 hv m ι hK] with p hp
  rw [hp.2.2 a b c, Pi.add_apply]
  ring

theorem lw_gradAt_int (a b : Fin 3) :
    IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * gradAt m ι G a b p) K.rect := by
  obtain ⟨hc, hs, -⟩ := h1 m v G H hv (labelTime ι)
  refine (((localModeIntegrable m _ _ _ hc K hK ι.1 a).2 b).add
    (((localModeIntegrable m _ _ _ hs K hK ι.1 a).2 b).const_mul Complex.I)).congr ?_
  filter_upwards [lift_rect h1 hv m ι hK] with p hp
  rw [hp.2.1 a b, Pi.add_apply]
  ring

theorem lw_velAt_int (a : Fin 3) :
    IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * velAt m ι v a p) K.rect := by
  obtain ⟨hc, hs, -⟩ := h1 m v G H hv (labelTime ι)
  refine (((localModeIntegrable m _ _ _ hc K hK ι.1 a).1).add
    (((localModeIntegrable m _ _ _ hs K hK ι.1 a).1).const_mul Complex.I)).congr ?_
  filter_upwards [lift_rect h1 hv m ι hK] with p hp
  rw [hp.1 a, Pi.add_apply]
  ring

end Lift

section Pressure

variable (h2 : HarmonicPressureLiftStatement) {Pg : ℝ → Space → Space} (hp : IsPeriodicPressure Pg) (m : ℕ)
    (ι : ℤ × ℤ) {K : CellBox} (hK : IsCellBox K)

theorem pres_int_of (Q : Space → Space) (hQ : IsGradientField Q) (n : ℤ) :
    IntegrableOn (fun p : ℝ × ℝ => presMode m n (potentialOf Q) p.1 p.2) K.rect := by
  have h := (MeshDataAffineModes.gradient_modes_integrable m Q hQ n 0 K.r₁ K.r₂ K.z₁ K.z₂).1
  simp only [sub_zero] at h
  exact h

include hp in
theorem labelPressure_int : IntegrableOn (labelPressure m ι Pg) K.rect :=
  (pres_int_of m (harmonicCos (labelTime ι) Pg) (hp.harmonic_gradient _).1 ι.1).add
    ((pres_int_of m (harmonicSin (labelTime ι) Pg) (hp.harmonic_gradient _).2 ι.1).const_mul Complex.I)

include h2 hp hK in
theorem presVel_w_int (a : Fin 3) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * velAt m ι Pg a p) K.rect := by
  have hc := (MeshDataAffineModes.gradient_modes_integrable m _ (hp.harmonic_gradient (labelTime ι)).1 ι.1 0
    K.r₁ K.r₂ K.z₁ K.z₂).2 a
  have hs := (MeshDataAffineModes.gradient_modes_integrable m _ (hp.harmonic_gradient (labelTime ι)).2 ι.1 0
    K.r₁ K.r₂ K.z₁ K.z₂).2 a
  refine (hc.add (hs.const_mul Complex.I)).congr ?_
  filter_upwards [pres_lift_rect h2 hp m ι hK] with p hq
  rw [hq a, Pi.add_apply]
  ring

theorem presMode_shift (Q : Space → Space) (hQ : IsGradientField Q) (n : ℤ) (e : ℝ) :
    ∀ᵐ p : ℝ × ℝ, presMode m n (fun y => potentialOf Q y - e) p.1 p.2
      = presMode m n (potentialOf Q) p.1 p.2 - (e : ℂ) * presMode m n (fun _ => 1) 0 0 := by
  have hQQ : (1 : ℝ) • Q + (0 : ℝ) • Q = Q := by simp
  have hC : potentialOf ((1 : ℝ) • Q + (0 : ℝ) • Q) =ᵐ[volume]
      fun y => (1 : ℝ) * potentialOf Q y + (0 : ℝ) * potentialOf Q y + 0 := by
    rw [hQQ]
    exact Filter.Eventually.of_forall (fun y => by simp)
  have h := MeshDataAffineModes.gradient_modes_affine m Q Q hQ hQ 1 0 0 0 0 e hC n
  rw [hQQ] at h
  filter_upwards [h] with p hp
  rw [hp.1]
  simp only [sub_zero]
  have : presMode m n (fun _ => (1 : ℝ)) p.1 p.2 = presMode m n (fun _ => 1) 0 0 := rfl
  rw [this]
  push_cast
  ring

end Pressure

theorem presMode_one (m : ℕ) (n : ℤ) (h : (n : ℝ) * m ≠ 0) : presMode m n (fun _ => 1) 0 0 = 0 := by
  unfold presMode azimuth
  have hw : ((n : ℂ) * (m : ℂ)) ≠ 0 := by exact_mod_cast h
  have hc : (-((n : ℂ) * (m : ℂ)) * Complex.I) ≠ 0 := mul_ne_zero (neg_ne_zero.2 hw) Complex.I_ne_zero
  have e1 : (fun θ : ℝ => Complex.exp (-(((n : ℝ) * m * θ : ℝ) : ℂ) * Complex.I) * (((1 : ℝ)) : ℂ)) =
      fun θ : ℝ => Complex.exp ((-((n : ℂ) * (m : ℂ)) * Complex.I) * (θ : ℂ)) := by
    funext θ
    push_cast
    ring_nf
  rw [e1, integral_exp_mul_complex hc]
  have e2 : (-((n : ℂ) * (m : ℂ)) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
      ((-(n * (m : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [e2, Complex.exp_int_mul_two_pi_mul_I]
  simp

end Breakdown.CertCell.CellCalculus.RowLow.Internal

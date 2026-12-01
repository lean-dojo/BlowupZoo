/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTorus
public import NavierStokes.Unforced.CertCell.AssemblyTrueRegularParts
public import NavierStokes.Unforced.CertCell.OwnSolidOrbit

/-!
# The long piece of the row expansion

The long part of the given profile is known only through a pointwise bound, and it enters the row
identity as the long piece. The main result is `Breakdown.CertCell.Assembly.longPieceBound_holds`:
under `RowConditions` and `RowFunctionalConditions`, the inverse weighted square of the long piece,
for the Gram matrix scaled by `longRowCost`, is at most the sum of the long allowances. The proof
uses the inequality of Bessel on the torus of time and angle.
`NavierStokes.Unforced.CertCell.CellLayerClosed` passes the theorem to
`Breakdown.CertCell.Assembly.rowMomentExpansion_of_parts`.

## Motivation

On a cell the given profile is split into a polynomial model, a high part, a long part and a
rest. The long part has only harmonics of large angular index and is known only through a
pointwise bound. Its couplings with the modes of the perturbation enter the row identity as
the long piece. This module bounds the piece. It serves the cell calculus of the chain from a
cell system (question `unforced`): the row moment expansion.

## The idea

The long piece of a row with label `ℓ` is the moment, against the test of the row, of
`∑_ι' (curl of the mode ι') × (long velocity)_{ℓ-ι'} + (long vorticity)_{ℓ-ι'} × (velocity of
the mode ι')` (`longCouplingVec`). At a point of the half plane this is the Fourier coefficient
`ℓ`, in time and angle, of the product of a trigonometric polynomial with the long fields on
the orbit of the point. The long fields are bounded on the orbit by `errVelocity` and
`errVorticity`, so the inequality of Bessel gives
`∑_ℓ |longCouplingVec_ℓ|² ≤ 2 errVelocity² ∑_ι |curl_ι|² + 2 errVorticity² ∑_ι |v_ι|²`. The
long fields have no label with first index of absolute value at most twice the cut. So a row
with a low label sees only sources with high labels, which allows two different costs for low
and high rows. The norm of a vector of moments in the inverse scaled Gram matrix is at most
the weighted `L²` norm of the function.

## Main results

* **all** `Breakdown.CertCell.Assembly.longPieceBound_holds`: the proposition
  `LongPieceBoundHolds`. Its hypotheses are `CellStatesIn`, `AssemblyRegular`,
  `TrueFieldRegular`, `RowConditions` and `RowFunctionalConditions`. For every cell and cell
  tuple, the inverse weighted square of the long piece for the Gram matrix scaled by
  `longRowCost` is at most the sum of the long allowances of the resolved modes, the band
  modes and the deactivated sources.
* **all** `Breakdown.CertCell.Assembly.Internal.LongPart.long_parseval`: under
  `CellCalculusConditions`, for a valid mesh and `azimuthOrder ≥ 1`, at almost every point of
  the cell and for all finite sets `S`, `T` of labels:
  `∑_{ℓ ∈ T} |longCouplingVec S ℓ|² ≤ 2 errVelocity² ∑_{ι ∈ S} modeCurlSq ι +
  2 errVorticity² ∑_{ι ∈ S} modeVelSq ι`.
* **all** `Breakdown.CertCell.Assembly.Internal.LongPart.long_class_split`: from that bound,
  with weights `uL` on low rows and `uH` on the other rows, the weighted sum over the rows is
  at most the sum over the sources `ι` of `2 uH` for a low source and `2 (uL + uH)` for the
  others, times `errVelocity² modeCurlSq ι + errVorticity² modeVelSq ι`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.LongPart.fiber_coefficients`: for a field
  that is continuous off the axis and off the plane `z = 0` and bounded by `e` on a set that
  contains the orbit of a point `p` with `r > 0` and `z ≠ 0`, there is a function on the torus
  of time and angle, integrable, of norm at most `e`, whose coefficients are the modes of the
  field at `p`.
* **definition** `Breakdown.CertCell.Assembly.Internal.LongPart.longCouplingVec`: the sum
  over the sources `ι'` in a finite set of the coupling of the mode `ι'` with the long
  velocity and vorticity at the label `ℓ - ι'`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.LongPart.weighted_pair_integrable`: if
  `∑_c |g_c|² ≤ Bd` almost everywhere on a cell box, `r Bd` is integrable and `φ` is
  continuous, then `r ∑_c g_c conj(φ_c)` is integrable on the rectangle.
* **all** `Breakdown.CertCell.Assembly.Internal.LongPart.label_coefficient_measurable`: the
  modes of such a field are measurable on every cell of a valid mesh.

And 13 further lemmas and definitions: the conjugate of the label phase, the values of a
field on an orbit, the set `offAxisPoints`, measurability of `crossVec`, and the modes of a
profile written with `curlOfU` and `velOfU`.

## Relations

`Breakdown.CertCell.Assembly.LongPieceBoundHolds`, `longPiece` and `longAllowance` are stated
in `NavierStokes.Unforced.CertCell.AssemblyRowParts`; the split of the given profile is
`IsCellModelSplit` of `NavierStokes.Unforced.CertCell.StatementDefs`. The inequality of
Bessel for products on the torus comes from
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTorus`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` passes `longPieceBound_holds` to
`Breakdown.CertCell.Assembly.rowMomentExpansion_of_parts`.

The module uses the shared lemma `Breakdown.CertCell.Assembly.scaled_rows_le` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestTests`.

## What stays open

The split of the given profile with the bounds `errVelocity`, `errVorticity` of the long part
and the vanishing of its low labels (`model_split` in `CellCalculusConditions`) is a
hypothesis on the entries of a cell system.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

namespace LongPart

open Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation TorusMean CellCert.CellAnalysis CellCert.CellFormula
  CellCalculus Coercive.StretchInternal Coupling

theorem coef_fiber (m : ℕ) (α : ℤ × ℤ) (X : ℝ → Space → Space) (p : ℝ × ℝ) (a : Fin 3) :
    coefOf m α (fun τ φ => ((fibVel X (planePoint p) τ φ a : ℝ) : ℂ)) = labelVel m α X p a := by
  simp only [coefOf, torusMean, labelVel, modeVel, modeAverage, fibVel, conj_phase_eq, zero_add]

def offAxisPoints : Set (ℝ × Space) :=
  {z | 0 < CellCert.CellAnalysis.cylRadius z.2 ∧ CellCert.CellAnalysis.cylHeight z.2 ≠ 0}

theorem offAxisPoints_open : IsOpen offAxisPoints := by
  have h1 : Continuous (fun z : ℝ × Space => CellCert.CellAnalysis.cylRadius z.2) := by
    unfold CellCert.CellAnalysis.cylRadius
    fun_prop
  have h2 : Continuous (fun z : ℝ × Space => CellCert.CellAnalysis.cylHeight z.2) := by
    unfold CellCert.CellAnalysis.cylHeight
    fun_prop
  exact (isOpen_lt continuous_const h1).inter (isOpen_ne_fun h2 continuous_const)

theorem orbit_offAxis (p : ℝ × ℝ) (hp1 : 0 < p.1) (hp2 : p.2 ≠ 0) (τ φ : ℝ) :
    (τ, axialRot φ (planePoint p)) ∈ offAxisPoints :=
  ⟨by rw [orbit_radius φ p hp1.le]; exact hp1, by rw [orbit_height]; exact hp2⟩

theorem fiber_continuous {X : ℝ → Space → Space} (hX : ContinuousOn (fun z : ℝ × Space => X z.1 z.2) offAxisPoints)
    (p : ℝ × ℝ) (hp1 : 0 < p.1) (hp2 : p.2 ≠ 0) (a : Fin 3) :
    Continuous (fun z : ℝ × ℝ => ((fibVel X (planePoint p) z.1 z.2 a : ℝ) : ℂ)) := by
  have hg : Continuous (fun z : ℝ × ℝ => (z.1, axialRot z.2 (planePoint p))) := by
    unfold axialRot
    fun_prop
  have hV : Continuous (fun z : ℝ × ℝ => X z.1 (axialRot z.2 (planePoint p))) :=
    hX.comp_continuous hg (fun z => orbit_offAxis p hp1 hp2 z.1 z.2)
  exact rotated_coord_continuous _ hV a

/-- For `X` continuous off the axis and off the plane `z = 0`, the modes of `X` at `p` are the
coefficients of a bounded function on the torus of time and angle. Precisely, if `|X| ≤ e` on a set
that contains the orbit of `p` under the rotations about the axis, with `r > 0` and `z ≠ 0` at `p`,
there is `E(τ, φ)` with integrable components `E_a` and `|E|² ≤ e²` such that
`coefOf m α E_a = labelVel m α X p a` for all `α`, `a`. -/
theorem fiber_coefficients (m : ℕ) (X : ℝ → Space → Space)
    (hX : ContinuousOn (fun z : ℝ × Space => X z.1 z.2) offAxisPoints)
    (S : Set Space) {e : ℝ} (he : 0 ≤ e) (hb : ∀ σ, ∀ y ∈ S, ‖X σ y‖ ≤ e) (p : ℝ × ℝ) (hp1 : 0 < p.1)
    (hp2 : p.2 ≠ 0) (hS : ∀ φ, axialRot φ (planePoint p) ∈ S) :
    ∃ E : ℝ → ℝ → Fin 3 → ℂ, (∀ a, IsTorusIntegrable (fun τ φ => E τ φ a)) ∧
      (∀ τ φ, ∑ a, ‖E τ φ a‖ ^ 2 ≤ e ^ 2) ∧
      ∀ α a, coefOf m α (fun τ φ => E τ φ a) = labelVel m α X p a := by
  refine ⟨fun τ φ a => ((fibVel X (planePoint p) τ φ a : ℝ) : ℂ), ?_, ?_, fun α a => coef_fiber m α X p a⟩
  · intro a
    refine torusIntegrable_of_continuous (fiber_continuous hX p hp1 hp2 a) ⟨e, fun τ φ => ?_⟩
    have h1 : ‖((fibVel X (planePoint p) τ φ a : ℝ) : ℂ)‖ ^ 2 ≤ e ^ 2 := by
      refine le_trans (Finset.single_le_sum (f := fun a => ‖((fibVel X (planePoint p) τ φ a : ℝ) : ℂ)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ a)) ?_
      rw [Coercive.StretchInternal.fibVel_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb τ _ (hS φ)) 2
    exact (abs_le_of_sq_le_sq' h1 he).2
  · intro τ φ
    rw [Coercive.StretchInternal.fibVel_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb τ _ (hS φ)) 2

/-- For `X` continuous off the axis and off the plane `z = 0`, the modes `labelVel m α X p a` are
measurable in `p` on every cell of a valid mesh. Measurable is meant up to a null set. -/
theorem label_coefficient_measurable (m : ℕ) (X : ℝ → Space → Space)
    (hX : ContinuousOn (fun z : ℝ × Space => X z.1 z.2) offAxisPoints) (M : CellMesh) (hM : IsCellMesh M)
    (K : Fin M.count) (α : ℤ × ℤ) (a : Fin 3) :
    AEStronglyMeasurable (fun p => labelVel m α X p a) (volume.restrict (M.box K).rect) := by
  have hs : MeasurableSet offAxisPoints := offAxisPoints_open.measurableSet
  set Y : ℝ → Space → Space := fun σ y => offAxisPoints.indicator (fun z : ℝ × Space => X z.1 z.2) (σ, y) with hYdef
  have hY : AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) volume :=
    (aestronglyMeasurable_indicator_iff hs).2 (hX.aestronglyMeasurable hs)
  have h1 := (TrueRegular.aesm_modeVel_plane hY (labelHarmonic m α) a).mono_ac
    (TrueRegular.restrict_ac (rect_ae_le_halfPlane (hM.box_valid K)))
  refine h1.congr ?_
  filter_upwards [ae_own_point M hM K, ae_off_plane (M.box K)] with p hown hp2
  have e : (fun τ φ i => axialRot (-φ) (Y (0 + τ) (axialRot φ (planePoint p))) i)
      = (fun τ φ i => axialRot (-φ) (X (0 + τ) (axialRot φ (planePoint p))) i) := by
    funext τ φ i
    simp only [hYdef, Set.indicator_of_mem (orbit_offAxis p hown.1 hp2 (0 + τ) φ)]
  simp only [labelVel, modeVel]
  rw [e]

/-- On the rectangle of a valid cell box, `r ∑_c g_c conj(φ_c)` is integrable if `∑_c |g_c|² ≤ Bd`
almost everywhere, `r Bd` is integrable and `φ` is continuous. Here `g` is measurable up to a null
set, and `r` is the first coordinate of the point. -/
theorem weighted_pair_integrable {B : CellBox} (hB : IsCellBox B) {g φ : ℝ × ℝ → Fin 3 → ℂ} {Bd : ℝ × ℝ → ℝ}
    (hg : ∀ c, AEStronglyMeasurable (fun p => g p c) (volume.restrict B.rect))
    (hBd : IntegrableOn (fun p => p.1 * Bd p) B.rect)
    (hle : ∀ᵐ p ∂(volume.restrict B.rect), ∑ c, ‖g p c‖ ^ 2 ≤ Bd p)
    (hφ : ∀ c, Continuous (fun p => φ p c)) :
    IntegrableOn (fun p => (p.1 : ℂ) * ∑ c, g p c * (starRingEnd ℂ) (φ p c)) B.rect := by
  have hb : ∀ c, ∃ M, ∀ p ∈ B.rect, ‖φ p c‖ ≤ M := fun c =>
    (CellCert.CellAnalysis.rect_compact B).exists_bound_of_continuousOn (hφ c).continuousOn
  choose M hM using hb
  set Cφ := ∑ c, |M c| with hCφ
  have hφb : ∀ p ∈ B.rect, ∀ c, ‖φ p c‖ ≤ Cφ := fun p hp c =>
    (hM c p hp).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun c => |M c|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ c)))
  have hC0 : 0 ≤ Cφ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hp1 : IntegrableOn (fun p : ℝ × ℝ => p.1) B.rect := integrableOn_rect_of_continuous continuous_fst
  refine Integrable.mono' ((hp1.const_mul (3 * Cφ)).add (hBd.const_mul Cφ)) ?_ ?_
  · refine (Complex.continuous_ofReal.comp continuous_fst).aestronglyMeasurable.mul ?_
    exact Finset.aestronglyMeasurable_fun_sum _ (fun c _ => (hg c).mul
      (Complex.continuous_conj.comp (hφ c)).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem (CellCert.CellAnalysis.rect_meas B), hle] with p hp hpl
    have hp0 : 0 ≤ p.1 := CellCert.CellAnalysis.fst_nonneg _ hB hp
    have hs : ‖∑ c, g p c * (starRingEnd ℂ) (φ p c)‖ ≤ Cφ * (3 + ∑ c, ‖g p c‖ ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ c, ‖g p c * (starRingEnd ℂ) (φ p c)‖ ≤ ∑ c, Cφ * (1 + ‖g p c‖ ^ 2) := by
            refine Finset.sum_le_sum (fun c _ => ?_)
            rw [norm_mul, Complex.norm_conj]
            have h1 : ‖g p c‖ ≤ 1 + ‖g p c‖ ^ 2 := by nlinarith [sq_nonneg (‖g p c‖ - 1), norm_nonneg (g p c)]
            calc ‖g p c‖ * ‖φ p c‖ ≤ (1 + ‖g p c‖ ^ 2) * Cφ :=
                  mul_le_mul h1 (hφb p hp c) (norm_nonneg _) (by positivity)
              _ = Cφ * (1 + ‖g p c‖ ^ 2) := by ring
        _ = Cφ * (3 + ∑ c, ‖g p c‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0]
    have h3 : Cφ * (3 + ∑ c, ‖g p c‖ ^ 2) ≤ Cφ * (3 + Bd p) := mul_le_mul_of_nonneg_left (by linarith) hC0
    calc p.1 * ‖∑ c, g p c * (starRingEnd ℂ) (φ p c)‖ ≤ p.1 * (Cφ * (3 + Bd p)) :=
          mul_le_mul_of_nonneg_left (hs.trans h3) hp0
      _ = 3 * Cφ * p.1 + Cφ * (p.1 * Bd p) := by ring

section Pointwise

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

/-- The sum over the sources `ι'` in a finite set of the coupling of the mode `ι'` with the long
velocity and vorticity at the label `ℓ - ι'`. -/
def longCouplingVec (K : Fin D.mesh.count) (S : Finset (ℤ × ℤ)) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (ℓ : ℤ × ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ := fun c =>
  ∑ ι' ∈ S, crossVec (bandProfile D ι' v G p) (longVelocity D R K (ℓ - ι') p) (longVorticity D R K (ℓ - ι') p) c

/-- If `CellCalculusConditions` holds, the mesh is valid and `D.azimuthOrder ≥ 1`, the sum over the
rows of `|longCouplingVec|²` is bounded by the source modes. At almost every point `p` of the cell
`K` and for all finite sets `S`, `T` of labels, `∑_{ℓ ∈ T} |longCouplingVec S ℓ p|² ≤ 2 errVelocity²
∑_{ι ∈ S} modeCurlSq ι p + 2 errVorticity² ∑_{ι ∈ S} modeVelSq ι p`. The constants `errVelocity` and
`errVorticity` are those of `R.long K`. -/
theorem long_parseval (hCC : CellCalculusConditions D R) (hmesh : IsCellMesh D.mesh) (hm : 1 ≤ D.azimuthOrder)
    (K : Fin D.mesh.count) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) :
    ∀ᵐ p ∂(volume.restrict (D.mesh.box K).rect), ∀ S T : Finset (ℤ × ℤ),
      ∑ ℓ ∈ T, ∑ c, ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2
        ≤ 2 * (R.long K).errVelocity ^ 2 * ∑ ι ∈ S, modeCurlSq D ι G p
          + 2 * (R.long K).errVorticity ^ 2 * ∑ ι ∈ S, modeVelSq D ι v p := by
  have hK := hmesh.box_valid K
  have hsp := hCC.model_split K
  obtain ⟨heW, heO, _, _⟩ := hsp.long_nonneg
  filter_upwards [ae_own_point D.mesh hmesh K, ae_off_plane (D.mesh.box K),
    ae_restrict_mem (CellCert.CellAnalysis.rect_meas (D.mesh.box K))] with p hown hp2 hp
  have hsol : ∀ φ, axialRot φ (planePoint p) ∈ ownSolid D.mesh.box K :=
    orbit_mem_ownSolid D.mesh.box K hK p hp hown.1 hown.2
  obtain ⟨EW, hWi, hWb, hWc⟩ := fiber_coefficients D.azimuthOrder (R.long K).velocity hsp.long_regular.1
    (ownSolid D.mesh.box K) heW hsp.velocity.long_bound p hown.1 hp2 hsol
  obtain ⟨EO, hOi, hOb, hOc⟩ := fiber_coefficients D.azimuthOrder (R.long K).vorticity hsp.long_regular.2.1
    (ownSolid D.mesh.box K) heO hsp.vorticity.long_bound p hown.1 hp2 hsol
  intro S T
  have h := cross_coef_sum_le D.azimuthOrder hm S T (fun ι => bandProfile D ι v G p) EW EO hWi hOi _ _ hWb hOb
  simp only [hWc, hOc, curl_band_eq, vel_band_eq] at h
  exact h

open Classical in
/-- A weighted form of the bound of `longCouplingVec` by the source modes, with the weight `uL` on
low rows and `uH` on the other rows. Assume `CellCalculusConditions` and, at a point `p`, for every
finite `S'`: `∑_{ℓ ∈ T} |longCouplingVec S' ℓ p|² ≤ 2 errVelocity² ∑_{ι ∈ S'} modeCurlSq ι p + 2
errVorticity² ∑_{ι ∈ S'} modeVelSq ι p`. Then for `uL, uH ≥ 0` the sum over `ℓ ∈ T` of the weight of
`ℓ` times `|longCouplingVec S ℓ p|²` is at most the sum over `ι ∈ S` of `2 uH` for a low `ι` and
`2 (uL + uH)` for the others, times `errVelocity² modeCurlSq ι p + errVorticity² modeVelSq ι p`. -/
theorem long_class_split (hCC : CellCalculusConditions D R) (K : Fin D.mesh.count) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (S T : Finset (ℤ × ℤ)) (uL uH : ℝ) (huL : 0 ≤ uL) (huH : 0 ≤ uH)
    (p : ℝ × ℝ)
    (hP : ∀ S' : Finset (ℤ × ℤ), ∑ ℓ ∈ T, ∑ c, ‖longCouplingVec D R K S' v G ℓ p c‖ ^ 2
        ≤ 2 * (R.long K).errVelocity ^ 2 * ∑ ι ∈ S', modeCurlSq D ι G p
          + 2 * (R.long K).errVorticity ^ 2 * ∑ ι ∈ S', modeVelSq D ι v p) :
    ∑ ℓ ∈ T, (if (R.long K).IsLowLabel ℓ then uL else uH) * ∑ c, ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2
      ≤ ∑ ι ∈ S, 2 * (if (R.long K).IsLowLabel ι then uH else uL + uH)
          * ((R.long K).errVelocity ^ 2 * modeCurlSq D ι G p + (R.long K).errVorticity ^ 2 * modeVelSq D ι v p) := by
  set SH := S.filter (fun ι => ¬ (R.long K).IsLowLabel ι) with hSH
  have hlow : ∀ ℓ, (R.long K).IsLowLabel ℓ → ∀ c,
      longCouplingVec D R K S v G ℓ p c = longCouplingVec D R K SH v G ℓ p c := by
    intro ℓ hℓ c
    unfold longCouplingVec
    rw [hSH, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    by_cases hι : (R.long K).IsLowLabel ι
    · rw [ite_eq_right (not_not.2 hι)]
      have hι' := hι
      unfold CellModelLong.IsLowLabel at hℓ hι'
      have hlab : |(ℓ - ι).1| ≤ 2 * ((R.long K).cut : ℤ) := by
        rw [Prod.fst_sub]
        obtain ⟨a1, a2⟩ := abs_le.1 hℓ
        obtain ⟨b1, b2⟩ := abs_le.1 hι'
        exact abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨h1, h2, _, _⟩ := (hCC.model_split K).long_modes (ℓ - ι) hlab p
      have e1 : longVelocity D R K (ℓ - ι) p = 0 := funext h1
      have e2 : longVorticity D R K (ℓ - ι) p = 0 := funext h2
      rw [e1, e2, crossVec_zero_zero]
    · rw [ite_eq_left hι]
  have hX0 : ∀ S' ℓ, 0 ≤ ∑ c, ‖longCouplingVec D R K S' v G ℓ p c‖ ^ 2 := fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hterm : ∀ ℓ ∈ T, (if (R.long K).IsLowLabel ℓ then uL else uH) * ∑ c, ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2
      ≤ uL * ∑ c, ‖longCouplingVec D R K SH v G ℓ p c‖ ^ 2 + uH * ∑ c, ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2 := by
    intro ℓ _
    by_cases hℓ : (R.long K).IsLowLabel ℓ
    · rw [ite_eq_left hℓ]
      have e : ∑ c, ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2 = ∑ c, ‖longCouplingVec D R K SH v G ℓ p c‖ ^ 2 :=
        Finset.sum_congr rfl (fun c _ => by rw [hlow ℓ hℓ c])
      rw [← e]
      nlinarith [mul_nonneg huH (hX0 S ℓ)]
    · rw [ite_eq_right hℓ]
      nlinarith [mul_nonneg huL (hX0 SH ℓ)]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  refine hsum.trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hP SH) huL) (mul_le_mul_of_nonneg_left (hP S) huH))
    (le_of_eq ?_)
  rw [hSH, Finset.sum_filter, Finset.sum_filter]
  simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ι _ => ?_)
  by_cases h : (R.long K).IsLowLabel ι
  · simp only [h, not_true_eq_false, ite_false, ite_true]
    ring
  · simp only [h, not_false_eq_true, ite_false, ite_true]
    ring

end Pointwise


end LongPart

end Internal

open Coupling CellCert.CellAnalysis CellCert.CellFormula CellCalculus _root_.Breakdown.CertCell.Assembly.Internal
  _root_.Breakdown.CertCell.Assembly.Internal.LongPart

/-- The long piece of the rows is bounded by the long allowances of its sources
(`LongPieceBoundHolds`). Under `CellStatesIn`, `AssemblyRegular`, `TrueFieldRegular`,
`RowConditions` and `RowFunctionalConditions`, for every cell tuple, the inverse weighted square of
`longPiece` for the Gram matrix scaled by `longRowCost` is at most the sum of `longAllowance` over
the resolved modes, the band modes and the deactivated sources. The proof writes the piece as the
row moments of `longCouplingVec`, bounds them by weighted `L²` norms with `scaled_rows_le`, and
bounds these norms pointwise by `long_parseval` and `long_class_split`. -/
theorem longPieceBound_holds : LongPieceBoundHolds := by
  intro k C nE nM D R A P states hstates hReg hTF hC hF K q v G H g κ F Pg ht
  have hK := hC.mesh_valid.box_valid K
  have hm : 1 ≤ D.azimuthOrder := hReg.field.azimuth_pos
  have hCC := hF.cell_conditions
  have hsp := hCC.model_split K
  obtain ⟨_, _, huL, huH, _⟩ := hF.costs_pos K
  -- The sources `S` are `D.mesh.resolved K`, `D.mesh.band K` and
  -- `deactSources D K (P.potential K)`. `eW` and `eO` are the errors of the long part.
  set S := D.mesh.resolved K ∪ D.mesh.band K ∪ deactSources D K (P.potential K) with hS
  set eW := (R.long K).errVelocity with heWdef
  set eO := (R.long K).errVorticity with heOdef
  -- By `long_parseval`, at almost every point the squares of `longCouplingVec` summed over a finite
  -- set of labels are at most the function `Bd` below.
  have hae := long_parseval D R hCC hC.mesh_valid hm K v G
  have hbpm : ∀ ι j, AEStronglyMeasurable (fun p => bandProfile D ι v G p j) (volume.restrict (D.mesh.box K).rect) :=
    fun ι j => ((hTF.1 K q v G H g κ F Pg ht).1 ι).1 j
  have hLm : ∀ α a, AEStronglyMeasurable (fun p => longVelocity D R K α p a) (volume.restrict (D.mesh.box K).rect) :=
    fun α a => label_coefficient_measurable D.azimuthOrder (R.long K).velocity hsp.long_regular.1 D.mesh
      hC.mesh_valid K α a
  have hOm : ∀ α a, AEStronglyMeasurable (fun p => longVorticity D R K α p a) (volume.restrict (D.mesh.box K).rect) :=
    fun α a => label_coefficient_measurable D.azimuthOrder (R.long K).vorticity hsp.long_regular.2.1 D.mesh
      hC.mesh_valid K α a
  have hcs := fun ι => (profile_integrable D hTF hK ht ι).2.1
  have hvs := fun ι => (profile_integrable D hTF hK ht ι).1
  -- Here `Bd S'` is `2 * eW ^ 2` times the sum of `modeCurlSq` plus `2 * eO ^ 2` times the sum of
  -- `modeVelSq` over `S'`, integrable with weight `p.1`.
  set Bd : Finset (ℤ × ℤ) → ℝ × ℝ → ℝ := fun S' p =>
    2 * eW ^ 2 * ∑ ι ∈ S', modeCurlSq D ι G p + 2 * eO ^ 2 * ∑ ι ∈ S', modeVelSq D ι v p with hBd
  have hBdi : ∀ S', IntegrableOn (fun p => p.1 * Bd S' p) (D.mesh.box K).rect := by
    intro S'
    have h : IntegrableOn (fun p => 2 * eW ^ 2 * ∑ ι ∈ S', p.1 * modeCurlSq D ι G p
        + 2 * eO ^ 2 * ∑ ι ∈ S', p.1 * modeVelSq D ι v p) (D.mesh.box K).rect :=
      ((integrable_finsetSum _ (fun ι _ => hcs ι)).const_mul _).add
        ((integrable_finsetSum _ (fun ι _ => hvs ι)).const_mul _)
    refine h.congr (Filter.Eventually.of_forall (fun p => ?_))
    simp only [hBd, ← Finset.mul_sum]
    ring
  have hfm : ∀ S' ℓ c, AEStronglyMeasurable (fun p => longCouplingVec D R K S' v G ℓ p c)
      (volume.restrict (D.mesh.box K).rect) := by
    intro S' ℓ c
    unfold longCouplingVec
    exact Finset.aestronglyMeasurable_fun_sum _ (fun ι' _ => Internal.crossVec_aesm (hbpm ι') (hLm _) (hOm _) c)
  -- So `Bd S` dominates the squares of `longCouplingVec D R K S v G ℓ` almost everywhere, and their
  -- weighted integrals are finite (`hfi`).
  have hXle : ∀ ℓ, ∀ᵐ p ∂(volume.restrict (D.mesh.box K).rect),
      ∑ c, ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2 ≤ Bd S p := by
    intro ℓ
    filter_upwards [hae] with p hp
    have h := hp S {ℓ}
    rw [Finset.sum_singleton] at h
    exact h
  have hfi : ∀ ℓ c, IntegrableOn (fun p => p.1 * ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2) (D.mesh.box K).rect := by
    intro ℓ c
    refine Integrable.mono' (hBdi S) (continuous_fst.aestronglyMeasurable.mul ((hfm S ℓ c).norm.pow 2)) ?_
    filter_upwards [ae_restrict_mem (CellCert.CellAnalysis.rect_meas (D.mesh.box K)), hXle ℓ] with p hp hpl
    have hp0 := CellCert.CellAnalysis.fst_nonneg _ hK hp
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hpl) hp0
    exact Finset.single_le_sum (f := fun c => ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ c)
  -- Each term of the long piece is integrable (`hterm`), so its row `i` is the moment of
  -- `longCouplingVec D R K S v G` against the row test (`heq`).
  have hterm : ∀ i ι', IntegrableOn (fun p => (p.1 : ℂ) * ∑ c, crossVec (bandProfile D ι' v G p)
      (longVelocity D R K ((A.blocks K).rowLabel i - ι') p) (longVorticity D R K ((A.blocks K).rowLabel i - ι') p) c
      * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c)) (D.mesh.box K).rect := by
    intro i ι'
    refine weighted_pair_integrable hK (fun c => Internal.crossVec_aesm (hbpm ι') (hLm _) (hOm _) c) (hBdi {ι'}) ?_
      (fun c => rowTestValue_continuous D K (A.blocks K) i c)
    filter_upwards [hae] with p hp
    have h := hp {ι'} {(A.blocks K).rowLabel i}
    simpa only [Finset.sum_singleton, longCouplingVec, hBd] using h
  have heq : ∀ i, longPiece D R K (A.blocks K) (P.potential K) v G i = ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) *
      ∑ c, longCouplingVec D R K S v G ((A.blocks K).rowLabel i) p c
        * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p c) := by
    intro i
    unfold longPiece
    simp only [crossTest_pairing]
    rw [← integral_finsetSum _ (fun ι' _ => hterm i ι')]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    simp only [longCouplingVec, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hcost : ∀ ℓ ∈ D.mesh.tested K, 0 < longRowCost D R K (A.blocks K) ℓ := by
    intro ℓ _
    unfold longRowCost
    split_ifs
    · exact huL
    · exact huH
  -- By `scaled_rows_le` the left side is at most the sum over tested labels of `longRowCost` times
  -- the weighted square integral of `longCouplingVec`.
  have hb := scaled_rows_le D R A hC K (longRowCost D R K (A.blocks K)) hcost (longCouplingVec D R K S v G)
    (fun ℓ _ c => hfm S ℓ c) (fun ℓ _ c => hfi ℓ c) _ heq
  have hsumi : ∀ ℓ, IntegrableOn (fun p => p.1 * ∑ c, ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2)
      (D.mesh.box K).rect := by
    intro ℓ
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ (fun c _ => hfi ℓ c)
  have hWterm : ∀ ι, IntegrableOn (fun p => 2 * longSourceCost D R K (A.blocks K) ι
      * (p.1 * (eW ^ 2 * modeCurlSq D ι G p + eO ^ 2 * modeVelSq D ι v p))) (D.mesh.box K).rect := by
    intro ι
    refine ((((hcs ι).const_mul (eW ^ 2)).add ((hvs ι).const_mul (eO ^ 2))).const_mul
      (2 * longSourceCost D R K (A.blocks K) ι)).congr (Filter.Eventually.of_forall (fun p => ?_))
    simp only [Pi.add_apply]
    ring
  -- This sum is at most the sum over the sources in `S` of the integrals with `longSourceCost`.
  -- Pointwise this is `long_class_split`.
  have h1 : ∑ ℓ ∈ D.mesh.tested K, longRowCost D R K (A.blocks K) ℓ
        * ∫ p in (D.mesh.box K).rect, p.1 * ∑ c, ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2
      ≤ ∑ ι ∈ S, ∫ p in (D.mesh.box K).rect, 2 * longSourceCost D R K (A.blocks K) ι
          * (p.1 * (eW ^ 2 * modeCurlSq D ι G p + eO ^ 2 * modeVelSq D ι v p)) := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ (fun ℓ _ => (hsumi ℓ).const_mul _), ← integral_finsetSum _ (fun ι _ => hWterm ι)]
    refine integral_mono_ae (integrable_finsetSum _ (fun ℓ _ => (hsumi ℓ).const_mul _))
      (integrable_finsetSum _ (fun ι _ => hWterm ι)) ?_
    filter_upwards [hae, ae_restrict_mem (CellCert.CellAnalysis.rect_meas (D.mesh.box K))] with p hp hpr
    have hp0 := CellCert.CellAnalysis.fst_nonneg _ hK hpr
    have hcl := long_class_split D R hCC K v G S (D.mesh.tested K) _ _ huL.le huH.le p
      (fun S' => hp S' (D.mesh.tested K))
    have e1 : ∑ ℓ ∈ D.mesh.tested K, longRowCost D R K (A.blocks K) ℓ
          * (p.1 * ∑ c, ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2)
        = p.1 * ∑ ℓ ∈ D.mesh.tested K, longRowCost D R K (A.blocks K) ℓ
          * ∑ c, ‖longCouplingVec D R K S v G ℓ p c‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      ring
    have e2 : ∑ ι ∈ S, 2 * longSourceCost D R K (A.blocks K) ι
          * (p.1 * (eW ^ 2 * modeCurlSq D ι G p + eO ^ 2 * modeVelSq D ι v p))
        = p.1 * ∑ ι ∈ S, 2 * longSourceCost D R K (A.blocks K) ι
          * (eW ^ 2 * modeCurlSq D ι G p + eO ^ 2 * modeVelSq D ι v p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ι _ => ?_)
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hcl hp0
  -- The sum over `S` is the sum of the three long allowances, because the three sets of sources are
  -- disjoint. With `hb` and `h1` this is the statement.
  have h2 : ∑ ι ∈ S, ∫ p in (D.mesh.box K).rect, 2 * longSourceCost D R K (A.blocks K) ι
          * (p.1 * (eW ^ 2 * modeCurlSq D ι G p + eO ^ 2 * modeVelSq D ι v p))
      = longAllowance D R K (A.blocks K) (D.mesh.resolved K) v G + longAllowance D R K (A.blocks K) (D.mesh.band K) v G
        + longAllowance D R K (A.blocks K) (deactSources D K (P.potential K)) v G := by
    unfold longAllowance
    have hd1 : Disjoint (D.mesh.resolved K) (D.mesh.band K) := hC.mesh_valid.band_apart K
    have hd2 : Disjoint (D.mesh.resolved K ∪ D.mesh.band K) (deactSources D K (P.potential K)) := by
      rw [Finset.disjoint_left]
      intro ι h1 h2
      unfold deactSources at h2
      rw [Finset.mem_filter] at h2
      rcases Finset.mem_union.1 h1 with h | h
      · exact h2.2.1 h
      · exact h2.2.2 h
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    rw [← integral_const_mul]
  calc _ ≤ _ := hb
    _ ≤ _ := h1
    _ = _ := h2

end Assembly

end CertCell

end Breakdown

/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Stages

/-!
# The infinite sequence of returns

Both reflections act on the gradients at a label by the same map `flipScene`, and `Result.uniform`
extends bounds invariant under it from the closed first quadrant to all labels. `effects` bounds the
initial velocity gradient, the pressure matrix and the physical gradients after one insertion. With
`Insertion.dominant` this gives `Insertion.station`, and `Insertion.child` is the next state, with
two more angles. `Start.seed` inserts the first wave into the fluid at rest, and `Start.run` is the
resulting sequence. The return times `Start.stamp` increase, the end times `Start.stop` decrease,
and the limit time `Start.expiry` lies strictly between them. The speeds of the cycles tend to
infinity (`Start.grows`).
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set

open Mirror (Lift Axis sy)

/-- Conjugation of a `2 × 2` matrix by `diag(-1, 1)`: the diagonal entries are kept and the
off-diagonal entries change sign. Conjugation by `diag(1, -1)` is the same map, so both physical
reflections act in this way on matrices. -/
def flipQ (F : Quad ℝ) : Quad ℝ := ((F.1.1,-F.1.2),(-F.2.1,F.2.2))

/-- The action of either reflection on the scene at one label. The four matrices are conjugated by
`flipQ`, and the label gradient of the temperature changes the sign of its first (horizontal)
component only. For the reflection `R` across the wall this holds because the temperature is odd, so
that the sign of the temperature cancels that of the vertical derivative; for `S` the temperature is
even. -/
def flipScene (s : Scene) : Scene :=
  ⟨flipQ s.F,flipQ s.V,flipQ s.L,flipQ s.C,(-s.x.1,s.x.2)⟩

/-- The map `flipQ` preserves the maximum norm of the entries. -/
lemma flipQ_norm (F : Quad ℝ) : ‖flipQ F‖ = ‖F‖ := by
  simp [flipQ,Prod.norm_def]

/-- The product `G · adj F` is compatible with `flipQ`: `spatial (flipQ F) (flipQ G) = flipQ
(spatial F G)`. -/
lemma flipQ_spatial (F G : Quad ℝ) :
    spatial (flipQ F) (flipQ G) = flipQ (spatial F G) := by
  simp [spatial,product,cof,times,turn,pair,flipQ,add_comm]

/-- Transport of covectors is compatible with the reflection: `covec (flipQ F) (-x₁, x₂)` is
obtained from `covec F x` by changing the sign of the first component. -/
lemma flipQ_covec (F : Quad ℝ) (x : Plane) :
    covec (flipQ F) (-x.1,x.2) = (-(covec F x).1,(covec F x).2) := by
  simp [covec,cof,times,turn,pair,flipQ,add_comm]

/-- Reflecting a scene does not change the norm of its velocity gradient. -/
lemma flipScene_speed (s : Scene) : ‖(flipScene s).M‖ = ‖s.M‖ := by
  simp only [Scene.M,flipScene,flipQ_spatial,flipQ_norm]

/-- A lower bound `Lower H Q` for the quadratic form of the pressure matrix of a scene also holds
for the reflected scene, with the same `H`. -/
lemma flipScene_pressure {s : Scene} {H : ℝ} (h : Lower H s.Q) :
    Lower H (flipScene s).Q := by
  change Lower H (spatial (flipQ s.F) (flipQ s.C))
  rw [flipQ_spatial]
  intro v
  have a : sq v = sq (-v.1,v.2) := by simp [sq,pair]
  have k : pair v (times (flipQ s.Q) v) = pair (-v.1,v.2) (times s.Q (-v.1,v.2)) := by
    simp only [times,pair,flipQ]
    ring
  change -H*sq v ≤ pair v (times (flipQ s.Q) v)
  rw [a,k]
  exact h _

/-- The bounds `RealSize D W` of a scene also hold for the reflected scene. -/
lemma flipScene_real {s : Scene} {D W : ℝ} (h : s.RealSize D W) :
    (flipScene s).RealSize D W := by
  refine ⟨(flipQ_norm _).trans_le h.frame,(flipScene_speed _).trans_le h.speed,?_,?_⟩
  · simp only [Scene.Q,flipScene,flipQ_spatial,flipQ_norm]
    exact h.pressure
  simp only [Scene.g,flipScene,flipQ_covec]
  simpa only [Scene.g,Prod.norm_def,norm_neg] using h.heat

/-- The bound `Size A` for the five entries of a scene also holds for the reflected scene. -/
lemma flipScene_size {s : Scene} {A : ℝ} (h : s.Size A) :
    (flipScene s).Size A := by
  refine ⟨(flipQ_norm _).trans_le h.flow,(flipQ_norm _).trans_le h.vel,
    (flipQ_norm _).trans_le h.acc,(flipQ_norm _).trans_le h.net,?_⟩
  simpa only [flipScene,Prod.norm_def,norm_neg] using h.heat

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r K M e ε b : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X Z : Body P T} {u : Raw P T}

/-- Let `l` be a lift of one of the two reflections, let `X` and `θ` be smooth, and let both be
invariant under the action of `l`. Then at every label `p` and every time the scene at `p` is
`flipScene` of the scene at the reflected label `l.label p`. -/
lemma mirrorAt {m : Axis} (l : Lift m ι π) (a : Nice X) (h : Reg θ)
    (q : sy m • l.field θ = θ) (i : l.body X = X) (p : P) (t : Time T) :
    atPath ι θ X p t = flipScene (atPath ι θ X (l.label p) t) := by
  obtain ⟨c,f,j,k⟩ := l.material_symm a h q i
  have z : grad ι θ = (-l.field (dx ι θ),l.field (dy ι θ)) := by
    refine (congrArg (grad ι) q.symm).trans ?_
    cases m <;> simp [grad,dx,dy,Mirror.sx,sy,col_neg,l.reflect_x h,l.reflect_y h]
  have y : atPath ι θ X p t =
      scene (l.mat (frame ι X.1),l.mat (D ι X.2.1),l.mat (D ι X.2.2))
        (l.mat (D ι (net θ X))) (-l.field (dx ι θ),l.field (dy ι θ)) p t := by
    rw [c,f,j,k,←z]
    rfl
  exact y

/-- Reduction to the first quadrant. Let `A` be a property of labels such that `A` at the reflected
label implies `A` at the label, for each of the two reflections. If `A` holds at all labels whose
physical coordinates are both nonnegative, then `A` holds at every label. -/
lemma Actions.complete (g : Actions ι Γ π) (A : P → Prop)
    (qr : ∀ p, A (g.R.label p) → A p) (qs : ∀ p, A (g.S.label p) → A p)
    (f : ∀ p, 0 ≤ (π p).1 → 0 ≤ (π p).2 → A p) : ∀ p, A p := by
  have right (p : P) (x : 0 ≤ (π p).1) : A p := by
    rcases le_total 0 (π p).2 with y|y
    · exact f p x y
    apply qr
    apply f
    · rw [g.R.anchor]
      exact x
    rw [g.R.anchor]
    exact neg_nonneg.mpr y
  intro p
  rcases le_total 0 (π p).1 with x|x
  · exact right p x
  apply qs
  apply right
  rw [g.S.anchor]
  exact neg_nonneg.mpr x

namespace Result

variable (res : Result g b r K M e ε d ht u Z)

include res

/-- Let `A` be a property of scenes that is preserved by `flipScene`, and fix a time `t`. If the
corrected solution of a `Result` satisfies `A` at time `t` at all labels over the closed first
quadrant, then it satisfies `A` at time `t` at every label. -/
lemma uniform (A : Scene → Prop) (ha : ∀ s, A s → A (flipScene s)) (t : Time T)
    (f : ∀ p, 0 ≤ (π p).1 → 0 ≤ (π p).2 → A (atPath ι u.heat (u.path+Z) p t)) :
    ∀ p, A (atPath ι u.heat (u.path+Z) p t) := by
  obtain ⟨_,w⟩ := res.arrival
  have n := w.energy.choose_spec.nice
  have h := w.heat.choose_spec.smooth
  refine g.complete _ ?_ ?_ f
  · intro p j
    rw [mirrorAt g.R n h res.sym.tempR res.sym.bodyR p t]
    exact ha _ j
  intro p j
  rw [mirrorAt g.S n h res.sym.tempS res.sym.bodyS p t]
  exact ha _ j

/-- If four times the norm of the initial velocity gradient of the corrected solution is at most `m`
over the closed first quadrant, the same bound holds at every label. -/
lemma speed {m : ℝ} (f : ∀ p, 0 ≤ (π p).1 → 0 ≤ (π p).2 →
    4*‖(atPath ι u.heat (u.path+Z) p (start ht)).M‖ ≤ m) :
    ∀ p, 4*‖(atPath ι u.heat (u.path+Z) p (start ht)).M‖ ≤ m :=
  res.uniform (fun s => 4*‖s.M‖ ≤ m)
    (fun s h => by simpa only [flipScene_speed] using h) (start ht) f

/-- If the pressure matrix of the corrected solution satisfies `Lower H` at all times over the
closed first quadrant, it does so at every label and every time. -/
lemma pressure {H : ℝ} (f : ∀ p, 0 ≤ (π p).1 → 0 ≤ (π p).2 →
    ∀ t, Lower H (atPath ι u.heat (u.path+Z) p t).Q) :
    ∀ p t, Lower H (atPath ι u.heat (u.path+Z) p t).Q :=
  fun p t => res.uniform (fun s => Lower H s.Q) (fun _ => flipScene_pressure)
    t (fun q i j => f q i j t) p

/-- If the corrected solution satisfies `RealSize D W` at all times over the closed first quadrant,
it does so at every label and every time. -/
lemma real {D W : ℝ} (f : ∀ p, 0 ≤ (π p).1 → 0 ≤ (π p).2 →
    ∀ t, (atPath ι u.heat (u.path+Z) p t).RealSize D W) :
    ∀ p t, (atPath ι u.heat (u.path+Z) p t).RealSize D W :=
  fun p t => res.uniform (fun s => s.RealSize D W) (fun _ => flipScene_real)
    t (fun q i j => f q i j t) p

/-- If the five entries of the scenes of the corrected solution have norm at most `A` at all times
over the closed first quadrant, the same holds at every label and every time. -/
lemma size {A : ℝ} (f : ∀ p, 0 ≤ (π p).1 → 0 ≤ (π p).2 →
    ∀ t, (atPath ι u.heat (u.path+Z) p t).Size A) :
    ∀ p t, (atPath ι u.heat (u.path+Z) p t).Size A :=
  fun p t => res.uniform (fun s => s.Size A) (fun _ => flipScene_size)
    t (fun q i j => f q i j t) p

end Result

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set Sprout.StepMade

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r K M L R δ ε b width : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X : Body P T} {n : Plane} {ρ : Clock T}
    {Z : Body ((P × ℝ) × ℝ) T}
    {m H l A N e q' L' γ : ℝ} {β : P → ℝ} {beam : Beam ht m H l β}
    {f : Field P T} {u v : Field (P × ℝ) T} {z : 0<e}

section Local

variable {S : Set P} {y : Scene} {W' D' G' b' : ℝ}
    (sh : Sprout beam ι Γ θ X n z f u v S r A N d q' L')

include sh

/-- Initial velocity gradient near the principal scene of one wave. Let `sh` be a `Sprout` over `(θ,
X)`, and suppose that at time `0` four times the norm of the velocity gradient of `(θ, X)` is at
most `b'` at every label. If the scene `y` is within `γ`, in the sense of `Close`, of the principal
scene of the wave at some label at time `0`, then four times the norm of its velocity gradient is at
most `b' + 4γ`. The principal change of the velocity gradient vanishes at time `0`. -/
lemma oneSpeed (b : ∀ p, 4*‖(atPath ι θ X p (start ht)).M‖ ≤ b') (p : P × ℝ)
    (a : ((sound beam ι θ X n z f u v).atStar ι θ X n p (start ht)).Close y γ) :
    4*‖y.M‖ ≤ b'+4*γ := by
  obtain ⟨m,j⟩ := sh.effects p (start ht)
  have w := a.velo
  rw [Safety.skip j m.matchK (hit_initial _ _ _ _ _ _ _)] at w
  have h := sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans w)
  linarith only [h,b p.1]

/-- Physical bounds near the principal scene of one wave. Let `sh` be a `Sprout` over `(θ, X)`, let
the central gain of its beam be at most `G'` at all times, let every scene of `(θ, X)` satisfy
`RealSize D' W'`, and assume `‖n‖ ≤ D'`, `β 0 ≥ 2` and `2 e D'² ≤ 1`. If the scene `y` is within
`γ`, in the sense of `Close`, of the principal scene of the wave at some label and time, then `y`
satisfies `RealSize (nextF D' G' γ) (nextW W' G' T γ)`. -/
lemma oneReal (a' : ∀ t, beam.gain e 0 t ≤ G')
    (c : ∀ p t, (atPath ι θ X p t).RealSize D' W')
    (j : ‖n‖ ≤ D') (b : 2 ≤ β 0) (m : e*(2*D'*D') ≤ 1)
    (p : P × ℝ) (t : Time T)
    (a : ((sound beam ι θ X n z f u v).atStar ι θ X n p t).Close y γ) :
    y.RealSize (nextF D' G' γ) (nextW W' G' T γ) := by
  have i₀ := beam.gain_pos z 0 t
  have g := a' t
  have g₀ := i₀.trans_le g
  have f₀ := (norm_nonneg _).trans j
  have h₀ := c p.1 t
  have w₀ := (norm_nonneg _).trans h₀.speed
  have l : ∀ q s, e*‖(atPath ι θ X q s).k n‖ ≤ 1 := by
    intro q s
    apply le_trans _ m
    exact mul_le_mul_of_nonneg_left ((covec_norm _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (c q s).frame (by norm_num)) j
        (norm_nonneg _) (by positivity))) z.le
  have k := shift_cost (sh.deformation b l p t) a.flow
  have h : (4*beam.gain e 0 t+1)*‖n‖ ≤ (4*G'+1)*D' := by gcongr
  obtain ⟨safe,upd⟩ := sh.effects p t
  obtain ⟨u,v,w⟩ := Sprout.effects_real safe upd (sh.slope p t) h₀.speed a
  have p₀ : 0 ≤ pressureCost G' W' T := by unfold pressureCost;positivity
  have i : 8*beam.gain e 0 t*T ≤ 8*G'*T := by gcongr
  have r : pressureCost (beam.gain e 0 t) W' T ≤ pressureCost G' W' T := by
    unfold pressureCost;gcongr
  have s : 0 ≤ 8*G'*T := by positivity
  obtain ⟨l₁,l₂,l₃,l₄⟩ := h₀
  constructor
  · unfold nextF
    linarith only [(norm_sub_norm_le _ _).trans k,l₁,h]
  · unfold nextW
    linarith only [(norm_sub_norm_le _ _).trans u,l₂,i,p₀,g₀]
  · unfold nextW
    linarith only [(norm_sub_norm_le _ _).trans v,l₃,r,s,g₀]
  unfold nextW
  linarith only [(norm_sub_norm_le _ _).trans w,l₄,g,s,p₀]

end Local

/-- If the five entries of the scene `s` have norm at most `B` and differ from those of `y` by at
most `C`, then the entries of `y` have norm at most `B + C`. -/
lemma sizeGap {s y : Scene} {B C : ℝ} (a : s.Size B) (g : s.Gap y C) : y.Size (B+C) := by
  have p {E : Type} [NormedAddCommGroup E] {x z : E} (h : ‖x‖ ≤ B) (k : ‖z-x‖ ≤ C) :
      ‖z‖ ≤ B+C := by
    calc
      ‖z‖ = ‖z-x+x‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add k h).trans_eq (add_comm _ _))
  exact ⟨p a.flow g.flow,p a.vel g.vel,p a.acc g.acc,p a.net g.net,p a.heat g.heat⟩

variable {S : Set P}

/-- Bounds for the physical gradients after one fourfold insertion with error `γ`, at all labels.
The hypotheses in the fields concern the background translated by `ι (1, 1)`, in which the beam and
the `Sprout` are given. The conclusions concern the corrected solution in the original labels with
two new angles. They are proved in `effects`. -/
structure Effects (g : Actions ι Γ π) (θ : Field P T) (X : Body P T)
    (sh : Sprout beam ι Γ (offset (ι core) θ) (on3 (slide (ι core)) X)
      n z f u v S r A N d q' L') (δ : ℝ)
    (Z : Body ((P × ℝ) × ℝ) T) (γ : ℝ) : Prop where
  /-- If at time `0` four times the norm of the velocity gradient of the background is at most `b'`
  at every label, then for the corrected solution it is at most `b' + 4γ` at every label. -/
  speed : ∀ {b' : ℝ},
    (∀ p, 4*‖(atPath ι (offset (ι core) θ) (on3 (slide (ι core)) X) p (start ht)).M‖ ≤ b') →
    ∀ p, 4*‖(corrected g n δ θ X (sound beam ι (offset (ι core) θ)
      (on3 (slide (ι core)) X) n z f u v) Z p (start ht)).M‖ ≤ b'+4*γ
  /-- Let the central gain be at most `G'` at all times, let the velocity gradient of the background
  be at most `W'` and its pressure matrix satisfy `Lower H'` at all labels and times, and let `L' ·
  pressureCost G' W' T ≤ q'`. Then the pressure matrix of the corrected solution satisfies `Lower
  (H' + 2q' + 4γ)` at every label and time. -/
  pressure : ∀ {G' W' H' : ℝ}, (∀ t, beam.gain e 0 t ≤ G') →
    (∀ p t, ‖(atPath ι (offset (ι core) θ) (on3 (slide (ι core)) X) p t).M‖ ≤ W') →
    (∀ p t, Lower H' (atPath ι (offset (ι core) θ) (on3 (slide (ι core)) X) p t).Q) →
    L'*pressureCost G' W' T ≤ q' →
    ∀ p t, Lower (H'+2*q'+4*γ) (corrected g n δ θ X (sound beam ι (offset (ι core) θ)
      (on3 (slide (ι core)) X) n z f u v) Z p t).Q
  /-- Let the central gain be at most `G'` at all times, let every scene of the background satisfy
  `RealSize D' W'`, and assume `‖n‖ ≤ D'`, `β 0 ≥ 2` and `2 e D'² ≤ 1`. Then the corrected solution
  satisfies `RealSize (nextF D' G' γ) (nextW W' G' T γ)` at every label and time. -/
  real : ∀ {G' D' W' : ℝ}, (∀ t, beam.gain e 0 t ≤ G') →
    (∀ p t, (atPath ι (offset (ι core) θ) (on3 (slide (ι core)) X) p t).RealSize D' W') →
    ‖n‖ ≤ D' → 2 ≤ β 0 → e*(2*D'*D') ≤ 1 →
    ∀ p t, (corrected g n δ θ X (sound beam ι (offset (ι core) θ)
      (on3 (slide (ι core)) X) n z f u v) Z p t).RealSize (nextF D' G' γ) (nextW W' G' T γ)

variable
    (sh : Sprout beam ι Γ (offset (ι core) θ) (on3 (slide (ι core)) X)
      n z f u v S r A N d q' L')
    (a : (sound beam ι (offset (ι core) θ) (on3 (slide (ι core)) X) n z f u v).Flight
      ι Γ ht (offset (ι core) θ) (on3 (slide (ι core)) X) n S ρ r L R K d)
    (q : Fit r L R K d δ M ε) (h : Reflections g θ X) (old : Anchor ι Γ π)
    (small : NearCore π S)
    (res : Result (g.extend n δ) b (r/2) (2*(2*K)) M (fourCost (load r R L δ)) ε (d+2) ht
      (jointTrial g n δ θ X
        (sound beam ι (offset (ι core) θ) (on3 (slide (ι core)) X) n z f u v)) Z)

include sh a q h old small res

/-- The bounds `Effects` hold with error `γ` whenever `impact4 r R L K M δ d ≤ γ`. The hypotheses
are those of `centralOn`: a `Sprout` whose wave is a `Flight` supported over a set `S` with
`NearCore π S`, constants satisfying `Fit`, a background invariant under the reflections, and a
correction as in `Result`. The estimates are proved over the closed first quadrant by comparison
with the principal scene of one wave, and extended to all labels by reflection. -/
theorem effects (tol : impact4 r R L K M δ d ≤ γ) : Effects g θ X sh δ Z γ := by
  let basePoint (p : (P × ℝ) × ℝ) := (p + -(Mirror.pairDeck ι n δ core)).1
  have c := fun p i j t => ((quadrantOn a q (soundSlope a δ) h old small res p i j t).2).mono tol
  constructor
  · intro b' w
    apply res.speed (m:=b'+4*γ)
    intro p i j
    exact oneSpeed sh w (basePoint p) (c p i j (start ht))
  · intro G' W' H' g w s k
    apply res.pressure (H:=H'+2*q'+4*γ)
    intro p i j t
    exact (sh.pressure g w s k (basePoint p) t).perturb (c p i j t).pres
  intro G' D' W' g w s k l
  apply res.real (D:=nextF D' G' γ) (W:=nextW W' G' T γ)
  intro p i j t
  exact oneReal sh g w s k l (basePoint p) t (c p i j t)

omit sh in
/-- Under the hypotheses of `effects` on the wave, the background and the correction, but without
the bound on `impact4`, the five entries of the corrected scene have norm at most `principal L +
gap4 r R L K M δ d` at every label and time. It is used for the first stage. -/
theorem fourSize (p : (P × ℝ) × ℝ) (t : Time T) :
    (corrected g n δ θ X (sound beam ι (offset (ι core) θ)
      (on3 (slide (ι core)) X) n z f u v) Z p t).Size (principal L + gap4 r R L K M δ d) := by
  refine res.size (A:=principal L + gap4 r R L K M δ d) ?_ p t
  intro x i j v
  have k := (quadrantOn a q (soundSlope a δ) h old small res x i j v).1
  exact sizeGap ((a.star δ).scene (x + -(Mirror.pairDeck ι n δ core)).1 v) k

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set

open Mirror (Axis Lift sy)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r K M L R δ ε b width A s N D' W' : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X : Body P T} {n : Plane} {σ : Signal P T} {ρ : Clock T}

open Scales

/-- Construction of a `Station` centred at the core. Let `(θ, X)` be a `Material` solution on
`[0,T]` with `c.stop ≤ T`, let its translate by `ι (1, 1)` be `Dominant` for the cycle `c`, and let
the three bounds hold at every label: four times the norm of the initial velocity gradient is at
most `M`, the pressure matrix satisfies `Lower H`, and the scenes satisfy `RealSize D' W'`. Then the
translated solution is a `Station` for `c` with these constants. -/
lemma stationAt {c : Cycle} {H : ℝ}
    (a : Material ι Γ ht d r A θ X) (v : c.stop ≤ T)
    (dom : Dominant c (track ht ι (offset (ι core) θ) (on3 (slide (ι core)) X)))
    (speed : ∀ p, 4*‖(atPath ι θ X p (start ht)).M‖ ≤ M)
    (pressure : ∀ p t, Lower H (atPath ι θ X p t).Q)
    (real : ∀ p t, (atPath ι θ X p t).RealSize D' W') :
    Station ι Γ ht d r A (offset (ι core) θ) (on3 (slide (ι core)) X) c M H D' W' := by
  have eq (p : P) (t : Time T) :
      atPath ι (offset (ι core) θ) (on3 (slide (ι core)) X) p t =
      atPath ι θ X (p+ι core) t := sceneShift ι (ι core) ⟨θ,X,0,0⟩ p t
  refine ⟨translate a _,v,dom,?_,?_,?_⟩
  · intro p
    rw [eq]
    exact speed _
  · intro p t
    rw [eq]
    exact pressure _ _
  intro p t
  rw [eq]
  exact real _ _

namespace Insertion

variable {l : Start} {a : State l} (z : Insertion a)

/-- The next stage, translated to the core and defined on `[0, a.endTime]`, is `Dominant` for the
next cycle `z.j`: throughout that cycle its velocity gradient and temperature gradient at `(1, 1)`
are close to those of the model shear. -/
lemma dominant :
    Dominant z.j (track a.pos a.extension z.localHeat z.localPath) := by
  have k := a.smaller.passage z.beam z.res
  have i := a.plan.next_fit _ z.hi
  exact (k.fitted a.smaller.drive z.entry z.space i.tiny
    (τ:=track a.pos a.extension z.localHeat z.localPath)
    (fun t h => z.coast t (a.c.time k.valid (z.space.sub h)))).dominant

/-- At every label and every time in `[0, a.endTime]`, the next stage has deformation gradient at
most `scale 12 (a.i+1)` and velocity gradient, pressure matrix and physical temperature gradient at
most `motionBound (a.i+1)`. -/
lemma pointwise (p : (a.P × ℝ) × ℝ) (t : Time a.endTime) :
    (atPath a.extension z.heat z.Q p t).RealSize
      (Scales.scale 12 (a.i+1)) (motionBound (a.i+1)) := by
  have q := a.plan.next_fit _ z.hi
  have k := a.smaller.passage z.beam z.res
  have v := effects (g:=a.groupAct) (θ:=a.temp0) (X:=a.path0)
    z.sh z.flight a.plan.step.fit a.sym a.old.anchor (a.patch z.k) z.result
    a.reserves.repeatedTests.impact
  have b : 2 ≤ a.pitch 0 := by linarith only [k.lower,q.beta]
  have w : ‖a.dir‖ ≤ Scales.scale 12 a.i :=
    (a.c.direction_norm (track a.pos a.ι a.temp a.path)).trans
      (a.real 0 (clampTime a.pos a.c.t)).frame
  have o := (norm_nonneg _).trans w
  have m := v.real (z.entry.gain a.smaller.stop) a.real w b
    ((mul_le_mul_of_nonneg_right z.entry.amplitude
      (show 0≤2*Scales.scale 12 a.i*Scales.scale 12 a.i from by positivity)).trans q.pitch)
  exact Sprout.StepMade.SceneBound (m p t) q.frame q.speed

/-- The next stage is a `Material` solution on `[0, a.endTime]` for the embedding `a.extension`,
with `a.d + 2` angles, radius `previous (a.i+1)` and size `scale 13 (a.i+1)`. -/
lemma material :
    Material a.extension (nextPeriods (nextPeriods a.Γ)) a.pos (a.d+2)
      (previous (a.i+1)) (Scales.scale 13 (a.i+1)) z.heat z.Q :=
  carry (g:=a.groupAct) (θ:=a.temp0) (X:=a.path0)
    z.flight a.plan.step.fit a.sym z.result a.original.energy a.original.heat (previous_pos _)
    a.reserves.repeatedTests z.pointwise a.reserves.repeatEnergy
    a.reserves.repeatTail a.reserves.repeatCap

/-- The next stage, translated to the core, satisfies the record `Station` at the next index: for
the cycle `z.j`, with `a.d + 2` angles, radius `previous (a.i+1)`, size `scale 13 (a.i+1)`, both
constants equal to `allotted (a.i+1)`, and bounds `scale 12 (a.i+1)` and `motionBound (a.i+1)`. -/
lemma station :
    Station a.extension (nextPeriods (nextPeriods a.Γ)) a.pos (a.d+2) (previous (a.i+1))
      (Scales.scale 13 (a.i+1)) z.localHeat z.localPath z.j (allotted (a.i+1))
      (allotted (a.i+1)) (Scales.scale 12 (a.i+1)) (motionBound (a.i+1)) := by
  have q := a.plan.next_fit _ z.hi
  have v := effects (g:=a.groupAct) (θ:=a.temp0) (X:=a.path0)
    z.sh z.flight a.plan.step.fit a.sym a.old.anchor (a.patch z.k) z.result
    a.reserves.repeatedTests.impact
  have ad := a.smaller.admission
  have u : allotted a.i+2*quota a.i+4*tolerance a.i ≤ allotted (a.i+1) := a.plan.next_bound
  refine stationAt z.material z.space.finish.le z.dominant ?_ ?_ z.pointwise
  · intro p
    exact (v.speed ad.speed p).trans (show allotted a.i + 4*tolerance a.i ≤ allotted (a.i+1)
      by linarith only [u,quota_pos a.i])
  intro p t
  exact (v.pressure (z.entry.gain a.smaller.stop) (fun x y => (a.real x y).speed)
    ad.pres q.price p t).mono u

/-- The next stage produced by the insertion `z`. Its label space is `(P × ℝ) × ℝ` with periods `(Γ
× ℤ) × ℤ`, its solution is `(z.heat, z.Q)` on `[0, a.endTime]`, its index is `a.i + 1`, its cycle is
`z.j`, and it has two more angles than `a`. The bound at labels far from the core increases by
`margin (4 · scale 17 a.i)`, and the ceiling for the number of erased insertions becomes `z.k +
1`. -/
def child : State l where
  slot := z.slot
  ok := a.ok.trans (Nat.le_succ _)
  P := (a.P × ℝ) × ℝ
  ι := a.extension
  Γ := nextPeriods (nextPeriods a.Γ)
  canvas := (a.canvas.extend _ _).extend _ _
  embed := z.result.arrival.choose.size.trans (next_out a.i)
  T := a.endTime
  ht := a.pos
  θ := z.heat
  X := z.Q
  π := liftAnchor (liftAnchor a.π)
  m := a.m + margin (2*(2*Scales.scale 17 a.i))
  origin := ⟨⟨a.origin,0,Int.cast_zero⟩,0,Int.cast_zero⟩
  hist := z.result.arrival.choose_spec.history
  funded := Start.spend a.ok a.funded a.plan.next_bound
  ceiling := z.k+1
  deck := a.deck.extend a.dir a.wave
  groupAct := a.groupAct.extend a.dir a.wave
  reflects := z.result.sym
  mat := z.material
  station := z.station
  compact x h := by
    have j : 2 < ‖a.π (a.ι x)‖ := by rw [a.hist.anchor.right];exact h
    have w := offHeatOn (g:=a.groupAct) (θ:=a.temp0) (X:=a.path0)
      z.flight a.sym a.old.anchor (a.patch z.k) a.wave (a.extension x) j
    exact w.trans ((congrArg (cutLine a.valid) (a.compact x h)).trans (map_zero _))

end Insertion

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Set Filter Topology ContinuousLinearMap Scales

open scoped ContDiff RealInnerProductSpace

/-- A first stage exists over every threshold `s`. It is obtained by inserting one packet and its
three reflected images into the fluid at rest, for a slot of index at least `s.least + 1` whose
cycle starts at time `0`. The stage constructed in the proof has two angles and ceiling `1`, and it
is defined up to the end of its cycle. -/
theorem Start.seed (s : Start) : Nonempty (State s) := by
  obtain ⟨x,u,t,d,f,ψ,Ψ,sh,Z,res⟩ := Paired.seed (s.least+1)
  have ok := Nat.le_of_succ_le u
  have a := s.ready x ok
  have v := s.budget x ok
  have w := v.initialTests
  have g : ∀ s, d.gain x.c.G 0 s ≤ x.c.G := fun s => (Rest.gain sh.ing.res _ s).le
  have z := a.first
  have h := sh.flight g Rest.noSpeed (Rest.press Rest.base)
    (norm_id_le.trans (first_in x.i)) z.terms
  let n := -x.c.ν
  let δ := wavelength 1 x.i
  let κ := Mirror.pairDeck Rest.base n δ
  let σ := sound d Rest.base 0 0 n x.c.magnitude f ψ Ψ
  let q := jointTrial Actions.base n δ 0 0 σ
  have dom : Dominant x.c (track x.c.positive κ (offset (κ core) q.heat)
      (on3 (slide (κ core)) (q.path+Z))) := by
    refine Rest.dominant sh.ing.res le_rfl t _ ?_ a.first_fit.tiny a.first_fit.small
    intro t' v'
    let τ : Time x.c.stop := ⟨t',v'⟩
    have b := centralOn (g:=Actions.base) (θ:=0) (X:=0) sh h z.fit (reflectedRest _)
      (rest x.c.positive).anchor (patchNear (rest x.c.positive).anchor z.suit.short) res τ
    dsimp only at b
    rw [Rest.rest] at b
    change ‖(_ : Scene).M-((track x.c.positive Rest.base 0 0 τ).M + gust d.path x.c.G τ)‖ ≤ _ ∧
        ‖(_ : Scene).g-((track x.c.positive Rest.base 0 0 τ).g + liftHeat d.path x.c.G τ)‖ ≤ _
    rw [Rest.plain,d.gust,d.heat_eq]
    have eq : clampTime x.c.positive t' = τ := clamp_eq _ τ
    simp only [track,eq,centerRead]
    exact ⟨b.1.trans w.impact,b.2.trans w.impact⟩
  have ad := effects (g:=Actions.base) (θ:=0) (X:=0) sh h z.fit (reflectedRest _)
    (rest x.c.positive).anchor (patchNear (rest x.c.positive).anchor z.suit.short) res w.impact
  have j := fourSize (g:=Actions.base) (θ:=0) (X:=0) h z.fit (reflectedRest _)
    (rest x.c.positive).anchor (patchNear (rest x.c.positive).anchor z.suit.short) res
  have l := (add_le_add le_rfl w.small).trans v.firstFrame
  have sz := fun p t => Rest.ofSize (j p t) l (by
    have o := (norm_nonneg _).trans (j p t).flow
    exact (mul_le_mul (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ)≤2))
      l o (mul_nonneg (by norm_num) (o.trans l))).trans a.first_fit.speed)
  have mat := carry (g:=Actions.base) (θ:=0) (X:=0) h z.fit (reflectedRest _) res
    (BodyEnergy.zero sh.base.pos) (Energy.zero sh.base.pos) a.first_fit.pos w sz
    (by rw [zero_add];exact scale_ge _ _) v.initialTail v.firstCap
  have fb := a.first_bound
  have st := stationAt mat le_rfl dom
    (fun p => (ad.speed (Rest.init Rest.base x.c.positive) p).trans
      (show 0+4*tolerance x.i ≤ allotted x.i by linarith only [fb,quota_pos x.i]))
    (fun p t => (ad.pressure g Rest.noSpeed (Rest.press Rest.base) a.first_fit.price p t).mono fb)
    sz
  have fund := Start.spend (s:=s) ok (by norm_num : (0:ℝ) ≤ 0/2048) fb
  let p : Slot := { x with d := 2, depth_le := by omega }
  refine ⟨{
    slot := p, ok := ok, P := (Plane × ℝ) × ℝ, ι := κ,
    Γ := nextPeriods (nextPeriods {0}), canvas := (Canvas.base.extend _ _).extend _ _,
    embed := res.arrival.choose.size.trans (first_out x.i).le,
    T := x.c.stop, ht := x.c.positive, θ := q.heat, X := q.path+Z,
    π := liftAnchor (liftAnchor Rest.base), m := 0 + margin (2*(2*Scales.scale 17 x.i)),
    origin := ⟨⟨rfl,0,Int.cast_zero⟩,0,Int.cast_zero⟩, hist := res.arrival.choose_spec.history,
    funded := fund, ceiling := 1, deck := Slots.base.extend n δ,
    groupAct := Actions.base.extend n δ,
    reflects := res.sym,
    mat := mat, station := st, compact := ?_ }⟩
  intro y hy
  exact offHeatOn (g:=Actions.base) (θ:=0) (X:=0) h (reflectedRest _)
    (rest x.c.positive).anchor (patchNear (rest x.c.positive).anchor z.suit.short) δ (κ y) hy

/-- A first stage over `s`, selected by classical choice from `Start.seed`. -/
def Start.birth (s : Start) : State s := Classical.choice s.seed

/-- The sequence of stages over `s`: `run 0` is the first stage `s.birth`, and `run (n+1)` is the
child of the chosen insertion step over `run n`. -/
def Start.run (s : Start) : ℕ → State s
  | 0 => s.birth
  | n+1 => (s.run n).add.child

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Scales

variable {s : Start} {a : State s}

namespace Start

variable (s : Start)

/-- The starting time `τ_n` of the shear cycle of the `n`-th stage. For `n ≥ 1` it is the return
time of the wave inserted in the preceding stage. -/
def stamp (n : ℕ) := (s.run n).c.t

/-- The end time `s_n` of the shear cycle of the `n`-th stage. -/
def stop (n : ℕ) := (s.run n).c.stop

/-- The limit time of the sequence: the supremum of the starting times `τ_n`. -/
def expiry := ⨆ n, s.stamp n

/-- The starting times are strictly increasing. -/
lemma rising : StrictMono s.stamp :=
  strictMono_nat_of_lt_succ fun n => (s.run n).add.space.start

/-- The end times are strictly decreasing. -/
lemma falling : StrictAnti s.stop :=
  strictAnti_nat_of_succ_lt fun n => (s.run n).add.space.finish

/-- Each cycle has positive length: `τ_n < s_n`. -/
lemma span (n : ℕ) : s.stamp n < s.stop n := (s.run n).c.span

/-- Every starting time precedes every end time: `τ_n < s_k` for all `n` and `k`. -/
lemma before (n k : ℕ) : s.stamp n < s.stop k := by
  rcases le_total n k with h|h
  · exact (s.rising.monotone h).trans_lt (s.span _)
  exact (s.span _).trans_le (s.falling.antitone h)

/-- The limit time is at most every end time `s_k`. -/
lemma stay (k : ℕ) : s.expiry ≤ s.stop k :=
  ciSup_le fun n => (s.before n k).le

/-- The set of starting times is bounded above. -/
lemma bounded : BddAbove (Set.range s.stamp) :=
  ⟨s.stop 0,by rintro _ ⟨n,rfl⟩;exact (s.before n _).le⟩

/-- Every starting time is strictly less than the limit time. -/
lemma interior (n : ℕ) : s.stamp n < s.expiry :=
  (s.rising (Nat.lt_succ_self n)).trans_le (le_ciSup s.bounded _)

/-- The limit time is strictly less than every end time. -/
lemma after (n : ℕ) : s.expiry < s.stop n :=
  (s.stay (n+1)).trans_lt (s.falling (Nat.lt_succ_self n))

/-- The limit time is positive. -/
lemma duration : 0 < s.expiry :=
  (s.run 0).c.start.trans_lt (s.interior 0)

/-- The starting times `τ_n` converge to the limit time as `n → ∞`. -/
lemma limit : Tendsto s.stamp atTop (𝓝 s.expiry) :=
  tendsto_atTop_ciSup s.rising.monotone s.bounded

/-- For every real `t` less than the limit time, `t < τ_n` for all sufficiently large `n`. -/
lemma covered {t : ℝ} (h : t<s.expiry) : ∀ᶠ n in atTop, t < s.stamp n :=
  s.limit.eventually_const_lt h

/-- Every stage is defined beyond the limit time: `s.expiry < (s.run n).T`. -/
lemma spare (n : ℕ) : s.expiry < (s.run n).T := (s.after n).trans_le (s.run n).valid

/-- The index of the `n`-th stage is the index of the first stage plus `n`. -/
lemma indices (n : ℕ) : (s.run n).i = s.birth.i+n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- The sequence of stages as a `Horizon` on the natural numbers: the filter `atTop` with the index
map `n ↦ (s.run n).i`, which tends to infinity. Growth estimates in the index are evaluated along
it. -/
def horizon : Horizon ℕ where
  along := atTop
  idx := fun n => (s.run n).i
  late := by
    apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with n h
    rw [s.indices n]
    omega

/-- The speeds `g_n` of the shear cycles tend to infinity. -/
lemma grows : Tendsto (fun n => (s.run n).c.g) atTop atTop := by
  apply (s.horizon.huge 9 zero_lt_one).congr'
  exact Eventually.of_forall fun n => (s.run n).slot.speed.symm

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Insertion

/-!
# Comparison with the principal wave in the first quadrant

Near every label over the closed first quadrant the fourfold trial coincides with the single packet
(`fourLocal`), so the other three packets enter there only through the Newton correction. The module
defines the bounds `gap4` and `impact4` for the distance between the corrected solution and the
principal scene of the packet; `quadrantOn` and `centralOn` in `Placement` prove them.
`FourTests` collects the smallness conditions of one stage, and `Slot.fourInitial` and
`Slot.fourRepeated` prove them for all slots of sufficiently large index, for the first and for
every later insertion.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Set Filter Topology

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Hom Plane P} {π : Hom P Plane} {Γ A : Set P}
  {T : ℝ} {θ : Field P T} {X : Body P T} {d : Raw P T}
  {g : Actions ι Γ π}

omit [NormedSpace ℝ P] in
/-- Let the trial `d'` have the same temperature and displacement triple as the background near
every label outside `A`. Then near every label `p ∉ A` the temperature and displacement triple of
the joined trial `join θ X d d'` coincide with those of `d`. -/
lemma Raw.join_local_left {d' : Raw P T} (off : AgreesOff A θ d'.heat X d'.path)
    {p : P} (i : p ∉ A) :
    atBody (Raw.join θ X d d').heat (Raw.join θ X d d').path =ᶠ[𝓝 p] atBody d.heat d.path := by
  filter_upwards [off p i] with q k
  change atBody d.heat d.path q + atBody d'.heat d'.path q - atBody θ X q = _
  rw [k,add_sub_cancel_right]

/-- The fourfold trial over the closed first quadrant. Let the background `(θ, X)` be invariant
under the reflections `g`, and let the trial `d` agree with it near every label outside a set `A`
whose physical points lie in the open first quadrant. If both coordinates of `π p` are nonnegative,
then `four g θ X d` and `d` have the same temperature and displacement triple, as functions of time,
at all labels in a neighbourhood of `p`. Hence all their label derivatives at `p` agree. -/
theorem fourLocal (h : Reflections g θ X) (off : AgreesOff A θ d.heat X d.path)
    (mask : ∀ p ∈ A, 0 < (π p).1 ∧ 0 < (π p).2)
    (p : P) (i : 0 ≤ (π p).1) (j : 0 ≤ (π p).2) :
    atBody (four g θ X d).heat (four g θ X d).path =ᶠ[𝓝 p] atBody d.heat d.path := by
  have r : p ∉ g.R.label ⁻¹' A := by
    intro u
    have v := (mask (g.R.label p) u).2
    rw [g.R.anchor] at v
    change 0 < -(π p).2 at v
    exact (not_lt_of_ge j) (neg_pos.mp v)
  have s : p ∉ g.S.label ⁻¹' (A ∪ g.R.label ⁻¹' A) := by
    intro u
    have v : 0 < (π (g.S.label p)).1 := by
      rcases (show g.S.label p ∈ A ∪ g.R.label ⁻¹' A from u) with w|w
      · exact (mask (g.S.label p) w).1
      have k := (mask (g.R.label (g.S.label p)) w).1
      rw [g.R.anchor] at k
      exact k
    rw [g.S.anchor] at v
    change 0 < -(π p).1 at v
    exact (not_lt_of_ge i) (neg_pos.mp v)
  let e := Raw.twice g.R θ X d
  have b := Raw.off_act g.R h.tempR h.bodyR off
  have c : AgreesOff (A ∪ g.R.label ⁻¹' A) θ e.heat X e.path :=
    Raw.off_join off b
  have k := Raw.off_act g.S h.tempS h.bodyS c
  exact (Raw.join_local_left (d:=e) k s).trans (Raw.join_local_left (d:=d) b r)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

/-- The bound for the distance between the corrected fourfold solution and the principal
coefficients of one packet: `Signal.strain r R A δ`, the discrepancy of the single trial, plus the
derivative cost `stretch (r/2) (4K) M (d+2)` of the Newton correction times the fourfold defect `4 ·
Signal.load r R A δ`. -/
def gap4 (r R A K M δ : ℝ) (d : ℕ) :=
  Signal.strain r R A δ + stretch (r/2) (2*(2*K)) M (d+2) * fourCost (Signal.load r R A δ)

/-- The bound `e + 4 (principal A + e) e`, with `e = gap4 r R A K M δ d`, for the distance between
the physical quantities (deformation gradient, velocity gradient, pressure matrix and temperature
gradient) of the corrected solution and those of the principal scene. -/
def impact4 (r R A K M δ : ℝ) (d : ℕ) :=
  let e := gap4 r R A K M δ d
  e+4*(Signal.principal A+e)*e

/-- The bound for the increase of the energy constants in one insertion: `4 |δ| A³` for the four
waves plus `2 · zCost (4K) · 4 · Signal.load r R A δ` for the Newton correction. -/
def added4 (r R A K δ : ℝ) :=
  fourCost (|δ| *(A*(A*A))) + 2*(zCost (2*(2*K))*fourCost (Signal.load r R A δ))

/-- The numerical conditions of one fourfold insertion. Here `r` is the Gevrey radius, `R` the bound
of the embedding, `A` the size of the data, `K` the admissibility constant of one packet, `M` the
derivative scale, `δ` the wavelength, `ε` the tolerance, `s` the radius required of the next stage
and `d` the number of old angles. `Slot.fourInitial` and `Slot.fourRepeated` prove them for slots of
large index. -/
structure FourTests (r R A K M δ ε s : ℝ) (d : ℕ) : Prop where
  /-- The two smallness conditions of the Newton scheme at radius `r/2` with constant `4K`, defect
  `4 · load r R A δ`, rate `ε` and `d + 2` angles. -/
  budget : Budget (r/2) (2*(2*K)) M (fourCost (Signal.load r R A δ)) ε (d+2)
  /-- The coefficient discrepancy `gap4` is at most the tolerance `ε`. -/
  gap : gap4 r R A K M δ d ≤ ε
  /-- The coefficient discrepancy `gap4` is at most `1`. -/
  small : gap4 r R A K M δ d ≤ 1
  /-- The error `impact4` in the physical quantities is at most the tolerance `ε`. -/
  impact : impact4 r R A K M δ d ≤ ε
  /-- The increase `added4` of the energy constants is at most `1`. -/
  energy : added4 r R A K δ ≤ 1
  /-- The next radius `s` is at most the radius `landing r (4K)` at which the corrected solution is
  controlled. -/
  radius : s ≤ Signal.landing r (2*(2*K))
  /-- The ratio `s / landing r (4K)` times the coefficient bound `principal A + gap4` is at most
  `1`. -/
  tail : s / Signal.landing r (2*(2*K)) * (Signal.principal A + gap4 r R A K M δ d) ≤ 1

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.Scales

noncomputable section

open Filter Growth CompactRepair.Paired

namespace TrackSize

variable {α : Type*} {m : Horizon α} {a b c : ℝ}
    {r B K : α → ℝ} {d : α → ℕ} (s : TrackSize m r B K d)

include s

/-- Under `TrackSize`, the constant `4K` has rate at most `0` at index `18`. -/
lemma fourCap : Growth m 18 0 (fun x => 2*(2*K x)) :=
  (num m 18 2).mul ((num m 18 2).mul s.cap')

/-- Under `TrackSize`, for every real `c` the fourfold defect `4 · Signal.load r (incoming c) B
(wavelength c)` has rate at most `-c - 18/100` at index `19`. -/
lemma fourLoad (c : ℝ) : Growth m 19 (-c-18/100) (fun x =>
    fourCost (Signal.load (r x) (incoming c (m.idx x)) (B x) (wavelength c (m.idx x)))) := by
  have z := (s.load c).plus (s.load c)
  exact z.plus z

/-- Under `TrackSize`, for every real `c` the discrepancy `gap4` with embedding bound `incoming c`,
derivative scale `outgoing c` and wavelength `wavelength c` has rate at most `-17/100` at index
`19`. -/
lemma fourGap (c : ℝ) : Growth m 19 (-17/100) (fun x =>
    gap4 (r x) (incoming c (m.idx x)) (B x) (K x) (outgoing c (m.idx x))
      (wavelength c (m.idx x)) (d x)) := by
  have y := s.radius.halfInv.stretchG s.fourCap (by decide : 18<19) (s.count.add 2)
    (grow m 19 (c+1/100))
  exact (s.strain c).plus_le (y.times (s.fourLoad c)) (by norm_num) (by linarith)

/-- Under `TrackSize`, for every real `c` the error `impact4` with embedding bound `incoming c`,
derivative scale `outgoing c` and wavelength `wavelength c` has rate at most `-17/100` at index
`19`. -/
lemma fourImpact (c : ℝ) : Growth m 19 (-17/100) (fun x =>
    impact4 (r x) (incoming c (m.idx x)) (B x) (K x) (outgoing c (m.idx x))
      (wavelength c (m.idx x)) (d x)) := by
  have j := s.fourGap c
  exact j.plus (((num m 19 4).mul (s.data'.mainG.plus
    (j.weaken (by norm_num : (-17:ℝ)/100≤0)))).mul_left j)

/-- Under `TrackSize` and for `c ≥ 1`, the energy increment `added4` with wavelength `wavelength c`
has rate at most `-1` at index `19`. -/
lemma fourAdded (hc : 1 ≤ c) : Growth m 19 (-1) (fun x =>
    added4 (r x) (incoming c (m.idx x)) (B x) (K x) (wavelength c (m.idx x))) := by
  have j := (grow m 19 (-c)).abs.mul_right (s.data'.mul (s.data'.mul s.data'))
  have k := (s.fourCap.up (by decide : 18<19)).zG
  exact ((j.plus j).plus (j.plus j)).plus_le
    ((num m 19 2).mul_left (k.mul_left (s.fourLoad c))) (by linarith) (by linarith)

/-- Under `TrackSize`, for every real `c`, eventually along the horizon both `gap4` and `impact4`
are at most `tolerance`, that is `H_19(i)^(-1/10)` at the index `i`. -/
theorem fourAccuracy (c : ℝ) : ∀ᶠ x in m.along,
    gap4 (r x) (incoming c (m.idx x)) (B x) (K x) (outgoing c (m.idx x))
      (wavelength c (m.idx x)) (d x) ≤ tolerance (m.idx x) ∧
    impact4 (r x) (incoming c (m.idx x)) (B x) (K x) (outgoing c (m.idx x))
      (wavelength c (m.idx x)) (d x) ≤ tolerance (m.idx x) := by
  have u : (-17:ℝ)/100 < -1/10 := by norm_num
  exact ((s.fourGap c).upper u).and ((s.fourImpact c).upper u)

/-- Choice of the next radius. Assume `TrackSize`, let `z` have rate at most `a` and `1/r` rate at
most `b` at index `18` with `a + b < 0`, and let `r` be eventually positive. Then for every real
`c`, eventually `z ≤ landing r (4K)` and `z / landing r (4K) · (principal B + gap4) ≤ 1`. -/
theorem fourEnds {z : α → ℝ} (i : Growth m 18 a z)
    (u : Growth m 18 b (fun x => (r x)⁻¹)) (h : a+b < 0) (c : ℝ)
    (p : ∀ᶠ x in m.along, 0 < r x) :
    ∀ᶠ x in m.along, z x ≤ Signal.landing (r x) (2*(2*K x)) ∧
      z x / Signal.landing (r x) (2*(2*K x)) *
        (Signal.principal (B x)+gap4 (r x) (incoming c (m.idx x))
         (B x) (K x) (outgoing c (m.idx x)) (wavelength c (m.idx x)) (d x)) ≤ 1 := by
  have w := u.landingInv s.fourCap
  have y := (i.mdiv w).mul_right ((s.data.mainG.up (by decide : 17<18)).plus
    ((s.fourGap c).earlier (by norm_num) 18))
  have l : ∀ᶠ x in m.along, 0 < Signal.landing (r x) (2*(2*K x)) := by
    filter_upwards [s.cap_large.eventually (eventually_ge_atTop 1),p] with x j v
    exact Signal.landing_pos v (by linarith)
  exact (i.compare w (by linarith) l).and (y.le_const (by linarith) zero_lt_one)

/-- Under `TrackSize`, with `c ≥ 1`, `r` eventually positive, `z` of rate at most `a` and `1/r` of
rate at most `b` at index `18` and `a + b < 0`, eventually all conditions `FourTests` hold with
embedding bound `incoming c`, size `B`, derivative scale `outgoing c`, wavelength `wavelength c`,
tolerance `tolerance` and next radius `z`. -/
theorem fourTests {z : α → ℝ} (i : Growth m 18 a z)
    (u : Growth m 18 b (fun x => (r x)⁻¹)) (h : a+b < 0) (hc : 1 ≤ c)
    (p : ∀ᶠ x in m.along, 0 < r x) :
    ∀ᶠ x in m.along, FourTests (r x) (incoming c (m.idx x)) (B x) (K x)
      (outgoing c (m.idx x)) (wavelength c (m.idx x)) (tolerance (m.idx x)) (z x) (d x) := by
  filter_upwards [s.fourBudget hc,s.fourAccuracy c,(s.fourGap c).le_const (by norm_num) zero_lt_one,
    (s.fourAdded hc).le_const (by norm_num) zero_lt_one,s.fourEnds i u h c p] with x g j v t l
  exact ⟨g,j.1,v,j.2,t,l.1,l.2⟩

end TrackSize

namespace Slot

/-- For all slots `x` of sufficiently large index, the conditions `FourTests` hold for the first
insertion: radius `site 1 x.i`, size `scale 11 x.i`, admissibility constant `scale 17 x.i`,
wavelength exponent `1`, next radius `previous x.i` and no old angles. -/
theorem fourInitial : ∀ᶠ x in late, FourTests (site 1 x.i) (incoming 1 x.i)
    (scale 11 x.i) (scale 17 x.i) (outgoing 1 x.i) (wavelength 1 x.i)
    (tolerance x.i) (previous x.i) 0 := by
  have a : Growth horizon 18 0 (fun _ => (1:ℝ)⁻¹) := num _ _ _
  exact (initial.sized (a.weaken zero_le_one)).fourTests (grow horizon 18 (-1))
    (a.site_inv (r:=fun _ => 1)) (by norm_num) (le_refl 1)
    (Eventually.of_forall fun _ => site_pos _ zero_lt_one)

/-- For all slots `x` of sufficiently large index, the conditions `FourTests` hold for a later
insertion: radius `site (previous x.i) x.i`, size `scale 15 x.i`, admissibility constant `scale 17
x.i`, wavelength exponent `6/5`, next radius `previous (x.i+1)` and `x.d` old angles. -/
theorem fourRepeated : ∀ᶠ x in late, FourTests (site (previous x.i) x.i)
    (incoming (6/5) x.i) (scale 15 x.i) (scale 17 x.i) (outgoing (6/5) x.i)
    (wavelength (6/5) x.i) (tolerance x.i) (previous (x.i+1)) x.d :=
  (repeated.sized old_radius).fourTests new_radius old_radius.site_inv
    (by linarith [ratio_gt 18]) (by norm_num : (1:ℝ) ≤ 6/5)
    (Eventually.of_forall fun _ => site_pos _ (previous_pos _))

end Slot

end

end BoussinesqWholePlane.Fiber.Scales

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Filter Topology Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {T : ℝ}
    {θ η : Field P T} {X Y Z : Body P T} {p : P} {t : Time T}

/-- If two pairs of temperature and displacement triple coincide near the label `p`, then their
scenes at `p` are equal at every time. -/
lemma sceneLocal (ι : Hom Plane P) (h : atBody θ X =ᶠ[𝓝 p] atBody η Y) (t : Time T) :
    atPath ι θ X p t = atPath ι η Y p t := by
  have v : atVector X.2.1 =ᶠ[𝓝 p] atVector Y.2.1 := h.fun_comp (·.2.2.1)
  have a : atVector X.2.2 =ᶠ[𝓝 p] atVector Y.2.2 := h.fun_comp (·.2.2.2)
  have k : θ =ᶠ[𝓝 p] η := h.fun_comp Prod.fst
  simp only [atPath,scene,frames,atEntry (sameFrame ι h),atEntry (sameD ι v),
    atEntry (sameD ι a),atEntry (sameD ι (sameNet h)),grad,dx,dy,spot,column,k.fderiv_eq]

/-- The scene of the trial `d` translated by `y`, at the label `q`, equals the scene of `d` at the
label `q + y`, at every time. -/
lemma sceneShift (ι : Hom Plane P) (y : P) (d : Raw P T) (q : P) (t : Time T) :
    atPath ι (d.shift y).heat (d.shift y).path q t =
    atPath ι d.heat d.path (q+y) t := by
  have c : D ι (net (d.shift y).heat (d.shift y).path) =
      slides y (D ι (net d.heat d.path)) := Raw.shiftD ι y (net d.heat d.path)
  have g : grad ι (d.shift y).heat = slide y (grad ι d.heat) :=
    Prod.ext (Raw.shiftColumn _ _ _) (Raw.shiftColumn _ _ _)
  rw [atPath,c,g]
  simp only [Raw.shift,on3,frames,Raw.shiftFrame,Raw.shiftD]
  rfl

/-- Adding one angle with an arbitrary phase `φ` does not change scenes of lifted fields: for smooth
`X` and regular `θ`, the scene of the lifts of `θ` and `X` along `ι.prod φ` at `q` is the scene of
`(θ, X)` along `ι` at `q.1`. -/
lemma sceneUp (ι : Hom Plane P) (φ : Hom Plane ℝ) (a : Nice X) (h : Reg θ)
    (q : P × ℝ) (t : Time T) :
    atPath (ι.prod φ) (up θ) (upB X) q t = atPath ι θ X q.1 t := by
  have c : D (ι.prod φ) (net (up θ) (upB X)) = upM (D ι (net θ X)) :=
    D_up _ _ (a.net h)
  rw [atPath,c,frames_up ι φ a,grad_up ι φ h]
  rfl

section

variable {s u v : Scene} {e A B : ℝ}

/-- Triangle inequality for `Scene.Gap`: if `s` and `u` differ by at most `A` in each of the five
entries, and `u` and `v` by at most `B`, then `s` and `v` differ by at most `A + B`. -/
lemma gapSum (a : s.Gap u A) (b : u.Gap v B) : s.Gap v (A+B) := by
  have m {E : Type} [NormedAddCommGroup E] {x y z : E}
      (i : ‖y-x‖ ≤ A) (j : ‖z-y‖ ≤ B) : ‖z-x‖ ≤ A+B :=
    (norm_sub_le_norm_sub_add_norm_sub z y x).trans ((add_le_add j i).trans_eq (add_comm _ _))
  exact ⟨m a.flow b.flow,m a.vel b.vel,m a.acc b.acc,m a.net b.net,m a.heat b.heat⟩

/-- If all five entries of the scene `s` have norm at most `A` and differ from those of `v` by at
most `e`, then the deformation gradient, velocity gradient, pressure matrix and physical temperature
gradient of `s` and `v` differ by at most `e + 4 (A + e) e`. -/
lemma comparison (a : s.Size A) (k : s.Gap v e) : s.Close v (e + 4*(A+e)*e) := by
  have m {E : Type} [NormedAddCommGroup E] {x y : E}
      (i : ‖x‖ ≤ A) (j : ‖y-x‖ ≤ e) : ‖y‖ ≤ A+e := by
    calc ‖y‖ = ‖y-x+x‖ := by rw [sub_add_cancel]
         _ ≤ _ := (norm_add_le _ _).trans ((add_le_add j i).trans_eq (add_comm _ _))
  exact k.close (a.mono (le_add_of_nonneg_right ((norm_nonneg _).trans k.flow)))
    ⟨m a.flow k.flow,m a.vel k.vel,m a.acc k.acc,m a.net k.net,m a.heat k.heat⟩

end

variable {r K M e ε b : ℝ} {ht : 0<T} {d : ℕ} {g : Actions ι Γ π} {u : Raw P T}

/-- Effect of the Newton correction on scenes. For a `Result` with correction `Z`, at every label
and every time each of the five entries of the scene of the trial changes by at most `stretch r K M
d · e` when `Z` is added to the displacement triple. -/
lemma Result.gap (a : Result g b r K M e ε d ht u Z) (p : P) (t : Time T) :
    (atPath ι u.heat u.path p t).Gap (atPath ι u.heat (u.path+Z) p t)
      (stretch r K M d * e) := by
  obtain ⟨q,f⟩ := a.arrival
  have k := f.correction.choose_spec.der
  have x := q.energy.choose_spec.nice
  have z := f.correction.choose_spec.energy.nice
  have h := x.net q.heat.choose_spec.smooth
  rw [atPath,atPath,frames_add ι x z,net_add,D_add ι h z.c]
  constructor
  · change ‖entries (frame ι u.path.1 + D ι Z.1) p t - entries (frame ι u.path.1) p t‖ ≤ _
    rw [entries_add,add_sub_cancel_left]
    exact k.a.entries p t
  · change ‖entries (D ι u.path.2.1 + D ι Z.2.1) p t - entries (D ι u.path.2.1) p t‖ ≤ _
    rw [entries_add,add_sub_cancel_left]
    exact k.b.entries p t
  · change ‖entries (D ι u.path.2.2 + D ι Z.2.2) p t - entries (D ι u.path.2.2) p t‖ ≤ _
    rw [entries_add,add_sub_cancel_left]
    exact k.c.entries p t
  · change ‖entries (D ι (net u.heat u.path) + D ι Z.2.2) p t -
      entries (D ι (net u.heat u.path)) p t‖ ≤ _
    rw [entries_add,add_sub_cancel_left]
    exact k.c.entries p t
  · change ‖spot (grad ι u.heat) p t - spot (grad ι u.heat) p t‖ ≤ _
    rw [sub_self,norm_zero]
    exact k.a.x.x.sup.nn

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r K M L R δ ε b width : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X : Body P T} {n : Plane} {σ : Signal P T} {ρ : Clock T}

variable {Z : Body ((P × ℝ) × ℝ) T}

/-- The fourfold trial over the background `(θ, X)`: the packet `σ` centred at the core `(1, 1)` and
its three reflected images, on the label space with two new angles. -/
abbrev jointTrial (g : Actions ι Γ π) (n : Plane) (δ : ℝ)
    (θ : Field P T) (X : Body P T) (σ : Signal P T) :=
  four (g.extend n δ) (up (up θ)) (upB (upB X)) (moved ι Γ n δ θ X σ)

/-- The principal scene of the single packet `σ` at a label `p` of the space with two new angles. It
is the scene `σ.atStar` over the background translated by `ι (1, 1)`, evaluated at the label
obtained from `p` by subtracting the image of the core and forgetting the second new angle. -/
def originStar (ι : Hom Plane P) (n : Plane) (δ : ℝ)
    (θ : Field P T) (X : Body P T) (σ : Signal P T) (p : (P × ℝ) × ℝ) (t : Time T) :=
  σ.atStar ι (offset (ι core) θ) (on3 (slide (ι core)) X) n (p + -(Mirror.pairDeck ι n δ core)).1 t

/-- The scene of the corrected fourfold solution, that is of `jointTrial` with the correction `Z`
added to its displacement triple, as a function of the label and the time. -/
def corrected (g : Actions ι Γ π) (n : Plane) (δ : ℝ)
    (θ : Field P T) (X : Body P T) (σ : Signal P T) (Z : Body ((P × ℝ) × ℝ) T) :=
  let u := jointTrial g n δ θ X σ
  atPath (Mirror.pairDeck ι n δ) u.heat (u.path + Z)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Signal Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P} {g : Actions ι Γ π}
    {T r K M L R δ ε b width : ℝ} {ht : 0<T} {d : ℕ}
    {θ : Field P T} {X : Body P T} {n : Plane} {ρ : Clock T}
    {Z : Body ((P × ℝ) × ℝ) T}

/-- The scene of the background translated by `ι (1, 1)` at the label `0` is the scene of the
background at the label `ι (1, 1)`, at every time. -/
lemma centerRead (ι : Hom Plane P) (θ : Field P T) (X : Body P T) (t : Time T) :
    atPath ι (offset (ι core) θ) (on3 (slide (ι core)) X) 0 t = atPath ι θ X (ι core) t := by
  have k := sceneShift ι (ι core) ⟨θ,X,0,0⟩ 0 t
  rw [zero_add] at k
  exact k

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

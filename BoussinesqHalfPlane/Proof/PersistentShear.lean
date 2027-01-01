/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Induction

/-!
# Vorticity that survives all later insertions

For every bound K there are a stage and a label at which the vorticity ∂₁u₂ - ∂₂u₁ of that stage and
of all later stages is at most -K, from the early time of the stage up to the lifespan `s.expiry`
(`persistent_spin`). The label is chosen so that its first new phase is twice the radius of the next
mask; it therefore misses every later mask and still sees the shear of the stage. The label depends
on K, so no blowup at a fixed particle is asserted.

The velocity gradient, the negative pressure Hessian and the temperature gradient of the stages,
read at material labels, converge uniformly in all labels on closed time intervals before the
lifespan (`uniform`). The clockwise vorticity `clockwise` = ∂₂u₁ - ∂₁u₂ of the limit is bounded at
each time (`sup_finite`), and the supremum of its absolute value over all labels tends to infinity
as time tends to the lifespan from below (`sup_diverges`).
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Endpoint Scales

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T r A b μ : ℝ} {ι : Hom Plane P} {Γ : Set P} {θ : Field P T} {X : Body P T}
  {n : Plane} {c : Cycle} {σ : ℝ → Scene}

/-- For real 2×2 matrices F and G, spin F ≤ spin G + 2‖F - G‖, where spin F = F₂₁ - F₁₂ and the norm
is the maximum of the absolute entries. For a velocity gradient, spin is the vorticity ∂₁u₂ -
∂₂u₁. -/
lemma spin_le (F G : Quad ℝ) : Vortex.spin F ≤ Vortex.spin G + 2 * ‖F-G‖ := by
  have q := (le_abs_self _).trans (Vortex.spin_bound (F-G))
  rw [Vortex.spin_sub] at q
  exact sub_le_iff_le_add'.mp q

/-- If the model shear of the cycle c, with inclination δ and speed g, dominates the scene path σ
(`Dominant c σ`), then the vorticity spin of the velocity gradient of σ is at most -δ²g/2 at every
time from the early time to the end of the cycle. -/
lemma central {t : ℝ} (d : Dominant c σ) (a : t ∈ Icc c.early c.stop) :
    Vortex.spin (σ t).M ≤ -(c.δ^2*c.g)/2 := by
  obtain ⟨x,h,rfl⟩ := c.onto (show t ∈ c.band from ⟨c.start_lt.le.trans a.1,a.2⟩)
  have i := c.strict.le_iff_le.mp (c.earlier.le.trans a.1)
  have k := mul_le_mul_of_nonneg_left ((le_div_iff₀ c.rt).mpr i) c.speed.le
  have y := spin_le (σ (c.clock x)).M (c.g • c.target x)
  rw [Vortex.model_spin] at y
  have u : c.δ^10 ≤ c.δ^2 := pow_le_pow_of_le_one c.pos.le c.le (by decide)
  linarith only [y,k,d.vel x h,mul_le_mul_of_nonneg_right u c.speed.le,
    mul_le_mul_of_nonneg_right c.tiny (mul_pos c.pos c.speed).le,mul_pos c.pos c.speed]

/-- Suppose the coefficients of (θ,X) have the stored bounds with constant A at Gevrey radius r.
Then, at every time in [0,T], the vorticities at the labels p and 0 differ by at most 8A²‖p‖/r. -/
lemma spatial_diff (h : Stored ι r A θ X) (p : P) (t : Time T) :
    |Vortex.spin (atPath ι θ X p t).M - Vortex.spin (atPath ι θ X 0 t).M| ≤
      8 * A^2 * (‖p‖/r) := by
  have F := h.flow.a
  have V := h.flow.b
  have U := ((F.y.y.sup.sway p).mul (V.y.x.sup.sway p)).add
    ((F.y.x.sup.sway p).neg.mul (V.y.y.sup.sway p))
  have W := ((F.x.y.sup.sway p).neg.mul (V.x.x.sup.sway p)).add
    ((F.x.x.sup.sway p).mul (V.x.y.sup.sway p))
  exact ((U.sub W).point t).trans_eq (by ring)

/-- The numerical condition at index i that H₁₉(i)^(101/100) · μ · 8H₁₃(i)² · H₁₃(i) ≤ 1, where μ is
the wavelength `wavelength (6/5) i`. The first factor bounds the embedding of the plane, 8H₁₃(i)²
bounds 1/(n·n) and H₁₃(i) bounds the new direction n. It provides the smallness hypothesis of
`escape`. -/
def Feasible (i : ℕ) : Prop :=
  Scales.allowance i * ((wavelength (6/5) i * (8 * (Scales.scale 13 i)^2)) * Scales.scale 13 i) ≤ 1

/-- The numerical condition at index i that 16 H₁₃(i)² `shrink i`² ≤ 1. It implies that the
vorticity varies by at most 1 over labels within twice the mask radius `width (previous i) i`
(`spatial_diff`, `accurate_diff`). -/
def Accurate (i : ℕ) : Prop :=
  16 * (Scales.scale 13 i)^2 * (shrink i)^2 ≤ 1

open Growth in
/-- The condition `Feasible i` holds for all sufficiently large i. -/
lemma feasible : ∀ᶠ i in atTop, Feasible i := by
  have a := (grow Slot.natural 13 1).up (by decide : 13 < 19)
  have b := (grow Slot.natural 19 (-(6/5))).mul_right ((num _ _ 8).mul (a.power 2))
  have u := (grow Slot.natural 19 (101/100)).times (b.mul_right a)
  filter_upwards [u.upper (by norm_num : (101:ℝ)/100 + -(6/5) < 0)] with i y
  rw [level_zero] at y
  exact y

open Growth in
/-- The condition `Accurate i` holds for all sufficiently large i. -/
lemma accurate : ∀ᶠ i in atTop, Accurate i := by
  have a := (grow Slot.natural 13 1).up (by decide : 13 < 16)
  have b := ((num _ _ 16).mul (a.power 2)).mul_left ((grow _ _ (-1)).pow 2)
  filter_upwards [b.upper (by norm_num : (2:ℕ)*(-1:ℝ) < 0)] with i y
  rw [level_zero] at y
  exact y

/-- Under `Accurate i`, the mask radius `width (previous i) i` is at most 1/4. -/
lemma small_width (i : ℕ) (a : Accurate i) : width (previous i) i ≤ 1/4 := by
  have l : 1 ≤ Scales.scale 13 i ^ 2 := one_le_pow₀ (scale_ge _ _)
  have q : 16 * 1 * shrink i ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ)≤16))
      (sq_nonneg (shrink i))).trans a
  unfold width reach
  rw [mul_assoc,←pow_two]
  linarith only [q, mul_le_mul_of_nonneg_right (previous_le i) (sq_nonneg (shrink i))]

omit [NormedSpace ℝ P] in
/-- Under `Accurate i`, if ‖p‖ is at most twice the mask radius `width (previous i) i`, then 8
H₁₃(i)² ‖p‖ / `previous i` ≤ 1. -/
lemma accurate_diff (i : ℕ) (a : Accurate i) {p : P}
    (h : ‖p‖ ≤ 2 * width (previous i) i) :
    8 * (Scales.scale 13 i)^2 * (‖p‖ / previous i) ≤ 1 := by
  have z := previous_pos i
  have k : ‖p‖ / previous i ≤ 2 * shrink i ^ 2 := by
    rw [div_le_iff₀ z]
    exact h.trans_eq (by unfold width reach;ring)
  unfold Accurate at a
  exact (mul_le_mul_of_nonneg_left k (by positivity :
    (0:ℝ) ≤ 8*(Scales.scale 13 i)^2)).trans (by linarith only [a])

/-- If 0 < b ≤ 1/4, then |2b - j| > b for every integer j. -/
lemma gap_int (u : 0 < b) (w : b ≤ 1/4) (j : ℤ) : b < |2*b - (j:ℝ)| := by
  rcases le_or_gt j 0 with h|h
  · have k : (j:ℝ) ≤ 0 := by exact_mod_cast h
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have k : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- Let μ > 0, n ≠ 0, 0 < b ≤ 1/4 and ‖ι‖ · μ |(n·n)⁻¹| ‖n‖ ≤ 1. Then there is a point y of the
plane whose image under the embedding with both new phases n·y/μ and Rn·y/μ has norm at most 2b,
while the distance of the first phase n·y/μ to the nearest integer is greater than b. The proof
takes y parallel to n with first phase exactly 2b. -/
lemma escape (w : 0 < μ) (nz : n ≠ 0) (u : 0 < b) (l : b ≤ 1/4)
    (z : ‖ι‖ * ((μ * |(pair n n)⁻¹|) * ‖n‖) ≤ 1) :
    ∃ y : Plane, ‖Mirror.pairDeck ι n μ y‖ ≤ 2*b ∧
      gap (tower ι n μ y).2 > b := by
  let v := (μ * (pair n n)⁻¹) • n
  have h : ‖ι v‖ ≤ 1 := by
    apply (ι.le_opNorm v).trans
    rw [show ‖v‖ = (μ * |(pair n n)⁻¹|) * ‖n‖ by
      unfold v;rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos w]]
    exact z
  have ph : (tower ι n μ v).2 = 1 := by
    change μ⁻¹ * carrier n ((μ * (pair n n)⁻¹) • n) = _
    rw [map_smul,smul_eq_mul,carrier_val,mul_assoc,inv_mul_cancel₀ (pair_pos nz).ne',
      mul_one,inv_mul_cancel₀ w.ne']
  have phR : ‖(Mirror.pairDeck ι n μ v).2‖ ≤ 1 := by
    have j : |pair (Mirror.map .R n) n| ≤ pair n n := by
      change |n.1*n.1 + -n.2*n.2| ≤ n.1*n.1+n.2*n.2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg n.1,sq_nonneg n.2]
    change ‖μ⁻¹ * carrier (Mirror.map .R n) ((μ * (pair n n)⁻¹) • n)‖ ≤ 1
    rw [map_smul,smul_eq_mul,carrier_val,←mul_assoc,←mul_assoc,inv_mul_cancel₀ w.ne',
      one_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (pair_pos nz))]
    exact (mul_le_mul_of_nonneg_left j (inv_pos.mpr (pair_pos nz)).le).trans_eq
      (inv_mul_cancel₀ (pair_pos nz).ne')
  have b' : 0 < 2*b := by positivity
  refine ⟨(2*b) • v, ?_, ?_⟩
  · have h' : ‖tower ι n μ v‖ ≤ 1 := by
      change max ‖ι v‖ ‖(tower ι n μ v).2‖ ≤ 1
      rw [ph,norm_one]
      exact max_le h le_rfl
    rw [map_smul,norm_smul,Real.norm_of_nonneg b'.le]
    exact mul_le_of_le_one_right b'.le (max_le h' phR)
  by_contra! m
  rw [map_smul,Prod.smul_snd,ph,smul_eq_mul,mul_one] at m
  exact (gap_int u l _).not_ge m

variable {s : Start} {a : State s} {t : ℝ} {y : Plane}

/-- The velocity gradient M, in physical variables, of the stage a at the physical label y and time
t. The time is first replaced by the nearest point of the interval [0,T] on which the stage is
defined. -/
def matrix (a : State s) (y : Plane) (t : ℝ) :=
  (atPath a.ι a.θ a.X (a.ι y) (clampTime a.ht t)).M

/-- The velocity gradient of the stage at the label y + (1,1) is the velocity gradient at the label
y of the centred solution, obtained by translating the labels by the image of the core (1,1). -/
lemma matrix_shift (a : State s) (y : Plane) (t : ℝ) :
    matrix a (y+core) t = (atPath a.ι (offset (a.ι core) a.θ) (on3 (slide (a.ι core)) a.X)
      (a.ι y) (clampTime a.ht t)).M := by
  unfold matrix
  rw [map_add]
  exact (congrArg Scene.M (sceneShift a.ι (a.ι core) ⟨a.θ,a.X,0,0⟩ (a.ι y)
    (clampTime a.ht t))).symm

/-- For times in [0, `a.endTime`], the velocity gradient of the stage at the label y + (1,1) is that
of the centred and restricted solution (`a.temp`, `a.path`) at the label y. -/
lemma matrix_clip (a : State s) (y : Plane) (t : Time a.endTime) :
    matrix a (y+core) t = (atPath a.ι a.temp a.path (a.ι y) t).M := by
  have w := a.station.flow
  change matrix a (y+core) (toTime a.valid t) =
    (atPath a.ι (Fiber.cut a.valid (offset (a.ι core) a.θ))
      (cutB a.valid (on3 (slide (a.ι core)) a.X)) (a.ι y) t).M
  rw [matrix_shift,clamp_eq,cut_atPath _ w.energy.nice w.heat.smooth]

/-- The label y, measured from the core (1,1), lies outside the mask `a.disk k` for every k. Here
`a.disk k` is the set of labels which, after the erasure of angles `a.deck.erase k`, are within the
distance `a.size` of a period. Thus y avoids every mask that may be chosen for the next
insertion. -/
def Miss (a : State s) (y : Plane) := ∀ k : ℕ, a.ι y ∉ a.disk k

/-- If y lies outside all masks of the stage a, then it lies outside all masks of the next stage
`z.child`. -/
lemma off_mask (z : Insertion a) (hy : Miss a y) : Miss z.child y := by
  intro k i
  exact hy k (a.deck.below a.dir a.wave (Nat.le_succ k) (width_succ a.i) i).1.1

/-- If ‖y‖ ≤ 1/2 and y lies outside all masks of the stage a, then at every time in [0, `a.endTime`]
the insertion changes the velocity gradient at the label y + (1,1) by at most `tolerance a.i`. -/
lemma off_step (z : Insertion a) (k : ‖y‖ ≤ 1/2) (hy : Miss a y)
    (v : Time a.endTime) :
    ‖matrix z.child (y+core) v - matrix a (y+core) v‖ ≤ tolerance a.i := by
  rw [matrix_clip a y v]
  let p := a.extension y
  have skip : (launchKick z.beam a.ι a.temp a.path a.dir z.entry.pos z.f p.1.1 v).A = 0 := by
    change (z.e * z.f (a.ι y) v) * z.beam.seed (a.ι y) v = 0
    rw [z.sh.mask.support _ (hy z.k)]
    simp
  obtain ⟨m,j⟩ := z.sh.effects p.1 v
  let u := a.extension (y+core)
  have ax : a.π u.1.1 = y+core := a.old.anchor.right _
  have ix : 0 ≤ (a.π u.1.1).1 := by
    rw [ax]
    change 0 ≤ y.1 + 1
    linarith only [(abs_le.mp ((abs_fst y).trans k)).1]
  have iy : 0 ≤ (a.π u.1.1).2 := by
    rw [ax]
    change 0 ≤ y.2 + 1
    linarith only [(abs_le.mp ((abs_snd y).trans k)).1]
  have c := quadrantOn (g:=a.groupAct) (θ:=a.temp0) (X:=a.path0) z.flight a.plan.step.fit
    (soundSlope z.flight _) a.sym a.old.anchor (a.patch z.k) z.result u ix iy v
  have sub : u + -(Mirror.pairDeck a.ι a.dir a.wave core) = p := by
    change a.extension (y+core) + -(a.extension core) = _
    rw [map_add,add_assoc,add_neg_cancel,add_zero]
  have eq : (originStar a.ι a.dir a.wave a.temp0 a.path0 z.signal u v).M =
      (atPath a.ι a.temp a.path (a.ι y) v).M := by
    rw [originStar,sub]
    exact Safety.skip j m.matchK skip
  have q := c.2.velo
  erw [eq] at q
  change ‖(atPath a.extension z.heat z.Q u (clampTime a.pos v)).M - _‖ ≤ _
  rw [clamp_eq]
  exact q.trans a.reserves.repeatedTests.impact

/-- If ‖y‖ ≤ 1/2, y lies outside all masks of the stage a and t ∈ [0, `a.endTime`], then the change
of the velocity gradient at the label y + (1,1) at time t caused by the insertion is at most
`allotted z.child.i - allotted a.i`, where `allotted i` = 1 - 2⁻ⁱ. -/
lemma step_cost (z : Insertion a) (k : ‖y‖ ≤ 1/2) (hy : Miss a y) (h : t ∈ Icc 0 a.endTime) :
    ‖matrix z.child (y+core) t - matrix a (y+core) t‖ + allotted a.i ≤ allotted z.child.i := by
  have u : ‖matrix z.child (y+core) t - matrix a (y+core) t‖ ≤ tolerance a.i := off_step z k hy ⟨t,
    h⟩
  have q : allotted a.i + 2*quota a.i + 4*tolerance a.i ≤ allotted (a.i+1) :=
    a.plan.next_bound
  change _ ≤ allotted (a.i+1)
  linarith only [u,q,quota_pos a.i,show 0 < tolerance a.i from level_pos _ _ _]

/-- Assume `Feasible` at the index of the stage a and `Accurate` at the index of the next stage
`z.child`. Then there is a point y with ‖y‖ ≤ 1/2 whose image in the label space of the next stage
has norm at most twice the mask radius of that stage, and which lies outside all masks of that
stage. -/
lemma escape_child (z : Insertion a) (p : Feasible a.i) (q : Accurate z.child.i) :
    ∃ y : Plane, ‖y‖ ≤ 1/2 ∧ ‖z.child.ι y‖ ≤ 2*z.child.size ∧ Miss z.child y := by
  have k : 0 < a.wave := level_pos _ _ _
  have u : a.dir ≠ 0 := a.c.direction_ne _ a.active.atStart
  have size : z.child.size ≤ 1/4 := small_width _ q
  suffices e : ∃ y : Plane, ‖z.child.ι y‖ ≤ 2*z.child.size ∧ Miss z.child y by
    obtain ⟨y,m,o⟩ := e
    have w := z.child.π.le_of_opNorm_le z.child.hist.anchor.norm (z.child.ι y)
    rw [z.child.hist.anchor.right,one_mul] at w
    exact ⟨y,(w.trans m).trans (by linarith),m,o⟩
  suffices ex : ∃ y : Plane, ‖a.extension y‖ ≤ 2*z.child.size ∧
      gap (tower a.ι a.dir a.wave y).2 > z.child.size by
    obtain ⟨y,m,v⟩ := ex
    refine ⟨y,m,?_⟩
    intro k i
    change z.child.deck.erase k (z.child.ι y) ∈
      patchSet (nextPeriods (nextPeriods a.Γ)) z.child.size at i
    rw [patchSet_next,patchSet_next] at i
    apply v.not_ge
    cases k with
    | zero =>
      rw [z.child.deck.zero] at i
      exact i.1.2
    | succ k => exact i.1.2
  refine escape (ι:=a.ι) k u z.child.width_pos size ?_
  have l : |(pair a.dir a.dir)⁻¹| ≤ 8 * Scales.scale 13 a.i ^ 2 := a.active.lower
  have m : ‖a.dir‖ ≤ Scales.scale 13 a.i := a.active.size
  have f : 0 < Scales.allowance a.i := level_pos _ _ _
  exact (mul_le_mul a.embed
    (mul_le_mul (mul_le_mul_of_nonneg_left l k.le) m (norm_nonneg _) (by positivity))
    (by positivity) f.le).trans p

/-- Let j ≤ n, ‖y‖ ≤ 1/2, and let y lie outside all masks of stage j. Then y lies outside all masks
of stage n, and at every time t ∈ [0, `s.expiry`) the velocity gradients of the stages n and j at
the label y + (1,1) differ by at most `allotted` at the index of stage n minus `allotted` at the
index of stage j. In particular the total change is at most 1. -/
lemma drift {j n : ℕ} (h : j≤n) (r : ‖y‖ ≤ 1/2) (hy : Miss (s.run j) y)
    (o : t ∈ Ico 0 s.expiry) :
    Miss (s.run n) y ∧
      ‖matrix (s.run n) (y+core) t - matrix (s.run j) (y+core) t‖ + allotted (s.run j).i ≤
        allotted (s.run n).i := by
  induction n,h using Nat.le_induction with
  | base => exact ⟨hy,by simp⟩
  | succ n h ih =>
    have u := step_cost (s.run n).add r ih.1 (t:=t) ⟨o.1,(o.2.trans (s.after n)).le⟩
    let M := fun k => matrix (s.run k) (y+core) t
    change ‖M (n+1)-M n‖ + _ ≤ allotted (s.run (n+1)).i at u
    refine ⟨off_mask (s.run n).add ih.1,?_⟩
    linarith only [norm_sub_le_norm_sub_add_norm_sub (M (n+1)) (M n) (M j),ih.2,u]

/-- Assume that the image of y in the label space of the stage a has norm at most twice the mask
radius `a.size`, and that `Accurate a.i` holds. Then, from the early time of the cycle of a to its
end, the vorticity ∂₁u₂ - ∂₂u₁ at the label y + (1,1) is at most -δ²g/2 + 1, where δ and g are the
inclination and the speed of that cycle. -/
lemma shadow (a : State s) (hy : ‖a.ι y‖ ≤ 2*a.size) (q : Accurate a.i)
    (b : t ∈ Icc a.c.early a.endTime) :
    Vortex.spin (matrix a (y+core) t) ≤ -(a.c.δ^2*a.c.g)/2 + 1 := by
  rw [matrix_shift]
  have w := spatial_diff a.station.flow.stored (a.ι y) (clampTime a.ht t)
  have r := (abs_le.mp (w.trans (accurate_diff _ q hy))).2
  exact (sub_le_iff_le_add'.mp r).trans (add_le_add_left (central a.drive b) _)

/-- The quantities δₙ² gₙ formed from the inclination and the speed of the cycle of stage n tend to
infinity. -/
lemma incline_growth (s : Start) :
    Tendsto (fun n => (s.run n).c.δ^2*(s.run n).c.g) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro K
  obtain ⟨n,h⟩ := eventually_atTop.mp (s.grows.eventually_ge_atTop K)
  filter_upwards [eventually_ge_atTop (n+1)] with k q
  cases k with
  | zero => omega
  | succ k =>
    have b := (s.run k).add.space.gap
    let c := (s.run (k+1)).c
    exact (h k (by omega)).trans ((le_mul_of_one_le_left (s.run k).c.speed.le
      (by norm_num : (1:ℝ)≤100)).trans (b.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one c.pos.le c.le (by decide : 2≤16)) c.speed.le)))

/-- For every real K there are a stage j and a label y such that the early time of the cycle of
stage j is before the lifespan `s.expiry`, and the vorticity ∂₁u₂ - ∂₂u₁ at the label y is at most
-K for all stages n ≥ j and all times from that early time up to, but not including, `s.expiry`. The
label depends on K but not on the time or on n. -/
theorem persistent_spin (s : Start) (K : ℝ) :
    ∃ (j : ℕ) (y : Plane), (s.run j).c.early < s.expiry ∧
      ∀ t ∈ Ico (s.run j).c.early s.expiry, ∀ n ≥ j,
        Vortex.spin (matrix (s.run n) y t) ≤ -K := by
  have h : Tendsto (fun n => (s.run n).i) atTop atTop := s.horizon.late
  have e : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  obtain ⟨i,u,v,w⟩ := ((h.eventually feasible).and
    ((((h.comp e).eventually accurate)).and
      (((incline_growth s).comp e).eventually_ge_atTop (2*(K+3))))).exists
  obtain ⟨y,g,m,o⟩ := escape_child (s.run i).add u v
  let j := i+1
  let a := s.run j
  have l : a.c.early < s.expiry := a.add.space.early.trans (s.interior (j+1))
  refine ⟨j,y+core,l,?_⟩
  intro t b n r
  have z := shadow a m v (t:=t) ⟨b.1,(b.2.trans (s.after j)).le⟩
  have k := (drift (s:=s) (j:=j) r (y:=y) g o
    (t:=t) ⟨a.c.start.trans (a.c.start_lt.le.trans b.1),b.2⟩).2
  change 2*(K+3) ≤ a.c.δ^2*a.c.g at w
  linarith only [spin_le (matrix (s.run n) (y+core) t) (matrix a (y+core) t),k,z,w,
    allotted_le (s.run n).i,allotted_nn a.i]

/-- The map F ↦ F₂₁ - F₁₂ on real 2×2 matrices is continuous. -/
lemma spin_continuous : Continuous Vortex.spin := by unfold Vortex.spin;fun_prop

/-- Suppose the velocity gradients of the stages converge pointwise to M(y,t) for every label y and
every t in the open interval (0, `s.expiry`). Then for every real K there is a label y, depending on
K, such that the vorticity of M(y,t) is at most -K for all t < `s.expiry` sufficiently close to
`s.expiry`. -/
theorem limit_spin (s : Start) (M : Plane → ℝ → Quad ℝ)
    (h : ∀ y t, t ∈ Ioo 0 s.expiry →
      Tendsto (fun n => matrix (s.run n) y t) atTop (𝓝 (M y t))) (K : ℝ) :
    ∃ y : Plane, ∀ᶠ t in 𝓝[<] s.expiry, Vortex.spin (M y t) ≤ -K := by
  obtain ⟨j,y,l,g⟩ := persistent_spin s K
  refine ⟨y,?_⟩
  filter_upwards [Ioo_mem_nhdsLT l] with t k
  have m : 0<t := (s.run j).c.start.trans_lt ((s.run j).c.start_lt.trans k.1)
  exact le_of_tendsto (spin_continuous.continuousAt.tendsto.comp (h y t ⟨m,k.2⟩))
    (eventually_atTop.mpr ⟨j,g t ⟨k.1.le,k.2⟩⟩)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Set Filter Topology Scales

open scoped ENNReal NNReal

variable {s : Start} {a : State s} {t : ℝ} {y : Plane}

/-- The type of triples (M, Q, g): two real 2×2 matrices and a vector of the plane, with the maximum
norm. It holds the velocity gradient, the negative pressure Hessian and the temperature gradient at
one label and time. -/
abbrev Values := Quad ℝ × Quad ℝ × Plane

/-- The triple (M, Q, g) of a scene: the velocity gradient, the matrix Q (the negative pressure
Hessian for an exact solution) and the temperature gradient, all with derivatives in physical
variables. -/
def readScene (u : Scene) : Values := (u.M,u.Q,u.g)

/-- The scene of the stage a (deformation gradient, its time derivatives, and the gradients of net
acceleration and temperature) at the physical label y and time t, where t is first replaced by the
nearest point of the time interval [0,T] of the stage. -/
def physical (a : State s) (y : Plane) (t : ℝ) :=
  atPath a.ι a.θ a.X (a.ι y) (clampTime a.ht t)

/-- The triple (M, Q, g) of the stage a at the pair p = (t,y) of a time and a physical label:
velocity gradient, negative pressure Hessian and temperature gradient in physical variables. -/
def values (a : State s) (p : ℝ × Plane) : Values :=
  readScene (physical a p.2 p.1)

/-- The distance between the triples (M, Q, g) of two scenes does not change when both scenes are
transformed by the reflection rule `flipScene`. -/
lemma flipDifference (u v : Scene) :
    ‖readScene (flipScene u) - readScene (flipScene v)‖ = ‖readScene u-readScene v‖ := by
  have q (x y : ℝ) : ‖-x - -y‖ = ‖x-y‖ := by rw [← neg_sub',norm_neg]
  simp only [readScene,Scene.M,Scene.Q,Scene.g,flipScene,flipQ_spatial,flipQ_covec]
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,flipQ,q]

/-- For either reflection m, R or S, the scene of a stage at the label y is obtained by the rule
`flipScene` from its scene at the reflected label m y, at the same time. -/
lemma physicalMirror (a : State s) (m : Mirror.Axis) (y : Plane) (t : ℝ) :
    physical a y t = flipScene (physical a (Mirror.map m y) t) := by
  unfold physical
  cases m with
  | R =>
    rw [mirrorAt a.groupAct.R a.mat.energy.nice a.mat.heat.smooth
      a.reflects.tempR a.reflects.bodyR (a.ι y),a.groupAct.R.phys]
  | S =>
    rw [mirrorAt a.groupAct.S a.mat.energy.nice a.mat.heat.smooth
      a.reflects.tempS a.reflects.bodyS (a.ι y),a.groupAct.S.phys]

/-- At times in [0, `a.endTime`] the scene of the stage at a physical label is the scene of the
solution restricted to that interval. -/
lemma physicalCut (a : State s) (x : Plane) (v : Time a.endTime) :
    physical a x v = atPath a.ι a.temp0 a.path0 (a.ι x) v := by
  change physical a x (toTime a.valid v) = _
  rw [physical,clamp_eq,State.temp0,State.path0,cut_atPath _ a.mat.energy.nice a.mat.heat.smooth]

/-- Let 0 ≤ T ≤ 1/8, G ≥ 0, W ≥ 0 and (1 + 16TW)G ≤ σ. Then 8GT + ε, `pressureCost G W T` + ε = 4G +
64GTW + ε and 4G + ε are all at most 4σ + ε. -/
lemma earlyBound {T G W ε σ : ℝ} (p : 0 ≤ T) (h : T ≤ 1/8)
    (g : 0 ≤ G) (w : 0 ≤ W) (small : (1+16*T*W)*G ≤ σ) :
    max (8*G*T+ε) (max (pressureCost G W T + ε) (4*G+ε)) ≤ 4*σ+ε := by
  have i : G ≤ σ := by
    nlinarith only [small,show 0 ≤ T*W*G from by positivity]
  apply max_le
  · nlinarith only [i,h,g]
  unfold pressureCost
  apply max_le <;> linarith only [i,small]

/-- At times in [0, `a.endTime`] not later than the early time of the cycle of a, and at labels x
with x₁ ≥ 0 and x₂ ≥ 0, the insertion changes the triple (M, Q, g) by at most 4 `quota a.i` +
`tolerance a.i`. -/
lemma localCost (z : Insertion a) (x : Plane) (v : Time a.endTime)
    (time : (v:ℝ) ≤ a.c.early) (hx : 0 ≤ x.1) (hy : 0 ≤ x.2) :
    ‖values z.child (v,x) - values a (v,x)‖ ≤ 4*quota a.i + tolerance a.i := by
  let u := a.extension x
  let b := (u + -(a.extension core)).1
  have ax : a.π u.1.1 = x := a.old.anchor.right _
  have c := quadrantOn (g:=a.groupAct) (θ:=a.temp0) (X:=a.path0) z.flight a.plan.step.fit
    (soundSlope z.flight _) a.sym a.old.anchor (a.patch z.k) z.result u
    (by rw [ax]; exact hx)
    (by rw [ax]; exact hy) v
  have close := c.2.mono a.reserves.repeatedTests.impact
  obtain ⟨m,j⟩ := z.sh.effects b v
  have diff := Sprout.effects_real m j (z.sh.slope b v) (a.real b.1 v).speed close
  have old : atPath a.ι a.temp a.path b.1 v = physical a x v := by
    rw [physicalCut]
    refine (sceneShift a.ι (a.ι core) ⟨a.temp0,a.path0,0,0⟩ b.1 v).trans ?_
    have eq : b.1 + a.ι core = a.ι x := by
      change (a.ι x + -(a.ι core)) + a.ι core = _
      rw [add_assoc,neg_add_cancel,add_zero]
    rw [eq]
  rw [old] at diff
  have gain : z.beam.gain z.e 0 v ≤ a.slot.earlyG := by
    apply (z.entry.small v time).trans
    rw [Cycle.G,z.hi]
    exact le_rfl
  have w : 0 ≤ motionBound a.i := (level_pos _ _ _).le
  have p := a.pos.le
  have small : (1+16*a.endTime*motionBound a.i)*z.beam.gain z.e 0 v ≤ quota a.i :=
    (mul_le_mul_of_nonneg_left gain (by positivity)).trans a.plan.signed
  apply le_trans _ (earlyBound p a.slot.short (z.beam.gain_pos z.entry.pos _ _).le w small)
  change ‖readScene (atPath a.extension z.heat z.Q u (clampTime a.pos v)) -
    readScene (physical a x v)‖ ≤ _
  rw [clamp_eq]
  exact max_le ((diff.1).trans (le_max_left _ _))
    ((max_le_max diff.2.1 diff.2.2).trans (le_max_right _ _))

/-- The bound of `localCost` holds at every label of the plane: at times in [0, `a.endTime`] not
later than the early time of the cycle of a, the insertion changes the triple (M, Q, g) by at most 4
`quota a.i` + `tolerance a.i`. The other quadrants follow by the two reflections. -/
lemma fullCost (z : Insertion a) (v : Time a.endTime) (time : (v:ℝ) ≤ a.c.early)
    (x : Plane) :
    ‖values z.child (v,x) - values a (v,x)‖ ≤ 4*quota a.i + tolerance a.i := by
  let A (y : Plane) := ‖values z.child (v,y) - values a (v,y)‖ ≤ 4*quota a.i + tolerance a.i
  have flip (m : Mirror.Axis) (y : Plane) (h : A (Mirror.map m y)) : A y := by
    change ‖readScene (physical z.child y v)-readScene (physical a y v)‖ ≤ _
    rw [physicalMirror z.child m y,physicalMirror a m y,flipDifference]
    exact h
  exact Actions.base.complete A (flip .R) (flip .S) (fun y => localCost z y v time) x

/-- At every label and every time from 0 to the starting time of the cycle of a, the change of the
triple (M, Q, g) caused by the insertion is at most 2 (`allotted z.child.i` - `allotted a.i`), where
`allotted i` = 1 - 2⁻ⁱ. -/
lemma stepValues (z : Insertion a) (p : ℝ × Plane) (k : 0 ≤ p.1) (b : p.1 ≤ a.c.t) :
    ‖values z.child p - values a p‖ + 2*allotted a.i ≤ 2*allotted z.child.i := by
  let v : Time a.endTime := ⟨p.1,k,b.trans a.c.span.le⟩
  have h : ‖values z.child p - values a p‖ ≤ 4*quota a.i + tolerance a.i :=
    fullCost z v (b.trans a.c.start_lt.le) p.2
  have j : allotted a.i + 2*quota a.i + 4*tolerance a.i ≤ allotted (a.i+1) :=
    a.plan.next_bound
  change _ ≤ 2*allotted (a.i+1)
  linarith only [j,h,show 0 < tolerance a.i from level_pos _ _ _]

/-- For stages m ≤ n, every label and every time from 0 to the starting time `s.stamp m` of the
cycle of stage m, the triples (M, Q, g) of the two stages differ by at most twice the difference of
the values of `allotted` at their indices. -/
lemma sumValues {m n : ℕ} (p : ℝ × Plane) (k : 0 ≤ p.1) (h : p.1 ≤ s.stamp m) (i : m ≤ n) :
    ‖values (s.run n) p-values (s.run m) p‖ + 2*allotted (s.run m).i ≤
      2*allotted (s.run n).i := by
  induction n,i using Nat.le_induction with
  | base => simp
  | succ n b ih =>
    let f := fun j => values (s.run j) p
    have u := stepValues (s.run n).add p k (h.trans (s.rising.monotone b))
    change ‖f (n+1) - f n‖ + _ ≤ 2*allotted (s.run (n+1)).i at u
    linarith only [ih,u,norm_sub_le_norm_sub_add_norm_sub (f (n+1)) (f n) (f m)]

/-- For stages m ≤ n, every label and every time from 0 to `s.stamp m`, the triples (M, Q, g) of the
two stages differ by at most 2·2⁻ⁱ, where i is the index of stage m. -/
lemma tailValues {m n : ℕ} (p : ℝ × Plane) (k : 0 ≤ p.1) (h : p.1 ≤ s.stamp m) (i : m ≤ n) :
    dist (values (s.run n) p) (values (s.run m) p) ≤ 2*(1/2:ℝ)^(s.run m).i := by
  have u := (sumValues p k h i).trans (mul_le_mul_of_nonneg_left (allotted_le _) (by norm_num))
  rw [dist_eq_norm]
  unfold allotted at u
  linarith only [u]

/-- The bounds 2·2⁻ⁱ, with i the index of stage m, tend to zero as m → ∞. -/
lemma tailSmall (s : Start) :
    Tendsto (fun m => 2*(1/2:ℝ)^(s.run m).i) atTop (𝓝 0) := by
  have h : Tendsto (fun m => (s.run m).i) atTop atTop := s.horizon.late
  simpa only [mul_zero,Function.comp_apply] using! (tendsto_const_nhds (x:=(2:ℝ))).mul
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp h)

/-- The limit as n → ∞ of the triples (M, Q, g) of the stages at p = (t,y). It is the actual limit
when 0 ≤ t < `s.expiry` (`pointwise`); at other times the definition gives an unspecified value if
there is no convergence. -/
def gradientLimit (s : Start) (p : ℝ × Plane) := limUnder atTop (fun n => values (s.run n) p)

/-- At every label and every time t with 0 ≤ t < `s.expiry`, the triples (M, Q, g) of the stages
converge to `gradientLimit`. -/
theorem pointwise {p : ℝ × Plane} (h : p.1 ∈ Ico 0 s.expiry) :
    Tendsto (fun n => values (s.run n) p) atTop (𝓝 (gradientLimit s p)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε e
  obtain ⟨m,b,c⟩ := ((s.covered h.2).and ((tailSmall s).eventually (gt_mem_nhds e))).exists
  exact ⟨m,fun n i => (tailValues p h.1 b.le i).trans_lt c⟩

/-- At every label and every time from 0 to the starting time `s.stamp m`, the limit `gradientLimit`
differs from the triple (M, Q, g) of stage m by at most 2·2⁻ⁱ, where i is the index of stage m. -/
lemma error {p : ℝ × Plane} (k : 0 ≤ p.1) {m : ℕ} (h : p.1 ≤ s.stamp m) :
    dist (gradientLimit s p) (values (s.run m) p) ≤ 2*(1/2:ℝ)^(s.run m).i := by
  have j := pointwise (s:=s) (p:=p) ⟨k,h.trans_lt (s.interior m)⟩
  exact le_of_tendsto (j.dist tendsto_const_nhds)
    (eventually_atTop.mpr ⟨m,fun n i => tailValues p k h i⟩)

/-- For every L < `s.expiry`, the triples (M, Q, g) of the stages converge to `gradientLimit`
uniformly over all times in [0,L] and all labels of the plane. -/
theorem uniform {L : ℝ} (h : L < s.expiry) :
    TendstoUniformlyOn (fun n => values (s.run n)) (gradientLimit s) atTop
      (Icc 0 L ×ˢ (univ : Set Plane)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  filter_upwards [s.covered h,(tailSmall s).eventually (gt_mem_nhds e)] with m b c
  intro p i
  exact (error (s:=s) (p:=p) i.1.1 (i.1.2.trans b.le)).trans_lt c

/-- The clockwise vorticity ∂₂u₁ - ∂₁u₂ of the limiting velocity gradient at the label y and time t.
It is minus the usual vorticity and is read along the particle with label y. -/
def clockwise (s : Start) (y : Plane) (t : ℝ) := -Vortex.spin (gradientLimit s (t,y)).1

/-- For every real K there is a label y, depending on K, such that the clockwise vorticity of the
limit at y is at least K for all t < `s.expiry` sufficiently close to `s.expiry`. -/
theorem large (s : Start) (K : ℝ) :
    ∃ y : Plane, ∀ᶠ t in 𝓝[<] s.expiry, K ≤ clockwise s y t := by
  obtain ⟨y,h⟩ := limit_spin s (fun y t => (gradientLimit s (t,y)).1)
    (fun y t i => (pointwise (s:=s) (p:=(t,y)) ⟨i.1.le,i.2⟩).fst_nhds) K
  refine ⟨y,?_⟩
  filter_upwards [h] with t i
  unfold clockwise
  linarith only [i]

/-- At each time t with 0 ≤ t < `s.expiry`, the clockwise vorticity of the limit is bounded over all
labels. The bound may depend on t. -/
lemma bounded (s : Start) (t : ℝ) (h : t ∈ Ico 0 s.expiry) :
    ∃ B : ℝ, ∀ y, ‖clockwise s y t‖ ≤ B := by
  obtain ⟨m,b⟩ := (s.covered h.2).exists
  let a := s.run m
  refine ⟨2*(2*(1/2:ℝ)^a.i + motionBound a.i),?_⟩
  intro y
  let v : Time a.endTime := ⟨t,h.1,b.le.trans a.c.span.le⟩
  have i := error (s:=s) (p:=(t,y)) h.1 b.le
  rw [dist_eq_norm] at i
  have j : ‖(gradientLimit s (t,y)).1 - matrix a y t‖ ≤ 2*(1/2:ℝ)^a.i :=
    (le_max_left _ _).trans i
  have f : ‖matrix a y t‖ ≤ motionBound a.i := by
    change ‖matrix a y v‖ ≤ _
    have e : y = y-core + core := (sub_add_cancel y core).symm
    rw [e,matrix_clip]
    exact (a.real _ _).speed
  rw [clockwise,norm_neg,Real.norm_eq_abs]
  exact (Vortex.spin_bound _).trans (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans j) |>.trans (add_le_add le_rfl f))
    (by norm_num))

/-- At each time t with 0 ≤ t < `s.expiry`, the supremum over all labels of the absolute value of
the clockwise vorticity of the limit is finite. -/
theorem sup_finite (s : Start) (t : ℝ) (h : t ∈ Ico 0 s.expiry) :
    (⨆ y : Plane, ‖clockwise s y t‖ₑ) < ⊤ := by
  obtain ⟨B,i⟩ := bounded s t h
  refine lt_of_le_of_lt (iSup_le fun y => ?_) (ENNReal.ofReal_lt_top (r:=B))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (i y)

/-- The supremum over all labels of the absolute value of the clockwise vorticity of the limit tends
to infinity as t tends to `s.expiry` from below. This is a limit through all times, not only along a
sequence. -/
theorem sup_diverges (s : Start) :
    Tendsto (fun t => ⨆ y : Plane, ‖clockwise s y t‖ₑ) (𝓝[<] s.expiry) (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top_iff_nnreal.mpr
  intro k
  obtain ⟨y,h⟩ := large s (k+1)
  filter_upwards [h] with t b
  apply lt_of_lt_of_le _ (le_iSup (fun z : Plane => ‖clockwise s z t‖ₑ) y)
  change (k : ℝ≥0∞) < (‖clockwise s y t‖₊ : ℝ≥0∞)
  rw [ENNReal.coe_lt_coe]
  change (k : ℝ) < ‖clockwise s y t‖
  rw [Real.norm_eq_abs]
  change (k:ℝ)+1 ≤ clockwise s y t at b
  linarith only [b,le_abs_self (clockwise s y t)]

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

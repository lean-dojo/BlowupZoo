/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Equivariance

/-!
# Gluing trials with disjoint supports

Two trials over the same old solution, each equal to it off its own patch, are combined on a common
label space. If the patches are disjoint, the two perturbations are added and the old solution is
kept once. The area and momentum defects then add without cross terms (`Trials.combine`), and the
coefficient hypotheses hold with twice the constant (`glueBase`), since near every label the sum has
the germ of one of the two trials. A `Drop` is a linear map of norm at most one between label spaces
which respects the embedded physical planes and the periods, for instance the map forgetting a
phase. It pulls trials and all their bounds back to the larger label space (`Drop.trial`,
`Drop.base`). `pairPieces` collects the gluing statements for a `Contribution`, and
`Contribution.dense` gives the hypotheses of the Newton iteration under a `Budget`.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint

variable {P : Type} {T : ℝ}

/-- The value of a vector field at the label `p`: the pair of its two components at `p`, each a
continuous function of time. -/
def atVector (x : Vec P T) (p : P) : Duo (Line T) := (x.1 p,x.2 p)

/-- The value of a `2 × 2` matrix field at the label `p`: its four entries at `p`, each a continuous
function of time. -/
def atMatrix (F : Mat P T) (p : P) : Quad (Line T) :=
  (atVector F.1 p,atVector F.2 p)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Trials

noncomputable section

open Endpoint Set Filter Topology

open scoped RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T : ℝ} {ht : 0<T} {ι : Hom Plane P} {Γ A B : Set P}
  {X Y Z U V : Body P T} {E H : Vec P T} {θ η τ : Field P T}

/-- The pair `(θ, X)` agrees with the old pair `(τ, Z)` off the set `A` as far as the two defect
equations require. At every label `p` outside `A` the displacements coincide in a neighbourhood of
`p`, and the accelerations and the temperatures coincide at `p`. -/
def Local (A : Set P) (τ θ : Field P T) (Z X : Body P T) :=
  ∀ p ∉ A, (∀ᶠ q in 𝓝 p, atVector X.1 q = atVector Z.1 q) ∧
    atVector X.2.2 p = atVector Z.2.2 p ∧ θ p = τ p

/-- The local data at the label `p` that enter the nonlinear terms: the deformation matrix `1 + D X`
and the net force `X_tt - (0, θ)`, both as functions of time. -/
def state (ι : Hom Plane P) (θ : Field P T) (X : Body P T) (p : P) :=
  (atMatrix (frame ι X.1) p, atVector (net θ X) p)

/-- If `(θ, X)` agrees with `(τ, Z)` off `A` in the sense of `Local`, then the deformation matrices
and the net forces of the two pairs coincide at every label outside `A`. -/
lemma Local.eq (h : Local A τ θ Z X) (ι : Hom Plane P) {p : P} (hp : p ∉ A) :
    state ι θ X p = state ι τ Z p := by
  obtain ⟨e,a,b⟩ := h p hp
  have u : X.1.1 =ᶠ[𝓝 p] Z.1.1 := e.mono fun _ w => congrArg Prod.fst w
  have v : X.1.2 =ᶠ[𝓝 p] Z.1.2 := e.mono fun _ w => congrArg Prod.snd w
  refine Prod.ext ?_ ?_
  · change atMatrix (frame ι X.1) p = atMatrix (frame ι Z.1) p
    simp only [atMatrix,frame,D,grad,dx,dy,atVector,Prod.fst_add,Prod.snd_add,Pi.add_apply,column,
      u.fderiv_eq (𝕜:=ℝ),v.fderiv_eq (𝕜:=ℝ)]
  · change atVector X.2.2 p - (0,θ p) = atVector Z.2.2 p - (0,τ p)
    rw [a,b]

/-- For smooth displacements, the deformation matrix and the net force of the combined pair `(θ + η
- τ, X + Y - Z)` are the sum of those of `(θ, X)` and `(η, Y)` minus those of `(τ, Z)`, at every
label. -/
lemma state_sum (ι : Hom Plane P) (x : Good X.1) (y : Good Y.1) (z : Good Z.1)
    (θ η τ : Field P T) (p : P) :
    state ι (θ+η-τ) (X+Y-Z) p = state ι θ X p + state ι η Y p - state ι τ Z p := by
  have eq : frame ι (X.1+Y.1-Z.1) = frame ι X.1 + frame ι Y.1 - frame ι Z.1 := by
    unfold frame
    rw [D_sub ι (x.add y) z,D_add ι x y]
    abel
  have n : net (θ+η-τ) (X+Y-Z) = net θ X + net η Y - net τ Z := by
    have h : forcing (θ+η-τ) = forcing θ + forcing η - forcing τ := by
      simp [forcing,Prod.mk_add_mk,Prod.mk_sub_mk]
    simp only [net,Prod.snd_add,Prod.snd_sub,h]
    abel
  unfold state
  rw [n,show frame ι (X+Y-Z).1 = _ from eq]
  rfl

/-- Let `A` and `B` be disjoint, let `(θ, X)` agree with `(τ, Z)` off `A` and `(η, Y)` agree with it
off `B`, with smooth displacements. Then for every function `f` of the deformation matrix and the
net force, linear or not, the value of `f` for `(θ + η - τ, X + Y - Z)` is the sum of its values for
`(θ, X)` and `(η, Y)` minus its value for `(τ, Z)`, at every label. This holds because at each label
at least one of the two pairs has the same data as `(τ, Z)`. -/
lemma evaluate {G : Type} [AddCommGroup G] (ι : Hom Plane P)
    (s : Disjoint A B) (a : Local A τ θ Z X) (b : Local B τ η Z Y)
    (x : Good X.1) (y : Good Y.1) (z : Good Z.1) (p : P)
    (f : Quad (Line T) × Duo (Line T) → G) :
    f (state ι (θ+η-τ) (X+Y-Z) p) =
    f (state ι θ X p) + f (state ι η Y p) - f (state ι τ Z p) := by
  rw [state_sum ι x y z]
  by_cases h : p ∈ A
  · rw [b.eq ι (fun m => Set.disjoint_left.mp s h m),add_sub_cancel_right,add_sub_cancel_right]
  · rw [a.eq ι h,add_sub_cancel_left,add_sub_cancel_left]

/-- Two trials over the same exact solution `(τ, Z)` are added when their patches are disjoint. Let
`(θ, X)` be a trial with flux defect `U` and momentum error `E`, equal to `(τ, Z)` off `A` in the
sense of `Local`, and `(η, Y)` a trial with defects `V`, `H`, equal to `(τ, Z)` off `B`, where `A`
and `B` are disjoint and the displacements and the fluxes `U`, `V` are smooth. Then `(θ + η - τ, X +
Y - Z)` is a trial with flux defect `U + V` and momentum error `E + H`. The determinant and the
pulled back force produce no cross terms, and the defects need not be supported in the patches. -/
theorem combine (old : Exact ι Γ ht τ Z)
    (first : Trial ι Γ ht θ X U E) (second : Trial ι Γ ht η Y V H)
    (s : Disjoint A B) (a : Local A τ θ Z X) (b : Local B τ η Z Y)
    (x : Good X.1) (y : Good Y.1) (z : Good Z.1) (u : Good U.1) (v : Good V.1) :
    Trial ι Γ ht (θ+η-τ) (X+Y-Z) (U+V) (E+H) := by
  refine ⟨(first.path.add second.path).sub old.path,first.fluxPath.add second.fluxPath,
    (first.init.add second.init).sub old.init,first.fluxInit.add second.fluxInit,
    (first.repeatT.add second.repeatT).sub old.repeatT,
    (first.repeatX.add second.repeatX).sub old.repeatX,
    first.repeatU.add second.repeatU,first.repeatE.add second.repeatE,?_,?_⟩
  · have h : Fiber.area ι (X+Y-Z).1 =
        Fiber.area ι X.1 + Fiber.area ι Y.1 - Fiber.area ι Z.1 :=
      funext fun p => evaluate ι s a b x y z p (fun w => det w.1)
    change div ι (U.1+V.1) = _
    rw [div_add ι u v,first.area,second.area,h,old.area]
    abel
  · have h : pull ι (θ+η-τ) (X+Y-Z) =
        pull ι θ X + pull ι η Y - pull ι τ Z := by
      have e (p : P) := evaluate ι s a b x y z p (fun w => times (turn w.1) w.2)
      exact Prod.ext (funext fun p => congrArg Prod.fst (e p))
        (funext fun p => congrArg Prod.snd (e p))
    rw [h,show pull ι θ X + pull ι η Y - pull ι τ Z - (E+H) =
      (pull ι θ X-E) + (pull ι η Y-H) - pull ι τ Z by abel]
    exact (first.mom.add second.mom).sub old.mom

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Trials

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint MeasureTheory Set ContinuousLinearMap

open scoped RealInnerProductSpace

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ι : Hom Plane P} {κ : Hom Plane Q} {Γ : Set P} {Λ : Set Q}
    {T r K : ℝ} {ht : 0<T}

/-- A linear map from a label space `Q`, with embedding `κ` of the physical plane and periods `Λ`,
to a label space `P` with embedding `ι` and periods `Γ`. It has norm at most one, respects the
embedded planes and maps periods to periods. Composition with it pulls fields on `P` back to `Q`.
The main examples, `leftDrop` and `rightDrop`, forget one of two phases. -/
structure Drop (κ : Hom Plane Q) (Λ : Set Q) (ι : Hom Plane P) (Γ : Set P) where
  /-- The underlying continuous linear map from the larger label space `Q` to `P`. -/
  f : Hom Q P
  /-- The map has operator norm at most one. -/
  norm : ‖f‖ ≤ 1
  /-- The map carries the embedded physical plane of `Q` to that of `P`: `f (κ v) = ι v`. -/
  plane : ∀ v, f (κ v) = ι v
  /-- The map sends every period in `Λ` to a period in `Γ`. -/
  period : ∀ z ∈ Λ, f z ∈ Γ

namespace Drop

variable (l : Drop κ Λ ι Γ) {x y : Vec P T} {F : Mat P T} {X U : Body P T}
    {θ : Field P T} {D₀ : Submodule ℝ HV} {t : Time T}

/-- The pullback `x ∘ f` of a vector field on `P` to `Q`, in each component. -/
def vec (x : Vec P T) : Vec Q T := (x.1 ∘ l.f,x.2 ∘ l.f)

/-- The pullback of a triple of vector fields on `P` to `Q`, in each of the three members. -/
def body (X : Body P T) : Body Q T := (l.vec X.1,l.vec X.2.1,l.vec X.2.2)

/-- The pullback of a `2 × 2` matrix field on `P` to `Q`, in each entry. -/
def mat (F : Mat P T) : Mat Q T := (l.vec F.1,l.vec F.2)

/-- The pullback of a scalar field with energy bound `K` at radius `r` has the same bound at the
same radius. -/
lemma energy (h : Energy ι r K θ) : Energy κ r K (θ ∘ l.f) := by
  obtain ⟨u,b,g⟩ := h.rep
  refine ⟨h.cont.comp l.f.continuous,u ∘ l.f,
    b.restrict l.f h.rad (mul_le_of_le_one_right h.rad.le l.norm),?_⟩
  intro t p
  apply (g t (l.f p)).trans
  filter_upwards with a
  simp only [Function.comp_apply,map_add,l.plane]

/-- The pullback of a vector field with componentwise energy bound `K` at radius `r` has the same
bound at the same radius. -/
lemma vector (h : VectorBound ι r K x) : VectorBound κ r K (l.vec x) :=
  ⟨l.energy h.x,l.energy h.y⟩

/-- The pullback of a triple of vector fields with energy bound `K` at radius `r` has the same bound
at the same radius. -/
lemma bodies (h : BodyEnergy ι r K X) : BodyEnergy κ r K (l.body X) :=
  ⟨l.vector h.a,l.vector h.b,l.vector h.c⟩

/-- If a flux triple `U` and a momentum error `x` have the common energy bound `K` at radius `r`,
then so do their pullbacks. -/
lemma errors (h : Errors ι r K U x) : Errors κ r K (l.body U) (l.vec x) :=
  ⟨l.bodies h.flux,l.vector h.mom⟩

/-- The pullback of a scalar field with multiplier bound `K` at radius `r`, that is, a Gevrey bound
in the supremum norm with time continuity on the fibers, has the same bound at the same radius. -/
lemma mult (h : Mult ι r K θ) : Mult κ r K (θ ∘ l.f) := by
  obtain ⟨v,e⟩ := h.path
  refine ⟨h.sup.restrict l.f h.sup.rad (mul_le_of_le_one_right h.sup.rad.le l.norm),
    v ∘ l.f,?_⟩
  intro q t p
  simp only [Function.comp_apply,map_add,l.plane]
  exact e (l.f q) t p

/-- The pullback of a vector field with componentwise multiplier bound `K` at radius `r` has the
same bound at the same radius. -/
lemma uniform (h : Uniform ι r K x) : Uniform κ r K (l.vec x) :=
  ⟨l.mult h.x,l.mult h.y⟩

/-- The pullback of a matrix field with entrywise multiplier bound `K` at radius `r` has the same
bound at the same radius. -/
lemma matrix (h : MatrixBound ι r K F) : MatrixBound κ r K (l.mat F) :=
  ⟨l.uniform h.x,l.uniform h.y⟩

/-- If all fiber restrictions of a vector field lie in a subspace of `L²(ℝ²; ℝ²)`, then all fiber
restrictions of its pullback lie in the same subspace. -/
lemma located (h : Located ι D₀ x) : Located κ D₀ (l.vec x) := by
  intro p t
  obtain ⟨v,i,g⟩ := h (l.f p) t
  refine ⟨v,i,?_⟩
  unfold Realizes at g ⊢
  apply g.trans
  filter_upwards with a
  simp only [spot,vec,Function.comp_apply,map_add,l.plane]

/-- The pullback of a smooth vector field is smooth. -/
lemma good (h : Good x) : Good (l.vec x) :=
  ⟨h.x.comp l.f.contDiff,h.y.comp l.f.contDiff⟩

/-- For a smooth vector field `x`, the Jacobian matrix of the pullback along `κ` is the pullback of
the Jacobian matrix along `ι`. -/
lemma derivative (h : Good x) : D κ (l.vec x) = l.mat (D ι x) := by
  simp only [D,mat,vec,grad,dx,dy,column_pull h.x,column_pull h.y,l.plane]

/-- For a smooth displacement `x`, the deformation matrix `1 + D x` of the pullback is the pullback
of the deformation matrix. -/
lemma frame_eq (h : Good x) : frame κ (l.vec x) = l.mat (frame ι x) := by
  unfold frame
  rw [l.derivative h]
  rfl

/-- For a smooth vector field, the divergence of the pullback along `κ` is the pullback of the
divergence along `ι`. -/
lemma divergence (h : Good x) : div κ (l.vec x) = div ι x ∘ l.f := by
  simp only [div,vec,dx,dy,column_pull h.x,column_pull h.y,l.plane]
  rfl

/-- If the second and third members of a triple are the first and second time derivatives of the
first, then the same holds for the pullback. -/
lemma motion (h : Motion ht X) : Motion ht (l.body X) :=
  ⟨⟨fun q => h.pos.x (l.f q),fun q => h.pos.y (l.f q)⟩,
    ⟨fun q => h.vel.x (l.f q),fun q => h.vel.y (l.f q)⟩⟩

/-- If a vector field vanishes at time `t` for every label, then so does its pullback. -/
lemma vanishes (h : Vanishes x t) : Vanishes (l.vec x) t :=
  fun q => h (l.f q)

/-- The pullback of a `Γ`-periodic scalar field is `Λ`-periodic. -/
lemma repeats (h : Repeats Γ θ) : Repeats Λ (θ ∘ l.f) := by
  intro z i p
  simp only [Function.comp_apply,map_add,h _ (l.period _ i)]

/-- The pullback of a `Γ`-periodic vector field is `Λ`-periodic. -/
lemma periods (h : Periods Γ x) : Periods Λ (l.vec x) :=
  ⟨l.repeats h.x,l.repeats h.y⟩

/-- The pullback of a `Γ`-periodic triple of vector fields is `Λ`-periodic. -/
lemma cyclic (h : Cyclic Γ X) : Cyclic Λ (l.body X) :=
  ⟨l.periods h.a,l.periods h.b,l.periods h.c⟩

/-- The pullback of a trial is a trial. If `(θ, X)` is a trial on `P` with flux defect `U` and
momentum error `x`, and the displacement and the flux are smooth, then the pullback of `(θ, X)` is a
trial on `Q` whose defects are the pullbacks of `U` and `x`. -/
theorem trial (a : Trial ι Γ ht θ X U x) (h : Good X.1) (k : Good U.1) :
    Trial κ Λ ht (θ ∘ l.f) (l.body X) (l.body U) (l.vec x) := by
  refine ⟨l.motion a.path,l.motion a.fluxPath,l.vanishes a.init,l.vanishes a.fluxInit,
    l.repeats a.repeatT,l.cyclic a.repeatX,l.cyclic a.repeatU,l.periods a.repeatE,?_,?_⟩
  · change div κ (l.vec U.1) = 1 - det (frame κ (l.vec X.1))
    rw [l.divergence k,l.frame_eq h,a.area]
    rfl
  · change Located κ freeᗮ
      (times (turn (frame κ (l.vec X.1))) (net (θ ∘ l.f) (l.body X)) - l.vec x)
    rw [l.frame_eq h]
    exact l.located a.mom

/-- The coefficient hypotheses `Base` of the Newton iteration pass from `(θ, X)` to its pullback
with the same radius `r` and constant `K`, provided that the triple `X` and the net force `X_tt -
(0, θ)` are smooth. -/
theorem base (a : Base ι r K θ X) (h : Nice X) (k : Good (net θ X)) :
    Base κ r K (θ ∘ l.f) (l.body X) := by
  have f : frames κ (l.body X) =
      (l.mat (frame ι X.1),l.mat (D ι X.2.1),l.mat (D ι X.2.2)) :=
    Prod.ext (l.frame_eq h.a) (Prod.ext (l.derivative h.b) (l.derivative h.c))
  have c : D κ (net (θ ∘ l.f) (l.body X)) = l.mat (D ι (net θ X)) := l.derivative k
  refine ⟨a.time,a.one,a.span,a.inv,?_,?_,?_,?_⟩
  · rw [f]
    exact ⟨l.matrix a.frame.a,l.matrix a.frame.b,l.matrix a.frame.c⟩
  · rw [c]
    exact l.matrix a.c
  · intro p t
    rw [show frame κ (l.body X).1 = _ from l.frame_eq h.a]
    exact a.lower (l.f p) t
  · intro p t
    rw [show frame κ (l.body X).1 = _ from l.frame_eq h.a,c]
    exact a.pressure (l.f p) t

end Drop

variable (ι : Hom Plane P) (Γ : Set P) (n m : Plane) (δ : ℝ)

/-- The map `((p, a), b) ↦ (p, a)` that forgets the second of two added phases. It leads from the
label space with the phases of `n` and `m` to the one with the phase of `n` only, both with the same
wavelength parameter `δ`. -/
def leftDrop : Drop (tower (tower ι n δ) m δ) (nextPeriods (nextPeriods Γ))
    (tower ι n δ) (nextPeriods Γ) where
  f := fst ℝ (P × ℝ) ℝ
  norm := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    change ‖x.1‖ ≤ max ‖x.1‖ ‖x.2‖
    exact le_max_left _ _
  plane _ := rfl
  period _ i := i.1

namespace Layer

/-- The linear map `((p, x), y) ↦ (p, y)`, which drops the first of two new angles and keeps the
second. -/
def keepRight (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Hom ((P × ℝ) × ℝ) (P × ℝ) :=
  ((fst ℝ P ℝ).comp (fst ℝ (P × ℝ) ℝ)).prod (snd ℝ (P × ℝ) ℝ)

/-- The map `((p, x), y) ↦ (p, y)` has operator norm at most one. -/
lemma norm_keepRight : ‖keepRight P‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro p
  change ‖(p.1.1,p.2)‖ ≤ _
  simp only [one_mul, Prod.norm_def]
  exact max_le_max (le_max_left _ _) le_rfl

end Layer

/-- The map `((p, a), b) ↦ (p, b)` that forgets the first of two added phases. It leads from the
label space with the phases of `n` and `m` to the one with the phase of `m` only, both with the same
wavelength parameter `δ`. -/
def rightDrop : Drop (tower (tower ι n δ) m δ) (nextPeriods (nextPeriods Γ))
    (tower ι m δ) (nextPeriods Γ) where
  f := Layer.keepRight P
  norm := Layer.norm_keepRight
  plane _ := rfl
  period _ i := ⟨i.1.1,i.2⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set Filter Topology

open scoped ContDiff

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T r K A B : ℝ} {ι : Hom Plane P} {p : P}
  {θ η τ : Field P T} {X Y V : Body P T}
  {x y : Vec P T} {F G H : Mat P T}

/-- Near every label, `f` coincides either with `g` or with `h`. The choice may depend on the
label. -/
def LocalChoice {E : Type*} (f g h : P → E) :=
  ∀ p, (f =ᶠ[𝓝 p] g) ∨ (f =ᶠ[𝓝 p] h)

omit [NormedSpace ℝ P] in
/-- If `f` coincides near every label with `g` or with `h`, then `v ∘ f` coincides near every label
with `v ∘ g` or with `v ∘ h`, for every function `v`. -/
lemma LocalChoice.post {E L : Type*} {f g h : P → E}
    (a : LocalChoice f g h) (v : E → L) :
    LocalChoice (v ∘ f) (v ∘ g) (v ∘ h) :=
  fun p => (a p).imp (fun e => e.fun_comp v) (fun e => e.fun_comp v)

/-- Suppose that `f` coincides near every label with `g` or with `h`. If `g` and `h` have Gevrey
bounds `A` and `B` at the same radius `r`, then `f` has the bound `A + B` at radius `r`. No
quantitative transition zone is needed, because equality near a label identifies all derivatives
there. -/
lemma glueBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : P → E}
    (a : Bound r A g) (b : Bound r B h) (j : LocalChoice f g h) :
    Bound r (A+B) f := by
  obtain ⟨u,hu,ku⟩ := a.jets
  obtain ⟨v,hv,kv⟩ := b.jets
  refine ⟨a.rad,?_,fun n => u n + v n,?_,mass_add ku kv⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    rcases j p with e|e
    · exact a.smooth.contDiffAt.congr_of_eventuallyEq e
    exact b.smooth.contDiffAt.congr_of_eventuallyEq e
  intro p n
  rcases j p with e|e
  · rw [(e.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (hu p n).trans (le_add_of_nonneg_right (envelope_nn' hv n))
  rw [(e.iteratedFDeriv ℝ n).eq_of_nhds]
  exact (hv p n).trans (le_add_of_nonneg_left (envelope_nn' hu n))

/-- Suppose that the scalar field `f` coincides near every label with `g` or with `h`. If `g` and
`h` have multiplier bounds `A` and `B` at the same radius `r`, then `f` has the multiplier bound `A
+ B` at radius `r`. Continuity in time, uniformly on each fiber, follows from that of `g` and `h`,
even if the fiber meets both patches. -/
lemma glueMult {f g h : Field P T} (a : Mult ι r A g) (b : Mult ι r B h)
    (j : LocalChoice f g h) : Mult ι r (A+B) f := by
  have d := glueBound a.sup b.sup j
  obtain ⟨u,hu⟩ := a.path
  obtain ⟨v,hv⟩ := b.path
  have w (p : P) : Continuous (coeffAt ι d p) := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    have k := (norm_gap (u p).continuous t).add (norm_gap (v p).continuous t)
    rw [zero_add] at k
    apply squeeze_zero (fun _ => norm_nonneg _) _ k
    intro i
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro z
    change ‖f (p+ι z) i - f (p+ι z) t‖ ≤ _
    rcases j (p+ι z) with e|e
    · rw [e.eq_of_nhds,←hu,←hu]
      exact ((u p i-u p t).norm_coe_le_norm z).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    rw [e.eq_of_nhds,←hv,←hv]
    exact ((v p i-v p t).norm_coe_le_norm z).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  exact ⟨d,fun p => ⟨_,w p⟩,fun _ _ _ => rfl⟩

/-- The values at the label `p` of the temperature `θ` and of the displacement, velocity and
acceleration in the triple `X`, all as functions of time. Equality of these data near a label is the
form in which two branches are compared. -/
def atBody (θ : Field P T) (X : Body P T) (p : P) :=
  (θ p,atVector X.1 p,atVector X.2.1 p,atVector X.2.2 p)

/-- If the matrix field `F` coincides near every label with `G` or with `H`, and `G`, `H` have
entrywise multiplier bounds `A`, `B` at the same radius, then `F` has the entrywise multiplier bound
`A + B` at that radius. -/
lemma glueMatrix (a : MatrixBound ι r A G) (b : MatrixBound ι r B H)
    (h : LocalChoice (atMatrix F) (atMatrix G) (atMatrix H)) :
    MatrixBound ι r (A+B) F :=
  ⟨⟨glueMult a.x.x b.x.x (h.post (·.1.1)),glueMult a.x.y b.x.y (h.post (·.1.2))⟩,
    ⟨glueMult a.y.x b.y.x (h.post (·.2.1)),glueMult a.y.y b.y.y (h.post (·.2.2))⟩⟩

/-- If two vector fields coincide near the label `p`, then their Jacobian matrices coincide near
`p`. -/
lemma sameD (ι : Hom Plane P) (h : atVector x =ᶠ[𝓝 p] atVector y) :
    atMatrix (D ι x) =ᶠ[𝓝 p] atMatrix (D ι y) := by
  have e : x.1 =ᶠ[𝓝 p] y.1 := h.fun_comp Prod.fst
  have f : x.2 =ᶠ[𝓝 p] y.2 := h.fun_comp Prod.snd
  have u : fderiv ℝ x.1 =ᶠ[𝓝 p] fderiv ℝ y.1 := e.fderiv
  have v : fderiv ℝ x.2 =ᶠ[𝓝 p] fderiv ℝ y.2 := f.fderiv
  filter_upwards [u,v] with q i j
  simp only [atMatrix,atVector,D,grad,dx,dy,column,i,j]

/-- If two pairs of a temperature and a displacement triple coincide near the label `p`, then their
deformation matrices `1 + D X` coincide near `p`. -/
lemma sameFrame (ι : Hom Plane P) (h : atBody τ V =ᶠ[𝓝 p] atBody θ X) :
    atMatrix (frame ι V.1) =ᶠ[𝓝 p] atMatrix (frame ι X.1) := by
  have e : atVector V.1 =ᶠ[𝓝 p] atVector X.1 := h.fun_comp (·.2.1)
  exact (sameD ι e).fun_comp (fun m => unit+m)

omit [NormedSpace ℝ P] in
/-- If two pairs of a temperature and a displacement triple coincide near the label `p`, then their
net forces `X_tt - (0, θ)` coincide near `p`. -/
lemma sameNet (h : atBody τ V =ᶠ[𝓝 p] atBody θ X) :
    atVector (net τ V) =ᶠ[𝓝 p] atVector (net θ X) := by
  have u : τ =ᶠ[𝓝 p] θ := h.fun_comp Prod.fst
  have v : atVector V.2.2 =ᶠ[𝓝 p] atVector X.2.2 := h.fun_comp (·.2.2.2)
  filter_upwards [u,v] with q a b
  change atVector V.2.2 q - (0,τ q) = atVector X.2.2 q - (0,θ q)
  rw [a,b]

/-- Suppose that `(τ, V)` coincides near every label with `(θ, X)` or with `(η, Y)`. If the matrices
`1 + D X`, `D X_t`, `D X_tt` have multiplier bound `A` and the corresponding matrices of `Y` have
multiplier bound `B` at the same radius, then those of `V` have multiplier bound `A + B` at that
radius. -/
lemma glueFrames (a : TensorSup ι r A (frames ι X)) (b : TensorSup ι r B (frames ι Y))
    (h : LocalChoice (atBody τ V) (atBody θ X) (atBody η Y)) :
    TensorSup ι r (A+B) (frames ι V) := by
  refine ⟨glueMatrix a.a b.a ?_,glueMatrix a.b b.b ?_,glueMatrix a.c b.c ?_⟩
  · exact fun p => (h p).imp (sameFrame ι) (sameFrame ι)
  · intro p
    rcases h p with e|e
    · exact Or.inl (sameD ι (x:=V.2.1) (y:=X.2.1) (e.fun_comp (·.2.2.1)))
    exact Or.inr (sameD ι (x:=V.2.1) (y:=Y.2.1) (e.fun_comp (·.2.2.1)))
  intro p
  rcases h p with e|e
  · exact Or.inl (sameD ι (x:=V.2.2) (y:=X.2.2) (e.fun_comp (·.2.2.2)))
  exact Or.inr (sameD ι (x:=V.2.2) (y:=Y.2.2) (e.fun_comp (·.2.2.2)))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If two matrix fields have the same value at the label `p` as functions of time, then their real
matrices at `p` coincide at every time `t`. -/
lemma equalEntries (e : atMatrix F p = atMatrix G p) (t : Time T) :
    entries F p t = entries G p t :=
  congrArg (fun m : Quad (Line T) => ((m.1.1 t,m.1.2 t),(m.2.1 t,m.2.2 t))) e

/-- Let `(θ, X)` satisfy the coefficient hypotheses `Base` with constant `K`, and let `(τ, V)`
coincide with it near the label `p`. Then at `p` and every time the pair `(τ, V)` satisfies the
pointwise lower bound on the deformation matrix with constant `2K/2` in place of `K/2`, and the
pointwise pressure condition `cushion`. -/
lemma gluePoint (a : Base ι r K θ X) (e : atBody τ V =ᶠ[𝓝 p] atBody θ X) (t : Time T) :
    lowerAt (2*K/2) (entries (frame ι V.1) p t) ∧
      cushion T (entries (frame ι V.1) p t) (entries (D ι (net τ V)) p t) := by
  rw [equalEntries (sameFrame ι e).eq_of_nhds t,
    equalEntries (sameD ι (sameNet e)).eq_of_nhds t]
  refine ⟨?_,a.pressure _ _⟩
  intro v
  apply (a.lower p t v).trans
  exact mul_le_mul_of_nonneg_right
    (by nlinarith only [sq_nonneg K] : (K/2)^2 ≤ (2*K/2)^2) (sq_nonnegative _)

/-- Suppose that `(τ, V)` coincides near every label with `(θ, X)` or with `(η, Y)`, and that both
of these satisfy the coefficient hypotheses `Base` of the Newton iteration at radius `r` with
constant `K`. Then `(τ, V)` satisfies them at radius `r` with constant `2K`. -/
theorem glueBase (a : Base ι r K θ X) (b : Base ι r K η Y)
    (h : LocalChoice (atBody τ V) (atBody θ X) (atBody η Y)) :
    Base ι r (2*K) τ V := by
  have u := glueFrames a.frame b.frame h
  have v : MatrixBound ι r (K/8 + K/8) (D ι (net τ V)) := by
    apply glueMatrix a.c b.c
    intro p
    rcases h p with e|e
    · exact Or.inl (sameD ι (sameNet e))
    exact Or.inr (sameD ι (sameNet e))
  rw [show K/8+K/8 = 2*K/8 by ring] at u v
  have m (p : P) (t : Time T) :
      lowerAt (2*K/2) (entries (frame ι V.1) p t) ∧
      cushion T (entries (frame ι V.1) p t) (entries (D ι (net τ V)) p t) := by
    rcases h p with e|e
    · exact gluePoint a e t
    exact gluePoint b e t
  exact ⟨a.time,by linarith only [a.one],by linarith only [a.one,a.span],
    by linarith only [a.inv],u,v,fun p t => (m p t).1,fun p t => (m p t).2⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set Filter Topology ContinuousLinearMap Signal

open scoped RealInnerProductSpace

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ι : Hom Plane P} {Γ A B : Set P} {T r K M e ε : ℝ}
    {ht : 0<T} {d : ℕ}
    {θ η τ : Field P T} {X Y Z U V : Body P T} {E H : Vec P T}

/-- The pair `(θ, X)` coincides with the pair `(τ, Z)` near every label outside the set `A`:
temperature, displacement, velocity and acceleration are equal on a neighbourhood of each such
label, at all times. -/
def AgreesOff (A : Set P) (τ θ : Field P T) (Z X : Body P T) :=
  ∀ p ∉ A, atBody θ X =ᶠ[𝓝 p] atBody τ Z

omit [NormedSpace ℝ P] in
/-- Agreement near every label outside `A` implies the weaker agreement `Trials.Local` used to add
the defects. -/
lemma AgreesOff.localData (a : AgreesOff A τ θ Z X) : Trials.Local A τ θ Z X := by
  intro p i
  have h := a p i
  exact ⟨h.mono fun _ e => congrArg (fun z => z.2.1) e,congrArg (fun z => z.2.2.2) h.eq_of_nhds,
    congrArg Prod.fst h.eq_of_nhds⟩

omit [NormedSpace ℝ P] in
/-- Let `A` and `B` be disjoint, and let `(θ, X)` and `(η, Y)` agree with `(τ, Z)` off `A` and off
`B` respectively. Then the combined pair `(θ + η - τ, X + Y - Z)` coincides near every label with
`(θ, X)` or with `(η, Y)`: with the first at labels in `A`, with the second at all other labels. -/
lemma choose (s : Disjoint A B) (a : AgreesOff A τ θ Z X) (b : AgreesOff B τ η Z Y) :
    LocalChoice (atBody (θ+η-τ) (X+Y-Z)) (atBody θ X) (atBody η Y) := by
  intro p
  by_cases i : p ∈ A
  · left
    filter_upwards [b p (fun j => Set.disjoint_left.mp s i j)] with q h
    change atBody θ X q + atBody η Y q - atBody τ Z q = _
    rw [h,add_sub_cancel_right]
  · right
    filter_upwards [a p i] with q h
    change atBody θ X q + atBody η Y q - atBody τ Z q = _
    rw [h,add_sub_cancel_left]

/-- A trial `(θ, X)` with flux defect `U` and momentum error `E`, together with the estimates that
survive reflection, pullback and gluing: the coefficient hypotheses with constant `K`, defects of
size `e` at radius `r`, and some finite energy bounds. Unlike `Dense` it contains no smallness
condition and no covering property of the label space. -/
structure Contribution (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (r K e : ℝ)
    (θ : Field P T) (X U : Body P T) (E : Vec P T) : Prop where
  /-- The coefficient hypotheses `Base` of the Newton iteration hold at radius `r` with constant
  `K`. -/
  base : Base ι r K θ X
  /-- The pair `(θ, X)` is a `Γ`-periodic trial solution with flux defect `U` and momentum error
  `E`. -/
  trial : Trial ι Γ ht θ X U E
  /-- The two defects `U` and `E` have energy bounds of size `e` at radius `r`. -/
  errors : Errors ι r e U E
  /-- The displacement triple has some finite energy bound at radius `r`. -/
  energy : ∃ L, BodyEnergy ι r L X
  /-- The temperature has some finite energy bound at radius `r`. -/
  heat : ∃ L, Energy ι r L θ

/-- If a trial on `P` satisfies the hypotheses `Dense` of the Newton iteration, then its pullback
along a `Drop` is a `Contribution` on the larger label space, with the same radius `r`, constant `K`
and defect size `e`. -/
lemma projectDense {κ : Hom Plane Q} {Λ : Set Q}
    (l : Drop κ Λ ι Γ) (a : Dense ι Γ ht r K M e ε d θ X U E) :
    Contribution κ Λ ht r K e (θ ∘ l.f) (l.body X) (l.body U) (l.vec E) := by
  obtain ⟨_,g⟩ := a.energy
  obtain ⟨_,h⟩ := a.heat
  exact ⟨l.base a.base g.nice (g.nice.net h.smooth),l.trial a.trial g.nice.a a.errors.flux.nice.a,
    l.errors a.errors,⟨_,l.bodies g⟩,⟨_,l.energy h⟩⟩

/-- Two pieces over the same exact solution `(τ, Z)` are glued. Let the pieces `(θ, X)` and `(η, Y)`
have the same radius `r`, constant `K` and defect size `e`, let them agree with `(τ, Z)` off the
disjoint sets `A` and `B`, and let `(τ, Z)` have finite energy bounds at radius `r`. Then `(θ + η -
τ, X + Y - Z)`, with the sums of the flux defects and of the momentum errors, is a piece at radius
`r` with constant `2K` and defect size `2e`. -/
lemma pairPieces (old : Exact ι Γ ht τ Z)
    (en : ∃ L, BodyEnergy ι r L Z) (heat : ∃ L, Energy ι r L τ)
    (a : Contribution ι Γ ht r K e θ X U E) (b : Contribution ι Γ ht r K e η Y V H)
    (s : Disjoint A B) (l : AgreesOff A τ θ Z X) (m : AgreesOff B τ η Z Y) :
    Contribution ι Γ ht r (2*K) (e+e) (θ+η-τ) (X+Y-Z) (U+V) (E+H) := by
  obtain ⟨_,g⟩ := a.energy
  obtain ⟨_,h⟩ := b.energy
  obtain ⟨_,z⟩ := en
  exact ⟨glueBase a.base b.base (choose s l m),
    Trials.combine old a.trial b.trial s l.localData m.localData g.nice.a h.nice.a z.nice.a
      a.errors.flux.nice.a b.errors.flux.nice.a,
    ⟨a.errors.flux.add b.errors.flux,a.errors.mom.add b.errors.mom⟩,
    ⟨_,(g.add h).sub z⟩,⟨_,(a.heat.choose_spec.add b.heat.choose_spec).sub heat.choose_spec⟩⟩

/-- The two smallness conditions on the defect size `e` under which the Newton iteration runs with
rate `ε`, for radius `r`, constant `K`, bound `M` on the embedding and covering exponent `d`. -/
structure Budget (r K M e ε : ℝ) (d : ℕ) : Prop where
  /-- The cost of one Newton step, times the growth factor `stride d = 4^(d+2)` and the defect size
  `e`, is at most the rate `ε`. -/
  small : stride d * outlay r K M d * e ≤ ε
  /-- Twice the cost of one Newton step times the defect size `e` is at most `margin K`, the
  perturbation of the coefficients that the linear inverse tolerates. -/
  limit : 2*(outlay r K M d * e) ≤ margin K

/-- A piece satisfies the hypotheses `Dense` of the Newton iteration with rate `ε` if the label
space has the covering property `Mesh ι Γ d`, the embedding has norm at most `M`, `r ≤ 1`, `0 < ε ≤
1/2`, and the smallness conditions `Budget` hold. -/
lemma Contribution.dense (h : Contribution ι Γ ht r K e θ X U E) (mesh : Mesh ι Γ d)
    (size : ‖ι‖ ≤ M) (rad : r≤1) (speed : 0<ε) (fast : ε ≤ 1/2)
    (q : Budget r K M e ε d) :
    Dense ι Γ ht r K M e ε d θ X U E :=
  ⟨h.base,h.trial,mesh,h.errors,h.energy,h.heat,size,rad,speed,fast,q.small,q.limit⟩

variable {ρ ν : Clock T} {σ ψ : Signal P T} {n m : Plane} {L R δ : ℝ}

/-- Let the signal `σ` satisfy the insertion hypotheses `Flight` over the old solution `(θ, X)` with
support set `A`. Then for every real `δ` the trial made of the temperature `σ.temp θ δ` and the
triple `σ.path X δ` agrees with the lifted old solution off the cylinder `A × ℝ`. -/
lemma supported (a : σ.Flight ι Γ ht θ X n A ρ r L R K d) (δ : ℝ) :
    AgreesOff (tube A) (up θ) (σ.temp θ δ) (upB X) (σ.path X δ) := by
  intro p i
  have c := (tube_closed a.closed).isOpen_compl.mem_nhds (show p ∈ (tube A)ᶜ from i)
  have y := a.main.size
  filter_upwards [c] with q j
  have w : q ∉ tube A := j
  change atBody θ X q.1 + δ • atBody σ.heat σ.y q = atBody θ X q.1
  have e : atBody σ.heat σ.y q = 0 := by
    simp only [atBody,atVector,y.heat.support q w,y.y.a.x.support q w,
      y.y.a.y.support q w,y.y.b.x.support q w,y.y.b.y.support q w,
      y.y.c.x.support q w,y.y.c.y.support q w]
    rfl
  rw [e,smul_zero,add_zero]

/-- Let `(θ, X)` agree with `(τ, Z)` off `A`, and let the map of a `Drop` send every label outside
`C` to a label outside `A`. Then the pullback of `(θ, X)` agrees with the pullback of `(τ, Z)` off
`C`. -/
lemma pullOff {κ : Hom Plane Q} {Λ C : Set Q}
    (l : Drop κ Λ ι Γ) (h : AgreesOff A τ θ Z X) (off : ∀ q ∉ C, l.f q ∉ A) :
    AgreesOff C (τ ∘ l.f) (θ ∘ l.f) (l.body Z) (l.body X) :=
  fun q i => (h _ (off q i)).comp_tendsto (l.f.continuous.tendsto q)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

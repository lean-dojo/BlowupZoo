---
number: 21
slug: the-leading-order-flow
title: The leading order flow
summary: The similarity variables and the radial integration that turns the leading residual into an annular stress, the five cumulative integrals that let profiles be joined, the admissible stress cone, Theorem 4.6 and its proof, and the three appendices that build the outer profile with its heat exterior, the analytic axis profile, and the loop of shears.
phases: [ns-leading-flow]
---

::: plain
The leading field is the slow, smooth part of the flow: the collapsing vortex column, written as fixed shapes that are shrunk and sped up as the singular time approaches. Those shapes cannot solve the equations everywhere. OpenAI's construction arranges that the leftover force is the push of a {{c21.stress}} that lives only in a ring around the core, and that this stress points in directions that oscillating waves can later supply. The waves need this form because they cancel a force only through averages of their quadratic products, and such averages always arrive as the divergence of a stress.
:::

The leading field of [The Navier–Stokes proof in one pass](#/chapter/the-navier-stokes-proof-in-one-pass) is an axisymmetric swirling flow written in similarity profiles $E$, $U$, $\Pi$. The proof needs three things from it: exact incompressibility, a tangential momentum residual equal to minus the cylindrical divergence of a two-component stress $T_0$ supported in an annulus $X_a\le X\le X_b$, and a stress that points into a cone of directions that real oscillations can produce. Theorem 4.6 constructs profiles with all three. In Lean the profile is [[NavierStokes.AnnularSlowBase.fixedProfile]], an element of [[NavierStokes.AnnularSlowBase.ProfileData]]. [Correcting to every order](#/chapter/correcting-to-every-order) removes the rest of the residual, and the waves of [Oscillations that carry momentum](#/chapter/oscillations-that-carry-momentum) supply the stress. The construction is Section 4 of the paper and its Appendices A, B and C.

## Similarity variables and radial integration of the residual

::: plain
I describe the flow in coordinates that zoom in on the singularity. The number {{c21.q}} measures how close a point of space-time is to the blowup point, {{c21.eta}} is the height measured in the local axial length, and {{c21.x}} is the squared distance from the axis measured against the core width. Every physical field becomes a power of $q$ times a profile in $(X,\eta)$, so one fixed picture describes the core at every time.
:::

Fix $0<h<1/2$ (Theorem 4.6 will take $h<1/100$) and put

$$
\tau=1-t,\quad A=\tfrac12+h,\quad D=\tfrac12-h,\quad z=q^D\eta,\quad \tau=q(1-\eta^2),\quad d=1-\eta^2,\quad L=1-2h\eta^2,\quad s=\tfrac{r^2}{2},\quad X=\tfrac{s}{q}. \tag{4.1}
$$

For $\tau>0$ and each $z$ these relations determine a unique $q>|z|^{1/D}$. The two exponents add up to one, $A+D=1$, and this is what makes the construction self-similar: the velocity grows like $q^{-A}$, the axial length shrinks like $q^D$, and the radial width like $q^{1/2}$ (since $r=\sqrt{2qX}$). For $h>0$ the axial length $q^D$ is slightly longer than the radial width $q^{1/2}$, so the core is a column that is a little taller than it is wide, and the ratio grows as $q\to0$.

::: details Why q is unique, and the Lean declarations

Eliminating $\eta$ gives $q-z^2q^{2h}=\tau$. The left side vanishes at $q=|z|^{1/D}$, tends to infinity, and has derivative $1-2hz^2q^{2h-1}=L\ge1-2h>0$ on that range, so the root is unique and $|\eta|<1$. To see the elimination: $\eta=zq^{-D}$ gives $q\eta^2=z^2q^{1-2D}=z^2q^{2h}$, so $\tau=q(1-\eta^2)=q-z^2q^{2h}$. Lean proves exactly this: [[NavierStokes.SimilarityCoordinates.exists_positive_solution]] gives a positive root, [[NavierStokes.SimilarityCoordinates.coordinateQ]] is the resulting function, [[NavierStokes.SimilarityCoordinates.eq_coordinateQ]] shows that every positive root equals it, [[NavierStokes.SimilarityCoordinates.coordinateEta_abs_lt_one]] is the bound $|\eta|<1$, and [[NavierStokes.SimilarityCoordinates.scalarSlope_eq_L]] identifies the derivative with $L$.

:::

::: details A worked point

With $h=1/200$ and $\tau=0.02$, the plane $z=0$ has $q=\tau=0.02$. At $z=0.3$ I solve $q-0.09\,q^{0.01}=0.02$ and get $q=0.10802$ and $\eta=zq^{-D}=0.9027$, values printed by the script of [Figure 22.4](#/chapter/correcting-to-every-order/figure-ch22-streamlines). There $d=0.1852$ and $L=0.99185$. So $L$ stays within one percent of $1$, while $d$ goes to zero as $\eta\to\pm1$.

:::

### Derivatives in profile coordinates

::: plain
Every field is a power of $q$ times a profile, so its time and height derivatives are again powers of $q$ times profiles, produced by fixed first-order operators. The exponents of those powers decide which terms lead and which come back later in powers of {{c21.small}}.
:::

I write $D_Xf=X\partial_Xf$ for the logarithmic radial derivative at fixed $\eta$.

**Lemma 4.1.** For a smooth profile $f$ and real $b$,

$$
\partial_t(q^bf)=q^{b-1}T_bf,\qquad \partial_z(q^bf)=q^{b-D}Z_bf,
$$
$$
T_bf=L^{-1}(-bf+D\eta f_\eta+D_Xf),\qquad Z_bf=L^{-1}(2b\eta f+df_\eta-2\eta D_Xf). \tag{4.2}
$$

The term $-bf$ in $T_b$ comes from differentiating the power $q^b$. The terms $D\eta f_\eta$ and $D_Xf$ come from the drift of the similarity coordinates as time runs, since a fixed physical point moves outward in $X$ and toward $\eta=\pm1$ as $q$ shrinks.

::: details Proof of Lemma 4.1

Differentiating $q-z^2q^{2h}=\tau$ gives $q_t=-L^{-1}$ and $q_z=2\eta q^{1-D}/L$. Then $\eta=zq^{-D}$ and $X=s/q$ give $\eta_t=D\eta/(qL)$, $X_t=X/(qL)$, $\eta_z=d/(q^DL)$ and $X_z=-2\eta X/(q^DL)$, where the middle entry uses $L-2D\eta^2=d$. The chain rule does the rest. In Lean the three pullback formulas are [[NavierStokes.SimilarityProfile.partialT_pullback]], [[NavierStokes.SimilarityProfile.partialS_pullback]] and [[NavierStokes.SimilarityProfile.partialZ_pullback]], and the coefficient identities behind them are [[NavierStokes.CoordinateAlgebra.time_chain_coefficient]] and [[NavierStokes.CoordinateAlgebra.axial_chain_coefficient]].

:::

The exponents already show why the later corrections come in powers of $q^{2h}$. Two axial derivatives cost $q^{-2D}=q^{-1}q^{2h}$ while two radial derivatives cost $q^{-1}$, so axial viscosity is smaller than radial viscosity by exactly $q^{2h}$. With $h=1/200$ the factor is $q^{0.01}$, which is still $0.794$ at $q=10^{-10}$. So "smaller by $q^{2h}$" is an asymptotic statement, not a numerical one, and this is why [Correcting to every order](#/chapter/correcting-to-every-order) corrects to every order in $q^{2h}$, with exponents $\lambda_n=2nh$, instead of stopping after a few terms.

### The profile ansatz

::: plain
The construction chooses two profiles freely, the swirl {{c21.e}} and the axial velocity {{c21.u}}. Incompressibility then fixes the radial velocity, and the balance between the pressure gradient and the centrifugal force fixes the pressure. The swirl carries a factor that vanishes linearly at the axis, as the speed of a spinning solid does, and that factor makes the field smooth across the axis.
:::

With a normalization constant $C>1$ and a smooth positive scalar $\phi$, the leading field is

$$
u^{(0)}_\theta=q^{-A}E,\qquad u^{(0)}_z=q^{-A}U,\qquad ru^{(0)}_r=V_0,\qquad p^{(0)}=q^{-2A}\Pi,\qquad E=C^{-1}\sqrt{2X}\,\phi. \tag{4.3}
$$

The pressure carries $q^{-2A}$, the square of the velocity scale, because it balances quadratic velocity terms. The constant $C$ is a free normalization, fixed large at the end of the proof.

::: details The field in Cartesian coordinates

Smoothness is imposed on $F=\phi/C$, $U$, $v_0=V_0/X$ and $\Pi$, and in Cartesian coordinates the field is

$$
u_1=\frac{v_0}{2q}x_1-q^{-A-1/2}Fx_2,\qquad u_2=\frac{v_0}{2q}x_2+q^{-A-1/2}Fx_1,\qquad u_3=q^{-A}U,
$$

with all profiles evaluated at $X=(x_1^2+x_2^2)/(2q)$. Every coefficient is a smooth function of $(x_1,x_2,z,t)$, because $X$ is a polynomial in $x_1,x_2$, and this is how axis regularity enters.

:::

Given $E$ and $U$, incompressibility and the leading radial balance fix the rest:

$$
V_0=\frac XL\bigl(2\eta U-2D\eta\,\mathcal A_X(U)-d\,\partial_\eta\mathcal A_X(U)\bigr),\qquad \Pi_X=\frac{E^2}{2X}, \tag{4.7}
$$

where $\mathcal A_X(f)=X^{-1}\int_0^Xf\,dx$ is the radial average of [[NavierStokes.ProfileHistories.average]]. The first identity is $\partial_s(ru_r)+\partial_zu_z=0$ after (4.2) and $A+D=1$. The second is the cyclostrophic balance of a vortex. It compares $\partial_rp^{(0)}$ with $(u_\theta^{(0)})^2/r$. Both carry $q^{-2A-1/2}$, while the other radial terms carry an extra $q^{2h}$ and are left for Section 5.

::: details Where the two identities in (4.7) come from

For the first identity, $\partial_z(q^{-A}U)=q^{-A-D}Z_{-A}U=q^{-1}Z_{-A}U$ by (4.2) and $A+D=1$, and $\partial_s V_0=q^{-1}\partial_XV_0$ since $X=s/q$. Incompressibility is $\partial_s(ru_r)+\partial_zu_z=0$, so the powers of $q$ cancel and

$$
(V_0)_X=L^{-1}(2A\eta U-dU_\eta+2\eta XU_X).
$$

Integrating from the axis with $V_0(0,\eta)=0$ and using $\int_0^X xU_x\,dx=XU-\int_0^XU$ gives the displayed formula with the radial average. For the second identity, $\partial_rp^{(0)}=q^{-2A}\Pi_X\,r/q=q^{-2A-1/2}\sqrt{2X}\,\Pi_X$ and $(u^{(0)}_\theta)^2/r=q^{-2A}E^2/(\sqrt{2X}\sqrt q)=q^{-2A-1/2}E^2/\sqrt{2X}$. Equating the two gives $\Pi_X=E^2/(2X)$.

:::

### The stress by radial integration

::: plain
The chosen profiles do not solve the momentum equations around and along the axis. Integrating what is left over outward from the axis turns it into a stress, a flux of angular momentum and of axial momentum through cylinders about the axis. Asking the flow to be {{c21.regular}} fixes the constants of integration.
:::

Set $H=\sqrt{2X}E$ (the profile of $ru_\theta$), $F=E/\sqrt{2X}$, $l=D_X\log H$, $W=1-2D\eta\mathcal A_X(U)-d\,\partial_\eta\mathcal A_X(U)$ and $H_c=D\eta+dU$. The construction integrates the inviscid part of the two tangential equations from the axis. The results $Q_s$, $N_s$ solve

$$
D_XQ_s+(1+l)Q_s=S_q,\qquad D_XN_s+N_s=S_n, \tag{4.9}
$$
$$
S_q=-Wl-h(1-2\eta U)-H_c(\log E)_\eta,\qquad S_n=-WD_XU-A(1-2\eta U)U-H_cU_\eta-d\Pi_\eta+4A\eta\Pi+2\eta D_X\Pi,
$$

with integrating factors $XH$ and $X$. A nonzero integration constant would produce an $X^{-2}$ or $X^{-1}$ singularity at the axis, so regularity selects

$$
Q_s=\frac1{F(X,\eta)}\int_0^1 sF(sX,\eta)S_q(sX,\eta)\,ds,\qquad N_s=\int_0^1S_n(sX,\eta)\,ds,
$$

with $Q_s(0,\eta)=S_q(0,\eta)/2$ and $N_s(0,\eta)=S_n(0,\eta)$. The stress coefficients, in the order $(r\theta,rz)$, are

$$
T_0=F(p_s-s),\qquad p_s=\Bigl(\frac{XQ_s}{L},\frac{XN_s}{LE}\Bigr),\qquad s=(a,-b_s),\qquad a=1-2D_X\log E=2-2l,\qquad b_s=\frac{2D_XU}{E}. \tag{4.11}
$$

Here $Fp_s$ is the integrated inviscid residual and $-Fs$ is radial viscosity: $\partial_ru_\theta-u_\theta/r=-q^{-A-1/2}Fa$ and $\partial_ru_z=q^{-A-1/2}Fb_s$. The stress vanishes where the two cancel.

The number $l$ measures how fast angular momentum grows with radius. The shear $a=2-2l$ is zero for a rigid rotation ($l=1$, where $H\propto X$ near the axis), which carries no viscous stress, and equals $2$ for a potential vortex ($l=0$, constant angular momentum). With $b_s=0$ the viscous condition $v_s>2$ below becomes $a>2$, that is $l<0$: the angular momentum must decrease with radius.

::: details Transport terms and the integration constants

The coefficients $W$ and $H_c$ collect the transport terms of the material derivative, in the radial direction and in $\eta$. The singularity count is this: with a constant $C_Q$, $Q_s=(C_Q+\int_0^XHS_q)/(XH)$, and $H=2X\phi/C$ near the axis, so $XH\asymp X^2$ and the constant contributes $C_Q/X^2$. Similarly $C_N/X$ appears in $N_s$.

:::

**Proposition 4.2.** The leading tangential residuals, with axial viscosity removed, are minus the cylindrical divergences $\partial_r+2/r$ and $\partial_r+1/r$ of $q^{-A-1/2}T_0$. The stress vanishes exactly when

$$
-2L\,\frac{X\phi_{XX}+2\phi_X}{\phi}=S_q,\qquad -2L(XU_{XX}+U_X)=S_n. \tag{4.13}
$$

::: details Proof of Proposition 4.2

The two divergences differ because the $r\theta$ component transports angular momentum, which gains a factor $r$ over momentum. The operator $\partial_r+2/r$ is $r^{-2}\partial_r(r^2\,\cdot)$ and $\partial_r+1/r$ is $r^{-1}\partial_r(r\,\cdot)$.

The proof is (4.14): in angular momentum $ru_\theta=q^{-h}H$ the material derivative is $-q^{-h-1}HS_q/L$, and the axial material derivative plus pressure gradient is $-q^{-A-1}S_n/L$. Integrating with the weights $r^2$ and $r$ produces $FXQ_s/L$ and $FXN_s/(LE)$. Lean checks the radial flux form of this identity in [[NavierStokes.RadialFluxResidual.residualRadial_radialB]], with the flux itself in [[NavierStokes.RadialFluxResidual.fluxResidual]].

For the second statement: $T_0=0$ means $p_s=s$, that is $XQ_s/L=a$ and $XN_s/(LE)=-b_s=-2D_XU/E$, so $N_s=-2LU_X$. Inserting $N_s=-2LU_X$ in $D_XN_s+N_s=S_n$ and using that $L$ does not depend on $X$ gives $-2L(XU_{XX}+U_X)=S_n$. The same substitution in the angular equation, with $a$ written through $\phi$, gives the first equation of (4.13).

:::

## The cumulative radial integrals

::: plain
The stress at a radius is an integral from the axis out to that radius, so it remembers the profiles at every smaller radius. To join an inner profile to an outer one without disturbing the stress outside, the profiles must match at the join and so must five running totals, the {{c21.moments}}. It is like two bank accounts that must agree from some date on: the later entries must match, and so must the balance carried forward.
:::

By (4.10) that memory is carried by five accumulated integrals:

$$
M=\int_0^XU,\quad I=\int_0^XH,\quad J=\int_0^XUH,\quad S=\int_0^X\Bigl(U^2-\frac{E^2}2\Bigr),\quad C_p=\int_0^X\frac{E^2}{2x},\quad \Pi=\Pi(0,\eta)+C_p. \tag{4.15}
$$

In the paper's reading, $M$ is the axial momentum carried inside radius $X$, $I$ the angular momentum, $J$ the axial transport of angular momentum, $S$ the axial momentum flux with the pressure included, and $C_p$ the pressure increment from the axis to $X$.

**Lemma 4.3.** For the regular solutions of (4.9),

$$
Q_s=-W+\frac{(1-h)I-D\eta I_\eta-dJ_\eta+2(h-D)\eta J}{XH},\qquad N_s=-WU+\frac{D(M-\eta M_\eta)+4h\eta S-dS_\eta}{X}+4A\eta\Pi-d\Pi_\eta. \tag{4.16}
$$

Each formula has a local part, built from values at $X$, and a memory part, the moments divided by $XH$ or $X$. So the profiles at smaller radii enter only through $M,I,J,S,C_p$ and their $\eta$-derivatives, and (4.16) contains no radial derivative of $E$ or $U$.

::: details Proof of Lemma 4.3 and the Lean declarations

The proof integrates $-WD_XH$ and $-WD_XU$ using $\partial_X(XW)=1-2D\eta U-dU_\eta$, combines $-dU_\eta H-dUH_\eta$ into $-d(UH)_\eta$, and integrates the pressure by parts. The pressure step is $\int_0^X\Pi\,dx=X\Pi-\int_0^XE^2/2\,dx$, from $\Pi_X=E^2/(2X)$, and it is why the $-E^2/2$ sits inside $S$. The source integrals come out as

$$
\int_0^XHS_q\,dx=-XWH+(1-h)I-D\eta I_\eta-dJ_\eta+2(h-D)\eta J,
$$

and the analogous expression for $\int_0^XS_n$, and dividing by $XH$ and $X$ gives (4.16). Lean has the primitive and the moments as [[NavierStokes.ProfileHistories.primitive]], [[NavierStokes.ProfileHistories.Profiles.M]], [[NavierStokes.ProfileHistories.Profiles.I]], [[NavierStokes.ProfileHistories.Profiles.J]] and [[NavierStokes.ProfileHistories.Profiles.S]], the formula for $W$ as [[NavierStokes.ProfileHistories.Profiles.W_formula]], and the angular lag equation of (4.9) as [[NavierStokes.ProfileHistories.Profiles.angularLag_equation]]. The axial lag [[NavierStokes.ProfileHistories.Profiles.axialLag]] is defined directly by its solution formula (4.10) with $C_N=0$. The integrated forms (4.16) are [[NavierStokes.ActivationStocks.profileStockOne_eq]] and [[NavierStokes.ActivationStocks.profileStockTwo_eq]].

:::

**Lemma 4.4.** (i) If two pairs $(U_i,E_i)$ agree for $X\ge X_h$, share the axis pressure value, and have equal five integrals at $X_h$ as functions of $\eta$, then $\Pi$, $V_0$, $Q_s$, $N_s$, $p_s$, $a$, $b_s$ and $T_0$ agree for all $X\ge X_h$. (ii) On a compact rectangle $[X_0,X_1]\times[-1,1]$ with $E_i\ge e_{\min}$,

$$
\|\Delta(Q_s,N_s,p_s)\|_k\le C_k\bigl(\|\Delta(U,E)\|_{k+1}+\|\Delta m\|_{k+1}\bigr), \tag{4.17}
$$

where the norms count only $\eta$-derivatives. No radial derivative of a difference occurs.

Part (ii) is what allows Step 2 of the proof to change the radial shears $a$, $b_s$ by order one while moving $p_s$ only by $O(1/N)$.

::: details Proof of Lemma 4.4

Part (i) is immediate: the integrands of $\Delta m$ vanish beyond $X_h$, so $\Delta m$ stays zero, and (4.7), (4.16), (4.11) give the rest. Part (ii) is the product rule applied to (4.16), together with the reciprocal identities $\Delta(H^{-1})=-\Delta H/(H_1H_2)$ and $\Delta(E^{-1})=-\Delta E/(E_1E_2)$. The lower bound $E_i\ge e_{\min}$ keeps these denominators away from zero, and $X\ge X_0>0$ does the same for the division by $X$. Lean proves part (i) in the form the join uses: [[NavierStokes.ActivationStocks.profiles_stocks_congr]] gives equal stocks from equal fields and histories, and [[NavierStokes.NominalConeAssembly.coordinates_of_prefix]] gives equal shears and stock coordinates for two profiles that agree up to a radius.

:::

### The reference moments

::: plain
The outer construction starts from an explicit pair whose running totals and integrated residual can be computed by hand. The computation shows that this reference region satisfies only the {{c21.relaxedcone}}, one of the gaps the loop of shears later closes.
:::

The outer construction starts from the reference pair $U_0=4\eta$, $E_0=P_*f(\eta)x^{1/10}$ with $x=X/X_R$ and $f=(1+\eta^2)^{-1}$. Direct integration, normalized by $\hat m=(M/X_R,\,I/X_R^{3/2},\,J/X_R^{3/2},\,S/X_R,\,C_p)$, gives

$$
\hat M_0=4\eta x,\qquad \hat I_0=\frac{5\sqrt2}{8}P_*fx^{8/5},\qquad \hat J_0=4\eta\hat I_0,\qquad \hat S_0=16\eta^2x-\frac5{12}P_*^2f^2x^{6/5},\qquad \hat C_{p,0}=\frac52P_*^2f^2x^{1/5}. \tag{4.34}
$$

The identity $\hat J_0=4\eta\hat I_0$ holds because $U_0$ does not depend on $X$.

::: details The computation for the reference pair

For example $\hat I_0$: $H=\sqrt{2X}\,P_*fX_R^{-1/10}X^{1/10}$, and $\int_0^X\sqrt2\,x^{3/5}dx=\sqrt2\cdot\frac58X^{8/5}$. The other entries go the same way: $\int_0^XU_0^2=16\eta^2X$, $\int_0^XE_0^2/2=\frac12P_*^2f^2X_R^{-1/5}\cdot\frac56X^{6/5}$, which gives the $\frac5{12}$, and $\int_0^XE_0^2/(2x)\,dx=\frac12P_*^2f^2X_R^{-1/5}\cdot5X^{1/5}$, which gives the $\frac52$. The shear of this pair is $a=1-2D_X\log E_0=1-2\cdot\frac1{10}=\frac45$ and $b_s=0$, since $D_XU_0=0$. Its angular momentum grows like $X^{3/5}$, so $l=3/5$, and $W=1-8D\eta^2-4d=-(4L-1)$. Since $Q_s$ is independent of $X$ here, (4.9) reads $(1+\frac35)Q_s=S_q$, which is (A.25):

$$
Q_s=\frac{\frac35(4L-1)-h(1-8\eta^2)+(D+4d)\eta J_0'}{8/5},\qquad J_0=\log(1+\eta^2).
$$

The value of $W$ uses $\mathcal A_X(U_0)=4\eta$ and $\partial_\eta\mathcal A_X(U_0)=4$: $W=1-2D\eta\cdot4\eta-4d$, and $8D\eta^2+4d=4-4\eta^2(1-2D)=4-8h\eta^2=4L$. The term with $J_0'$ is $-H_c(\log E_0)_\eta$, since $(\log E_0)_\eta=(\log f)_\eta=-J_0'$ and $H_c=D\eta+4d\eta$.

:::

At $\eta=0$ this is $Q_s=\frac58(\frac95-h)=\frac98-\frac58h$, and with $h=1/200$, $Q_s=1.121875$. In the construction $X$ is of order $X_R$ there, which is enormous, so $P_c=XQ_s/L$ is far above $2$. What fails in the reference region is the viscous condition $v_s>2$ of the cone below, since $v_s=a=0.8<2$ here.

## The cone imposed on the leading stress

::: plain
The waves of later chapters can produce only stresses of a special kind: each wave family contributes a fixed direction times a squared amplitude, and squares are positive. So the leading stress must point into a cone of allowed directions, the {{c21.cone}}, written through the radial {{c21.shear}} of the profile and the integrated residual.
:::

The waves of Section 7 produce the stress as a positive combination of covariance directions. I express the resulting condition in the profile data $(a,-b_s)$ and $p_s=(p_{s,1},p_{s,2})$. Where $a>0$ put

$$
t_s=-\frac{b_s}a,\qquad v_s=a(1+t_s^2),\qquad P_c=p_{s,1}+t_sp_{s,2},\qquad J_c=p_{s,2}-t_sp_{s,1}. \tag{4.20}
$$

So $s=a(1,t_s)$, and $P_c$, $J_c$ are the components of $p_s$ along $(1,t_s)$ and $(-t_s,1)$. Define

$$
\mathcal U(P_c,J_c)=P_c+\frac{J_c^2}4-|J_c|\sqrt{\frac{P_c-2}2+\frac{J_c^2}{16}}. \tag{4.21}
$$

The relaxed cone condition is $P_c>2$ and $v_s<\mathcal U(P_c,J_c)$. The admissible stress cone condition adds $v_s>2$, which the viscous waves require.

The number $t_s$ is the slope of the shear vector, and $v_s=a+b_s^2/a$ is $|s|^2/a$: it grows both with the angular shear $a$ and with the axial shear $b_s$. The bound $\mathcal U$ equals $P_c$ when $J_c=0$ and is smaller otherwise. So the condition says that the shear must be weaker than the inviscid push along it, and the more sideways the push is, the weaker the shear must be.

**Lemma 4.5.** If $v_s>2$, the admissible condition is equivalent to

$$
P_c>v_s,\qquad (v_s-2)J_c^2<2(P_c-v_s)^2. \tag{4.22}
$$

For every compact set $K$ of triples $(a,b_s,w)$ with $a>0$, $a-b_sw>0$ and $2b_sw+b_s^2/a+(a-2)w^2<2$, there is $P_K$ such that $p_{s,1}\ge P_K$ and $p_{s,2}=wp_{s,1}$ give the relaxed condition.

::: details Proof of Lemma 4.5, first part

For the first part, the quadratic $2(P_c-v)^2-(v-2)J_c^2$ in $v$ has roots $v_\pm=P_c+J_c^2/4\pm|J_c|\sqrt{(P_c-2)/2+J_c^2/16}$, and for $P_c>2$ one has $2<v_-\le P_c$. On $2<v<P_c$ the quadratic is positive exactly when $v<v_-=\mathcal U$. The two inequalities for $v_-$ have short reasons. The square root is at least $|J_c|/4$, so $|J_c|$ times it is at least $J_c^2/4$, which gives $v_-\le P_c$. At $v=2$ the quadratic equals $2(P_c-2)^2>0$, and its vertex $(v_++v_-)/2=P_c+J_c^2/4$ lies to the right of $2$, so $2$ lies to the left of both roots. Lean defines the bound as

```lean
-- from NavierStokes.Profiles.Cone.Algebra
noncomputable def coneBound (P J : ℝ) : ℝ :=
  P + J ^ 2 / 4 - |J| * Real.sqrt ((P - 2) / 2 + J ^ 2 / 16)
```

and states the equivalence as

```lean
-- from NavierStokes.Profiles.Cone.Algebra
theorem true_cone_iff {P J v : ℝ} (hv : 2 < v) :
    (2 < P ∧ v < coneBound P J) ↔
      (v < P ∧ (v - 2) * J ^ 2 < 2 * (P - v) ^ 2)
```

that is, [[NavierStokes.ConeAlgebra.true_cone_iff]], with [[NavierStokes.ConeAlgebra.coneBound]] for $\mathcal U$ and [[NavierStokes.ConeAlgebra.coneBound_gt_two]] for $\mathcal U>2$ when $P_c>2$. The case $v_s\le2$ is [[NavierStokes.ConeAlgebra.relaxed_cone_of_le_two]], and the large-amplitude statement of the second part is [[NavierStokes.ConeAlgebra.finite_amplitude_cone]].

:::

::: details Proof of Lemma 4.5, second part

For the second part, write $c=1-b_sw/a$ and $j=w+b_s/a$, so $P_c=p_{s,1}c$ and $J_c=p_{s,1}j$. The identity

$$
(v_s-2)\Bigl(w+\frac{b_s}a\Bigr)^2-2\Bigl(1-\frac{b_sw}a\Bigr)^2=\Bigl(1+\frac{b_s^2}{a^2}\Bigr)\Bigl((a-2)w^2+2b_sw+\frac{b_s^2}a-2\Bigr)
$$

turns the hypothesis into $G=2c^2-(v_s-2)j^2>0$, and then $\bigl(2(P_c-v)^2-(v-2)J_c^2\bigr)/p_{s,1}^2=G-4cv/p_{s,1}+2v^2/p_{s,1}^2$, which is positive for large $p_{s,1}$. By compactness $c$, $G$ and $v$ have uniform bounds on $K$, so one threshold $P_K$ works for all of $K$ at once. The ratio $w=N_s/(EQ_s)=p_{s,2}/p_{s,1}$ is independent of the large radius, while $p_{s,1}=XQ_s/L$ grows with it. With $b_s=0$ the hypothesis reads $(a-2)w^2<2$. On a power law with $a=2+2\lambda$ that is $|w|<1/\sqrt\lambda$, which is why Appendix A only needs $\sqrt\lambda|w|=o(1)$ there.

:::

::: details A worked point

Take $P_c=6$ and $J_c=2$. Then $\mathcal U=6+1-2\sqrt{2+\frac14}=7-3=4$. With $v_s=3$, (4.22) reads $6>3$ and $1\cdot4<2\cdot9$, both true. At $v_s=4$ the second becomes $2\cdot4=2\cdot4$, the boundary. The other root at this point is $v_+=7+3=10$, and it is irrelevant because it exceeds $P_c=6$. That is the role of the first inequality $P_c>v_s$ in (4.22): it discards the second interval where the quadratic is positive.

:::

[Figure 21.1](#/chapter/the-leading-order-flow/figure-ch21-cone) shows the two descriptions agreeing on a grid. For $v_s\le2$ the region is the whole half plane $P_c>2$, since $\mathcal U>2$ there.

![The region in the P_c J_c plane where the relaxed cone holds, a wedge opening to the right with vertex near P_c equal to v_s, bounded by two curves that match the lines of the equivalent quadratic test.](assets/ch21-cone.png "The admissible region $\{P_c>2,\ v_s<\mathcal U(P_c,J_c)\}$ of (4.21) at $v_s=3$, filled on a grid, with the boundary $(v_s-2)J_c^2=2(P_c-v_s)^2$, $P_c>v_s$ of (4.22) drawn on top. The two descriptions agree at every grid point, which is Lemma 4.5 and [[NavierStokes.ConeAlgebra.true_cone_iff]].")

![Animation of the cone region as v_s increases from 1.5 to 4.](assets/ch21-cone.gif "Animation of Figure 21.1. As $v_s$ grows from $1.5$ to $4$ the vertex moves right with $P_c=v_s$ and the region narrows.")

::: details The cone in stress coordinates, and in Lean

In stress coordinates the condition reads $T_{0,\theta}+t_sT_{0,z}=F(P_c-v_s)>0$ and $(v_s-2)(T_{0,z}-t_sT_{0,\theta})^2<2(T_{0,\theta}+t_sT_{0,z})^2$. Both inequalities are homogeneous in $T_0$, so the unit direction of a stress that tends to zero at an annular edge can keep a strict margin. The first identity follows from $T_0=F(p_s-s)$: the component of $s=a(1,t_s)$ along $(1,t_s)$ is $a(1+t_s^2)=v_s$, and the component of $p_s$ is $P_c$. Along $(-t_s,1)$ the shear has no component, so $T_{0,z}-t_sT_{0,\theta}=FJ_c$. Lean records the cone test in shear and stock coordinates as [[NavierStokes.NominalConeAssembly.IsAdmissible]], and [[NavierStokes.NominalConeAssembly.isAdmissible_iff_loop]] identifies it with [[NavierStokes.TrueConeLoop.InAdmissibleCone]], the form used for the loop of shears.

:::

## Properties of the leading profile

::: plain
Theorem 4.6 is the result the rest of the proof uses: a leading profile whose stress lives in a fixed ring, the {{c21.annulus}}, points strictly into the cone there, and dies out at the edges of the ring no faster than a fixed {{c21.flat}} weight. Beyond the ring the flow is the {{c21.heat}}. The lower bound by the flat weight matters because later chapters divide by the stress when they choose wave amplitudes.
:::

For $0<X_a<X_b$ the inner and outer collars are $\mathcal C_a(\varepsilon)=[X_a,X_ae^\varepsilon]\times[-1,1]$ and $\mathcal C_b(\varepsilon)=[X_be^{-\varepsilon},X_b]\times[-1,1]$. A function is flat at an edge if all its radial derivatives vanish there.

**Theorem 4.6.** There are fixed $h\in(0,1/100)$, $\lambda>0$, $C>1$ and $0<X_a<X_b$, and profiles $E,U,\Pi$, such that:

1. $F=\phi/C$, $U$, $\Pi$, $V_0/X$ are smooth on every $[0,R]\times[-1,1]$, $\phi>0$, and on some $[0,X_{an}]\times[-1,1]$ they are analytic in $\eta$ on one complex neighborhood of $[-1,1]$. The pressure is $\Pi(X,\eta)=-\int_X^\infty E^2/(2x)\,dx$.
2. The radial balance and Proposition 4.2 hold exactly. $T_0=0$ for $X\le X_a$ and $X\ge X_b$, $T_0\ne0$ for $X_a<X<X_b$, and (4.13) holds for $X\le X_a$.
3. $F$, $a$, $v_s-2$ are bounded below on the closed annulus. The direction $n=T_0/|T_0|$ extends smoothly to it, and for some $\kappa\in(0,2)$, $n_\theta+t_sn_z\ge\kappa$ and $(v_s-2)(n_z-t_sn_\theta)^2\le(2-\kappa)(n_\theta+t_sn_z)^2$. At $X_a$, $n$ is parallel to $(a,-b_s)$. At $X_b$, $n=(1,0)$ and $b_s=0$.
4. There is a flat weight $\zeta$ with $|T_0|\ge c\zeta$ and $|\partial^\alpha T_0|\le C_\alpha\zeta\delta^{-m_\alpha}$, where $\delta=\min\{1,\log(X/X_a),\log(X_b/X)\}$.
5. $M(\infty)=J(\infty)=S(\infty)=0$ and $\int_0^\infty(H-H_{\rm pow})\,dX=0$ with $H_{\rm pow}=\sqrt{2X}c_\infty X^{-A}$. For $X\ge X_b$, $U=V_0=0$ and $E=c_\infty X^{-A}\mathcal H(2d/X)$ with $\mathcal H(Z)=\Gamma(1+h)^{-1}\int_0^\infty e^{-v}v^h(1+Zv)^{-h}dv$. For a fixed $X_v\in(X_a,X_b)$, $U=V_0=0$ already on $[X_v,\infty)$.
6. Two intervals $I_{\rm pos}$ and $I_{\rm mean}$ in $(X_a,X_v)$ keep $U=0$ and $E=c_{\rm patch}(1+\eta^2)^{-1}X^{-1/2-\lambda}$.

::: details Why the moment identities matter, and the Lean counterparts

The four total moment identities in (v) are what make the exterior stress vanish: without them a zero exterior residual could still leave stresses proportional to $r^{-2}$ and $r^{-1}$. The physical swirl in the exterior is $c_\infty s^{-A}\mathcal H(2\tau/s)$, an exact radial heat solution, which is the heat exterior of [The physics of the blowup](#/chapter/the-physics-of-the-blowup). Items (iv) and (vi) have Lean counterparts in the weight [[NavierStokes.ActiveAnnulusWeight.weight_pos]], [[NavierStokes.ActiveAnnulusWeight.weight_smooth]], [[NavierStokes.ActiveAnnulusWeight.radialWeight_zero_left]] and the reserved patches, whose logarithmic windows are the explicit offsets [[NavierStokes.ReservedPatches.leftOffset]] and [[NavierStokes.ReservedPatches.rightOffset]] in $[-25,-3]$, each with ends in ratio $e^5$ ([[NavierStokes.ReservedPatches.right_eq_left_mul_exp]]), so that each window spans five units of $\log X$.

:::

The flat weight of item 4 is, in the proof, $\zeta=\exp(-t_1^2/y_a^2-4/y_b^2)$ with $y_a=\log(X/X_a)$ and $y_b=\log(X_b/X)$. Near the outer edge $e^{-4/y_b^2}$ is already $1.13\times10^{-7}$ at $y_b=1/2$. Each radial derivative of $e^{-4/y^2}$ brings a factor $8y^{-3}$, and this is where the powers $\delta^{-m_\alpha}$ in the derivative bounds come from.

## Construction results used in the proof

The outer and inner profiles are built independently and meet at one radius. The proof needs an outer flow that fixes the axis pressure (Lemmas 4.8 and 4.9), a regular inner flow matching its five integrals (Proposition 4.10), a shear on the connecting interval that satisfies the admissible cone (Lemma 4.11), and bumps that repair the five integrals (Lemma 4.7).

### Finite moment solves

::: plain
To change a few integrals of a profile without touching it elsewhere, the construction adds bumps with unknown coefficients. The coefficients solve a linear system of power moments plus a small quadratic term, since some of the five totals, such as $J$ and $S$, are quadratic in the profiles.
:::

**Lemma 4.7.** For distinct reals $\alpha_1,\dots,\alpha_m$ and nonnegative nonzero bumps $\beta_j$ with ordered disjoint supports in $(0,\infty)$, the matrix $B_{ij}=\int_0^\infty x^{\alpha_i}\beta_j(x)\,dx$ is invertible. If $8\nu_j^2q_j\|d\|_{C^j}\le1$ for $j=0,k$, then $B(\eta)c+Q_\eta(c,c)=d(\eta)$ has a smooth solution with $\|c\|_{C^k}\le2\nu_k\|d\|_{C^k}$.

Here $\nu_j$ bounds the inverse matrix and $q_j$ the quadratic term.

::: details Proof of Lemma 4.7 and the Lean declarations

Invertibility comes from

$$
\det B=\int\det[x_j^{\alpha_i}]\prod_j\beta_j(x_j)\,dx_1\cdots dx_m,
$$

and a nonzero combination of $m$ distinct powers has at most $m-1$ positive zeros (induction and Rolle), so the determinant in the integrand has constant sign on $x_1<\dots<x_m$. In the smallest case, powers $0$ and $1$, the determinant in the integrand is $x_2-x_1$, positive when $\beta_2$ sits to the right of $\beta_1$. Lean proves the three layers as [[NavierStokes.PowerMomentMatrix.expSum_coefficients_zero]] (the Rolle induction, in the variable $\log x$), [[NavierStokes.PowerMomentMatrix.intervalMomentMatrix_det_ne_zero]] and [[NavierStokes.PowerMomentMatrix.bumpMomentMatrix_det_ne_zero]], with the injectivity of distinct powers as [[NavierStokes.FiveRowRank.angularPowers_injective]]. The quadratic solve is the contraction $c\mapsto B^{-1}(d-Q(c,c))$ on the ball of radius $2\nu_j\|d\|$. Lean proves existence and local uniqueness of the small solution by Banach's fixed point theorem as [[NavierStokes.MomentRepair.exists_unique_small_correction]], and [[NavierStokes.SmoothMomentRepair.compact_inverse_quadratic_bounds]] bounds $\|B^{-1}\|$ and $\|Q\|$ uniformly on a compact parameter set.

The constant $8$ can be traced as follows, with $\nu$ a bound for $B^{-1}$ and $q$ for the bilinear form, $|Q(c,c')|\le q|c||c'|$. On the ball $|c|\le2\nu\|d\|$ the map sends $c$ to a point of size at most $\nu\|d\|+\nu q(2\nu\|d\|)^2=\nu\|d\|(1+4\nu^2q\|d\|)\le\frac32\nu\|d\|$, so the ball maps into itself. Its Lipschitz constant is at most $\nu q(|c|+|c'|)\le4\nu^2q\|d\|\le\frac12$, so the map is a contraction.

:::

### The prepared exterior

::: plain
Lemma 4.8 supplies the outer profile, built in Appendix A. Lemma 4.9 shows that its stress can be computed from the outside in, so it vanishes beyond the ring.
:::

**Lemma 4.8.** There are parameters, chosen in the order $M_d$, $P_*$, $\lambda$, $h$, with $T_d=e^{M_d}+10$, $P_*>e^{T_d}$ and $0<h<\min\{1/100,\lambda,e^{-T_d}\}$, such that for every $X_R\ge R_*$ there are outer profiles with:

1. $U_o=4\eta$ and $E_o=P_*f(\eta)x^{1/10}$ for $x=X/X_R\le1$.
2. A pressure datum $\Pi_0(\eta)=-\int_0^\infty E_o^2/(2X)\,dX$ that is even, analytic, independent of $X_R$, with $\Pi_0\le-\frac52P_*^2f^2$ and $\eta\Pi_0'>0$.
3. Four reserved intervals $I_1,\dots,I_4$ with $U_o=0$.
4. The four total moment identities.
5. The relaxed cone on $[e^{-5}X_R,e^{1/2}X_{\rm tail}]$ and the admissible cone on $[X_{\rm good},e^{1/2}X_{\rm tail}]$.
6. The heat exterior for $X\ge X_b$.

The bound $\Pi_0\le-\frac52P_*^2f^2$ is visible from (4.34): the reference region alone contributes $\hat C_{p,0}=\frac52P_*^2f^2$ at $x=1$, and the rest of the outer profile only adds to $\int E^2/(2x)$. Independence of $X_R$ is the scale invariance of $C_p$, which has weight $X_R^0$ in $\hat m$.

**Lemma 4.9.** If a leading field is regular at the axis, agrees with the family for $X\ge X_{\rm tail}$, satisfies the four moment identities and has the canonical pressure, then its stress is given by backward primitives

$$
T_\theta(r)=r^{-2}\int_r^\infty r'^2R^{(0)}_\theta(r')\,dr',\qquad T_z(r)=r^{-1}\int_r^\infty r'R^{(0)}_z(r')\,dr',
$$

so $T_0=0$ for $X\ge X_b$. Near the outer edge $b_s=0$, $2+h<a\le2+2h$, and with $y_b=\log(X_b/X)$,

$$
T_{0,\theta}=e^{-4/y_b^2}y_b^{-3}b_\theta,\qquad T_{0,z}=e^{-4/y_b^2}y_b^3b_z,\qquad \inf b_\theta>0. \tag{4.32}
$$

The step behind the backward primitives: the divergence relation $-r^{-2}\partial_r(r^2T_\theta)=R^{(0)}_\theta$ gives $r^2T_\theta(r)=-\int_0^rr'^2R^{(0)}_\theta\,dr'$ for the regular solution, and the total moment identities say that the integral over $(0,\infty)$ vanishes, so the integral from $0$ to $r$ equals minus the integral from $r$ to $\infty$. The same holds for $T_z$ with weight $r$. Since the residual vanishes beyond $X_b$, so does the backward integral.

::: details The Lean declarations

In Lean, (4.32) is [[NavierStokes.TerminalEdgeFactor.profileStress_factorization]], and $b_\theta>0$ at the edge is [[NavierStokes.TerminalEdgeFactor.profileAngularFactor_zero_pos]]. The lower bound $|T_0|\ge ce^{-4/\delta^2}\delta^{-3}$ follows from these two facts on the compact range of $\eta$.

:::

### The analytic inner extension

::: plain
Proposition 4.10 builds profiles near the axis that solve the stress-free equations exactly, with the axis pressure dictated by the outer profile, and continues them outward until they agree with the reference pair and all five running totals at the join radius. Along the way the stress switches on flatly at the inner edge of the ring, in an admissible direction.
:::

**Proposition 4.10.** With the outer data fixed, one can choose axis parameters $j_0,\delta_*,\sigma_*,\Lambda$, a transition length $T_{sh}$ and a threshold $C_0$ such that every $C\ge C_0$ admits profiles on $[0,X_h]$, $X_h=X_Re^{-5}$, $X_R=110(CP_*)^{10}$, $X_a=4/\Lambda$, that are regular at the axis, analytic in $\eta$ near it, solve (4.13) for $X\le X_a$, satisfy the relaxed cone on $(X_a,X_h]$ and the admissible cone on the first collar, factor there as $T_0=e^{-t_1^2/y_a^2}g_a(y_a)B_a(y_a,\eta)$ with $B_a(0,\eta)=F(X_a,\eta)s(X_a,\eta)$, and match the reference moments (4.34) exactly at $X_h$.

::: details The join radius and the relaxed cone check

The formula $X_R=110(CP_*)^{10}$ can be read off from the reference pair. At the end radius $X_i=110$ of the inner continuation, $(110/X_R)^{1/10}=1/(CP_*)$, so the outer reference swirl there is $E_o=P_*f\cdot(CP_*)^{-1}=f/C$. The inner edge $X_a=4/\Lambda$ is the point $Y=\Lambda X=4$ of the stretched variable of Appendix B, where the certified slope bound is proved.

The continuation ends at $X_i=110$ with $a=4/5$ and $D_XU=0$, the value computed for the reference pair above. The restoration interval then brings $U$ back to $4\eta$ and five moment corrections match $m$ before $x=e^{-5}$. On that interval the proof checks $0.7\le a\le0.9$ and $|b_s|\le0.1/(1+w_*)$, so $v_s\le0.9+0.01/0.7<1$ and $P_c=\frac{X_Rx}{L}G>2$ for large $X_R$: the relaxed cone, as required.

:::

### The loop of shears

::: plain
Where the joined profile satisfies only the relaxed cone, the construction replaces its shear by a periodic family with the same mean, every member of which is admissible. This works because $v=|s|^2/a$ is a convex function of the shear vector $s$, so swinging the shear around its mean raises the average of $v$ above $v$ of the average shear.
:::

The joined profile satisfies only the relaxed cone on an interval near $X_a$. To measure distance from the constraints of the admissible cone put

$$
\Psi(a,b,p)=\Bigl(a,\ v-2,\ c-v,\ 2(c-v)^2-(v-2)j^2\Bigr),\qquad v=a+\frac{b^2}a,\quad c=p_1-\frac bap_2,\quad j=p_2+\frac bap_1. \tag{4.35}
$$

The four components of $\Psi$ are the four strict inequalities of the admissible cone: $a>0$, $v>2$, $P_c>v$ and the quadratic test of (4.22), written with $c=P_c$ and $j=J_c$.

**Lemma 4.11.** If $P_c>2$ and $v_s<\mathcal U$ on $I\times[-1,1]$ and $v_s>2$ near both ends of $I$, there is a smooth period-one loop $(a_L,-b_L)(X,\eta,\varphi)$ with mean $(a,-b_s)$ and $\Psi_i(a_L,b_L,p_s)\ge\mu_L>0$ for all four components, equal to $(a,-b_s)$ near the ends.

::: details The Lean declarations

Appendix C gives the construction. Lean proves it in parts: [[NavierStokes.TrueConeLoop.exists_family_choices]] fixes the constants and the margins, [[NavierStokes.TrueConeLoop.family_pointwise_properties]] gives period one, the mean and the admissible cone, [[NavierStokes.TrueConeLoop.family_joint_contDiffOn]] the joint smoothness, and [[NavierStokes.TrueConeLoop.family_nominal_neighborhood]] the collar where the loop is constant.

:::

## Proof of the leading profile theorem

::: plain
The proof has four steps. Join the inner and outer profiles at a radius where both equal the reference pair. Where the cone may fail, wiggle the profiles at a high frequency $N$ in the logarithm of the radius, so that their slopes follow the loop of shears while the profiles themselves move only by an amount of order one over $N$. Repair the resulting small change in the five running totals with bumps, and read off the six conclusions.
:::

### Step 1: join the two profiles

Inner and outer profiles agree near the join radius and have the same five running totals there, so by Lemma 4.4(i) the joined profile inherits everything the outer one had beyond that radius.

::: details The join in detail

Choose the outer parameters and $\Pi_0$ from Lemma 4.8, then apply Proposition 4.10 with that $\Pi_0$ and $C$ large enough that $X_R=110(CP_*)^{10}\ge R_*$. The parameters are ordered

$$
0<C^{-1}\ll T_{sh}^{-1}\ll\Lambda^{-1}\ll\sigma_*\ll\delta_*\ll j_0\ll\varepsilon_m\ll h\ll\lambda\ll P_*^{-1}\ll M_d^{-1}\ll1,\qquad 0<\omega_{\rm fin}\ll t_1\ll\kappa_0\ll C^{-1}.
$$

The chain runs from right to left: $M_d$ is fixed first, then $P_*$, then $\lambda$ and $h$, as in Lemma 4.8, then the axis parameters, and $C$ last. Each quantity may depend on everything to its right, and each "$\ll$" means that the smaller one is chosen after, and small enough for, the larger. The second chain is chosen after $C$.

Define $(U_0,E_0)$ as the inner pair for $X\le X_h$ and the outer pair for $X\ge X_h$. Both equal $(4\eta,P_*f\,(X/X_R)^{1/10})$ near $X_h$, so the join is smooth. Proposition 4.10(iii) gives $m_0(X_h)=m_{\rm out}(X_h)$, the integrands agree beyond $X_h$, and Lemma 4.4(i) makes every derived coefficient equal to the outer one there. So the joined pair inherits the pressure normalization, the four moment identities and Lemma 4.9. Lean's version of this join is the structure [[NavierStokes.NominalConeAssembly.IsAdmissible]] with [[NavierStokes.NominalConeAssembly.isAdmissible_iff_loop]], and the witness facts [[NavierStokes.NominalConeAssembly.Witness.seed_admissible]] and [[NavierStokes.NominalConeAssembly.Witness.history_after]], which writes every history beyond the heat join as its initial value plus the outgoing moment.

:::

### Step 2: realize the loop at a finite frequency

Apply Lemma 4.11 on an interval $I=[X_-,X_+]$ containing every point where the joined pair may fail admissibility. The loop has periodic primitives with zero mean,

$$
\partial_\varphi\mathcal A=-\tfrac12(a_L-a_0),\qquad \partial_\varphi\mathcal B=\tfrac12E_0(b_L-b_0),
$$

and for an integer $N$ I set

$$
E_N=E_0\exp\Bigl(\frac{\mathcal A(X,\eta,N\log X)}N\Bigr),\qquad U_N=U_0+\frac{\mathcal B(X,\eta,N\log X)}N. \tag{4.38}
$$

The primitives are periodic because the loop has mean $(a_0,-b_0)$. The modulation is exponential in $E$ and additive in $U$ because $a=1-2D_X\log E$ involves $\log E$ and $b_s=2D_XU/E$ involves $U$ itself. Differentiating in $\log X$ hits the phase with a factor $N$, so

$$
a_N=a_L-\frac{2D_X\mathcal A}N,\qquad b_N=e^{-\mathcal A/N}\Bigl(b_L+\frac{2D_X\mathcal B}{NE_0}\Bigr):
$$

the shear follows the loop to $O(1/N)$ while the profiles move by $O(1/N)$. The running totals, and with them the integrated part of the stress, also move only by $O(1/N)$, so for large $N$ the strict margins of the loop survive.

::: details Why the modulated pair is admissible

In detail, with $D_X\mathcal A$ the derivative at fixed phase, $D_X\log E_N=D_X\log E_0+\partial_\varphi\mathcal A+D_X\mathcal A/N$, and $\partial_\varphi\mathcal A=-\frac12(a_L-a_0)$ turns $1-2D_X\log E_N$ into $a_0+(a_L-a_0)-2D_X\mathcal A/N$. For the axial shear, $2D_XU_N=2D_XU_0+E_0(b_L-b_0)+2D_X\mathcal B/N=E_0b_L+2D_X\mathcal B/N$, and dividing by $E_N=E_0e^{\mathcal A/N}$ gives $b_N$. The five moment increments are integrals of $u_N=U_N-U_0$ and $e_N=E_N-E_0$, so $\|\Delta m_N\|_k\le D_k/N$, and Lemma 4.4(ii) gives $\|p_N-p_0\|_k\le P_k/N$ with no smallness of radial derivatives. With $C_\Psi$ a Lipschitz bound for $\Psi$, for large $N$

$$
\Psi_i(a_N,b_N,p_N)\ge\mu_L-C_\Psi(B_0+P_0)/N\ge\mu_L/2\ \text{on }I,\qquad \Psi_i\ge\mu_R/2\ \text{on }[X_+,Y_1]. \tag{4.41}
$$

The modulated pair is admissible on $[X_-,Y_1]$. The second bound covers the stretch beyond $I$: the loop equals the original shear near the ends of $I$, so there only $p_N$ changes, and the original margin $\mu_R$ absorbs a change of order $1/N$.

:::

### Step 3: restore the five integrals

Bumps on a reserved interval, where the profile is still an exact power law, cancel the change in the running totals, and the cone margins shrink only by $O(1/N)$. The power law makes the bump matrix a matrix of power moments, so that Lemma 4.7 applies.

::: details The bump correction

On $(Y_0,Y_1)\subset I_1$ nothing has changed: $U=0$ and $E=K(\eta)X^{-1/2-\lambda}$. The construction adds $u_c=\sum_{i=1}^2\alpha_i\beta_i$ and $e_c=\sum_{j=1}^3\xi_j\gamma_j$ and requires the moment changes to cancel $-\Delta m_N(Y_1)$. The linear part has two blocks,

$$
B_U=\begin{pmatrix}\int\beta_1&\int\beta_2\\ \int H_0\beta_1&\int H_0\beta_2\end{pmatrix},\qquad B_E=\begin{pmatrix}\int\sqrt{2X}\gamma_j\\ -\int E_0\gamma_j\\ \int E_0\gamma_j/X\end{pmatrix}_{j=1,2,3},
$$

with power weights $X^0,X^{-\lambda}$ and $X^{1/2},X^{-1/2-\lambda},X^{-3/2-\lambda}$. The exponents are distinct because $\lambda>0$, so Lemma 4.7 inverts both blocks, and for $N\ge8\max_k\nu_k^2q_kD_k$ the quadratic system has a solution of size $O(1/N)$. The cone margins survive: $\Psi_i\ge\mu_R/2-C_\Psi C_{\rm rep}/N\ge\mu_R/4$. After this step $m_f=m_0$ beyond $Y_1$, and Lemma 4.4(i) makes all outer data unchanged.

The weights come from linearizing the five moments at $U=0$, $E=KX^{-1/2-\lambda}$. The axial bumps enter $M$ with weight $1$ and $J=\int UH$ with weight $H_0=\sqrt{2X}E_0\propto X^{-\lambda}$. The swirl bumps enter $I$ with weight $\sqrt{2X}\propto X^{1/2}$, $S$ through $-E_0e_c$ with weight $X^{-1/2-\lambda}$, and $C_p$ through $E_0e_c/X$ with weight $X^{-3/2-\lambda}$. The system is block diagonal at the linear level because $U_0=0$ on the interval: $u_c$ does not enter $I$, $S$ or $C_p$ linearly, and $e_c$ does not enter $M$ or $J$ linearly.

:::

### Step 4: the six conclusions

Most of the six items of Theorem 4.6 follow because Steps 2 and 3 changed the profile only on a bounded interval inside the annulus and preserved the five totals beyond it.

::: details The six conclusions

Regularity and analyticity near the axis are untouched, since all changes lie above $X_{an}$. The pressure satisfies $C_p(\infty)=-\Pi_0$, so $\Pi=-\int_X^\infty E^2/(2x)$. The cone holds on $(X_a,X_b)$, and (4.23) gives $T_{0,\theta}+t_sT_{0,z}=F(P_c-v_s)>0$, so the stress never vanishes inside. For (iii), the factorizations give $n=B_a/|B_a|$ near $X_a$ and $n=(b_\theta,y_b^6b_z)/\sqrt{b_\theta^2+y_b^{12}b_z^2}$ near $X_b$, hence $n(X_b)=(1,0)$. Put $A_n=n_\theta+t_sn_z$ and $G_n=2-(v_s-2)(n_z-t_sn_\theta)^2/A_n^2$. Both are positive, with $A_n=\sqrt{1+t_s^2}$ at $X_a$, $A_n=1$ at $X_b$ and $G_n=2$ at both edges, and $\kappa=\min\{1,\min A_n,\min G_n\}$. For (iv), $\zeta$ is the weight given after Theorem 4.6. For (v), the last correction preserves $(M,J,S)(\infty)=0$ and $\int(H_f-H_0)=I_f(Y_1)-I_0(Y_1)=0$, and $q^{-A}c_\infty X^{-A}\mathcal H(2d/X)=c_\infty s^{-A}\mathcal H(2\tau/s)$. For (vi), the heat compensation used $I_2$ and Step 3 used $I_1$, so $I_{\rm pos}=I_3$ and $I_{\rm mean}=I_4$ keep their exact form.

The edge values of $A_n$ and $G_n$ are short computations. At $X_a$ the direction is parallel to $(a,-b_s)=a(1,t_s)$, so $n=(1,t_s)/\sqrt{1+t_s^2}$, $A_n=(1+t_s^2)/\sqrt{1+t_s^2}=\sqrt{1+t_s^2}$ and $n_z-t_sn_\theta=0$, hence $G_n=2$. At $X_b$, $n=(1,0)$ and $b_s=0$, so $t_s=0$, $A_n=1$ and again $n_z-t_sn_\theta=0$. The exterior identity is the power count $q^{-A}X^{-A}=q^{-A}(s/q)^{-A}=s^{-A}$, together with $2d/X=2dq/s=2\tau/s$ from $\tau=qd$.

:::

## Appendix A: the outer profile and the heat exterior

The outer profile is built in stages in a local logarithmic radial coordinate $y$ with $d/dy=D_X$. Prescribing $l=D_X\log H$ means integrating $(\log E)'=l-\frac12$. Every stage uses the flat step

$$
\sigma(y)=\frac{e^{-1/y^2}}{e^{-1/y^2}+e^{-1/(1-y)^2}}\quad(0<y<1),\qquad\sigma=0\ (y\le0),\quad\sigma=1\ (y\ge1), \tag{A.5}
$$

which is [[NavierStokes.OutgoingSchedule.sigma]]. On $y\le0$ the profile is the reference pair $U=4\eta$, $E=P_*f(\eta)e^{y/10}$ of (A.7).

The relation $(\log E)'=l-\frac12$ comes from $H=\sqrt{2X}E$: in $y=\log X$ the factor $\sqrt{2X}$ contributes slope $\frac12$. The step $\sigma$ is symmetric, $\sigma(1-y)=1-\sigma(y)$, so $\sigma(1/2)=1/2$. All its derivatives vanish at $y=0$ and $y=1$, so a stage that switches on through $\sigma$ joins its neighbour to infinite order.

### The stages

The axial velocity is reduced first: $l=\frac35(1-\sigma(y))$ for one unit, then $l=0$ and $U=k(y)\eta$ with $k(y)=4[1-\sigma(\log(1+y)/M_d)]$ for $0\le y\le T_d$. Next comes an intermediate power law $l=-\lambda$ for $T_w=60\log(1/\lambda)$ units, inside which four intervals are reserved: for the correction after the loop, for the heat compensation, for the higher-order background (Section 5) and for the phase-averaged corrections (Section 8). Then the axial pulse, a profile interpolation that makes $E$ independent of $\eta$, and the transition to the exterior power law, which holds $l=-1$ for $4\log(1/h)$ units before settling at $l=-h$.

::: details Checks on the stages

On the first stage $l$ goes from the reference value $\frac35$ to $0$, where $a=2$. On the intermediate power law $E\propto X^{-1/2-\lambda}$, the exact form of Theorem 4.6(vi), and $a=2+2\lambda$. On the hold with $l=-1$, $(XE^2)'=2lXE^2$ gives the factor $e^{-2\cdot4\log(1/h)}=h^8$ for $XE^2$, and $(\log E)'=-\frac32$ gives $h^6$ for $E$. These are (A.17).

:::

The axial pulse supplies the adjustable part of the total $S$ moment. With $\xi_b=\lambda y$ it is $U=ER_b$, $R_b=\mathrm{Amp}(\eta)R_0(\xi_b)+c_1\beta_1+c_2\beta_2$, where

$$
\varphi_b(\xi_b)=\int_0^{\xi_b}\sigma(v/0.02)\,dv,\qquad R_0(\xi_b)=\varphi_b(\xi_b)\,[1-\sigma(\xi_b-10)].
$$

::: details The ramp, and the Lean declarations

The ramp $\varphi_b$ is the integral of a step that switches on over $[0,0.02]$, so it is zero at the start and has slope one after $\xi_b=0.02$. By the symmetry of $\sigma$ the area missed during the switch-on is exactly half of $0.02$, which is why $\varphi_b(\xi)=\xi-\frac1{100}$ afterwards. The factor $1-\sigma(\xi_b-10)$ cuts the ramp off over $10\le\xi_b\le11$.

Lean defines [[NavierStokes.OutgoingSchedule.pulseRamp]] and [[NavierStokes.OutgoingSchedule.mainPulse]] and proves $R_0(\xi)=\xi-\frac1{100}$ on $[\frac1{50},10]$ as [[NavierStokes.OutgoingSchedule.mainPulse_eq_sub]], from the ramp identity [[NavierStokes.OutgoingSchedule.pulseRamp_eq_sub]].

:::

### Closing the moments

::: plain
Once the stages are fixed, one knob is left: the height of the axial pulse. It is set so that the total $S$ moment vanishes, a balance between the energy in axial motion and the energy in swirl, and the amplitude comes out close to one.
:::

After the axial transition the only free scalar is the pulse amplitude. The total $S$ moment on the pulse has the exact form

$$
\frac{\lambda S(\infty)}{X_pe_b^2f^2}=\mathrm{Amp}^2K_b-\frac{1-e^{-26}}4+\mathcal E(\mathrm{Amp},\eta),\qquad K_b=\int_0^{13}e^{-2\xi_b}R_0(\xi_b)^2\,d\xi_b, \tag{A.19}
$$

with $\|\mathcal E\|_{C^1}\le C_{\rm pre}\lambda(1+\log(1/\lambda))$. Lean brackets $K_b$:

$$
0.2450492<K_b<0.245052,
$$

as [[NavierStokes.PulseAmplitude.pulseConstant_lower]] and [[NavierStokes.PulseAmplitude.pulseConstant_upper]] for [[NavierStokes.PulseAmplitude.pulseConstant]]. The principal equation $\mathrm{Amp}^2K_b=(1-e^{-26})/4$, with the quadrature value $K_b=0.2450496$ of [Figure 21.3](#/chapter/the-leading-order-flow/figure-ch21-pulse), then gives

$$
\mathrm{Amp}=\sqrt{\frac{0.25}{0.2450496}}=1.01005.
$$

The other three identities are arranged by the stages themselves, independently of the amplitude.

::: details The shape of (A.19) and the bracket for the amplitude

The shape of (A.19) comes from the paper's computation on the pulse. There $XE^2=X_pe_b^2f^2e^{-2\lambda y}$, and $dX=X\,dy$, so $\int(U^2-E^2/2)\,dX=\int XE^2(R_b^2-\frac12)\,dy$. Changing to $\xi_b=\lambda y$ divides by $\lambda$ and turns $e^{-2\lambda y}$ into $e^{-2\xi_b}$. The axial part gives $\mathrm{Amp}^2K_b$, and the swirl part gives $\frac12\int_0^{13}e^{-2\xi}\,d\xi=\frac{1-e^{-26}}4$. The upper bound $K_b\le\frac14$ follows from $R_0\le\xi$ and $\int_0^\infty\xi^2e^{-2\xi}\,d\xi=\frac14$, so the true $K_b$ is close to that bound: the ramp $\xi-0.01$ is close to $\xi$ where the weight $e^{-2\xi}$ has its mass.

On $[0.9,1.2]$ the principal part changes sign: at $0.9$ it is $0.81K_b-0.25\le0.81/4-0.25<-0.047$, at $1.2$ it is $1.44K_b-0.25>1.44\cdot0.2-0.25=0.038$, and its derivative is at least $0.36$. For the corrected amplitude, [[NavierStokes.CorrectedPulseAmplitude.amplitude_spec]] states, under $\lambda\le1/120$, $T_w=60\log(1/\lambda)$ and a combined error scale at most $1/1000$, that the root satisfies $0.985<\mathrm{Amp}<1.021$, that the total energy vanishes, and that $|\mathrm{Amp}'|\le79$ times the error scale. Its last clause, proved inside the same theorem, is uniqueness of the root on $[0.9,1.2]$.

:::

### The cone on the outer interval

By Lemma 4.5 the cone test on the outer interval reduces to two inequalities in the shears. On the pulse both shears vary and the test is tightest. There two one-variable quadratic bounds give the margins $0.7260<0.74$ and $1.6595<1.68$ below the threshold $2$. Off the pulse the test is easy.

::: details The cone test on the pulse

Write $w=N_s/(EQ_s)$. By Lemma 4.5 it suffices to show $a-b_sw>0$ and $2b_sw+b_s^2/a+(a-2)w^2<2$ (A.24) with the data in a compact set. A final increase of $X_R$ makes $p_{s,1}=XQ_s/L$ large. On the pulse the paper shows

$$
w=2R_b-C_d\,\partial_{\xi_b}R_b+o(1),\qquad C_d\le2+o(1),\qquad b_s=-R_b+O(\lambda),\qquad a=2+2\lambda,
$$

and $R_b\ge0$, $\partial_{\xi_b}R_b\le1.2$ away from exponentially small end bumps. So $b_sw\le-2R^2+2.4R$ and, since $b_s^2/a\approx R^2/2$ and $(a-2)w^2=O(\lambda)$, the second expression is at most $-3.5R^2+4.8R$. With a little room for the $o(1)$ terms,

$$
b_sw\le\sup_{R\ge0}(-2R^2+2.41R)=\frac{2.41^2}8=0.7260<0.74,\qquad 2b_sw+\frac{b_s^2}a+(a-2)w^2\le\sup_{R\ge0}(-3.5R^2+4.82R)=\frac{4.82^2}{14}=1.6595<1.68.
$$

The first margin gives $a-b_sw\ge2-0.74>1$, and $1.68<2$ is the second. A downward parabola $-\alpha R^2+\beta R$ has its maximum $\beta^2/(4\alpha)$ at $R=\beta/(2\alpha)$, here $R=0.6025$ and $R=0.6886$. The factorization of the angular source used in that section is [[NavierStokes.SchedulePressure.angular_square_factorization]].

:::

The right panel of Figure 21.3 is this whole margin: both parabolas stay below their thresholds for every $R\ge0$.

![Left: the main pulse R_0, a ramp rising linearly from zero at xi about 0.02 to about 10 and then dropping smoothly to zero, together with the decaying energy density e^{-2 xi} R_0^2 that peaks near xi 1. Right: two downward parabolas in R, peaking at 0.726 and 1.66, below the dotted margins 0.74 and 1.68 and the solid threshold 2.](assets/ch21-pulse.png "The axial pulse of Appendix A. Left: $R_0(\xi)=\varphi_b(\xi)[1-\sigma(\xi-10)]$ ([[NavierStokes.OutgoingSchedule.mainPulse]]) and the density $e^{-2\xi}R_0^2$ whose integral is $K_b=0.2450496$, inside Lean's bracket $(0.2450492,\,0.245052)$. Right: the bounds $-2R^2+2.41R$ (maximum $0.7260$) and $-3.5R^2+4.82R$ (maximum $1.6595$) of the pulse cone test, against the thresholds $0.74$, $1.68$ and $2$ of (A.24).")

::: details The cone off the pulse

Off the pulse the test is easier. On the reference region $b_s=0$ and $a=4/5$, so only the relaxed condition is needed and $P_c=p_{s,1}>2$ suffices. On the intermediate power law $a=2+2\lambda$, $b_s=0$ and $\sqrt\lambda|w|=o(1)$. After the pulse, $U=M=J=0$, $I=XH/(1-\lambda)$, and (4.16) gives $Q_s=(\lambda-h)/(1-\lambda)$ exactly at the start of the exterior transition.

The last value is a direct substitution: with $U=M=J=0$ one has $W=1$, and the paper's $I=XH/(1-\lambda)$ is $\int_0^XH$ for $H\propto X^{-\lambda}$, independent of $\eta$. Then (4.16) gives $Q_s=-1+(1-h)/(1-\lambda)=(\lambda-h)/(1-\lambda)$. This is positive because $h<\lambda$ in Lemma 4.8.

:::

### Replacing the exterior power by a heat flow

::: plain
A pure power-law swirl outside the ring would still leave a viscous residual. The construction replaces it by the exact solution of the radial heat equation that tends to that power law at the singular time, and this exterior needs no force.
:::

The reference profile ends in the pure power $c_\infty X^{-A}$. The physical swirl $c_\infty s^{-A}$ is not smooth at $s=0$ for $t=1$ in the right way, so Section A.6 replaces it by the heat solution with that terminal profile,

$$
\mathcal H(Z)=\frac1{\Gamma(1+h)}\int_0^\infty e^{-v}v^h(1+Zv)^{-h}\,dv,\qquad E=c_\infty X^{-A}\mathcal H(2d/X).
$$

The variable $Z=2d/X$ is $2\tau/s$ in physical terms, the ratio of the time left to the squared radius. At $Z=0$ the integral is $\Gamma(1+h)$, so $\mathcal H(0)=1$ and the exterior reduces to the power law at $t=1$. For $Z>0$ the factor $(1+Zv)^{-h}$ is below one, so $\mathcal H<1$: diffusion has smoothed the swirl slightly below the power law.

::: details Properties of the heat profile in Lean

In Lean, [[NavierStokes.RadialHeatProfile.profile]] is $\Gamma(a)^{-1}\int_0^\infty e^{-v}v^{a-1}(1+zv)^{1-a}dv$ with $a=1+h$. It proves $\mathcal H(0)=1$ ([[NavierStokes.RadialHeatProfile.profile_zero]]), $\mathcal H\le1$ ([[NavierStokes.RadialHeatProfile.profile_le_one]]), the first order bound $|\mathcal H(z)-1|\le a(a-1)z=h(1+h)z$ ([[NavierStokes.RadialHeatProfile.profile_h_sub_one_bound]]), the slope bound $-z\mathcal H'/\mathcal H<a-1$ ([[NavierStokes.RadialHeatProfile.profile_logSlope_lt]]) and the second order equation

```lean
-- from NavierStokes.Profiles.Radial.HeatProfile
theorem profileJet_ode {a z : ℝ} (ha : 1 < a) (hz : 0 ≤ z) :
    z ^ 2 * profileJet a 2 z + (1 + 2 * a * z) * profileJet a 1 z +
      a * (a - 1) * profile a z = 0
```

that is, $z^2\mathcal H''+(1+2az)\mathcal H'+a(a-1)\mathcal H=0$ ([[NavierStokes.RadialHeatProfile.profileJet_ode]]). The physical field [[NavierStokes.RadialHeatProfile.radialProfile]] solves the radial heat equation in the forward time $t=1-\tau$ ([[NavierStokes.RadialHeatProfile.forward_radial_heat_equation]]), and every positive multiple of it decreases in $r$ ([[NavierStokes.RadialHeatProfile.scaled_radialProfile_derivative_neg]]).

:::

::: details Derivatives at zero and a numerical check

The derivatives at zero are rising factorials, $\mathcal H^{(n)}(0)=(-1)^n(h)_n(1+h)_n$. Lean identifies the one-sided derivatives with the jets $\Gamma(a)^{-1}c_nM_n(z)$ ([[NavierStokes.RadialHeatProfile.iteratedDerivWithin_profile]], [[NavierStokes.RadialHeatProfile.profileJet]]), where [[NavierStokes.RadialHeatProfile.derivativeCoeff]] is $c_n=\prod_{k<n}(1-a-k)=(-1)^n(h)_n$. At $z=0$ the moment is $M_n(0)=\Gamma(a+n)$, which gives the factor $(1+h)_n$. Setting $z=0$ in the equation gives $\mathcal H'(0)=-a(a-1)=-h(1+h)$, the $n=1$ case. With $h=1/200$ and $Z=0.01$,

$$
\mathcal H(0.01)\approx1-h(1+h)Z+\tfrac12h(h+1)(1+h)(2+h)Z^2=1-5.025\times10^{-5}+5.06\times10^{-7}=0.99995026,
$$

and quadrature gives $0.99995025$.

:::

The heat factor changes the outer shear to

$$
a=1-2D_X\log E=2+2h+\frac{2Z\mathcal H'(Z)}{\mathcal H(Z)},\qquad Z=\frac{2d}X,
$$

and the slope bound $-Z\mathcal H'/\mathcal H<h$ says precisely that $a>2$. The $2+2h$ is the shear of the pure power $X^{-A}$: $1-2D_X\log X^{-A}=1+2A=2+2h$. The heat factor lowers it by $-2Z\mathcal H'/\mathcal H$, which is less than $2h$ by the slope bound, so the viscous condition $v_s>2$ survives at the outer edge, with $2+h<a\le2+2h$ where $Z$ is small (Lemma 4.9). [Figure 21.4](#/chapter/the-leading-order-flow/figure-ch21-heat-edge) shows that $(a-2)/(2h)$ never reaches zero, and its animation shows the departure from the power law retreating toward the axis as $\tau\to0$, in step with $s\lesssim\tau$.

![Left: the relative gap between heat flow and power law, divided by h, falling from about seven at the smallest s to zero as s grows, below the dashed first order bound, which blows up as s goes to zero. Right: the normalized outer shear excess, between zero and one, rising toward one at large s.](assets/ch21-heat-edge.png "The heat exterior at $\tau=0.1$, $h=1/200$. Left: $(1-\mathcal H(2\tau/s))/h$ against $s=r^2/2$, below the Lean bound $(1+h)Z$ of [[NavierStokes.RadialHeatProfile.profile_h_sub_one_bound]] (dashed). Right: $(a-2)/(2h)=1+Z\mathcal H'/(h\mathcal H)$, which stays in $(0,1]$ by [[NavierStokes.RadialHeatProfile.profile_logSlope_lt]], so $a>2$ at the outer edge.")

![Animation of the heat exterior as tau decreases from 1 to 0.001.](assets/ch21-heat-edge.gif "Animation of Figure 21.4. As $\tau$ decreases from $1$ to $10^{-3}$ the departure from the power law retreats to $s\lesssim\tau$.")

## Appendix B: the analytic axis profile

::: plain
In a stretched radial variable the swirl profile near the axis is close to an explicit Bessel-type function, and the true solution is a small analytic perturbation of it, obtained by a contraction argument. The stretching factor $\Lambda$ is large, so the core where the stress vanishes is thin in $X$, and the inner edge of the ring sits at $X_a=4/\Lambda$.
:::

Near the axis the construction must solve the stress-free equations (4.13) with the pressure value $\Pi_0(\eta)$ already fixed by the exterior.

::: details The axis data and the estimate (B.13)

The axis data are $U_*=4\eta+j_0$ with $0<j_0\le0.05$, $H_*=D\eta+dU_*$, and

$$
Z_*=-A(1-2\eta U_*)U_*-H_*U_*'-d\Pi_0'+4A\eta\Pi_0,\qquad -W_*=3-8h\eta^2+(1-2h)j_0\eta>2.8.
$$

$H_*$ has one zero $\eta_0\in(-1,0)$ with $|\eta_0|\asymp j_0$, and $Z_*(\eta_0)\ge cj_0P_*^2>0$ because $\Pi_0\le-cP_*^2f^2$. With $\chi=H_*^2/(H_*^2+\sigma_*^2)$, the azimuthal axis value is

$$
\phi(0,\eta)=\exp\Bigl(-\Lambda\int_0^\eta\frac{L(w)H_*(w)}{H_*(w)^2+\sigma_*^2}\,dw\Bigr).
$$

In the radial variable $Y=\Lambda X$ the solution is $\phi=\phi_*\Phi$, $U=U_*+\Lambda^{-1}u$, and Proposition B.2 shows

$$
\bigl|\partial_Y^r\partial_\eta^s\bigl(\Phi-f_0(Y\chi),\ u+YZ_*/(2L)\bigr)\bigr|\le C_{r,s}/\Lambda \quad\text{on }[0,4.1]\times I, \tag{B.13}
$$

by a contraction in a weighted analytic coefficient space.

$U_*$ is the reference straining flow $4\eta$ shifted by $j_0$, which moves the zero of $H_*$ off the plane $\eta=0$. At $j_0=0$ the value $-W_*$ is $3-8h\eta^2$. The shift adds $(1-2h)j_0\eta$, and with $j_0\le0.05$, $h<1/100$ and $|\eta|\le1$ the sum is at least $3-0.08-0.05=2.87$, above $2.8$.

:::

The leading angular equation is $2(Y\Phi_{YY}+2\Phi_Y)=-\chi\Phi$, and its regular solution is the comparison function

$$
f_0(z)=\sum_{\alpha\ge0}\frac{(-z/2)^\alpha}{\alpha!\,(\alpha+1)!}=\frac{J_1(2\sqrt t)}{\sqrt t},\qquad t=\frac z2.
$$

Lean defines it as [[NavierStokes.AxisSeries.bessel]] with terms [[NavierStokes.AxisSeries.term]], and [[NavierStokes.AxisSeries.profile]] is $f_0(\chi Y)$, defined as $\mathrm{bessel}\,1\,(\chi Y/2)$.

::: details The series, term by term

$Y\Phi_{YY}+2\Phi_Y$ sends $Y^\alpha$ to $\alpha(\alpha+1)Y^{\alpha-1}$, so the equation gives $2(\alpha+1)(\alpha+2)c_{\alpha+1}=-\chi c_\alpha$, which with $c_0=1$ is the displayed series in $z=\chi Y$. The interval $[0,4.1]$ in $Y$ is $t\le2.05$ at $\chi=1$.

:::

### Two certified inequalities

Two numerical facts about the comparison function are needed, and Lean proves both from truncated alternating series. It stays positive, $f_0>1/4$ on $0\le t\le2.05$, so the construction may divide by it. At the exit radius its logarithmic slope is steep enough for the relaxed cone: $-8\,\partial_Y\Phi(4)/\Phi(4)>2.36$ at $Y=4$ for every $\chi\in[0.99,1]$.

::: details The lower bound on the comparison function

Division by $\phi$ needs $f_0>0$ on the whole interval. The alternating series after the cubic term has decreasing magnitudes, so for $0\le t\le2.05$

$$
f_0\ge1-\frac t2+\frac{t^2}{12}-\frac{t^3}{144}\ge\frac{305719}{1152000}=0.26538.
$$

The cubic is decreasing, so its minimum is at $t=2.05$. Lean's polynomial is

```lean
-- from NavierStokes.Profiles.Axis.Natural.Data.Profile
def cubicLower (t : ℝ) : ℝ := 1 - t / 2 + t ^ 2 / 12 - t ^ 3 / 144
```

and Lean proves $\mathrm{cubicLower}>1/4$ on $[0,41/20]$ ([[NavierStokes.AxisProfile.cubicLower_gt_quarter]]) and hence $f_0>1/4$ ([[NavierStokes.AxisSeries.bessel_one_gt_quarter]], [[NavierStokes.AxisSeries.profile_gt_quarter]]). The comparison $\mathrm{cubicLower}\le f_0$, from the nonnegative alternating tail, is proved inside [[NavierStokes.AxisSeries.bessel_one_gt_quarter]]. The upper bound $f_0\le1$ comes from the odd partial sums ([[NavierStokes.AxisSeries.bessel_le_odd_partial_sum]]) and is proved inside [[NavierStokes.AxisSeries.bessel_one_log_slope_gt]], where it is used. The certified bound $1/4$ suffices.

The ratio of consecutive terms of the series in $t$ is $t/((\alpha+1)(\alpha+2))$, below one for $t\le2.05$ once $\alpha\ge1$. That is the decreasing-magnitude condition.

:::

::: details The slope bound at the exit

The exit inequality (B.19) needs $p_{s,1}>2$ at $Y=4$ where $\chi>0.99$. There $p_{s,1}=a=-2Y\Phi_Y/\Phi$ and $f_0+zf_0'=J_0(2\sqrt t)$, proved inside [[NavierStokes.AxisSeries.bessel_one_log_slope_gt]] from the contiguous relation [[NavierStokes.AxisSeries.bessel_contiguous]]. For $1.98<t\le2$,

$$
f_0+zf_0'\le1-t+\frac{t^2}4-\frac{t^3}{36}+\frac{t^4}{576},
$$

which is Lean's [[NavierStokes.AxisProfile.quarticUpper]]. Its value at $t=1.98$ is $-75535511/400000000=-0.188839$, and it decreases on $[1.98,2]$, so $f_0+zf_0'<-0.18$ ([[NavierStokes.AxisSeries.bessel_zero_lt_neg_eighteen_hundredths]]). Then

$$
-\frac{2zf_0'}{f_0}=2-\frac{2(f_0+zf_0')}{f_0}>2+\frac{2\cdot0.18}{1}=2.36,
$$

using $f_0\le1$. Lean proves the resulting bound $-8\,\partial_Y\Phi(4)/\Phi(4)>2.36$ for every $\chi\in[0.99,1]$ as [[NavierStokes.AxisSeries.profile_log_slope_at_four]], with $\Phi(Y)=f_0(\chi Y)$. In the complementary region $\chi\le0.99$ one has $|Z_*|>\delta_*$ and the axial term $p_{s,2}^2/p_{s,1}$ does the job for large $C$. Lean transfers the slope bound to the axis reference profile as [[NavierStokes.AxisReference.referenceCoefficients_log_slope_at_four]], and the axis source bound $-W_*-h(1-2\eta U_*)>2.9$ used in the join is [[NavierStokes.NaturalAxisRange.base_source_lower]].

The window $1.98<t\le2$ is the range of $t=\chi Y/2$ at $Y=4$ for $\chi\in[0.99,1]$, and the factor $8$ is $2Y$ at $Y=4$. Since $f_0+zf_0'<0$, dividing it by $0<f_0\le1$ makes it at least as negative, which is the direction the bound needs.

:::

Figure 21.6 shows both bounds in $t=\chi Y/2$: the cubic stays above $1/4$ all the way to $t=2.05$, and the quartic sits above $f_0+zf_0'$ on the window $[1.98,2]$.

![The comparison function bessel 1 of t decreasing from 1 to about 0.28 at t equal 2, above its cubic lower bound, and bessel 0 of t crossing zero and falling below minus 0.18, below its quartic upper bound near t equal 2.](assets/ch21-axis-profile.png "The axis comparison profile of Appendix B in $t=\chi Y/2$. $f_0=\mathrm{bessel}\,1$ stays above cubicLower, whose minimum on $[0,2.05]$ is $305719/1152000=0.26538>1/4$. $f_0+zf_0'=\mathrm{bessel}\,0$ stays below quarticUpper, which is $-0.18884<-0.18$ at $t=1.98$.")

## Appendix C: the loop of shears

Lemma C.1 builds the loop of Lemma 4.11. Write shear vectors as $v(1,t)/(1+t^2)$. The construction varies the ratio $t$ around a circle with mean $t_s$, picks $v>2$ from the variance, and reparametrizes so that the mean vector is $(a,-b_s)$. The paper tilts the ratio with an exponential. With $M_e(z)=\langle e^{z\sin\theta'}\rangle=I_0(z)$,

$$
t(\theta';\mu)=t_s+d_0\,\frac{e^{\mu p_{s,2}\sin\theta'}/M_e(\mu p_{s,2})-1}{p_{s,2}}. \tag{C.5}
$$

This has $\langle t\rangle=t_s$, $P_c(t)\ge P_c(t_s)-d_0>2$, and a variance $V(\mu,p_{s,2})=\langle(t-t_s)^2\rangle$ that increases strictly in $\mu$ and is unbounded. That is what makes the required tilt solvable. Where the original shear is already admissible the required spread is zero, and the loop collapses to a constant.

The rest of the proof uses only these three properties of the tilt and its smooth dependence on the data. Lean takes a tilt with the same properties whose variance is explicit. Let $K_q(\theta)=(1-q^2)/(1-2q\cos\theta+q^2)$ be the Poisson kernel of radius $q$ with $|q|<1$. For a signed root $r$ of the required variance and $p_{s,2}\ne0$, put

$$
t(\theta')=t_s+\frac{d_0}{p_{s,2}}\bigl(K_q(\theta')-1\bigr),\qquad q=\frac{p_{s,2}\,r}{L},\qquad L=\sqrt{2d_0^2+p_{s,2}^2r^2}.
$$

Then $\langle t\rangle=t_s$, $P_c(t)>P_c(t_s)-d_0$ and $\langle(t-t_s)^2\rangle=r^2$, so no equation has to be solved for the variance. The original Lean proof used the exponential tilt (C.5) and solved for its variance. It is kept in the library `NavierStokesOriginal`, with the tilt in `NavierStokes/Original/Profiles/Moments/Loop/Variance.lean` and the smooth family of loops as `NavierStokes.Original.family_joint_contDiffOn` in `NavierStokes/Original/Profiles/Cone/TrueLoop.lean`.

::: details The Poisson tilt in Lean, and the three properties

Lean's tilt is [[NavierStokes.SmoothLoop.poissonTilt]]. It is written as

$$
t(\theta')=t_s+\frac{2d_0r}{L}\,\frac{\cos\theta'-q}{1-2q\cos\theta'+q^2},
$$

which agrees with the formula above because $K_q(\theta)-1=2q(\cos\theta-q)/(1-2q\cos\theta+q^2)$. This form has no division by $p_{s,2}$, so it also covers $p_{s,2}=0$, where it is $t_s+\sqrt2\,r\cos\theta'$ for $d_0>0$. At $r=0$ it is the constant $t_s$. For $d_0\ne0$ it is smooth in all its arguments together ([[NavierStokes.SmoothLoop.poissonTilt_smooth_family]]).

The three properties follow from $\langle K_q\rangle=1$, $K_q>0$ and $\langle K_q^2\rangle=(1+q^2)/(1-q^2)$. The mean is $t_s$ ([[NavierStokes.SmoothLoop.poissonTilt_mean]]). The bound on $P_c$ uses $P_c(t)=P_c(t_s)+(t-t_s)p_{s,2}$ and $(t-t_s)p_{s,2}=d_0(K_q-1)>-d_0$, whatever the sign of $p_{s,2}$ ([[NavierStokes.SmoothLoop.poissonTilt_projection]]). The variance is $(d_0/p_{s,2})^2(\langle K_q^2\rangle-1)=(d_0/p_{s,2})^2\,2q^2/(1-q^2)$, and $1-q^2=2d_0^2/L^2$ turns this into $r^2$ ([[NavierStokes.SmoothLoop.poissonTilt_variance]]). Lean gets the two averages from the mean value property on the unit disc: $(\cos\theta-q)/(1-2q\cos\theta+q^2)$ is the real part of $z/(1-qz)$ at $z=e^{i\theta}$, and its square is the real part of a second function that is complex differentiable on the closed disc.

:::

::: details The variance target and the reparametrization

The required variance is $\rho/a$ with $\rho=\zeta_L(v_s)^2(v_*-v_s)$ and $v_*=2+\delta_L/2$, so $v=v_s+\rho$ equals $v_*$ where $v_s$ is at or below two and equals $v_s$ where it is already admissible. The tilt with $r=\sqrt{\rho}/\sqrt{a}$ has this variance ([[NavierStokes.SmoothLoop.poissonTilt_variance]]), mean $t_s$ and period $2\pi$ ([[NavierStokes.SmoothLoop.poissonTilt_periodic]]). The reparametrization

$$
\frac{d\varphi}{d\theta'}=\frac{a(1+t^2)}{2\pi v},\qquad (a_L,-b_L)=\frac{v(1,t)}{1+t^2} \tag{4.37}
$$

has period one because $a\langle1+t^2\rangle=v_s+aV=v$, and then $\int_0^1a_Ld\varphi=a$ and $\int_0^1(-b_L)d\varphi=a\langle t\rangle=-b_s$. Each loop member has $-b_L/a_L=t$ and $a_L(1+t^2)=v$ with $2<v<\mathcal U(P_c(t),J_c(t))$, so it is admissible.

:::

In Figure 21.7 every tilted curve keeps mean zero and stays above $-d_0/p_{s,2}$, and the variance grows without bound as $q$ approaches one.

![Left: three periodic curves of t minus t_s over one period, close to a cosine for small r and increasingly peaked for larger r, each with zero mean and above the floor at minus one. Right: the variance two q squared over one minus q squared rising from zero and growing without bound as q approaches one, with three marked points.](assets/ch21-loop.png "The Poisson tilt of the loop with $d_0=p_{s,2}=1$. Left: $t-t_s$ over one period for $r=0.5,1,2$. Each has mean zero and stays above $-d_0/p_{s,2}=-1$. Right: the variance $2q^2/(1-q^2)$, in units of $(d_0/p_{s,2})^2$, against the radius $q$. The marked radii $q=r/\sqrt{2+r^2}$ give the variances $r^2=0.25,1,4$ ([[NavierStokes.SmoothLoop.poissonTilt_variance]]).")

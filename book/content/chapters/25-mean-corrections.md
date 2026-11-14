---
number: 25
slug: mean-corrections
title: Mean corrections
summary: The angular mean of the residual in divergence form, a radial primitive that stays inside the active shell, pressure and divergence-free velocity from that primitive, the three integral defects that obstruct compact support, the inverse of the fast time derivative, and the five-row moment correction that removes the defects.
phases: [ns-mean-corrections]
---

::: plain
The waves of the previous chapter cancel every part of the residual that varies with angle. What is left is its angular average: three functions, one per momentum row. I cancel them with velocity and pressure corrections that do not depend on angle and stay inside the {{c25.shell}}, since the flow outside is the exact heat flow and must not be touched. Integrating in radius does this only when certain weighted integrals of the source vanish, and most of the chapter arranges that.
:::

Proposition 8.1 writes the angular mean of the residual in divergence form (8.3). A source independent of the auxiliary torus is undone by a radial primitive that stays in the shell when a weighted integral vanishes (Lemma 8.2, with [[NavierStokes.TransportPrimitive.transport_compactIntegral]]), and a source of zero torus mean by inverting the fast time derivative (Lemma 8.6). Proposition 8.3 builds the pressure $p_m$ from the radial row, and the other two rows give the corrections $(\beta,v,\gamma)$. The integrals that refuse to vanish are three scalar functions of height and time, and Lemma 8.7 removes them with a five-by-five linear system, [[NavierStokes.FiveRowRank.FiveRows]] in Lean. By Lemma 8.8 (8.27) the new defects are products of corrections, so repeating the step drives them down. [Closing the iteration](#/chapter/closing-the-iteration) alternates these mean updates with the wave updates.

## Conservative momentum equations and integral constraints

::: plain
The correction must carry no net angular momentum and no net axial flux, the two {{c25.moments}}. Otherwise its time derivative would show up as a defect that no compactly supported stress could remove.
:::

In a common chart I write the velocity as

$$
u=(b+\beta,\ V+v,\ G+\gamma)+w,\qquad\langle w\rangle_\theta=0,\qquad W_{ab}=\langle w_aw_b\rangle_\theta, \tag{8.1}
$$

with $(b,V,G)$ the slow base, $(\beta,v,\gamma)$ its angularly invariant correction and $w$ the full divergence-free wave field, curl remainders included. The waves reach the mean equations only through the averaged products $W_{ab}$, $a,b\in\{r,\theta,z\}$, which act as a stress. The correction is divergence-free, $(D_r+R^{-1})\beta+D_z\gamma=0$, and I impose two moment constraints at every $(Z,T)$:

$$
M_\theta=\int_0^\infty R^2\langle v\rangle_Y\,dR=0,\qquad M_z=\int_0^\infty R\langle\gamma\rangle_Y\,dR=0. \tag{8.2}
$$

These are the angular momentum and the axial flux of the averaged correction. The paper imposes them on the correction only, and the base is treated separately.

### Proposition 8.1: the residual in divergence form

::: plain
Averaged over angle, each momentum equation becomes a time derivative plus radial and axial derivatives of momentum fluxes, with the wave stresses {{c25.w}} among the fluxes. This divergence form is what lets me undo the residual by integrating in radius.
:::

The angular mean of the normalized residual is $(D_rp_m-g_r,\,E_\theta,\,E_z)$ with

$$
\begin{aligned}
E_\theta&=\partial_{t,*}v+(D_r+\tfrac2R)(bv+\beta V+\beta v+W_{r\theta})+D_z(Gv+V\gamma+\gamma v+W_{z\theta})-\varepsilon(\Delta_0-R^{-2})v-(D_r+\tfrac2R)\Sigma_\theta,\\
E_z&=\partial_{t,*}\gamma+(D_r+\tfrac1R)(b\gamma+\beta G+\beta\gamma+W_{rz})+D_z(2G\gamma+\gamma^2+W_{zz}+p_m)-\varepsilon\Delta_0\gamma-(D_r+\tfrac1R)\Sigma_z,\\
g_r&=-\partial_{t,*}\beta-(D_r+\tfrac1R)(2b\beta+\beta^2+W_{rr})-D_z(b\gamma+G\beta+\beta\gamma+W_{zr})+\frac{2Vv+v^2+W_{\theta\theta}}R+\varepsilon(\Delta_0-R^{-2})\beta,
\end{aligned} \tag{8.3}
$$

where $\Delta_0=D_r^2+R^{-1}D_r+D_z^2$ and $\Sigma$ is the normalized base stress.

Each row has the same shape: a fast time derivative of the correction, a radial divergence of the $r$-flux, an axial derivative of the $z$-flux, viscosity, and the base stress $\Sigma$ that the waves were built to carry. In $bv+\beta V+\beta v$ the pure base term $bV$ is absent because the base equations already account for it. The radial row is written with the opposite sign as a source $g_r$, so that the pressure equation reads $D_rp_m=g_r$ up to remainders.

::: details Proof of Proposition 8.1

The proof writes the transport terms of a divergence-free field in cylindrical components,

$$
(u\cdot\nabla u)_\theta=(D_r+\tfrac2R)(u_ru_\theta)+R^{-1}\partial_\theta u_\theta^2+D_z(u_zu_\theta),
$$

and similarly for $r$ and $z$. The rotation of the frame gives the centrifugal term $-u_\theta^2/R$ in the radial row, which is the source of $(2Vv+v^2+W_{\theta\theta})/R$ in $g_r$, and the extra $u_ru_\theta/R$ that turns $1/R$ into $2/R$ in the azimuthal row. Angular derivatives and products with exactly one factor of $w$ average to zero. In Lean the radial source is [[NavierStokes.MeanIncrementBounds.gr]].

The viscous term follows the same pattern. The angular derivative terms of the vector Laplacian have zero angular average, which leaves $\Delta_0-R^{-2}$ in the radial and azimuthal rows and $\Delta_0$ in the axial row. The residual stress of the base contributes the two radial divergences of $\Sigma_\theta$ and $\Sigma_z$. Pulse tails that were excluded from the wave construction have nonzero angular harmonics, so they have zero angular mean and do not appear here at all.

:::

The weights $R^2$ and $R$ in (8.2) are the ones for which $(D_r+2/R)$ and $(D_r+1/R)$ are divergences: $R^2(D_r+2/R)f=\partial_R(R^2f)$ and $R(D_r+1/R)f=\partial_R(Rf)$ after averaging in $Y$, by the product rule. So multiplying the azimuthal row by $R^2$ and the axial row by $R$ and integrating over $R$ kills every radial flux of a compactly supported field. The same weights reappear in every defect below.

## A compactly supported primitive for the cylindrical weights

::: plain
Undoing a radial derivative means integrating outward from the axis. The integral is zero below the shell, and beyond it equals the weighted total of the source, which need not vanish. So the primitive stays inside the shell exactly when that total is zero.
:::

### The shifted primitive

Along the phase map a radial derivative also moves the auxiliary variable, by (6.4), so the radial integral must follow the same path on the torus. On a common torus $y=Y_{i_0}$ with $M=\Lambda_g^{i_0}Q^{d_r/2}$, set

$$
Ig(R,y)=\int_0^R g\big(R',\,y+M(R'^{d_r}-R^{d_r})v_r\big)\,dR',\qquad Jg(R,y)=\int_0^\infty g\big(R',\,y+M(R'^{d_r}-R^{d_r})v_r\big)\,dR', \tag{8.5}
$$

and $I_cg=Ig-\chi_mJg$, with a fixed cutoff $\chi_m(X)$ that is $0$ on an inner collar of the shell and $1$ on an outer collar. Below the shell $Ig=0$ and above it $Ig=Jg$, so the {{c25.ic}} $I_cg$ vanishes on both sides. For $e\in\{0,1,2\}$ put

$$
D_e=D_r+\frac eR,\qquad\mathcal T_ef=R^{-e}I_c(R^ef),\qquad\mathcal A_ef=R^{-e}(\partial_R\chi_m)J(R^ef). \tag{8.6}
$$

The torus argument in (8.5) is the point $y$ transported back along the phase map from radius $R$ to radius $R'$. The operator $\mathcal T_e$ multiplies by $R^e$, integrates and divides by $R^e$ again, the inverse of $D_e=R^{-e}\partial_RR^e$. The index $e=0$ serves the pressure, $e=1$ the axial row and the stream function, $e=2$ the azimuthal row.

### Lemma 8.2: the inverse and its remainder

::: plain
The compact primitive inverts the radial derivative up to a remainder where the cutoff changes. If the weighted source has zero average over the torus, that remainder is flat, because a fast oscillation integrated along a path that sweeps across the torus nearly cancels. When the source does not depend on the torus at all, the remainder is exactly zero.
:::

For $f\in\mathcal M_\alpha$, $\mathcal T_ef$ is supported in the shell, lies in $\mathcal M_\alpha$, and

$$
D_e\mathcal T_ef=f-\mathcal A_ef. \tag{8.7}
$$

If moreover $\int R^e\langle f\rangle_Y\,dR=0$ at every $(Z,T)$, then $\langle\mathcal A_ef\rangle_Y=0$ and, for every integer $p\ge1$,

$$
|\partial^I\mathcal A_ef|\le C_{I,p}\,\varepsilon^{\alpha+p\kappa_s}S_*^{B}\zeta\delta^{-B}. \tag{8.8}
$$

The inverse keeps the class $\mathcal M_\alpha$, so no power of $\varepsilon$ is lost by integrating in radius. Under the moment condition, (8.8) makes the error smaller than the source by $\varepsilon^{p\kappa_s}$ for any $p$, with the weight $\zeta\delta^{-B}$ of the class unchanged. Since $p$ is arbitrary, the remainder vanishes to every order as $q\to0$. The proof straightens the shift with $U=R^{d_r}$ and differentiates along the transport direction, which gives (8.7). For the flatness, each integration by parts along the torus gains a factor $\varepsilon^{\kappa_s}$, up to powers of $S_*$.

In Lean, [[NavierStokes.TransportPrimitive.compactIntegral]] is $I_c$ with a general shift vector and [[NavierStokes.TransportPrimitive.compactIntegral_supported]] is the support statement. [[NavierStokes.TransportPrimitive.transport_compactIntegral]] is the identity: the derivative along $(1,Mv)$ of the compact integral is `f z - deriv χ z.1 • totalIntegral M v f z`, that is, $f-\chi_m'Jf$.

::: details Proof of Lemma 8.2

**Step 1: support.** Change variables to $U=R^{d_r}$, with $g=R^ef$, and split $Jg=A_-+A_+$ into the half-line integrals

$$
A_-(U,y)=\int_{-\infty}^0F(U+u,\,y+Muv_r)\,du,\qquad A_+(U,y)=\int_0^\infty F(U+u,\,y+Muv_r)\,du,\qquad I_cg=(1-\chi_m)A_--\chi_mA_+, \tag{8.9}
$$

where $F(U)=g(R)/(d_rR^{d_r-1})$.

The variable $U=R^{d_r}$ straightens the shift: in $U$ the torus argument moves at the constant speed $Mv_r$, and the factor $1/(d_rR^{d_r-1})$ is the Jacobian $dR/dU$. The formula for $I_cg$ follows from $Ig=A_-$ and $Jg=A_-+A_+$.

Near the inner edge only $A_-$ occurs, and the class weight behaves like $e^{-a/s^2}s^{-B}$ in the distance $s$ to the edge, which is increasing for small $s$. The segment of $A_-$ runs from the edge to the current point, so every input value on it is bounded by the weight at the current point. The same holds for $A_+$ near the outer edge, so the $\mathcal M_\alpha$ bound survives integration. The shift does not depend on $U$, so derivatives of the coefficients do not produce factors of $M$.

**Step 2: the identity.** The operator $\partial_U+ML$, with $L=v_r\cdot\partial_y$, acting on the integrand of (8.9) is the $u$-derivative. So $(\partial_U+ML)A_-=\int_{-\infty}^0\partial_uF\,du=F$ at $u=0$, $(\partial_U+ML)A_+=\int_0^\infty\partial_uF\,du=-F$ at $u=0$, and $Jg$ goes to zero. The derivative of $I_cg=(1-\chi_m)A_--\chi_mA_+$ is therefore $(1-\chi_m)F+\chi_mF-\chi_m'(A_-+A_+)=F-\chi_m'Jg$, and multiplying by $dU/dR$ turns $F$ back into $g$, which is (8.7).

**Step 3: the remainder is flat.** Haar measure is translation invariant, so $\langle Jg\rangle_Y=\int\langle g\rangle_YdR=0$ under the moment condition. The zero-mean part is handled with the directional inverse. For a zero-mean torus function $H$, the Diophantine bound (6.7) gives

$$
\|L^{-p}H\|_{C^m_y}\le C_{m,p}\|H\|_{C^{m+p+3}_y},\qquad p\ge1, \tag{8.10}
$$

and $p$ integrations by parts in $u$ give

$$
Jg=(-M^{-1})^p\int_{\mathbb R}\partial_U^pL^{-p}F^\circ(U+u,\,y+Muv_r)\,du.
$$

The derivative count in (8.10) comes from the Fourier multiplier $(2\pi iv_r\cdot k)^{-p}$. The Diophantine bound makes it at most $C(1+|k|)^p$, which costs $p$ derivatives, and three more derivatives make the remaining series $\sum_k(1+|k|)^{-3}$ converge in two dimensions. The integration by parts uses $\partial_u[G(U+u,y+Muv_r)]=(\partial_U+ML)G$: I write $F^\circ=L(L^{-1}F^\circ)$, trade $ML$ for $\partial_u-\partial_U$, drop the boundary term by compact support, and gain a factor $-M^{-1}$ each time.

Since $M^{-1}\le C\varepsilon^{\kappa_s}S_*^{\rho_g}$, each integration gains $\varepsilon^{\kappa_s}$. To reach flatness of order $q^N$ in a fixed physical derivative, the proof chooses $p$ with $h(\alpha+p\kappa_s)$ larger than $N$ plus the fixed derivative loss. No bound uniform in $p$ is claimed. If $f$ does not depend on $Y$, then $J(R^ef)=\int R^ef\,dR=0$ and $\mathcal A_ef$ vanishes identically.

:::

![Left: a radial source on a shell, its primitive, and the compact primitive, for a source with zero integral and one with nonzero integral. The second leaves a remainder where the cutoff changes. Right: the full integral of a zero-mean oscillating source against the shift speed, for four frequencies, on log axes, falling faster than any power.](assets/ch25-compact-primitive.png "Lemma 8.2. (a) For a $Y$-independent source on the shell $[1,2]$: the primitive $Ig$ and $I_cg$, for a source of zero integral (then $I_cg=Ig$ is supported in the shell) and for a source with mass (then the remainder $(\partial_R\chi_m)Jg$, shaded, is left). (b) $\max_y|Jg|$ for $g=a(R)\cos(2\pi k\cdot y)$ against the shift speed $M$, for $k=(1,0),(1,2),(2,5),(5,12)$, with $|v_r\cdot k|=1,\ 0.172,\ 0.071,\ 0.029$ and the guides $M^{-2}$, $M^{-6}$. Near-resonant frequencies need larger $M$ before the decay sets in.")

In [Figure 25.1](#/chapter/mean-corrections/figure-ch25-compact-primitive)(b) the frequencies close to resonance with $v_r$, the Pell convergents of [Figure 23.3](#/chapter/the-auxiliary-torus/figure-ch23-diophantine), need a larger $M$ before the decay starts, and (8.10) pays for them with extra torus derivatives. The figure shows only the dependence on $M$: at $\ell=40$ the coefficient is $M_{12}=0.0139$, well below one, and the flatness in (8.8) is a statement about $\varepsilon^{p\kappa_s}$ as $\ell\to\infty$.

## Pressure reconstruction and divergence-free velocity corrections

::: plain
The radial momentum row determines the pressure. The part that a compact primitive cannot absorb, the {{c25.pdefect}}, waits on a fixed bump as one number per height and time for the five-row correction. The axial velocity is corrected through a stream function, so the new field is exactly divergence-free.
:::

The pressure source $g_r$ need not have zero radial integral. Choose a fixed bump $\hat\rho$ supported in the reserved mean patch $I_m$ with $\int\hat\rho=1$, and put $\rho=Q^{1/2}q^{-1/2}\hat\rho(r/\sqrt q)$, so $\int\rho\,dR=1$. The bump is fixed once and for all and does not depend on the velocity corrections, which is what makes the defect bookkeeping linear later.

### Proposition 8.3

(i) Define the radial defect and the pressure

$$
\mathcal P=\int\langle g_r\rangle_Y\,dR,\qquad p_m=\mathcal T_0(g_r-\rho\mathcal P). \tag{8.12}
$$

The source $g_r-\rho\mathcal P$ has zero integral, so by Lemma 8.2

$$
D_rp_m-g_r=-\rho\mathcal P-\mathcal A_0(g_r-\rho\mathcal P),\qquad\partial_R\langle p_m\rangle_Y=\langle g_r\rangle_Y-\rho\mathcal P, \tag{8.13}
$$

with a flat, zero-mean remainder. The only obstruction left is $\rho\mathcal P$, a fixed bump times a scalar.

Since $\int\langle g_r-\rho\mathcal P\rangle_YdR=\mathcal P-\mathcal P\int\rho\,dR=0$, the first identity in (8.13) is (8.7) with $e=0$, and the second is its torus average, where the remainder drops out. Integrating $\partial_Rp_m=g_r$ across the shell, $\mathcal P$ is the pressure jump from the inner to the outer edge that the radial balance asks for. A pressure supported in the shell has zero jump, so the proof parks the jump on $\rho$.

(ii) For a desired axial increment $\gamma_d$ with $\int R\langle\gamma_d\rangle_YdR=0$, take the azimuthal stream function $\Psi_*=\mathcal T_1\gamma_d$ and

$$
\Delta\beta=-\varepsilon\partial_Z\Psi_*,\qquad\Delta\gamma=(D_r+1/R)\Psi_*=\gamma_d-\mathcal A_1\gamma_d. \tag{8.14}
$$

The pair $(\Delta\beta,\Delta\gamma)$ is exactly divergence-free, because $(\partial_r+r^{-1})(-\partial_z\Psi)+\partial_z(\partial_r+r^{-1})\Psi=0$ and the two derivatives commute after evaluation at the phase map. The radial part gains a factor $Q^{1/2-D}=\varepsilon$.

The condition $\int R\langle\gamma_d\rangle_Y=0$ is the axial-flux constraint $M_z=0$ for the increment, and it is exactly what Lemma 8.2 needs to keep $\Psi$ inside the shell. When $\gamma_d$ does not depend on $Y$, the remainder $\mathcal A_1\gamma_d$ vanishes and $\Delta\gamma=\gamma_d$ exactly.

In Lean, [[NavierStokes.PressureStream.meanPressure]] is (8.12) in physical variables, [[NavierStokes.PressureStream.torusAverage_physicalCompact_of_mass_zero]] is the statement that zero mass removes the compactification term from the average, and [[NavierStokes.PressureStream.stream_divergence_zero]] is the divergence identity of (ii) at every point off the axis.

## Three compatibility defects in the integrated equations

::: plain
Up to a factor $\varepsilon$, the weighted integrals of the two tangential rows are axial derivatives of three scalar functions of height and time: the pressure defect and the two flux defects {{c25.jtheta}} and {{c25.jz}}. A stress supported in the shell can move angular and axial momentum around in radius but cannot change their totals over a slice, so these three {{c25.defects}} have to be fixed by changing the velocity itself.
:::

The tangential residuals can be written as radial divergences of compactly supported stresses only if their weighted integrals vanish. Define, besides $\mathcal P$,

$$
\mathcal J_\theta=\int R^2\langle Gv+V\gamma+\gamma v+W_{z\theta}\rangle_YdR,\qquad\mathcal J_z=\int R\langle2G\gamma+\gamma^2+W_{zz}\rangle_YdR-\frac12\int R^2\langle g_r\rangle_YdR, \tag{8.15}
$$

and $c_\rho=\frac12\int R^2\rho\,dR$.

$\mathcal J_\theta$ is the $z$-flux of the azimuthal row from (8.3), weighted by $R^2$. $\mathcal J_z$ is the axial flux of axial momentum weighted by $R$, and its second term is what the pressure contributes, from the moment of $p_m$ computed in the proof below. Because $\rho$ is scaled with the moving $q=q(z,t)$, $c_\rho$ may depend on $(Z,T)$, which is why the product $c_\rho\mathcal P$ stays inside the $Z$-derivative in (8.16).

### Proposition 8.4

If the constraints (8.2) hold and $p_m$ is built by (8.12), then

$$
\int R^2\langle E_\theta\rangle_YdR=\varepsilon\partial_Z\mathcal J_\theta,\qquad\int R\langle E_z\rangle_YdR=\varepsilon\partial_Z(\mathcal J_z+c_\rho\mathcal P). \tag{8.16}
$$

Weighted radial divergences integrate to zero, the time terms and the axial viscosity are derivatives of the vanishing moments $M_\theta$ and $M_z$, and the radial viscosity vanishes after two integrations by parts. What survives is the axial derivative of the axial fluxes, with the pressure moment in the $z$ row. The factor $\varepsilon$ in front is the chart's $D_z=\varepsilon\partial_Z$ acting on the surviving axial fluxes. Corollary 8.5 keeps this factor $\varepsilon\partial_Z$ in front of the bump terms it leaves behind.

In Lean the three defects are [[NavierStokes.CorrectionState.pressureDefect]], [[NavierStokes.CorrectionState.thetaDefect]] and [[NavierStokes.CorrectionState.axialDefect]]. The moment identity for the azimuthal row is [[NavierStokes.GaugeMomentBalances.state_angular_moment]], and its axial counterpart is [[NavierStokes.GaugeMomentBalances.reconstructed_state_axial_moment]].

::: details Proof of Proposition 8.4

Averaging in $Y$ turns $D_r$ into $\partial_R$ and $\partial_{t,*}$ into $-\varepsilon\partial_T$, so the time terms and the axial viscosity are derivatives of $M_\theta$ and $M_z$. The radial viscous terms vanish after two integrations by parts:

$$
\int R^2\big(v_{RR}+R^{-1}v_R-R^{-2}v\big)dR=(2-1-1)\int v\,dR=0,\qquad\int R\big(\gamma_{RR}+R^{-1}\gamma_R\big)dR=-\int\gamma_R+\int\gamma_R=0.
$$

The three coefficients in the first identity come from three separate integrals: $\int R^2v_{RR}=-\int2Rv_R=2\int v$ after two integrations by parts, $\int Rv_R=-\int v$ after one, and $-\int v$ directly. In the second, $\int R\gamma_{RR}=-\int\gamma_R$ after one integration by parts, which cancels the other term. All boundary terms vanish because the corrections are supported in the shell.

In the $z$ row the pressure also survives, and its moment is fixed by (8.13): $\int R\langle p_m\rangle_Y=-\frac12\int R^2\langle g_r\rangle_Y+c_\rho\mathcal P$. This is one integration by parts, $\int R\langle p_m\rangle_Y\,dR=-\frac12\int R^2\partial_R\langle p_m\rangle_Y\,dR$, and substituting $\partial_R\langle p_m\rangle_Y=\langle g_r\rangle_Y-\rho\mathcal P$ from (8.13) gives $-\frac12\int R^2\langle g_r\rangle_Y+\frac12\mathcal P\int R^2\rho$, whose last term is $c_\rho\mathcal P$.

:::

### Corollary 8.5: covariance targets

Subtract fixed interior bumps $\sigma_\theta$, $\sigma_z$ with $\int R^2\sigma_\theta=\int R\sigma_z=1$ times the right sides of (8.16). The resulting sources have zero weighted integrals and do not depend on $Y$, so Lemma 8.2 inverts them exactly:

$$
H_\theta=-\mathcal T_2\big(\langle E_\theta\rangle_Y-\sigma_\theta\varepsilon\partial_Z\mathcal J_\theta\big),\qquad H_z=-\mathcal T_1\big(\langle E_z\rangle_Y-\sigma_z\varepsilon\partial_Z(\mathcal J_z+c_\rho\mathcal P)\big). \tag{8.18}
$$

These are the targets for the next covariance increment of the waves. They enter (8.3) through $W_{r\theta}$ and $W_{rz}$. The defects $\mathcal P$, $\mathcal J_\theta$, $\mathcal J_z$ remain, each multiplying a fixed bump. The primitives act at fixed $(Z,T)$, so $H_\theta$ and $H_z$ do not spread in the axial direction.

## Inverting the auxiliary-time derivative on zero-mean functions

::: plain
The parts of the averaged residual with zero torus mean oscillate in fast time, and the proof removes them by integrating in fast time. This is the counterpart of the radial inverse: the radial inverse needs a zero integral in $R$, the time inverse a zero average on the torus, and together they cover the whole mean residual.
:::

The auxiliary-mean parts are handled by Corollary 8.5. The zero-mean parts $E^\circ_\theta$, $E^\circ_z$ are removed by inverting the fast time derivative $c_{i_0}N_{i_0}$ of (6.6). In the chart the normalized time derivative splits as $\partial_{t,*}=-\varepsilon\partial_T+c_{i_0}N_{i_0}$, and only the fast part is inverted here.

### Lemma 8.6

For $N=v_t\cdot\partial_y$ on $\mathbb T^2$ and $F$ of zero mean,

$$
N^{-1}F=\sum_{k\ne0}\frac{\hat F(k)}{2\pi i\,v_t\cdot k}e^{2\pi ik\cdot y},\qquad\|N^{-1}F\|_{C^m}\le C_m\|F\|_{C^{m+4}}, \tag{8.19}
$$

by (6.7) for $v_t$ and the summability of $(1+|k|)^{-3}$ in two dimensions. The chart updates are

$$
\Delta v=-c_{i_0}^{-1}N_{i_0}^{-1}E^\circ_\theta,\qquad\gamma_d=-c_{i_0}^{-1}N_{i_0}^{-1}E^\circ_z,\qquad c_{i_0}^{-1}\le CS_*, \tag{8.20}
$$

with $\gamma_d$ realized through (8.14). Both have zero $Y$ mean, so they preserve (8.2). The physical definition $-N_{\rm abs}^{-1}E^\circ_{\rm phys}$ is chart independent because $N_{\rm abs}P_i=T_g^{\,i}P_iN_i$ for the pullback $P_i$ (8.23). The inverse loses no power of $\varepsilon$, only a factor $S_*$ and four torus derivatives. The slow term $-\varepsilon\partial_T$ applied to the update gains $\varepsilon$ and stays in the residual.

The sign in (8.20) is chosen so that $c_{i_0}N_{i_0}\Delta v=-E^\circ_\theta$, which cancels the fast part of the azimuthal residual. The axial increment is realized through the stream function, so its small cutoff remainder $-\mathcal A_1\gamma_d$ is flat by (8.8) and is carried into the next recomputation. In Lean the chart independence (8.23) is [[NavierStokes.TemporalMeanUpdate.absoluteInverse_coverMap]], the update solves its equation by [[NavierStokes.TemporalMeanUpdate.temporalInverse_solves]], and the inverse is built on [[NavierStokes.SmoothFourierData.inverse_solves_smooth_periodic]].

## Five-dimensional correction of the moment constraints

::: plain
On a reserved {{c25.patch}} where the background is an exact power law, the proof adds a combination of five fixed bumps, three in the azimuthal velocity and two in the axial velocity. The power law makes every condition a moment of a bump against a power of the radius.
:::

Three scalars $\mathcal P$, $\mathcal J_\theta$, $\mathcal J_z$ remain, and the correction must also keep the two constraints (8.2). That is five linear conditions per $(Z,T)$. On the reserved patch $x=r/\sqrt q\in I_m$ the base is a pure power law,

$$
G_q=0,\qquad V_q=a(\eta)\,x^{-1-2\lambda},\qquad a(\eta)=2^{1/2+\lambda}c_{\rm patch}(1+\eta^2)^{-1},\quad|a(\eta)|\ge a_0>0, \tag{8.24}
$$

with $\lambda>0$ fixed.

The patch is reserved in the construction of the background exactly so that nothing else lives there: the other tangential coefficients of the base are supported elsewhere, so on $I_m$ the base is this one power law. The lower bound on $|a(\eta)|$ matters because $a$ multiplies every row that involves $V$. If it could vanish, the rows answering $\mathcal P$, $\mathcal J_\theta$ and $\mathcal J_z$ would lose their coefficient.

### Lemma 8.7: five rows

::: plain
Moments of bumps on separated intervals against distinct powers form an invertible matrix, much as a Vandermonde matrix with distinct nodes is invertible, so any targets can be met. The two moment constraints are two of the five rows, so the correction that removes the defects leaves the angular momentum and axial flux at zero.
:::

There are three azimuthal and two axial bump profiles on the patch such that, for any targets, a unique linear combination $(\Delta v,\gamma_d)$ satisfies

$$
\int R^2\Delta v=0,\quad\int R\gamma_d=0,\quad\int\frac{2V}R\Delta v=-\mathcal P,\quad\int R^2(G\Delta v+V\gamma_d)=-\mathcal J_\theta,\quad\int(2RG\gamma_d-RV\Delta v)=-\mathcal J_z. \tag{8.25}
$$

Each row is the linear change of one quantity. The first two are the constraints $M_\theta$ and $M_z$ for the increment. The third is the change of $\mathcal P$ caused by $\Delta v$ through the centrifugal term $2Vv/R$ of $g_r$. The fourth is the change of $\mathcal J_\theta$ through its terms $Gv+V\gamma$. The fifth is the change of $\mathcal J_z$: its first part comes from $2G\gamma$, and $-RV\Delta v$ comes from $-\frac12\int R^2\cdot(2V/R)\Delta v$, the pressure part of $\mathcal J_z$. Setting each change to minus the current defect cancels the defect to first order.

In Lean the rows are [[NavierStokes.FiveRowRank.FiveRows]], and their invertibility is [[NavierStokes.PowerMomentMatrix.bumpMomentMatrix_det_ne_zero]]: for nonnegative nonzero bumps on separated intervals in $(0,\infty)$ and any distinct real exponents, the moment matrix $\big(\int t^{a_i}\beta_j\big)$ is nonsingular.

::: details The paper's Vandermonde solution

With $G=0$ the rows split. The first, third and fifth involve only $\Delta v$, with powers $x^2$, $x^{-2-2\lambda}$, $x^{-2\lambda}$. The second and fourth involve only $\gamma_d$, with powers $x^1$, $x^{1-2\lambda}$. The paper takes dilated copies $\eta_j(x)=a_j^{-1}\eta_0(x/a_j)$, $a_j=e^{jd}$, of one bump. Their moments are $\int x^p\eta_j=\mu_pe^{jdp}$, so after dividing row $p$ by $\mu_p$ each block is a Vandermonde matrix in the distinct numbers $e^{dp}$:

$$
A_\theta=\begin{pmatrix}\mu_2&\mu_2e^{2d}&\mu_2e^{4d}\\2a\mu_{-2-2\lambda}&2a\mu_{-2-2\lambda}e^{-d(2+2\lambda)}&2a\mu_{-2-2\lambda}e^{-2d(2+2\lambda)}\\-a\mu_{-2\lambda}&-a\mu_{-2\lambda}e^{-2d\lambda}&-a\mu_{-2\lambda}e^{-4d\lambda}\end{pmatrix},\qquad A_z=\begin{pmatrix}\mu_1&\mu_1e^d\\a\mu_{1-2\lambda}&a\mu_{1-2\lambda}e^{d(1-2\lambda)}\end{pmatrix},
$$

and $(u_0,u_1,u_2)=A_\theta^{-1}(0,-\mathcal P_q,-\mathcal J_{z,q})$, $(s_0,s_1)=A_z^{-1}(0,-\mathcal J_{\theta,q})$. The increments are independent of $Y$, so the axial realization has $\Delta\gamma=\gamma_d$ exactly.

The moment formula is a change of variables: with $x=a_jt$, $\int x^pa_j^{-1}\eta_0(x/a_j)\,dx=a_j^p\int t^p\eta_0(t)\,dt=e^{jdp}\mu_p$. Row $p$ of a block is then $\mu_p(1,e^{dp},e^{2dp})$, the Vandermonde row at the node $e^{dp}$ scaled by $\mu_p>0$, and distinct powers give distinct nodes. The factors $2a$ and $-a$ are nonzero by the lower bound on $|a(\eta)|$, so they do not affect invertibility. The paper also remarks that the inverse may deteriorate as $\lambda\to0$, where the two axial powers $1$ and $1-2\lambda$ merge. No uniformity in that limit is needed because $\lambda$ is fixed.

:::

::: details The Lean declarations

Lean states the rows as a proposition:

```lean
-- from NavierStokes.Mean
def FiveRows (V G : ℝ → ℝ) (d : Debt) (dv ga : ℝ → ℝ) : Prop :=
  (∫ R, R ^ (2 : ℕ) * dv R) = 0 ∧
  (∫ R, R * ga R) = 0 ∧
  (∫ R, (2 * V R / R) * dv R) = -(d 0) ∧
  (∫ R, R ^ (2 : ℕ) * (G R * dv R + V R * ga R)) = -(d 1) ∧
  (∫ R, 2 * R * G R * ga R - R * V R * dv R) = -(d 2)
```

The five conjuncts are the five rows of (8.25) in the same order, with the debt vector `d` holding $(\mathcal P,\mathcal J_\theta,\mathcal J_z)$. [[NavierStokes.FiveRowRank.five_rows]] proves that its explicit increments satisfy the rows for the unaltered power-law background with $G=0$. Lean does not use dilated copies, because the determinant lemma covers any family of separated bumps and any distinct exponents at once. [[NavierStokes.LocalizedMomentRepair.matrix_det_ne_zero]] applies it to the constructed profiles.

:::

![Left: three bumps on the patch and the power law background. Middle: the azimuthal and axial increments that answer three unit targets. Right: the five row values for a random target, matching the requested values.](assets/ch25-moment-rows.png "Lemma 8.7 with $\lambda=0.3$, $a=1$, $d=0.35$. (a) The bumps $\eta_0,\eta_1,\eta_2$, each scaled to height one, and $V=x^{-1-2\lambda}$. (b) The response $\Delta v$ to $\mathcal P=1$ and to $\mathcal J_z=1$, and $\gamma_d$ to $\mathcal J_\theta=1$. With $G=0$ the other responses are zero. (c) The five rows of (8.25) for a random target, labelled by the constraint or defect each row controls: the two constraints are zero and the three defect rows equal minus the targets.")

In [Figure 25.2](#/chapter/mean-corrections/figure-ch25-moment-rows)(b) the responses are large, up to $64$ in size for a unit target, and change sign from bump to bump. That is the price of forcing a zero angular momentum or axial flux while producing a unit change in a defect row: the bumps must nearly cancel each other in one moment and add up in another.

### Lemma 8.8: what remains

::: plain
Solving the rows exactly leaves new defects that are products of corrections, smaller than the old ones by nearly a factor $\varepsilon^{0.9}$, as in a Newton-type step. Repeating the step drives the defects down.
:::

Apply Lemma 8.7 with the current defects as targets. The last three rows cancel the old defects and the terms linear in the base. Recomputing from the updated field leaves only products of the increments:

$$
\mathcal P_{\rm new}=\int\langle\mathcal R_g\rangle_Y,\qquad(\mathcal J_\theta)_{\rm new}=\int R^2\langle\gamma\Delta v+v\Delta\gamma+\Delta\gamma\Delta v\rangle_Y,\qquad(\mathcal J_z)_{\rm new}=\int R\langle2\gamma\Delta\gamma+(\Delta\gamma)^2\rangle_Y-\frac12\int R^2\langle\mathcal R_g\rangle_Y, \tag{8.27}
$$

where $\mathcal R_g=g_{r,\rm new}-g_r-(2V/R)\Delta v$ is listed in (8.26). If $v,\gamma\in\mathcal M_{0.9}$, $\beta\in\mathcal M_{1.9}$ and the targets are in $\mathcal S_\alpha$ with $\alpha\ge0.9$, then $\mathcal R_g\in\mathcal M_{\alpha+0.9-2\kappa_s}$ and the new defects are in $\mathcal S_{\alpha+0.9-2\kappa_s}$.

The expansion at the new field gives (8.27): $(\gamma+\Delta\gamma)(v+\Delta v)-\gamma v=\gamma\Delta v+v\Delta\gamma+\Delta\gamma\Delta v$, the terms $G\Delta v+V\Delta\gamma$ linear in the base were cancelled by the fourth row, and the wave stress $W$ is unchanged by a mean update. The same expansion of $(\gamma+\Delta\gamma)^2-\gamma^2$ gives the axial formula. The gain is the smallest exponent among these products: an increment of size $\varepsilon^\alpha$ times a current correction of size $\varepsilon^{0.9}$. In Lean, [[NavierStokes.LocalRankDefect.defects_after_solved_rows_on]] writes the updated defects as old defects plus linear rows plus remainders, and concludes that when the rows cancel the old defects only the remainders are left.

::: details Where the exponent comes from

The paper's table of the terms in $\mathcal R_g$ gives these classes: $-\partial_{t,*}\Delta\beta\in\mathcal M_{\alpha+2}$ (the increment is $Y$-independent, so only the slow time derivative acts and gains $\varepsilon$), $(D_r+1/R)(2b\Delta\beta)\in\mathcal M_{\alpha+2-\kappa_s}$, $D_z(b\Delta\gamma+G\Delta\beta)\in\mathcal M_{\alpha+2}$, $2v\Delta v/R\in\mathcal M_{\alpha+0.9}$, $(\Delta v)^2/R\in\mathcal M_{2\alpha}$, and $\varepsilon(\Delta_0-R^{-2})\Delta\beta\in\mathcal M_{\alpha+2-2\kappa_s}$. Since $\alpha\ge0.9$, each exponent is at least $\alpha+0.9-2\kappa_s$, for example $2\alpha\ge\alpha+0.9$. The smallest gain comes from $2v\Delta v/R\in\mathcal M_{\alpha+0.9}$, and the $2\kappa_s$ is a common lower bound that also covers the two $D_r$ in the viscous term. The exponent $0.9$ is the assumed size of the current correction $v$, and $\Delta\beta$ sits one power higher than $\Delta v$ because of the $\varepsilon$ in (8.14).

:::

## Recomputation and compatibility between charts

After each change of velocity the sources are recomputed in a fixed order:

1. Form $W_{ab}=\langle w_aw_b\rangle_\theta$ from the full wave velocities, and $g_r$ from the third row of (8.3).
2. Set $\mathcal P=\int\langle g_r\rangle_Y$ and $p_m=\mathcal T_0(g_r-\rho\mathcal P)$.
3. With this pressure, form $E_\theta$, $E_z$ from the first two rows of (8.3).
4. Form $\mathcal J_\theta$, $\mathcal J_z$ from (8.15).

The order matters because a cutoff remainder of zero $Y$ mean can acquire a nonzero mean when multiplied by another term, so it must enter the products at the next step. The axial increment $\Delta\gamma$ includes its remainder $-\mathcal A_1\gamma_d$ before step 1. Charts agree on overlaps: the radial integrals keep $(z,t)$ fixed, so no new band appears, and the Fourier inverse transforms by (8.23). The cycle that alternates these mean updates with the wave updates is in [Closing the iteration](#/chapter/closing-the-iteration).

For example $\cos(2\pi k\cdot y)$ has zero torus mean, but its product with another factor $\cos(2\pi k\cdot y)$ has mean $\frac12$. So a remainder that is harmless in a linear term can create a torus mean in a quadratic flux such as $\gamma v$, and that mean then shows up in $\mathcal J_\theta$.

## Worked example: repeated moment corrections

For [Figure 25.2](#/chapter/mean-corrections/figure-ch25-moment-rows) I took $\lambda=0.3$, $a=1$, $d=0.35$, and $\eta_0$ a smooth bump on $[1.1,1.3]$. The condition numbers are $50.7$ for $A_\theta$ and $20.2$ for $A_z$, and for the random target $(\mathcal P,\mathcal J_\theta,\mathcal J_z)=(2.0409,-2.5557,0.4181)$ the five rows hold to $1.1\times10^{-14}$.

::: details The Vandermonde nodes of this example

The azimuthal powers are $2$, $-2.6$, $-0.6$, so the Vandermonde nodes are

$$
e^{0.7}=2.014,\qquad e^{-0.91}=0.4025,\qquad e^{-0.21}=0.8106,
$$

with determinant $(0.4025-2.014)(0.8106-2.014)(0.8106-0.4025)=0.791$. The axial block has powers $1$ and $0.4$, so its nodes are $e^{0.35}=1.419$ and $e^{0.14}=1.150$, and its Vandermonde determinant is $1.150-1.419=-0.269$. The nodes of the azimuthal block are well separated, which is why the condition numbers are moderate. A smaller $d$ would push all nodes toward $1$ and make both blocks nearly singular. The unscaled matrices contain the small moments $\mu_p$ of the narrow bump, about $10^{-3}$, and this is where the large responses in panel (b) come from.

:::

To see Lemma 8.8 at work I ran a toy version of the cycle ([Figure 25.3](#/chapter/mean-corrections/figure-ch25-correction-cycle)). I froze the slow variables at one $(Z,T)$, set $b=\beta=G=0$, and kept a fixed wave covariance $W$ of size $\delta=2\times10^{-4}$. Then $g_r=(2Vv+v^2+W_{\theta\theta})/R$ and the defects follow from (8.12) and (8.15). Each step applies Lemma 8.7 to the current defects and recomputes in the order of the previous section. At every step the recomputed defects agree with the product formulas (8.27), and $M_\theta$, $M_z$ stay at about $10^{-19}$.

Over six steps the largest defect falls from $2.6\times10^{-4}$ to $4.9\times10^{-9}$, by a factor between about $5$ and $9$ per step, as the product structure of (8.27) predicts. The fall is not monotone in each component: $\mathcal J_z$ rises from $1.4\times10^{-5}$ to $2.9\times10^{-5}$ at step 1, and (8.27) permits this, since it bounds the new defects by products and not by the old defect of the same row. The linear map has a gain of order $60$, the size of the responses in [Figure 25.2](#/chapter/mean-corrections/figure-ch25-moment-rows)(b), so a defect of size $D$ produces increments of size about $60D$. The loop contracts when their products with the current correction or with themselves are smaller than $D$. With $\delta=2\times10^{-3}$ the largest defect grows from $2.6\times10^{-3}$ to $1.7\times10^{5}$ in six steps, so already a factor ten in the wave stress is enough to lose the contraction for this gain. In the proof the gain is fixed while the defects carry powers of $\varepsilon$ that eventually win.

![Left: the azimuthal and axial mean corrections on the patch after several steps. Right: the three defects on a log scale falling step by step, and the two preserved moments at round off.](assets/ch25-correction-cycle.png "Toy model of repeated moment corrections: slow variables frozen, $b=\beta=G=0$, fixed $W$ ($\delta=2\times10^{-4}$). Left: $v$, $\gamma$ and the fixed $10\,W_{\theta\theta}$ on the patch. Right: $|\mathcal P|$, $|\mathcal J_\theta|$, $|\mathcal J_z|$ per step, and the constraints $M_\theta$, $M_z$ at round off. Constraints that are exactly zero are drawn at $10^{-21}$.")

In [Figure 25.3](#/chapter/mean-corrections/figure-ch25-correction-cycle) the accumulated corrections sit on the three bumps and nowhere else.

![Animation of the toy correction cycle.](assets/ch25-correction-cycle.gif "Animation of Figure 25.3. Each step adds the bump combination of Lemma 8.7. The defects drop by the size of the step while the two moments stay zero.")

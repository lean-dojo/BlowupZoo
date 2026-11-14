"""Read the ball modes of the closure and solver code on besselBasis 32 (float64 switch).

The evaluators of Closure/ and Spectral/ (`Closure/closure_fields.BallBasis`,
`Spectral/ball_modes.BallModes`) follow the frame of the source code, in which the polar and
azimuthal components of every ball mode carry the factor sin(theta) P_l'(cos theta) =
-d/dtheta P_l(cos theta); Lean's besselBasis has +d/dtheta P_l(cos theta). `use()` switches both
evaluators to besselBasis by negating those two components: in closure_fields through the angular tables of the polar
and azimuthal factors (the tables "00" and "01"; the radial factors use "10" and "11"), which
covers `modes`, `combine` and the mode matrices of Closure/ball-capture.py; in ball_modes by
negating the second and third components of `psi`. The compensation matrix is read as stored.
"""

_DONE = {"closure": False, "spectral": False}


def use(spectral=False):
    import closure_fields as cf
    if not _DONE["closure"]:
        tables = cf.BallBasis.angular_tables

        def lean_tables(self, th, lh=48):
            out = tables(self, th, lh)
            return {b: (-v if b in ("00", "01") else v) for b, v in out.items()}

        cf.BallBasis.angular_tables = lean_tables
        _DONE["closure"] = True
    if spectral and not _DONE["spectral"]:
        import ball_modes
        psi = ball_modes.BallModes.psi

        def lean_psi(self, *a, **k):
            c = psi(self, *a, **k)
            return [c[0], -c[1], -c[2]]

        ball_modes.BallModes.psi = lean_psi
        _DONE["spectral"] = True

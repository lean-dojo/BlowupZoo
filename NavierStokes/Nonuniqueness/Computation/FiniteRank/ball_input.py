"""Ball-mode inputs of the finite-rank solves: tangential sign and eigenvectors (float64).

Two frames: "code", the polar and azimuthal components of the ball modes as in the source code,
with the polar angular factor sin(theta) P_l'(cos theta) = -d/dtheta P_l(cos theta) (the default
of `Spectral/ball_modes.py` and `Closure/closure_fields.py`), and "lean", Lean's `besselBasis`,
which negates those two components of every mode; the compensation matrix keeps its stored
entries.

`use_frame(frame)` patches the two mode evaluators, and `use_eigen(source)` makes them read the
eigenpairs from `source`: a .mat file with the arrays of eig.mat, or a directory
in the word format of the ball tables (hex words, provenance.json with shapes and digests)
with the arrays eig_val_even, eig_vec_even, eig_val_odd, eig_vec_odd.
"""

import hashlib
import json
from pathlib import Path

import numpy as np
import scipy.io

FRAMES = ("code", "lean")
NAMES = {"even": ("eig_val_even", "eig_vec_even"), "odd": ("eig_val_odd", "eig_vec_odd")}


def _flip(comps):
    return [comps[0], -comps[1], -comps[2]]


def use_frame(frame):
    if frame not in FRAMES:
        raise ValueError(frame)
    if frame == "code":
        return
    import ball_modes
    import closure_fields
    if getattr(ball_modes.BallModes, "_frame", "code") == "lean":
        return
    psi = ball_modes.BallModes.psi
    combine = closure_fields.BallBasis.combine
    modes = closure_fields.BallBasis.modes
    ball_modes.BallModes.psi = lambda self, *a, **k: _flip(psi(self, *a, **k))
    closure_fields.BallBasis.combine = lambda self, *a, **k: _flip(combine(self, *a, **k))
    closure_fields.BallBasis.modes = lambda self, *a, **k: _flip(modes(self, *a, **k))
    ball_modes.BallModes._frame = "lean"
    closure_fields.BallBasis._frame = "lean"


def _decode(text, shape):
    if len(text) != 16 * int(np.prod(shape)):
        raise ValueError("word count does not match the shape")
    return np.frombuffer(bytes.fromhex(text), dtype=">u8").view(">f8").astype("<f8").reshape(shape)


def load_eigen(source):
    """{"even": (lambda, V), "odd": (lambda, V)} and a provenance record of the source."""
    p = Path(source)
    if p.is_file():
        E = scipy.io.loadmat(str(p))
        out = {g: (E[a][:, 0].astype(float), E[b].astype(float)) for g, (a, b) in NAMES.items()}
        return out, {"file": p.name, "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
    prov = json.loads((p / "provenance.json").read_text())
    arrays = {}
    for name, rec in prov["arrays"].items():
        text = (p / f"{name}.hex").read_text().strip()
        if hashlib.sha256(text.encode()).hexdigest() != rec["hexSHA256"]:
            raise ValueError(f"{p}/{name}.hex does not match its digest")
        arrays[name] = _decode(text, tuple(rec["shape"]))
    out = {g: (arrays[a].reshape(-1), arrays[b]) for g, (a, b) in NAMES.items()}
    rec = {"directory": p.name,
           "provenanceSHA256": hashlib.sha256((p / "provenance.json").read_bytes()).hexdigest(),
           "hexSHA256": {n: prov["arrays"][n]["hexSHA256"] for n in sorted(arrays)}}
    return out, rec


def use_eigen(source):
    """Read the eigenpairs of `ball_modes.BallModes` and `closure_fields.load_eig` from `source`."""
    eig, rec = load_eigen(source)
    import ball_modes
    import closure_fields
    init = ball_modes.BallModes.__init__

    def new_init(self, data_dir):
        init(self, data_dir)
        self.eigval = {g: v[0] for g, v in eig.items()}
        self.eigvec = {g: v[1] for g, v in eig.items()}

    ball_modes.BallModes.__init__ = new_init
    closure_fields.load_eig = lambda path: {g: (v[0].copy(), v[1].copy()) for g, v in eig.items()}
    return eig, rec

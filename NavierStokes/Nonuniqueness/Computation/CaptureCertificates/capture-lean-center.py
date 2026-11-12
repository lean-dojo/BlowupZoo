#!/usr/bin/env python3
"""Lean modules of the capture centers: per-mode tables, mass shards, mode checks, center rows
and block-check shards with their collectors. Usage: capture-lean-center.py SECTOR OUT REPO
"""
# Lean modules of the capture centers: tables, mass shards, mode checks, center rows and
import json, math, os, sys
from fractions import Fraction as Fr
sector, outd, repo = sys.argv[1:4]
k6d = outd
S = sector.capitalize(); s = sector
N, G, m = (1257, 96, 19) if s == 'even' else (1260, 95, 25)
odd = s == 'odd'
T = json.load(open(f'{outd}/{s}-tables.json')); C = json.load(open(f'{outd}/{s}-center.json'))
K = json.load(open(f'{k6d}/{s}-meta.json')); E4 = json.load(open(f'{k6d}/{s}-e4num.json'))
q, PM, K0, Td, R, ETA = C['q'], C['PM'], C['K0'], C['Td'], C['R'], C['eta']
cw = K['w']
pkg = f'NavierStokes.Nonuniqueness.Ball.CaptureCertificates.{S}'
moddir = os.path.join(repo, *pkg.split('.'))
datadir = os.path.join(repo, 'NavierStokes/Nonuniqueness/Ball/Data/CaptureCertificates')
DATA = '../../Data/CaptureCertificates'
os.makedirs(moddir, exist_ok=True); os.makedirs(datadir, exist_ok=True)
HDR = '''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

'''
def mod(name): return f'{pkg}.{name}'
def write(name, imports, doc, body, meta=(), noncomp=False, opens=''):
    txt = HDR + ''.join(f'public import {x}\n' for x in imports)
    txt += ''.join(f'public meta import {x}\n' for x in meta)
    sec = 'noncomputable section' if noncomp else 'section'
    txt += f'\n/-!\n{doc}\n-/\n\n@[expose] public {sec}\n\nnamespace NavierStokes.Nonuniqueness.Ball\n\n'
    txt += f'open CAS.Numerics{opens}\n\n' + body
    txt += '\nend NavierStokes.Nonuniqueness.Ball\n'
    for i, line in enumerate(txt.split('\n')):
        assert len(line) <= 100, (name, i, len(line), line[:80])
    open(os.path.join(moddir, f'{name}.lean'), 'w').write(txt)
ns = f'{s}Cap'
K6N = 1089 if s == 'even' else 1113
PK = K['P']
# ---------------------------------------------------------------- tables
p, r, dg, mlo, mhi = T['p'], T['r'], T['dg'], T['mlo'], T['mhi']
g = [int(x) for x in json.load(open(f'{k6d}/{s}-g.json'))['g']]
el, eh, EN = E4['el'], E4['eh'], E4['EN']
mvals = [r[a] * 2 ** (PM - p[a]) for a in range(N)]
def width(vals): return max(int(x).bit_length() for x in vals) + 2
W = dict(p=16, r=width(r), dg=width(dg), mlo=width(mlo), mhi=width(mhi), g=width(g), el=width(el),
         eh=width(eh))
MW = max(x.bit_length() for x in mvals) + 1
DW = max(x.bit_length() for x in dg) + 1
import capture_hex
TW = 8 * ((max(W.values()) + 7) // 8)
capture_hex.write_rows(f'{datadir}/{s}-tables.hex', [p, r, dg, mlo, mhi, g, el, eh])
names = dict(p='P', r='R', dg='Dg', mlo='Mlo', mhi='Mhi', g='G', el='El', eh='Eh')
descr = dict(p='the scaling exponents `p_a` (`σ_a = 2 ^ (q - p_a)`)' f'.\nHere `q = {q}` and `q - p_a` is an integer difference; equivalently, `σ_a = 2^{q} / 2^{{p_a}}`',
             r='the frame scale numerators `r_a` (`ρ̂_a = r_a / 2 ^ 62`)',
             dg='the diagonal mass shifts `dg_a ≈ 2 ^ 40 δ_Q σ_a² M_aa`',
             mlo='the lower squared-norm bounds (grid `2 ^ (-40)`)',
             mhi='the upper squared-norm bounds (grid `2 ^ (-40)`)',
             g=f'the K₆ weights `g_a ≤ 2 ^ {PK} K₆ σ_a² e_a`',
             el='the lower energy weights `el_a ≤ 2 ^ 40 σ_a² e_a`',
             eh='the energy weights `eh_a ≈ 2 ^ 40 σ_a² e_a`')
body = (f'/-- The rows `p`, `r`, `dg`, `M_lo`, `M_hi`, `g`, `el`, `eh` of the per-mode tables, in slots\n'
        f'of `{TW}` bits (`Data/CaptureCertificates/{s}-tables.hex`). -/\n'
        f'def {ns}Tab : Binary64WordTree 8 :=\n'
        f'  hex_rows% {TW} {N} (include_str "{DATA}/{s}-tables.hex")\n\n')
for row, (k, nm) in enumerate(names.items()):
    body += (f'/-- Entry `a` of {descr[k]}. -/\n'
             f'def {ns}{nm} (a : ℕ) : ℕ := Nat.sub (slot {TW} a ({ns}Tab.getNat {row})) (slotBias {TW})\n\n')
body += (f'/-- The multipliers `m_a = r_a 2 ^ ({PM} - p_a)` in slots of `{MW}` bits. -/\n'
         f'def {ns}MTab : ℕ := computed_nat% (packSlots {MW} {N} fun a ↦ {ns}R a * 2 ^ ({PM} - {ns}P a))\n\n'
         f'/-- The computed multiplier literal equals the packing of `{N}` values\n'
         f'`r_a * 2^({PM} - p_a)`, with `{MW}` bits between entries and subtraction in `ℕ`. -/\n'
         f'theorem {ns}MTab_eq :\n    {ns}MTab = packSlots {MW} {N} (fun a ↦ {ns}R a * 2 ^ ({PM} - {ns}P a)) := by\n'
         f'  cega [fast]\n\n'
         f'/-- The diagonal mass shifts in slots of `{DW}` bits. -/\n'
         f'def {ns}DgTab : ℕ := computed_nat% (packSlots {DW} {N} {ns}Dg)\n\n'
         f'/-- The computed diagonal-shift literal equals the packing of the `{N}` numerators\n'
         f'`{ns}Dg a`, with `{DW}` bits between consecutive entries. -/\n'
         f'theorem {ns}DgTab_eq : {ns}DgTab = packSlots {DW} {N} {ns}Dg := by\n  cega [fast]\n')
write('Tables', ['CAS.Numerics.CompactRows', 'CAS.Numerics.ComputedLiteral',
                 'CAS.Numerics.PackedSlots', 'CAS.Numerics.Binary64',
                 'CAS.Numerics.Tactic'],
      f'# Per-mode tables of the {s} capture certificates\n\n'
      f'For every {s} mode `a`: the scaling exponent `p_a` of `σ_a = 2 ^ ({q} - p_a)`, the frame scale\n'
      f'numerator `r_a` of `ρ̂_a = r_a / 2 ^ 62`, the multiplier `m_a = r_a 2 ^ ({PM} - p_a)`, the\n'
      f'diagonal mass shift `dg_a`, the squared-norm bounds, the K₆ weights and the energy\n'
      f'weights of the residual certificate, read from `Data/CaptureCertificates/{s}-tables.hex`.'
      f'\n\nIn the notation for `σ_a`, exponent differences are taken in `ℤ`: `σ_a = 2^{q} / 2^{{p_a}}` in `ℝ`.\n'
      f'The multiplier exponent `{PM} - p_a` uses natural subtraction; checked modes have `p_a ≤ {PM}`.',
      body, meta=['CAS.Numerics.PackedSlots'])
# ---------------------------------------------------------------- mass shards
kinds = T['kind']
cost = [1.2 if kinds[a] == 0 else 0.45 for a in range(N)]
start = 1 if odd else 0
shards, lo, acc = [], start, 0.0
for a in range(start, N):
    acc += cost[a]
    if acc >= 22 or a == N - 1:
        shards.append((lo, a + 1)); lo, acc = a + 1, 0.0
R_ = 'oddRadialMode' if odd else 'evenRadialMode'
write('MassDefs', [mod('Tables'), 'NavierStokes.Nonuniqueness.Ball.CaptureModeChecks',
                   'NavierStokes.Nonuniqueness.Ball.RadialModeData'],
      f'# The mass check of a {s} mode',
      f'/-- The mass check of mode `a` against its tabulated squared-norm bounds. -/\n'
      f'def {ns}MassOk (a : ℕ) : Bool :=\n'
      f'  massCheck ({R_} a).kind ({R_} a).degree ({R_} a).numerator\n    ({ns}Mlo a) ({ns}Mhi a)\n')
for k, (a0, a1) in enumerate(shards):
    write(f'Mass{k:02d}', [mod('MassDefs'), 'CAS.Numerics.Tactic'],
          f'# Squared norms of the {s} modes `{a0}` to `{a1 - 1}`',
          f'/-- The {s} mass check holds at each global mode `{a0} + a`, with local index\n`a < {a1 - a0}`. It compares the squared-norm enclosure with the tabulated bounds on\nthe grid `2^(-40)`; the root numerator is rounded from 64 to 32 fractional bits. -/\ntheorem {ns}Mass_{k:02d} : ∀ a : Fin {a1 - a0}, {ns}MassOk ({a0} + a.val) = true := by\n'
          f'  cega [fast, batch := {a1 - a0}]\n', meta=[mod('MassDefs')])
PP = (f'a = 0 ∨ {ns}MassOk a = true' if odd else f'{ns}MassOk a = true')
lines = [f'theorem {ns}Mass_all : ∀ a < {N}, {PP} := by']
if odd:
    lines.append(f'  have hs : ∀ a < 1, {PP} := fun a ha ↦ Or.inl (by omega)')
    prev = 'hs'
else:
    prev = None
for k, (a0, a1) in enumerate(shards):
    if prev is None:
        lines.append(f'  have h{k} : ∀ a < {a1}, {PP} := forall_lt_of_forall_fin fun a ↦ by\n'
                     f'    simpa using {ns}Mass_{k:02d} a')
    elif odd:
        lines.append(f'  have h{k} : ∀ a < {a1}, {PP} :=\n'
                     f'    forall_lt_add_of_forall_fin {prev} fun a ↦ Or.inr ({ns}Mass_{k:02d} a)')
    else:
        lines.append(f'  have h{k} : ∀ a < {a1}, {PP} :=\n'
                     f'    forall_lt_add_of_forall_fin {prev} {ns}Mass_{k:02d}')
    prev = f'h{k}'
lines.append(f'  exact {prev}')
write('MassAll', [mod(f'Mass{k:02d}') for k in range(len(shards))] +
      ['CAS.Numerics.PackedLDL'],
      f'# Squared norms of all {s} modes\n\nThe mass checks of the shards `Mass*`, joined.',
      '/-- The mass checks of all modes. -/\n' + '\n'.join(lines) + '\n')
json.dump(dict(mass=shards, W=W, MW=MW, DW=DW), open(f'{outd}/{s}-emit.json', 'w'))
print(s, 'mass shards', len(shards), 'W', W, 'MW', MW, 'DW', DW)
# ---------------------------------------------------------------- per-mode checks
Dmax = max(dg)
RM = 'oddRadialMode' if odd else 'evenRadialMode'
MG = 'oddNodeMag' if odd else 'evenNodeMag'
AM = 'oddAmp' if odd else 'evenAmp'
mode_body = f'''/-- The lower energy numerator `((n - 1)² 200 + 2 ^ 138) M_lo` of mode `a`. -/
def {ns}Elo (a : ℕ) : ℕ :=
  ((({RM} a).numerator - 1) ^ 2 * 200 + 2 ^ 138) * {ns}Mlo a

/-- The upper energy numerator `((n + 1)² 200 + 2 ^ 138) M_hi` of mode `a`. -/
def {ns}Ehi (a : ℕ) : ℕ :=
  ((({RM} a).numerator + 1) ^ 2 * 200 + 2 ^ 138) * {ns}Mhi a

/-- The per-mode checks of mode `a`: the frame scale (`rhoCheck`{", not for `e_z`" if odd else ""}), the
multiplier and the slot fits of the packed tables, the diagonal mass shift within `{Td} / 2 ^ 40`,
the K₆ weight, and the lower and two-sided energy weights of the residual certificate, all
against `e_a ∈ [((α_lo / 32)² + η₂) M_lo, ((α_hi / 32)² + η₂) M_hi]` for the root interval
`[(n - 1) / 2 ^ 64, (n + 1) / 2 ^ 64]` and `σ_a² = 2 ^ (2 · {q}) / 2 ^ (2 p_a)`. -/
def {ns}ModeOk (a : ℕ) : Bool :=
  let p := {ns}P a
  let dg := {ns}Dg a
  let w2 := 2 ^ (2 * p)
  let eh := {ns}Eh a * 2 ^ 20
  {"(a == 0 || rhoCheck (" + RM + " a).kind (" + RM + " a).numerator (" + ns + "R a) 62 50)" if odd else "rhoCheck (" + RM + " a).kind (" + RM + " a).numerator (" + ns + "R a) 62 50"} &&
    Nat.ble p {PM} &&
    Nat.blt ({ns}R a * 2 ^ ({PM} - p)) (2 ^ {MW}) && Nat.blt dg (2 ^ {DW}) && Nat.ble dg {Dmax} &&
    Nat.ble {Td} dg && Nat.ble ((dg - {Td}) * 5000 * w2) (2 ^ (2 * {q}) * {ns}Mlo a) &&
    Nat.ble (2 ^ (2 * {q}) * {ns}Mhi a) ((dg + {Td}) * 5000 * w2) &&
    Nat.ble ({ns}G a * (2500 * 200) * 2 ^ 178 * w2) ({K6N} * 2 ^ (2 * {q} + {PK}) * {ns}Elo a) &&
    Nat.ble ({ns}El a * (1 * 200) * 2 ^ 178 * w2) (1 * 2 ^ (2 * {q} + 40) * {ns}Elo a) &&
    Nat.ble (2 ^ (2 * {q} + 60) * {ns}Ehi a) ((eh + {EN}) * 200 * 2 ^ 178 * w2) &&
    Nat.ble {EN} eh &&
    Nat.ble ((eh - {EN}) * (1 * 200) * 2 ^ 178 * w2) (1 * 2 ^ (2 * {q} + 60) * {ns}Elo a)

/-- All {N} {s} modes satisfy the packed multiplier, mass-shift, and energy-weight
checks in `{ns}ModeOk`. These are finite integer inequalities. The frame-scale check
uses 62 fractional bits and relative tolerance `2^(-50)`.{" Mode zero is exempt." if odd else ""} -/
theorem {ns}Modes : ∀ a : Fin {N}, {ns}ModeOk a = true := by
  cega [fast, batch := 128]

/-- The integer sum over all {N} {s} modes of `(r_a * 2^({PM} - p_a))^2`,
weighted by one, is at most
`{C["S0"]}`.
The exponent difference is natural subtraction. -/
theorem {ns}Sum0 :
    natSum {N} (fun a ↦ ({ns}R a * 2 ^ ({PM} - {ns}P a)) ^ 2) ≤
      {C["S0"]} := by
  cega [fast]

/-- The integer sum over all {N} {s} modes of `(r_a * 2^({PM} - p_a))^2`,
weighted by `{MG} a ^ 2`, is at most
`{C["S1"]}`.
The exponent difference is natural subtraction. -/
theorem {ns}Sum1 :
    natSum {N} (fun a ↦ ({ns}R a * 2 ^ ({PM} - {ns}P a)) ^ 2 * {MG} a ^ 2) ≤
      {C["S1"]} := by
  cega [fast]

/-- The integer sum over all {N} {s} modes of `(r_a * 2^({PM} - p_a))^2`,
weighted by `{AM} a ^ 2`, is at most
`{C["S2"]}`.
The exponent difference is natural subtraction. -/
theorem {ns}Sum2 :
    natSum {N} (fun a ↦ ({ns}R a * 2 ^ ({PM} - {ns}P a)) ^ 2 * {AM} a ^ 2) ≤
      {C["S2"]} := by
  cega [fast]
'''
write('Modes', [mod('Tables'), 'NavierStokes.Nonuniqueness.Ball.CaptureModeChecks',
                'NavierStokes.Nonuniqueness.Ball.RadialModeData',
                f'NavierStokes.Nonuniqueness.Ball.QMatrix.{S}NodeMag',
                f'NavierStokes.Nonuniqueness.Ball.QMatrix.{S}ModeBounds'],
      f'# Per-mode checks of the {s} capture certificates', mode_body,
      meta=[mod('Tables'), 'NavierStokes.Nonuniqueness.Ball.CaptureModeChecks',
            'NavierStokes.Nonuniqueness.Ball.RadialModeData',
            f'NavierStokes.Nonuniqueness.Ball.QMatrix.{S}NodeMag',
            f'NavierStokes.Nonuniqueness.Ball.QMatrix.{S}ModeBounds'])
# ---------------------------------------------------------------- center rows and block checks
LT = 'odd' if odd else 'even'
A_body = (f'/-- The rows of the center of `σ A_δ σ` on the grid `2 ^ (-40)`, in slots of `{cw}` bits,\n'
          f'computed during elaboration from the tile literals (`centerRowSlots`); the shards\n'
          f'`Center*` check every entry against the certified entries. -/\n'
          f'def {ns}A : Binary64WordTree {N} :=\n'
          f'  computed_rows% {cw} {N} (fun b ↦\n'
          f'    centerRowSlots {LT}LocTile {LT}LocPos {LT}LocSwap {LT}TileW {LT}TileS {LT}TileLit\n'
          f'      (fun g ↦ ({LT}Group g).start) (fun g ↦ ({LT}Group g).size) {G}\n'
          f'      (fun b ↦ if h : b < {N} then {LT}GroupOf ⟨b, h⟩ else 0) {MW} {ns}MTab {DW} {ns}DgTab\n'
          f'      {K0} {cw} b)\n\n'
          f'/-- The center `c_kl` of the scaled shifted compensation matrix. -/\n'
          f'noncomputable def {ns}Center (k l : Fin {N}) : ℝ :=\n'
          f'  (signedSlot {cw} k.val ({ns}A.getNat l.val) : ℝ) / 2 ^ 40\n\n'
          f'/-- The scaling `σ_k = 2 ^ ({q} - p_k)`. -/\n'
          f'noncomputable def {ns}Sigma (k : Fin {N}) : ℝ := (2 : ℝ) ^ {q} * ((2 : ℝ) ^ {ns}P k)⁻¹\n')
AI = [mod('Tables'), f'NavierStokes.Nonuniqueness.Ball.QMatrix.{S}Tiles',
      'NavierStokes.Nonuniqueness.Ball.QMatrix.Groups',
      'CAS.Numerics.CenterBlockChecks', 'CAS.Numerics.CompactRows',
      'PDE.Analysis.Matrix.CenterCertificates']
write('A', AI,
      f'# The center of the {s} capture certificates\n\nThe center rows `{ns}A`, computed from the\n'
      f'certified pairing entries during elaboration, the center `{ns}Center` and the scaling\n'
      f'`{ns}Sigma`.',
      A_body, noncomp=True, meta=AI[:4])
blk = (f'/-- The block check of the groups `(gA, gB)`: the center entries round\n'
       f'`m_a m_b E_ab / 2 ^ {K0}` plus the diagonal mass shift. -/\n'
       f'def {ns}Block (gA gB : ℕ) : Bool :=\n'
       f'  centerBlockCheck {LT}LocTile {LT}LocPos {LT}LocSwap {LT}TileW {LT}TileS {LT}TileLit\n'
       f'    (fun g ↦ ({LT}Group g).start) (fun g ↦ ({LT}Group g).size) {MW} {ns}MTab {cw} {ns}A.getNat\n'
       f'    {DW} {ns}DgTab (2 ^ {K0}) (2 ^ {K0 - 1}) (slotBias {cw} * 2 ^ {K0}) gA gB\n')
write('CenterDefs', [mod('A'), f'NavierStokes.Nonuniqueness.Ball.QMatrix.{S}Tiles',
                     'CAS.Numerics.CenterBlockChecks'],
      f'# The block checks of the {s} center', blk)
sizes = [0] * G
for a in range(N):
    sizes[T['grp'][a]] += 1
starts = [sum(sizes[:g_]) for g_ in range(G)]
cshards, g0, acc = [], 0, 0
TARGET = int(os.environ.get('CENTER_ENTRIES', 50000))
for g_ in range(G):
    if acc > 0 and acc + sizes[g_] * N > TARGET:
        cshards.append((g0, g_)); g0, acc = g_, 0
    acc += sizes[g_] * N
cshards.append((g0, G))
for k, (a0, a1) in enumerate(cshards):
    write(f'Center{k:02d}', [mod('CenterDefs'), 'CAS.Numerics.Tactic'],
          f'# The {s} center against the certified entries, row groups `{a0}` to `{a1 - 1}`',
          f'/-- For the {s} capture center, row groups `{a0} ≤ gA < {a1}` (mode indices\n'
          f'`{starts[a0]} ≤ a < {starts[a1] if a1 < G else N}`) are checked against all `{G}` column groups. With `c_ab` the signed\n'
          f'`{cw}`-bit center entry and `E_ab` the decoded `64`-bit tile entry, the integer bound is\n'
          f'`|m_a m_b E_ab + [a = b] dg_b * 2^{K0} - c_ab * 2^{K0}| ≤ 2^{K0 - 1}`,\n'
          f'where `m` and `dg` are read from `{ns}MTab` and `{ns}DgTab`.\n'
          f'The center matrix uses the entries `c_ab / 2^40`; `g` is relative to group `{a0}`. -/\n'
          f'theorem {ns}Center_{k:02d} : ∀ g : Fin {a1 - a0}, ∀ gB : Fin {G},\n'
          f'    {ns}Block ({a0} + g.val) gB = true := by\n  cega [fast, batch := {G}]\n',
          meta=[mod('CenterDefs')])
CP = f'∀ gB : Fin {G}, {ns}Block g gB = true'
lines = [f'theorem {ns}Center_all : ∀ g < {G}, {CP} := by']
prev = None
for k, (a0, a1) in enumerate(cshards):
    if prev is None:
        lines.append(f'  have h{k} : ∀ g < {a1}, {CP} := forall_lt_of_forall_fin fun g ↦ by\n'
                     f'    simpa using {ns}Center_{k:02d} g')
    else:
        lines.append(f'  have h{k} : ∀ g < {a1}, {CP} :=\n'
                     f'    forall_lt_add_of_forall_fin {prev} {ns}Center_{k:02d}')
    prev = f'h{k}'
lines.append(f'  exact {prev}')
write('CenterAll', [mod(f'Center{k:02d}') for k in range(len(cshards))] +
      ['CAS.Numerics.PackedLDL'],
      f'# The {s} center against all certified entries\n\nThe block checks of the shards `Center*`, joined.',
      '/-- The block checks of all pairs of groups. -/\n' + '\n'.join(lines) + '\n')
json.dump(dict(mass=shards, center=cshards, W=W, MW=MW, DW=DW, Dmax=Dmax, EN=EN, sizes=sizes,
               starts=starts), open(f'{outd}/{s}-emit.json', 'w'))
print(s, 'center shards', len(cshards))

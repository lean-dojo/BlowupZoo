/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0175
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1496` to `1503` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1496` to `1503`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node1496` to `node1503`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1496_first`, `_second` to `node1503_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `1496`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1496 : ℕ :=
  consChunk 288 0x80000000000000004730470580000000000000018bd5affc7ffffffffffffffe9f7a7a55 <|
  consChunk 288 0x80000000000000003a0279bb7fffffffffffffffb08fb8857fffffffffffffff9241e0d6 <|
  consChunk 288 0x7fffffffffffffffdeae8e6f80000000000000001f80533e7fffffffffffffffd287e7d9 <|
  consChunk 288 0x80000000000000000fe75e3e7fffffffffffffffef3482fb80000000000000001fee2a58 <|
  consChunk 288 0x7ffffffffffffffff31f2faf7ffffffffffffffff36bc0c880000000000000000fa4cd19 <|
  consChunk 288 0x7ffffffffffffffffc52834c80000000000000000ea017228000000000000000001cb9b3 <|
  consChunk 288 0x7ffffffffffffffffdfce60f800000000000000008a6a4b87ffffffffffffffff853f8f7 <|
  consChunk 288 0x7ffffffffffffffff97a2ef77ffffffffffffffffde1cd447ffffffffffffffff6bb550d <|
  consChunk 288 0x80000000000000005dd0cda0800000000000000052f3baeb7fffffffffffffffffdc0bbb <|
  consChunk 288 0x80000000000000003c1ceaa88000000000000000469d3204800000000000000058bb87de <|
  consChunk 288 0x80000000000000000506a4a8800000000000000029c3894e8000000000000000350f7e89 <|
  consChunk 288 0x800000000000000011d526a280000000000000001b3cb8868000000000000000230cf65f <|
  consChunk 288 0x80000000000000000014ef0a80000000000000000cf41e68800000000000000006dbc4a3 <|
  consChunk 288 0x80000000000000000305a792800000000000000001d19611800000000000000009771934 <|
  consChunk 288 0x800000000000000004871faf800000000000000000199b58800000000000000005294383 <|
  consChunk 288 0x80000000000000000179febc800000000000000001779dd480000000000000000166a658 <|
  consChunk 288 0x8000000000000000290fe392800000000000000000f4ed248000000000000000007465cc <|
  0x8000000000000228ea64402380000000000001ecc9c6395b8000000000000001a756499b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1496` pass. -/
theorem node1496_first : firstCheck 1496 node1496 = true := by
  cega

/-- The fields `13` to `24` of the node `1496` pass. -/
theorem node1496_second : fieldsCheck 13 12 1496 node1496 = true := by
  cega

/-- The stored value of the node `1497`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1497 : ℕ :=
  consChunk 288 0x8000000000000000465df9ae8000000000000001861f29aa7ffffffffffffffea48d6e2a <|
  consChunk 288 0x80000000000000003955bdd87fffffffffffffffb18c4e367fffffffffffffff93af94a7 <|
  consChunk 288 0x7fffffffffffffffdf0465f280000000000000001f16ac007fffffffffffffffd309f20f <|
  consChunk 288 0x80000000000000000fbd2d097fffffffffffffffef56c4c080000000000000001f98868c <|
  consChunk 288 0x7ffffffffffffffff33aa0727ffffffffffffffff39d695e80000000000000000f826d20 <|
  consChunk 288 0x7ffffffffffffffffc4fd91a80000000000000000e73cbd880000000000000000011ee9f <|
  consChunk 288 0x7ffffffffffffffffe0dd07d80000000000000000894727f7ffffffffffffffff87288a0 <|
  consChunk 288 0x7ffffffffffffffff98f91c37ffffffffffffffffdf324417ffffffffffffffff6d6ed1c <|
  consChunk 288 0x80000000000000002a6c1321800000000000000025281c727fffffffffffffffffd51a23 <|
  consChunk 288 0x80000000000000001d32792c8000000000000000213e3fac800000000000000028b94f94 <|
  consChunk 288 0x8000000000000000027745f68000000000000000157c6b8080000000000000001a4e2141 <|
  consChunk 288 0x80000000000000000959813480000000000000000dedca0d800000000000000011784bae <|
  consChunk 288 0x80000000000000000002f6c1800000000000000006d31a788000000000000000038b8100 <|
  consChunk 288 0x8000000000000000017458278000000000000000010021c6800000000000000004f439d7 <|
  consChunk 288 0x800000000000000002686384800000000000000000022554800000000000000002c2172f <|
  consChunk 288 0x800000000000000000d6e77e800000000000000000a80eae800000000000000000c65faf <|
  consChunk 288 0x800000000000000028716dfd80000000000000000085cf8380000000000000000029fb0a <|
  0x8000000000000210279ddfa480000000000001e9276ee59d8000000000000001a740994b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1497` pass. -/
theorem node1497_first : firstCheck 1497 node1497 = true := by
  cega

/-- The fields `13` to `24` of the node `1497` pass. -/
theorem node1497_second : fieldsCheck 13 12 1497 node1497 = true := by
  cega

/-- The stored value of the node `1498`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1498 : ℕ :=
  consChunk 288 0x800000000000000045b85fba800000000000000180a89f307ffffffffffffffea965efce <|
  consChunk 288 0x800000000000000038cc86347fffffffffffffffb262596e7fffffffffffffff94f24f20 <|
  consChunk 288 0x7fffffffffffffffdf3d8c1580000000000000001eb8f2447fffffffffffffffd36ccc03 <|
  consChunk 288 0x80000000000000000f9fca1c7fffffffffffffffef64f3dc80000000000000001f5c67d9 <|
  consChunk 288 0x7ffffffffffffffff347611c7ffffffffffffffff3cf008780000000000000000f71537d <|
  consChunk 288 0x7ffffffffffffffffc426f1480000000000000000e4ffb1e80000000000000000000ccf4 <|
  consChunk 288 0x7ffffffffffffffffe2439d98000000000000000088c4fc07ffffffffffffffff8913202 <|
  consChunk 288 0x7ffffffffffffffff9a21e587ffffffffffffffffe0a07437ffffffffffffffff6ecd02c <|
  consChunk 288 0x800000000000000020ac992480000000000000001e31ee467fffffffffffffffffc97d2d <|
  consChunk 288 0x8000000000000000127a22c480000000000000001651693d80000000000000001db01517 <|
  consChunk 288 0x8000000000000000013a6a0480000000000000000c35311080000000000000000f7788b1 <|
  consChunk 288 0x800000000000000004608ad38000000000000000068667c5800000000000000008672cb4 <|
  consChunk 288 0x8000000000000000001544ac800000000000000003103828800000000000000001847b7d <|
  consChunk 288 0x800000000000000000e92e5580000000000000000042b0d28000000000000000024a4ddb <|
  consChunk 288 0x8000000000000000012eac9f8000000000000000001d1f53800000000000000000fc49d4 <|
  consChunk 288 0x80000000000000000041286080000000000000000086bf798000000000000000002f2855 <|
  consChunk 288 0x800000000000000027d5447f8000000000000000001f9da9800000000000000000454cf7 <|
  0x800000000000021304196eb180000000000001e58a30cd138000000000000001a72c037d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1498` pass. -/
theorem node1498_first : firstCheck 1498 node1498 = true := by
  cega

/-- The fields `13` to `24` of the node `1498` pass. -/
theorem node1498_second : fieldsCheck 13 12 1498 node1498 = true := by
  cega

/-- The stored value of the node `1499`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1499 : ℕ :=
  consChunk 288 0x800000000000000045273fb280000000000000017b5929ff7ffffffffffffffeae1b4ea3 <|
  consChunk 288 0x800000000000000038539fab7fffffffffffffffb32625237fffffffffffffff961fe827 <|
  consChunk 288 0x7fffffffffffffffdf6a046780000000000000001e611f627fffffffffffffffd3c17ee7 <|
  consChunk 288 0x80000000000000000f880e5f7fffffffffffffffef6a7b4a80000000000000001f2bb203 <|
  consChunk 288 0x7ffffffffffffffff34dc5137ffffffffffffffff400229c80000000000000000f67c15c <|
  consChunk 288 0x7ffffffffffffffffc30908580000000000000000e3015017fffffffffffffffffed29e2 <|
  consChunk 288 0x7ffffffffffffffffe3cbf95800000000000000008888bec7ffffffffffffffff8af9fec <|
  consChunk 288 0x7ffffffffffffffff9b346707ffffffffffffffffe2310297ffffffffffffffff7001299 <|
  consChunk 288 0x800000000000000048ff40b58000000000000000442b9fd67fffffffffffffffffbbff3f <|
  consChunk 288 0x80000000000000002519f6db80000000000000002f2539e080000000000000004117dd18 <|
  consChunk 288 0x80000000000000000256aa0c800000000000000015d612f680000000000000001dc068c4 <|
  consChunk 288 0x80000000000000000719878e80000000000000000b3b1e9280000000000000000f69876e <|
  consChunk 288 0x8000000000000000003cddad800000000000000004d4562a800000000000000002785053 <|
  consChunk 288 0x800000000000000001da60f48000000000000000003638e2800000000000000003b697e3 <|
  consChunk 288 0x800000000000000001e3337180000000000000000054841580000000000000000151e8b2 <|
  consChunk 288 0x80000000000000000035843b80000000000000000130ccbc8000000000000000001e16fd <|
  consChunk 288 0x8000000000000000273b5e8880000000000000000016a75d800000000000000000b0e1a6 <|
  0x800000000000021359e7d45e80000000000001e1e68e34478000000000000001a7229a47

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1499` pass. -/
theorem node1499_first : firstCheck 1499 node1499 = true := by
  cega

/-- The fields `13` to `24` of the node `1499` pass. -/
theorem node1499_second : fieldsCheck 13 12 1499 node1499 = true := by
  cega

/-- The stored value of the node `1500`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1500 : ℕ :=
  consChunk 288 0x8000000000000000448f27968000000000000001761486767ffffffffffffffeb2c7e6cd <|
  consChunk 288 0x800000000000000037d5497f7fffffffffffffffb3eeaf367fffffffffffffff975127c0 <|
  consChunk 288 0x7fffffffffffffffdf9bedf080000000000000001e085cfa7fffffffffffffffd41b5832 <|
  consChunk 288 0x80000000000000000f6de5627fffffffffffffffef74469a80000000000000001ef66806 <|
  consChunk 288 0x7ffffffffffffffff35739167ffffffffffffffff430606780000000000000000f5aabb1 <|
  consChunk 288 0x7ffffffffffffffffc215c4c80000000000000000e0eeeaa7fffffffffffffffffdb571d <|
  consChunk 288 0x7ffffffffffffffffe5390f980000000000000000882b4647ffffffffffffffff8cd73ef <|
  consChunk 288 0x7ffffffffffffffff9c4af8c7ffffffffffffffffe3a684c7ffffffffffffffff7143239 <|
  consChunk 288 0x8000000000000000829ea70e800000000000000078383fb57fffffffffffffffffafc7b5 <|
  consChunk 288 0x800000000000000046095bc48000000000000000579874c2800000000000000076307e13 <|
  consChunk 288 0x800000000000000004e3f56380000000000000002aad34ee800000000000000039a7942a <|
  consChunk 288 0x80000000000000000f5a2c30800000000000000018447804800000000000000020d16fe4 <|
  consChunk 288 0x80000000000000000059659180000000000000000ab8aa68800000000000000005a39ecc <|
  consChunk 288 0x80000000000000000384d34a800000000000000000e5a81f8000000000000000081721d7 <|
  consChunk 288 0x800000000000000003f720278000000000000000007b14778000000000000000037ff498 <|
  consChunk 288 0x800000000000000000bead668000000000000000021c03a8800000000000000000a19506 <|
  consChunk 288 0x800000000000000026a3b3ad80000000000000000072581b800000000000000001154796 <|
  0x8000000000000212fe0ebb9980000000000001de393e6de28000000000000001a7277aa8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1500` pass. -/
theorem node1500_first : firstCheck 1500 node1500 = true := by
  cega

/-- The fields `13` to `24` of the node `1500` pass. -/
theorem node1500_second : fieldsCheck 13 12 1500 node1500 = true := by
  cega

/-- The stored value of the node `1501`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1501 : ℕ :=
  consChunk 288 0x800000000000000043d765d3800000000000000170c12c827ffffffffffffffeb7837172 <|
  consChunk 288 0x8000000000000000373df1227fffffffffffffffb4d0a8757fffffffffffffff989c635f <|
  consChunk 288 0x7fffffffffffffffdfe3913180000000000000001da8814b7fffffffffffffffd48bb61b <|
  consChunk 288 0x80000000000000000f4a0f937fffffffffffffffef8df18a80000000000000001eae2738 <|
  consChunk 288 0x7ffffffffffffffff36c35b97ffffffffffffffff45f57e480000000000000000f402302 <|
  consChunk 288 0x7ffffffffffffffffc1b379580000000000000000de7e22f7fffffffffffffffffcf31db <|
  consChunk 288 0x7ffffffffffffffffe65442380000000000000000874fc127ffffffffffffffff8ea5b42 <|
  consChunk 288 0x7ffffffffffffffff9d7d7497ffffffffffffffffe4c9ed57ffffffffffffffff72c53d6 <|
  consChunk 288 0x80000000000000009e5900a180000000000000008fba860f7fffffffffffffffffa7aae4 <|
  consChunk 288 0x80000000000000005a53a15d80000000000000006e898c5a8000000000000000917d65dc <|
  consChunk 288 0x800000000000000006c969aa800000000000000039b0c53f80000000000000004c566256 <|
  consChunk 288 0x80000000000000001660e61e800000000000000022f2f5b580000000000000002e562c11 <|
  consChunk 288 0x80000000000000000053983280000000000000000fea0d0e8000000000000000086d15f5 <|
  consChunk 288 0x8000000000000000048b4a90800000000000000001c0cf6180000000000000000bd657d8 <|
  consChunk 288 0x800000000000000005b76904800000000000000000715a1c800000000000000005bc96ce <|
  consChunk 288 0x8000000000000000016c465680000000000000000287c95f8000000000000000014d7e11 <|
  consChunk 288 0x8000000000000000260e3baa800000000000000000e722cf800000000000000001208512 <|
  0x8000000000000222ec53859b80000000000001da83f1cf1e8000000000000001a7396c7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1501` pass. -/
theorem node1501_first : firstCheck 1501 node1501 = true := by
  cega

/-- The fields `13` to `24` of the node `1501` pass. -/
theorem node1501_second : fieldsCheck 13 12 1501 node1501 = true := by
  cega

/-- The stored value of the node `1502`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1502 : ℕ :=
  consChunk 288 0x800000000000000042ef53e580000000000000016b4dbaad7ffffffffffffffebc5dfbc1 <|
  consChunk 288 0x8000000000000000368063cf7fffffffffffffffb5da06727fffffffffffffff9a10b67d <|
  consChunk 288 0x7fffffffffffffffe04be26f80000000000000001d3d60c87fffffffffffffffd51e4e9e <|
  consChunk 288 0x80000000000000000f17affb7fffffffffffffffefbf4a9880000000000000001e493cd5 <|
  consChunk 288 0x7ffffffffffffffff3926e497ffffffffffffffff48cc9d180000000000000000f1174ff <|
  consChunk 288 0x7ffffffffffffffffc226e7780000000000000000db7cd7e7fffffffffffffffffcb4e7d <|
  consChunk 288 0x7ffffffffffffffffe6f91ab8000000000000000085b79f27ffffffffffffffff90620cf <|
  consChunk 288 0x7ffffffffffffffff9edc19f7ffffffffffffffffe5765ea7ffffffffffffffff74a96bd <|
  consChunk 288 0x80000000000000008544189d800000000000000077459eac7fffffffffffffffffa58e93 <|
  consChunk 288 0x80000000000000005134f725800000000000000061048abe80000000000000007c704b78 <|
  consChunk 288 0x8000000000000000067671558000000000000000367991978000000000000000465e07d8 <|
  consChunk 288 0x8000000000000000166114aa80000000000000002275bdb480000000000000002ccff61b <|
  consChunk 288 0x800000000000000000304b488000000000000000101f646f800000000000000008881393 <|
  consChunk 288 0x80000000000000000414f65280000000000000000213144c80000000000000000bdc8dea <|
  consChunk 288 0x800000000000000005b1f10d8000000000000000003f5b078000000000000000062f8ab8 <|
  consChunk 288 0x800000000000000001af4f1e8000000000000000021b0848800000000000000001942f4d <|
  consChunk 288 0x8000000000000000257aee5f80000000000000000114c00f800000000000000000c92b99 <|
  0x8000000000000237c545f5e680000000000001d6cea3bcfb8000000000000001a7518658

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1502` pass. -/
theorem node1502_first : firstCheck 1502 node1502 = true := by
  cega

/-- The fields `13` to `24` of the node `1502` pass. -/
theorem node1502_second : fieldsCheck 13 12 1502 node1502 = true := by
  cega

/-- The stored value of the node `1503`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1503 : ℕ :=
  consChunk 288 0x800000000000000041d1cff8800000000000000165b489eb7ffffffffffffffec15c9935 <|
  consChunk 288 0x800000000000000035988fa97fffffffffffffffb70f1a7a7fffffffffffffff9bb2dd11 <|
  consChunk 288 0x7fffffffffffffffe0d8380480000000000000001cc5ac5f7fffffffffffffffd5d6bd9e <|
  consChunk 288 0x80000000000000000ed550237ffffffffffffffff00ab16080000000000000001dc4ac9a <|
  consChunk 288 0x7ffffffffffffffff3cb9fcd7ffffffffffffffff4b8a75b80000000000000000ecc92d8 <|
  consChunk 288 0x7ffffffffffffffffc384dca80000000000000000d7db9b07fffffffffffffffffd06e72 <|
  consChunk 288 0x7ffffffffffffffffe71cec380000000000000000834fa5d7ffffffffffffffff920b88f <|
  consChunk 288 0x7ffffffffffffffffa06c29e7ffffffffffffffffe5a0e357ffffffffffffffff76fa35b <|
  consChunk 288 0x80000000000000004b9d07e28000000000000000429cb0f47fffffffffffffffffaa045a <|
  consChunk 288 0x800000000000000031e9a0c1800000000000000039df6a26800000000000000047fd0b2a <|
  consChunk 288 0x8000000000000000042ca4cf8000000000000000237a79d480000000000000002c6dccc2 <|
  consChunk 288 0x80000000000000000f49bb548000000000000000171d460280000000000000001d67c41f <|
  consChunk 288 0x8000000000000000000c6eae80000000000000000b212d2d800000000000000005d962f4 <|
  consChunk 288 0x80000000000000000280050180000000000000000198238e8000000000000000081bfee0 <|
  consChunk 288 0x800000000000000003e65e918000000000000000000dfbb6800000000000000004770315 <|
  consChunk 288 0x8000000000000000014fde4b8000000000000000012d8fcc8000000000000000013b22cd <|
  consChunk 288 0x800000000000000024e9c3cf800000000000000000d5748e8000000000000000005620b4 <|
  0x80000000000002152519123180000000000001d333b8e4bd8000000000000001a757f5fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1503` pass. -/
theorem node1503_first : firstCheck 1503 node1503 = true := by
  cega

/-- The fields `13` to `24` of the node `1503` pass. -/
theorem node1503_second : fieldsCheck 13 12 1503 node1503 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0704
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5728` to `5735` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5728` to `5735`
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

* `node5728` to `node5735`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5728_first`, `_second` to `node5735_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5728`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5728 : ℕ :=
  consChunk 288 0x8000000000000000022d0460800000000000000006e4c4397fffffffffffffffe91fce55 <|
  consChunk 288 0x8000000000000000013fb9767ffffffffffffffffdf890a07ffffffffffffffffdc3589f <|
  consChunk 288 0x7fffffffffffffffff4d836f800000000000000000fffef97ffffffffffffffffef2369f <|
  consChunk 288 0x80000000000000000062bd417fffffffffffffffffa28160800000000000000000cbf368 <|
  consChunk 288 0x7fffffffffffffffffb3caf17fffffffffffffffffb76e8680000000000000000062f280 <|
  consChunk 288 0x7fffffffffffffffffe72da380000000000000000058bdf180000000000000000000eaf3 <|
  consChunk 288 0x7ffffffffffffffffff1d66280000000000000000035799a7fffffffffffffffffd6f96e <|
  consChunk 288 0x7fffffffffffffffffdb6ca27ffffffffffffffffff7303b7fffffffffffffffffc7bb07 <|
  consChunk 288 0x8000000000006e46330b55c8800000000014672097a0dbd67ffffffffffffffffffca959 <|
  consChunk 288 0x80000000000000d4ce069f51800000000000020e826de9f4800000000000066f69d2a86c <|
  consChunk 288 0x80000000000001ce66a2157880000000000000012471f8fb800000000000004243f9e7a7 <|
  consChunk 288 0x8000000000000008a81caafc800000000000000d76b47781800000000000002b1d0e608f <|
  consChunk 288 0x800000000000000005c09dd780000000000000010b7b48f28000000000000000e62aa1f1 <|
  consChunk 288 0x80000000000000004393e678800000000000000055ecf3728000000000000000a4827977 <|
  consChunk 288 0x80000000000000000272cd68800000000000000124cce63680000000000000000c60e146 <|
  consChunk 288 0x80000000000000004ee5656580000000000000001ff5c5a78000000000000001647cc3cd <|
  consChunk 288 0x800000000000000000ef4ef08000000000000000343ba753800000000000000061efb237 <|
  0x80000000000052f75cc03ead8000000000000db34f71c0b680000000000000000903ffb1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5728` pass. -/
theorem node5728_first : firstCheck 5728 node5728 = true := by
  cega

/-- The fields `13` to `24` of the node `5728` pass. -/
theorem node5728_second : fieldsCheck 13 12 5728 node5728 = true := by
  cega

/-- The stored value of the node `5729`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5729 : ℕ :=
  consChunk 288 0x80000000000000000233d6a1800000000000000006d1e9837fffffffffffffffe98ac2c2 <|
  consChunk 288 0x80000000000000000147b72d7ffffffffffffffffdf402e57ffffffffffffffffdbebf88 <|
  consChunk 288 0x7fffffffffffffffff44fe12800000000000000000ff2c207ffffffffffffffffeead02f <|
  consChunk 288 0x80000000000000000066237d7fffffffffffffffff9bb318800000000000000000d27ea8 <|
  consChunk 288 0x7fffffffffffffffffaeff0c7fffffffffffffffffb947fe800000000000000000685ef3 <|
  consChunk 288 0x7fffffffffffffffffe2d9548000000000000000005a5ce07ffffffffffffffffffdf463 <|
  consChunk 288 0x7ffffffffffffffffff4bd4680000000000000000038bc4e7fffffffffffffffffd818c0 <|
  consChunk 288 0x7fffffffffffffffffdb12847ffffffffffffffffff9ff947fffffffffffffffffc68f07 <|
  consChunk 288 0x8000000000006d65648fc5458000000000143dbbb0ac7f337ffffffffffffffffffa96bb <|
  consChunk 288 0x80000000000000d33e9b240a800000000000020a72e5839a8000000000000662a8d40c65 <|
  consChunk 288 0x80000000000001cabc2999938000000000000001357803288000000000000041d76205c6 <|
  consChunk 288 0x80000000000000089defda42800000000000000d656faf58800000000000002ad6016a33 <|
  consChunk 288 0x800000000000000005d1b7d580000000000000010e1099ca8000000000000000e6bd1292 <|
  consChunk 288 0x800000000000000044a0a530800000000000000055df811e8000000000000000a7140229 <|
  consChunk 288 0x80000000000000000437448f80000000000000012287bb6880000000000000000dee631e <|
  consChunk 288 0x80000000000000004e7ef8e1800000000000000020a6871d80000000000000016249d583 <|
  consChunk 288 0x800000000000000000ea2c7d8000000000000000340062f2800000000000000061a48d2f <|
  0x80000000000052c9bea13a658000000000000da3d4fa7ccd800000000000000008f54342

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5729` pass. -/
theorem node5729_first : firstCheck 5729 node5729 = true := by
  cega

/-- The fields `13` to `24` of the node `5729` pass. -/
theorem node5729_second : fieldsCheck 13 12 5729 node5729 = true := by
  cega

/-- The stored value of the node `5730`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5730 : ℕ :=
  consChunk 288 0x80000000000000000235e4fb800000000000000006bab5387fffffffffffffffe9f82781 <|
  consChunk 288 0x8000000000000000014be3567ffffffffffffffffdf36ae47ffffffffffffffffdbe66ff <|
  consChunk 288 0x7fffffffffffffffff3fb114800000000000000000fd37707ffffffffffffffffee6ce0a <|
  consChunk 288 0x800000000000000000681a817fffffffffffffffff97333a800000000000000000d63888 <|
  consChunk 288 0x7fffffffffffffffffabe1017fffffffffffffffffbb060e8000000000000000006bd4ee <|
  consChunk 288 0x7fffffffffffffffffdfcdb68000000000000000005b14e57ffffffffffffffffffbc7d7 <|
  consChunk 288 0x7ffffffffffffffffff6f0ac8000000000000000003ad92d7fffffffffffffffffd9232b <|
  consChunk 288 0x7fffffffffffffffffdb01907ffffffffffffffffffc1b307fffffffffffffffffc5ff0b <|
  consChunk 288 0x8000000000006c8540e0cd6f800000000014149eb940fb527ffffffffffffffffff915f8 <|
  consChunk 288 0x80000000000000d1c47aa19a800000000000020653d727818000000000000656310e6905 <|
  consChunk 288 0x80000000000001c71fbdf2348000000000000001491a9c6e8000000000000041674325d1 <|
  consChunk 288 0x8000000000000008944ad9d5800000000000000d5a41746d800000000000002a8da63f05 <|
  consChunk 288 0x800000000000000005d7e1ca800000000000000112d4b1478000000000000000e897edcb <|
  consChunk 288 0x800000000000000045f93e1b8000000000000000560e7afb8000000000000000aa7202e7 <|
  consChunk 288 0x8000000000000000068724478000000000000001203b14708000000000000000105f4f63 <|
  consChunk 288 0x80000000000000004e7e30bd8000000000000000216471198000000000000001602ec268 <|
  consChunk 288 0x800000000000000000e5228b80000000000000003406185d800000000000000061378df1 <|
  0x800000000000529be55fd8488000000000000d94509bfc37800000000000000008e69e88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5730` pass. -/
theorem node5730_first : firstCheck 5730 node5730 = true := by
  cega

/-- The fields `13` to `24` of the node `5730` pass. -/
theorem node5730_second : fieldsCheck 13 12 5730 node5730 = true := by
  cega

/-- The stored value of the node `5731`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5731 : ℕ :=
  consChunk 288 0x80000000000000000230538b8000000000000000069c38657fffffffffffffffea6abf11 <|
  consChunk 288 0x80000000000000000149fa597ffffffffffffffffdf92d147ffffffffffffffffdc4e3f2 <|
  consChunk 288 0x7fffffffffffffffff3f7e77800000000000000000f96a7a7ffffffffffffffffee8326e <|
  consChunk 288 0x80000000000000000067cb7e7fffffffffffffffff96591e800000000000000000d576e3 <|
  consChunk 288 0x7fffffffffffffffffab6b7d7fffffffffffffffffbc9d808000000000000000006c2e1d <|
  consChunk 288 0x7fffffffffffffffffdec8398000000000000000005a5c727ffffffffffffffffffad7a9 <|
  consChunk 288 0x7ffffffffffffffffff80b968000000000000000003b24677fffffffffffffffffda0f6d <|
  consChunk 288 0x7fffffffffffffffffdb664c7ffffffffffffffffffd1d3b7fffffffffffffffffc6680c <|
  consChunk 288 0x8000000000006ba590416d25800000000013ebc5dad069f37ffffffffffffffffff87aab <|
  consChunk 288 0x80000000000000d04226ff06800000000000020203235ffc8000000000000649d2a1f1e0 <|
  consChunk 288 0x80000000000001c38ee772d880000000000000014cc6059a8000000000000040db3fb812 <|
  consChunk 288 0x800000000000000883b599c3800000000000000d492bdc5b800000000000002a34776223 <|
  consChunk 288 0x800000000000000005becdcc80000000000000011450973d8000000000000000e8cc571e <|
  consChunk 288 0x80000000000000004626fc9e800000000000000055caac7a8000000000000000aa99fb13 <|
  consChunk 288 0x8000000000000000077a9f5e80000000000000011dcb4b8f8000000000000000119f6c67 <|
  consChunk 288 0x80000000000000004e5b35e78000000000000000216841ae80000000000000015da55d9b <|
  consChunk 288 0x800000000000000000e030b8800000000000000033f0c52c80000000000000006058e8d3 <|
  0x800000000000526ddc0a00598000000000000d84c62bac23800000000000000008d80f0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5731` pass. -/
theorem node5731_first : firstCheck 5731 node5731 = true := by
  cega

/-- The fields `13` to `24` of the node `5731` pass. -/
theorem node5731_second : fieldsCheck 13 12 5731 node5731 = true := by
  cega

/-- The stored value of the node `5732`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5732 : ℕ :=
  consChunk 288 0x8000000000000000022208b8800000000000000006754e9e7fffffffffffffffeae39ef4 <|
  consChunk 288 0x800000000000000001411d187ffffffffffffffffe0635747ffffffffffffffffdd335e2 <|
  consChunk 288 0x7fffffffffffffffff451f31800000000000000000f37e7f7ffffffffffffffffeefc36e <|
  consChunk 288 0x80000000000000000064e4637fffffffffffffffff99a896800000000000000000cf958e <|
  consChunk 288 0x7fffffffffffffffffadfed67fffffffffffffffffbe0a2280000000000000000068f920 <|
  consChunk 288 0x7fffffffffffffffffe0118f80000000000000000057fe9f7ffffffffffffffffffb4f47 <|
  consChunk 288 0x7ffffffffffffffffff7e79c800000000000000000395bd17fffffffffffffffffdada1a <|
  consChunk 288 0x7fffffffffffffffffdc52057ffffffffffffffffffcded17fffffffffffffffffc7ede4 <|
  consChunk 288 0x8000000000006ac665d14521800000000013c32b7c4599f57ffffffffffffffffff8e4e2 <|
  consChunk 288 0x80000000000000ceab9fe9f080000000000001fd7df8c9a2800000000000063d762cd3b5 <|
  consChunk 288 0x80000000000001c006e8d92080000000000000013a5593bc80000000000000402d9eca8f <|
  consChunk 288 0x8000000000000008697f6fa2800000000000000d2ccc247a8000000000000029c5f42b26 <|
  consChunk 288 0x8000000000000000058cadaa8000000000000001100c91768000000000000000e603409b <|
  consChunk 288 0x800000000000000044b8e7f2800000000000000054b012ff8000000000000000a5f545a5 <|
  consChunk 288 0x800000000000000006488b2580000000000000011b4064568000000000000000109ef8eb <|
  consChunk 288 0x80000000000000004dbc62f080000000000000002089f41780000000000000015a638be8 <|
  consChunk 288 0x800000000000000000db56a3800000000000000033844df180000000000000005f0dfe63 <|
  0x800000000000523fc6ad2e4a8000000000000d754192c8ee800000000000000008c98cce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5732` pass. -/
theorem node5732_first : firstCheck 5732 node5732 = true := by
  cega

/-- The fields `13` to `24` of the node `5732` pass. -/
theorem node5732_second : fieldsCheck 13 12 5732 node5732 = true := by
  cega

/-- The stored value of the node `5733`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5733 : ℕ :=
  consChunk 288 0x8000000000000000020be03f80000000000000000646d2cb7fffffffffffffffeb61fedd <|
  consChunk 288 0x80000000000000000131f9717ffffffffffffffffe19ccc97ffffffffffffffffde89884 <|
  consChunk 288 0x7fffffffffffffffff50019a800000000000000000eba94a7ffffffffffffffffefce6fe <|
  consChunk 288 0x8000000000000000005fa6bd7fffffffffffffffffa0b9fe800000000000000000c5142e <|
  consChunk 288 0x7fffffffffffffffffb34f8a7fffffffffffffffffbf4f8e800000000000000000628e24 <|
  consChunk 288 0x7fffffffffffffffffe3706e8000000000000000005424c57ffffffffffffffffffd0b58 <|
  consChunk 288 0x7ffffffffffffffffff6a3dd80000000000000000035b2ea7fffffffffffffffffdb863c <|
  consChunk 288 0x7fffffffffffffffffddb7a67ffffffffffffffffffb7f0b7fffffffffffffffffca74cd <|
  consChunk 288 0x80000000000069e8217b02f78000000000139ac96c919a5a7ffffffffffffffffffa3b52 <|
  consChunk 288 0x80000000000000cd0df5617180000000000001f8e6eba41a800000000000063127f16827 <|
  consChunk 288 0x80000000000001bc85d36cd380000000000000011d5388db800000000000003f714bce01 <|
  consChunk 288 0x80000000000000084a40aaa7800000000000000d0a68397680000000000000294d35241e <|
  consChunk 288 0x8000000000000000055d13cc80000000000000010887a1ab8000000000000000e18c15a7 <|
  consChunk 288 0x8000000000000000429cc1f0800000000000000052fc4dda80000000000000009eb7f3ae <|
  consChunk 288 0x800000000000000003ec5024800000000000000118be962980000000000000000e30e963 <|
  consChunk 288 0x80000000000000004cbd13ac80000000000000001f6034f08000000000000001569e8780 <|
  consChunk 288 0x800000000000000000d693ec800000000000000032d40e2480000000000000005dadfb1a <|
  0x80000000000052120cba1e2c8000000000000d65e439b8d8800000000000000008bb0221

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5733` pass. -/
theorem node5733_first : firstCheck 5733 node5733 = true := by
  cega

/-- The fields `13` to `24` of the node `5733` pass. -/
theorem node5733_second : fieldsCheck 13 12 5733 node5733 = true := by
  cega

/-- The stored value of the node `5734`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5734 : ℕ :=
  consChunk 288 0x800000000000000001f0709680000000000000000613640f7fffffffffffffffebe37058 <|
  consChunk 288 0x8000000000000000011e9be07ffffffffffffffffe31c9887ffffffffffffffffe02b83e <|
  consChunk 288 0x7fffffffffffffffff5e7032800000000000000000e28ebc7fffffffffffffffff0dcc01 <|
  consChunk 288 0x80000000000000000058d64b7fffffffffffffffffaa55cd800000000000000000b7742b <|
  consChunk 288 0x7fffffffffffffffffba7a577fffffffffffffffffc0783d80000000000000000059f762 <|
  consChunk 288 0x7fffffffffffffffffe838d18000000000000000004f4b737fffffffffffffffffffa317 <|
  consChunk 288 0x7ffffffffffffffffff49cc880000000000000000030c5257fffffffffffffffffdc1c87 <|
  consChunk 288 0x7fffffffffffffffffdf6f3d7ffffffffffffffffff95ac47fffffffffffffffffcda8c7 <|
  consChunk 288 0x800000000000690b44c17386800000000013729a1300fcb47ffffffffffffffffffc3208 <|
  consChunk 288 0x80000000000000cb80c87d8780000000000001f46fa2f5c1800000000000062500b28ae5 <|
  consChunk 288 0x80000000000001b90a1d05ab800000000000000109c381e8800000000000003ec45536e2 <|
  consChunk 288 0x80000000000000082e828aaf800000000000000cecee8f398000000000000028dd283f75 <|
  consChunk 288 0x8000000000000000054a25e68000000000000001030b3d458000000000000000de32243d <|
  consChunk 288 0x80000000000000004154a92a800000000000000051630ed9800000000000000099288123 <|
  consChunk 288 0x80000000000000000256bd368000000000000001166729f980000000000000000c595953 <|
  consChunk 288 0x80000000000000004bd0e14c80000000000000001ec1df6c800000000000000152eae944 <|
  consChunk 288 0x800000000000000000d1e8348000000000000000322f4f9680000000000000005c9d016f <|
  0x80000000000051e4afff7eee8000000000000d56b10432b7800000000000000008ac6d14

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5734` pass. -/
theorem node5734_first : firstCheck 5734 node5734 = true := by
  cega

/-- The fields `13` to `24` of the node `5734` pass. -/
theorem node5734_second : fieldsCheck 13 12 5734 node5734 = true := by
  cega

/-- The stored value of the node `5735`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5735 : ℕ :=
  consChunk 288 0x800000000000000001d371b1800000000000000005deca037fffffffffffffffec6470b2 <|
  consChunk 288 0x80000000000000000109f63d7ffffffffffffffffe4b0fe77ffffffffffffffffe1e3bfb <|
  consChunk 288 0x7fffffffffffffffff6df6bf800000000000000000d91ad57fffffffffffffffff1fd5da <|
  consChunk 288 0x800000000000000000518bbb7fffffffffffffffffb4bc98800000000000000000a8df96 <|
  consChunk 288 0x7fffffffffffffffffc238c57fffffffffffffffffc1932280000000000000000050b399 <|
  consChunk 288 0x7fffffffffffffffffed73b38000000000000000004a25a1800000000000000000028081 <|
  consChunk 288 0x7ffffffffffffffffff256bf8000000000000000002b71f97fffffffffffffffffdca95f <|
  consChunk 288 0x7fffffffffffffffffe13f327ffffffffffffffffff6f7277fffffffffffffffffd11106 <|
  consChunk 288 0x8000000000006830364456d68000000000134a997508e7497ffffffffffffffffffe5bfb <|
  consChunk 288 0x80000000000000ca0e721e8880000000000001f0372dc1d48000000000000619020d24a8 <|
  consChunk 288 0x80000000000001b5917b599e80000000000000010bfc6ed0800000000000003e3997a946 <|
  consChunk 288 0x80000000000000081c36e6ee800000000000000cdb2a102f8000000000000028828f7367 <|
  consChunk 288 0x80000000000000000556e5608000000000000001032bcbba8000000000000000ddd37356 <|
  consChunk 288 0x800000000000000041b14d5780000000000000005082fbf480000000000000009835e9f7 <|
  consChunk 288 0x800000000000000002d463a18000000000000001143b89d980000000000000000c9f5a5b <|
  consChunk 288 0x80000000000000004b5c5f9c80000000000000001f121b3d80000000000000014fd15b8b <|
  consChunk 288 0x800000000000000000cd531d800000000000000031db8ccc80000000000000005bfdd955 <|
  0x80000000000051b746e5c0d48000000000000d47845cc9b18000000000000000089de4ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5735` pass. -/
theorem node5735_first : firstCheck 5735 node5735 = true := by
  cega

/-- The fields `13` to `24` of the node `5735` pass. -/
theorem node5735_second : fieldsCheck 13 12 5735 node5735 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

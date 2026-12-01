/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0550
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4496` to `4503` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4496` to `4503`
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

* `node4496` to `node4503`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4496_first`, `_second` to `node4503_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4496`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4496 : ℕ :=
  consChunk 288 0x800000000000019bfee410a2800000000000029181fd00417ffffffffffffc99f0a76276 <|
  consChunk 288 0x800000000000010d6a3bdba97ffffffffffffec58d511efb7ffffffffffffec1ec5bda6c <|
  consChunk 288 0x7fffffffffffff976a13c32b80000000000000327a2f9c7e7fffffffffffff60c778f9fc <|
  consChunk 288 0x80000000000000342ef8d3837fffffffffffff9a287b88248000000000000064da1f1edb <|
  consChunk 288 0x7fffffffffffffd8ae1ef44c7fffffffffffffdb80aa7ee08000000000000046fbc66248 <|
  consChunk 288 0x7ffffffffffffffe8106f33e800000000000002aa2bf5324800000000000000fe8970467 <|
  consChunk 288 0x8000000000000005589b7e3080000000000000233ad527c27fffffffffffffd9206b2807 <|
  consChunk 288 0x7fffffffffffffe9bfc628fd800000000000000cd4e5dff37fffffffffffffdad19f8317 <|
  consChunk 288 0x80000003d4ea62cdfd6190be80000004a796d1b91f3edefd80000000000000027b4eb627 <|
  consChunk 288 0x800000009a23c31e7bf670a7800000011abade8a0e45db96800000024a465b19eb65b545 <|
  consChunk 288 0x80000000072feed52b545b27800000004075fd0a31ec59848000000066251ddd24248adb <|
  consChunk 288 0x800000000c0cb4e64704749d8000000017f1815e034c0b91800000002c4f81b834bfc565 <|
  consChunk 288 0x80000000045e88239424921080000000072da4027b7e905d80000000035163649c5c2b08 <|
  consChunk 288 0x80000000045ee0817839d90c80000000002eac6f498ef6f980000000061bb0f545df818b <|
  consChunk 288 0x800000000218a6f28f382b9d8000000001f1cc34905cee9380000000011b71131497d517 <|
  consChunk 288 0x8000000000361a1f35e4d88d8000000002b38bcc068f555980000000005f9955ffc7faf2 <|
  consChunk 288 0x8000000000000001151c8c1780000000000c623cb07c8f3280000000014133583024a0dd <|
  0x80000000000a3cbccfeca58280000000000a3b749ad34630800000000000000006e782ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4496` pass. -/
theorem node4496_first : firstCheck 4496 node4496 = true := by
  cega

/-- The fields `13` to `24` of the node `4496` pass. -/
theorem node4496_second : fieldsCheck 13 12 4496 node4496 = true := by
  cega

/-- The stored value of the node `4497`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4497 : ℕ :=
  consChunk 288 0x800000000000018b75e0f01c800000000000027da1a8fc917ffffffffffffcacb892bc7a <|
  consChunk 288 0x8000000000000106e856b9f37ffffffffffffecc9cea2d477ffffffffffffecc5d79b6be <|
  consChunk 288 0x7fffffffffffff9bdbd51e4380000000000000307e8dd5f67fffffffffffff66c74028d7 <|
  consChunk 288 0x800000000000003304fe66b47fffffffffffff9be57173ff80000000000000626f0961c0 <|
  consChunk 288 0x7fffffffffffffdadb9879de7fffffffffffffdcd313c9018000000000000044c2157f5f <|
  consChunk 288 0x7ffffffffffffffeef272ba9800000000000002963df7122800000000000001022569051 <|
  consChunk 288 0x80000000000000061c2c7a088000000000000022f117c3647fffffffffffffda173e8504 <|
  consChunk 288 0x7fffffffffffffeac8d0305e800000000000000ce39b40a87fffffffffffffdbe0901ade <|
  consChunk 288 0x80000003d03575cb4edb82c080000004a1ee7d00e993e671800000000000000307814f39 <|
  consChunk 288 0x80000000997f13eb9b7bd34c8000000119b09cd9ff76f66b8000000247d8609b0d4265c7 <|
  consChunk 288 0x80000000072954fc14631852800000004042104c553039548000000065bc5d699c2fbeaf <|
  consChunk 288 0x800000000bfdad0d7ac583ec8000000017d2e0146dd8f2c1800000002c23e7d8d59d77b7 <|
  consChunk 288 0x80000000045950c988bdc20e800000000727b37ade7a7e1780000000034e0b6a3b602fea <|
  consChunk 288 0x80000000045b79b1ebbdcee280000000002eaa776999c070800000000619492fe2109371 <|
  consChunk 288 0x8000000002155f16e9c1d82b8000000001f11aeb196173ad8000000001194b7d5eda9812 <|
  consChunk 288 0x80000000003510e563eab6248000000002afc58c47e8cfcc80000000006023cb4148aa96 <|
  consChunk 288 0x80000000000000011a3663db80000000000c416fe59b9ee180000000013f677abbb07454 <|
  0x80000000000a3ba09458dda080000000000a3a4d55e43a8b800000000000000006f99882

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4497` pass. -/
theorem node4497_first : firstCheck 4497 node4497 = true := by
  cega

/-- The fields `13` to `24` of the node `4497` pass. -/
theorem node4497_second : fieldsCheck 13 12 4497 node4497 = true := by
  cega

/-- The stored value of the node `4498`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4498 : ℕ :=
  consChunk 288 0x800000000000017ac42ff21680000000000002697d56b1b07ffffffffffffcbfce12cc01 <|
  consChunk 288 0x8000000000000100510a25d47ffffffffffffed3bc98cf307ffffffffffffed6e12c3e5d <|
  consChunk 288 0x7fffffffffffffa053376799800000000000002e7e4067bb7fffffffffffff6cd7be9ce7 <|
  consChunk 288 0x8000000000000031d4c9e0d87fffffffffffff9daa6c57de800000000000006001960d4c <|
  consChunk 288 0x7fffffffffffffdd0c62d1317fffffffffffffde284cac9a80000000000000427e0130f8 <|
  consChunk 288 0x7fffffffffffffff58423c48800000000000002825b4889d80000000000000105b115d29 <|
  consChunk 288 0x8000000000000006defda1c68000000000000022a6daac447fffffffffffffdb12574979 <|
  consChunk 288 0x7fffffffffffffebd47e953c800000000000000cebd081a77fffffffffffffdcf722ad5b <|
  consChunk 288 0x80000003cb87fa0416f8548c800000049c47deb50b160ebf800000000000000396efe8ef <|
  consChunk 288 0x8000000098dc2a585040a6488000000118aa7348d9efba81800000024572fab05fc4d5c8 <|
  consChunk 288 0x800000000722d07105085d5480000000400ef91c5c2306b9800000006554bded645be9f2 <|
  consChunk 288 0x800000000beec9d8b9606ba98000000017b487e6ef497616800000002bf8b439431ab1f0 <|
  consChunk 288 0x8000000004542af6f0fb1336800000000721ea54c39161f480000000034ac34e63ecc47a <|
  consChunk 288 0x800000000458130d3ec7f32580000000002ea655e62b2e99800000000616fa7b37550a7d <|
  consChunk 288 0x800000000212236d31ac9eaa8000000001f06d09499301898000000001171a33c9e7a5d2 <|
  consChunk 288 0x80000000003400aca9c6cc348000000002ac0448cce9897b800000000060a9304da405fc <|
  consChunk 288 0x80000000000000011f690c3080000000000c2ba3aef3beef80000000013db46e90517283 <|
  0x80000000000a3a679ccbbf0b80000000000a390931e311818000000000000000070bcedb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4498` pass. -/
theorem node4498_first : firstCheck 4498 node4498 = true := by
  cega

/-- The fields `13` to `24` of the node `4498` pass. -/
theorem node4498_second : fieldsCheck 13 12 4498 node4498 = true := by
  cega

/-- The stored value of the node `4499`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4499 : ℕ :=
  consChunk 288 0x8000000000000169ea5285e98000000000000255154972357ffffffffffffcd3311e8294 <|
  consChunk 288 0x80000000000000f9a46888e67ffffffffffffedaec32d4727ffffffffffffee17709ea47 <|
  consChunk 288 0x7fffffffffffffa4cfed7db2800000000000002c7960d4347fffffffffffff72f8b9d64a <|
  consChunk 288 0x80000000000000309e51ca7c7fffffffffffff9f7788c8bd800000000000005d91d2fc45 <|
  consChunk 288 0x7fffffffffffffdf4033366d7fffffffffffffdf805364e080000000000000402fa1b40a <|
  consChunk 288 0x7fffffffffffffffbc4087f48000000000000026e85d1b4a800000000000001092a45e37 <|
  consChunk 288 0x8000000000000007a0dc4c7c80000000000000225be41acb7fffffffffffffdc11ba3272 <|
  consChunk 288 0x7fffffffffffffece294c3f7800000000000000ced7822e17fffffffffffffde1573b3d8 <|
  consChunk 288 0x80000003c6e1f44657ef84b68000000496a30022d8154b61800000000000000429587870 <|
  consChunk 288 0x80000000983afbd27a1cc03a8000000117a84ed743e33b468000000243161a60134ebb2d <|
  consChunk 288 0x80000000071c60cca09c1c9d800000003fdcb4c244644d7a8000000064ee3ba095fe953d <|
  consChunk 288 0x800000000be00a45070e2a1480000000179676bcdd23f33e800000002bcde35fc7203a51 <|
  consChunk 288 0x80000000044f168b05f6314e80000000071c48e53e78ea098000000003478b25d825dad7 <|
  consChunk 288 0x800000000454abc98013b1fc80000000002e9fecf61645b0800000000614c3144d59ac28 <|
  consChunk 288 0x80000000020ef3e8da0b7cf88000000001efc26ed05bf2e2800000000114ddbd1a2b7e0f <|
  consChunk 288 0x800000000032ea237640bed68000000002a848524e6526d8800000000061290dfc36f09a <|
  consChunk 288 0x800000000000000124b4f72a80000000000c20cc0063569480000000013c1a26cfa4c72c <|
  0x80000000000a391200a63ce180000000000a37a845d2bca08000000000000000071e2630

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4499` pass. -/
theorem node4499_first : firstCheck 4499 node4499 = true := by
  cega

/-- The fields `13` to `24` of the node `4499` pass. -/
theorem node4499_second : fieldsCheck 13 12 4499 node4499 = true := by
  cega

/-- The stored value of the node `4500`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4500 : ℕ :=
  consChunk 288 0x8000000000000158e8f5aaa0800000000000024069f3d3b27ffffffffffffce6e180b086 <|
  consChunk 288 0x80000000000000f2e29f6d727ffffffffffffee22b6feeb07ffffffffffffeec1e856690 <|
  consChunk 288 0x7fffffffffffffa951977d6c800000000000002a7010588b7fffffffffffff7929e0693c <|
  consChunk 288 0x800000000000002f619444677fffffffffffffa14cd7d0a6800000000000005b1fdc0625 <|
  consChunk 288 0x7fffffffffffffe176b554017fffffffffffffe0db2339d7800000000000003dd71ad609 <|
  consChunk 288 0x80000000000000001b0865848000000000000025abfd67558000000000000010c8ebd48b <|
  consChunk 288 0x80000000000000086195f57180000000000000220ffe028a7fffffffffffffdd15682b3b <|
  consChunk 288 0x7fffffffffffffedf2cf2222800000000000000ce88851357fffffffffffffdf3b97c4d8 <|
  consChunk 288 0x80000003c2439cd6bb7c309b8000000491001dfada2e0b718000000000000004be75e694 <|
  consChunk 288 0x80000000979b8b616bb744e38000000116aa321d59336cd68000000240c1d71832d52400 <|
  consChunk 288 0x800000000716069a925b9fb5800000003fab488ad0afdbdf800000006488dd65474db59d <|
  consChunk 288 0x800000000bd16f353b577f19800000001778ae247074f7cc800000002ba37818c8292ba9 <|
  consChunk 288 0x80000000044a136f15038e96800000000716d0c789000927800000000344639df481722e <|
  consChunk 288 0x80000000045143b118f4580380000000002e972ed67c0948800000000612a25653aea039 <|
  consChunk 288 0x80000000020bd0dd3ac4e1528000000001ef1b04aa1d4beb800000000112970ff5fddd74 <|
  consChunk 288 0x800000000031cde74d033da58000000002a49255d6954d47800000000061a2cccf6bb4ee <|
  consChunk 288 0x80000000000000012a1a990380000000000c20cda1aa2d8b80000000013a98a2297f17c4 <|
  0x80000000000a379f7161918d80000000000a362a42cbe09f800000000000000007309ebb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4500` pass. -/
theorem node4500_first : firstCheck 4500 node4500 = true := by
  cega

/-- The fields `13` to `24` of the node `4500` pass. -/
theorem node4500_second : fieldsCheck 13 12 4500 node4500 = true := by
  cega

/-- The stored value of the node `4501`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4501 : ℕ :=
  consChunk 288 0x8000000000000147c0ed7e19800000000000022b7bf3871c7ffffffffffffcfadedbb71c <|
  consChunk 288 0x80000000000000ec0bf30cb57ffffffffffffee979ee17617ffffffffffffef6d6f1e91b <|
  consChunk 288 0x7fffffffffffffadd7c7055480000000000000286276633e7fffffffffffff7f6ace3971 <|
  consChunk 288 0x800000000000002e1e94f83c7fffffffffffffa32a6228428000000000000058abd71c57 <|
  consChunk 288 0x7fffffffffffffe3af8db8837fffffffffffffe238b3d91c800000000000003b74991fa1 <|
  consChunk 288 0x800000000000000074804aec800000000000002470be5bee8000000000000010fdc4ea78 <|
  consChunk 288 0x800000000000000920f6dcca8000000000000021c2f48beb7fffffffffffffde1d5d9b9b <|
  consChunk 288 0x7fffffffffffffef04e318b7800000000000000cdcf98e3d7fffffffffffffe0699bf864 <|
  consChunk 288 0x80000003bdad58bb430e89a0800000048b5fa064555effcc800000000000000556015537 <|
  consChunk 288 0x8000000096fde8a7b7c80bc98000000115b033be0ba3e80b800000023e766af9b505e975 <|
  consChunk 288 0x80000000070fc33e90b594bd800000003f7ac0ea1362c060800000006424b3c29bc4cfa5 <|
  consChunk 288 0x800000000bc2fb34f3310b7a80000000175b32e0ed214ef1800000002b797abcf11fa339 <|
  consChunk 288 0x800000000445219c9038399780000000071184b5735caea28000000003414ded7e12f9cb <|
  consChunk 288 0x80000000044ddb1aa09587cf80000000002e8c1ad4c6d588800000000610989d77befbdf <|
  consChunk 288 0x800000000208baec69d0f5978000000001ee76c0cf2aea6b8000000001104780719affe1 <|
  consChunk 288 0x800000000030ac8a2579bd368000000002a0e35474dd13c080000000006215bbc23e5377 <|
  consChunk 288 0x80000000000000012f9a682280000000000c2b7ff0692b008000000001392fea8bfcd0b9 <|
  0x80000000000a360fdc04d25b80000000000a348f15734d858000000000000000074338b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4501` pass. -/
theorem node4501_first : firstCheck 4501 node4501 = true := by
  cega

/-- The fields `13` to `24` of the node `4501` pass. -/
theorem node4501_second : fieldsCheck 13 12 4501 node4501 = true := by
  cega

/-- The stored value of the node `4502`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4502 : ℕ :=
  consChunk 288 0x80000000000001367328e86480000000000002164c047f6f7ffffffffffffd0f28b5705e <|
  consChunk 288 0x80000000000000e520b52e4d7ffffffffffffef0d73b6bbb7fffffffffffff019f8e112d <|
  consChunk 288 0x7fffffffffffffb26206920b800000000000002650bdcb877fffffffffffff85bb146c44 <|
  consChunk 288 0x800000000000002cd55a046b7fffffffffffffa5102d3faf800000000000005635edf55c <|
  consChunk 288 0x7fffffffffffffe5ea5d9b357fffffffffffffe398f975338000000000000039084d9261 <|
  consChunk 288 0x8000000000000000c89179ef800000000000002336cb53338000000000000011310f2bbc <|
  consChunk 288 0x8000000000000009dec8ee3b80000000000000217493a1c07fffffffffffffdf29929b0d <|
  consChunk 288 0x7ffffffffffffff018801c70800000000000000ccac57ef37fffffffffffffe19f8767b3 <|
  consChunk 288 0x80000003b91fa95aa722865d8000000485c209b06d5d2db88000000000000005efb34890 <|
  consChunk 288 0x8000000096622c300f5bfdc38000000114ba78883fc93ebc800000023c34279fdfc6980d <|
  consChunk 288 0x80000000070998aa57d469a9800000003f4b2f0f43e1e1128000000063c1d5cbaf6ed7df <|
  consChunk 288 0x800000000bb4b1e303198cec80000000173e0bc91b656654800000002b4ff7449874725e <|
  consChunk 288 0x800000000440411f8e11042780000000070c681f96b8f31280000000033e4ba8ddb6ffbe <|
  consChunk 288 0x80000000044a72c3af19a90580000000002e7eb7ee5476a080000000060ea6ef8e40bd59 <|
  consChunk 288 0x800000000205b2e278e6ea738000000001edd5a71844a55a80000000010df09b2e89fcad <|
  consChunk 288 0x80000000002f869bcbc362de80000000029d3c8bd78e33f6800000000062811d634e1695 <|
  consChunk 288 0x80000000000000013534dd2880000000000c40adf3059e48800000000137e00e3dfcfdb0 <|
  0x80000000000a346326e59dc680000000000a32d6a3bc971d80000000000000000755f452

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4502` pass. -/
theorem node4502_first : firstCheck 4502 node4502 = true := by
  cega

/-- The fields `13` to `24` of the node `4502` pass. -/
theorem node4502_second : fieldsCheck 13 12 4502 node4502 = true := by
  cega

/-- The stored value of the node `4503`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4503 : ℕ :=
  consChunk 288 0x800000000000012500a045d58000000000000200daee66f27ffffffffffffd23be888216 <|
  consChunk 288 0x80000000000000de21397ce47ffffffffffffef842e32f997fffffffffffff0c7792c537 <|
  consChunk 288 0x7fffffffffffffb6efe23bec80000000000000243b1170647fffffffffffff8c1a433547 <|
  consChunk 288 0x800000000000002b85e89eff7fffffffffffffa6fe40e54d8000000000000053be46c1c7 <|
  consChunk 288 0x7fffffffffffffe826c710ed7fffffffffffffe4fbe5a41d80000000000000369268fa2d <|
  consChunk 288 0x8000000000000001172a909a8000000000000021fe4f1680800000000000001162ad846e <|
  consChunk 288 0x800000000000000a9ad3367d800000000000002124a42b117fffffffffffffe039fbfd79 <|
  consChunk 288 0x7ffffffffffffff12d517cf1800000000000000cb1e62d1c7fffffffffffffe2dd5d6727 <|
  consChunk 288 0x80000003b49b1616e48a8e6c800000048027df862146c89a80000000000000068b4475e9 <|
  consChunk 288 0x8000000095c871db535bfe278000000113c92a998d5ea3cc8000000239fb65e83e539227 <|
  consChunk 288 0x80000000070388f5279b1384800000003f1ca573fd4b213d8000000063605ca393c2f6c3 <|
  consChunk 288 0x800000000ba697251aed83868000000017214038033813b5800000002b26fa975d9a63c0 <|
  consChunk 288 0x80000000043b7215344d97108000000007077e9bcd5467ca80000000033b5e836d513c11 <|
  consChunk 288 0x8000000004470b97294aae6b80000000002e6f0e3b0fc13780000000060cce7e119f3b6d <|
  consChunk 288 0x800000000202b985b460e1028000000001ed37c72f9eff4d80000000010b93f66d506e01 <|
  consChunk 288 0x80000000002e5cb4d1868ab38000000002999f5504a68326800000000062e4387ca58134 <|
  consChunk 288 0x80000000000000013aea72fa80000000000c6016649bd295800000000136a913d17a5f46 <|
  0x80000000000a32994a99ad4880000000000a3100e5d9dd9d80000000000000000768d1d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4503` pass. -/
theorem node4503_first : firstCheck 4503 node4503 = true := by
  cega

/-- The fields `13` to `24` of the node `4503` pass. -/
theorem node4503_second : fieldsCheck 13 12 4503 node4503 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

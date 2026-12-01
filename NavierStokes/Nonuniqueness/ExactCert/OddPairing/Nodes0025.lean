/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0013
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `200` to `207` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `200` to `207`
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

* `node0200` to `node0207`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0200_first`, `_second` to `node0207_first`, `_second`: the two tests of a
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

/-- The stored value of the node `200`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0200 : ℕ :=
  consChunk 288 0x80000000000000291569337d800000000000003d2c179fed7fffffffffffffbe6df74830 <|
  consChunk 288 0x7ffffffffffffff7d6e40f2d7ffffffffffffffc6724a7e67fffffffffffffebe790b629 <|
  consChunk 288 0x80000000000000101721aeb67ffffffffffffff9bef26864800000000000000e1d6cb28b <|
  consChunk 288 0x7ffffffffffffffe379b811880000000000000074aa2ad0b7ffffffffffffff31e6ddbb7 <|
  consChunk 288 0x7ffffffffffffffa64073e927ffffffffffffffed5a865697ffffffffffffffebf7d3d72 <|
  consChunk 288 0x7ffffffffffffffa10b0aa0c800000000000000800eeb8478000000000000002dfac415a <|
  consChunk 288 0x8000000000000003f9decf768000000000000008b759f11d7ffffffffffffffa37c02435 <|
  consChunk 288 0x7ffffffffffffffe476387218000000000000004340463cf7ffffffffffffff9a7a3fadb <|
  consChunk 288 0x80000000028f1b8b8c8e492e8000000002f91ca3bcc1a6127ffffffffffffffca6c9fdf1 <|
  consChunk 288 0x800000000013ad28f80a39278000000000475801c5d04c6e8000000001278219fab4b448 <|
  consChunk 288 0x80000000000ce6e7408ae110800000000044d62ad3f8c8a280000000002e2128b5c5e248 <|
  consChunk 288 0x80000000000d1fecde9efb4e800000000028296aad74dcfa8000000000479fed9f42ba7f <|
  consChunk 288 0x800000000020f93bab333eb18000000000042fe75dbb2265800000000003094978e01e51 <|
  consChunk 288 0x80000000001711b6e7aba16080000000000538d10fc2efcb80000000001133027f274e3c <|
  consChunk 288 0x8000000000190f4c7d1b7c5280000000001513f5cb2b99ad800000000013f66c3427bd6a <|
  consChunk 288 0x8000000000080531419efe238000000000140efcb334477a80000000000a7e9aac1c47a8 <|
  consChunk 288 0x80000000000000001b4c0a3c80000000000621f5a252cd73800000000006e1b30ec11a3e <|
  0x80000000000049dd98eca9be8000000000004a8534f4db87800000000000000001b7d47e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `200` pass. -/
theorem node0200_first : firstCheck 200 node0200 = true := by
  cega

/-- The fields `13` to `24` of the node `200` pass. -/
theorem node0200_second : fieldsCheck 13 12 200 node0200 = true := by
  cega

/-- The stored value of the node `201`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0201 : ℕ :=
  consChunk 288 0x8000000000000028f376389a800000000000003d4198594f7fffffffffffffbe3ada38a7 <|
  consChunk 288 0x7ffffffffffffff7825e4b8e7ffffffffffffffcc236ca4b7fffffffffffffec30efe7e6 <|
  consChunk 288 0x80000000000000101cc25c9e7ffffffffffffff9b19eecf1800000000000000e5216177c <|
  consChunk 288 0x7ffffffffffffffe68c0c6f18000000000000007074b95807ffffffffffffff34716c9e3 <|
  consChunk 288 0x7ffffffffffffffa19bdce567ffffffffffffffebdc871a37fffffffffffffff13d55944 <|
  consChunk 288 0x7ffffffffffffff9ea60f41380000000000000082225c1da8000000000000002c18a2885 <|
  consChunk 288 0x8000000000000004042bc0818000000000000008b94b875b7ffffffffffffffa4fcc4477 <|
  consChunk 288 0x7ffffffffffffffe966a14c3800000000000000426d495697ffffffffffffff9df5b953a <|
  consChunk 288 0x8000000002902a48bfc589f38000000002fd0b9dab18ade17ffffffffffffffcc6016c47 <|
  consChunk 288 0x800000000013b57bf872da4b8000000000455a20e356304980000000012518bbc865a943 <|
  consChunk 288 0x80000000000d0272be96f094800000000045e75417aa61d680000000002f9768f922dccb <|
  consChunk 288 0x80000000000c48f47c3781ae800000000026ef92472c616f80000000004746acbbc74cd0 <|
  consChunk 288 0x80000000002116427fbcd76a8000000000043aeee133113b8000000000031b9431fa2226 <|
  consChunk 288 0x80000000001796cd22bf1d468000000000052f793d7e134e800000000012384fe2755963 <|
  consChunk 288 0x800000000018c82356eac6098000000000152380f633a330800000000014592b9c7e3132 <|
  consChunk 288 0x80000000000800b3c9c730088000000000130df75462236380000000000a8802b08f8dfa <|
  consChunk 288 0x80000000000000001b6b86fb8000000000061568841998a080000000000664de082a270b <|
  0x8000000000004a314e6ef79b8000000000004ad8d24b5ff0800000000000000001b97a60

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `201` pass. -/
theorem node0201_first : firstCheck 201 node0201 = true := by
  cega

/-- The fields `13` to `24` of the node `201` pass. -/
theorem node0201_second : fieldsCheck 13 12 201 node0201 = true := by
  cega

/-- The stored value of the node `202`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0202 : ℕ :=
  consChunk 288 0x8000000000000028cf7edc25800000000000003d54f12d397fffffffffffffbe09b34784 <|
  consChunk 288 0x7ffffffffffffff72e3559c57ffffffffffffffd1de9890d7fffffffffffffec7bbdef89 <|
  consChunk 288 0x80000000000000102074a10e7ffffffffffffff9a4e01682800000000000000e857cd37a <|
  consChunk 288 0x7ffffffffffffffe9a3ed6238000000000000006c2dd11c67ffffffffffffff3719de6f1 <|
  consChunk 288 0x7ffffffffffffff9d0fa679a7ffffffffffffffea64495b47fffffffffffffff67f807c6 <|
  consChunk 288 0x7ffffffffffffff9c65faab28000000000000008414778318000000000000002a3ced7ab <|
  consChunk 288 0x80000000000000040cc7b6048000000000000008b7c4f04b7ffffffffffffffa688ab1ea <|
  consChunk 288 0x7ffffffffffffffee655bf0f8000000000000004179a81627ffffffffffffffa19b252a5 <|
  consChunk 288 0x800000000291237780a4a134800000000300eb6145c4c7977ffffffffffffffce6a8d676 <|
  consChunk 288 0x800000000013cda3f0459bc080000000004361f40813ac18800000000122a20c407a116e <|
  consChunk 288 0x80000000000d1c9e877921d8800000000046f4218973ea5480000000003117c746242ba8 <|
  consChunk 288 0x80000000000b7adfc698dae7800000000025b3371df35bca800000000046e15ea5c3eb3d <|
  consChunk 288 0x80000000002131897b65aa988000000000045348e5c80e9380000000000333a4e025b8a3 <|
  consChunk 288 0x80000000001815b555706b8d800000000005273772aab6b680000000001340c18ada1dd6 <|
  consChunk 288 0x80000000001870a0fe0c23be800000000015322724cd5a37800000000014b24ca89f3c9e <|
  consChunk 288 0x800000000007fba86c813f238000000000120b424bd78e6280000000000a8e780b8b0418 <|
  consChunk 288 0x80000000000000001b8ab6288000000000060ab153c79d69800000000005f6ddadc7b39e <|
  0x8000000000004a8379e260078000000000004b2ae1e48bf2800000000000000001bb1d11

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `202` pass. -/
theorem node0202_first : firstCheck 202 node0202 = true := by
  cega

/-- The fields `13` to `24` of the node `202` pass. -/
theorem node0202_second : fieldsCheck 13 12 202 node0202 = true := by
  cega

/-- The stored value of the node `203`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0203 : ℕ :=
  consChunk 288 0x8000000000000028a945a20b800000000000003d65dcc3ef7fffffffffffffbddac74a8e <|
  consChunk 288 0x7ffffffffffffff6da49f5b17ffffffffffffffd7a6290c57fffffffffffffecc82a6b8e <|
  consChunk 288 0x80000000000000102255c0947ffffffffffffff998ac1a94800000000000000eb7bbc2c8 <|
  consChunk 288 0x7ffffffffffffffecbfd44dd80000000000000067d79e2157ffffffffffffff39de1cac6 <|
  consChunk 288 0x7ffffffffffffff989e05ddd7ffffffffffffffe8f21aa027fffffffffffffffbbbf4cea <|
  consChunk 288 0x7ffffffffffffff9a4c0994980000000000000085e3f8885800000000000000286869cea <|
  consChunk 288 0x800000000000000413b35b558000000000000008b2be08697ffffffffffffffa81fb9cd5 <|
  consChunk 288 0x7fffffffffffffff37087e43800000000000000406630b977ffffffffffffffa569a32f7 <|
  consChunk 288 0x8000000002920689c8fccb99800000000304bb280605cf1b7ffffffffffffffd08aa025c <|
  consChunk 288 0x800000000013f665f7a8f8fd800000000041704474854ca08000000001201e4a377fa561 <|
  consChunk 288 0x80000000000d357575e6ac5e800000000047fcc08c362d0b800000000032a2ac03f51c14 <|
  consChunk 288 0x80000000000ab621c37cd177800000000024752697abfd6f8000000000467086e5f92084 <|
  consChunk 288 0x8000000000214b0363c6232e8000000000047886f0a9af5c80000000000351663451b019 <|
  consChunk 288 0x8000000000188ddeb994a9d88000000000051ffb171ec90f8000000000144b28c53015fc <|
  consChunk 288 0x800000000018091e312a4fd58000000000153fedb6a458cd80000000001501397b0c5cba <|
  consChunk 288 0x800000000007f6649b7f7b3b8000000000110831981c4f7d80000000000a920bb30c89a6 <|
  consChunk 288 0x80000000000000001ba9978d8000000000060210addb1c428000000000059844dcc36687 <|
  0x8000000000004ad3f112b9288000000000004b7b3986fda2800000000000000001bcbc86

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `203` pass. -/
theorem node0203_first : firstCheck 203 node0203 = true := by
  cega

/-- The fields `13` to `24` of the node `203` pass. -/
theorem node0203_second : fieldsCheck 13 12 203 node0203 = true := by
  cega

/-- The stored value of the node `204`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0204 : ℕ :=
  consChunk 288 0x800000000000002880bf3b97800000000000003d744a692f7fffffffffffffbdae286999 <|
  consChunk 288 0x7ffffffffffffff6869f27a37ffffffffffffffdd7a16a6f7fffffffffffffed1639ee8c <|
  consChunk 288 0x800000000000001022695d0c7ffffffffffffff98d03378c800000000000000ee8d0ec67 <|
  consChunk 288 0x7ffffffffffffffefdee231580000000000000063733d6f37ffffffffffffff3cbd6acc0 <|
  consChunk 288 0x7ffffffffffffff94485fb4d7ffffffffffffffe7862581880000000000000000f139976 <|
  consChunk 288 0x7ffffffffffffff9858e9aa680000000000000087902dfa5800000000000000269ba0d85 <|
  consChunk 288 0x800000000000000418f2be9e8000000000000008aa38d5fc7ffffffffffffffa9c1c82f2 <|
  consChunk 288 0x7fffffffffffffff885f22d48000000000000003f33efe857ffffffffffffffa95fd56cd <|
  consChunk 288 0x800000000292d52ae6975f6f8000000003087c8bbc49847e7ffffffffffffffd2bebb5e0 <|
  consChunk 288 0x8000000000142fdd345aa15a80000000003f85e7a03657d580000000011d8edce9311249 <|
  consChunk 288 0x80000000000d4cdea8b2d8b1800000000049006cc0cc5f31800000000034377515b62484 <|
  consChunk 288 0x800000000009fb11534c376f80000000002335cc4d060c1f800000000045f3e8b09e3650 <|
  consChunk 288 0x80000000002162a6dc121f91800000000004aa4e4e849fb280000000000374d3a82e822c <|
  consChunk 288 0x800000000018fedf0722f7b480000000000519ba4f639ff08000000000155699cd14027b <|
  consChunk 288 0x800000000017923e88a2426d8000000000154cd8316ddefc80000000001545a08f542cea <|
  consChunk 288 0x800000000007f13b332a9aa28000000000100632d063aa8280000000000a92d91dd68b2c <|
  consChunk 288 0x80000000000000001bc82afe800000000005fbbabde47f1a8000000000054992a96fa35c <|
  0x8000000000004b22e4945ad68000000000004bca09c1ec3b800000000000000001be58b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `204` pass. -/
theorem node0204_first : firstCheck 204 node0204 = true := by
  cega

/-- The fields `13` to `24` of the node `204` pass. -/
theorem node0204_second : fieldsCheck 13 12 204 node0204 = true := by
  cega

/-- The stored value of the node `205`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0205 : ℕ :=
  consChunk 288 0x80000000000000285615d777800000000000003d8061c70e7fffffffffffffbd83b270e6 <|
  consChunk 288 0x7ffffffffffffff6335bdd8f7ffffffffffffffe357d72167fffffffffffffed65c369cf <|
  consChunk 288 0x80000000000000102098a17b7ffffffffffffff981f011b8800000000000000f189c5e66 <|
  consChunk 288 0x7fffffffffffffff300e233d8000000000000005f00b76567ffffffffffffff3fb86f044 <|
  consChunk 288 0x7ffffffffffffff900f43d8a7ffffffffffffffe6206940c800000000000000061ec04e5 <|
  consChunk 288 0x7ffffffffffffff968cbb67280000000000000089190240780000000000000024d6e5e9b <|
  consChunk 288 0x80000000000000041c8ce35b80000000000000089e41b4917ffffffffffffffab6e797f3 <|
  consChunk 288 0x7fffffffffffffffda30e4ec8000000000000003de42a7597ffffffffffffffad7bd8db9 <|
  consChunk 288 0x80000000029392e4ee2a5bc780000000030c332f75826e957ffffffffffffffd50520f2c <|
  consChunk 288 0x800000000014796ef6a4d74980000000003da39a9e1a95fd80000000011af60f40e5ce35 <|
  consChunk 288 0x80000000000d62a11570cdb9800000000049fd8544e748bc800000000035d47e6cf1b721 <|
  consChunk 288 0x80000000000949f9a598390a800000000021f54cc37d3fb58000000000456aa460e6d745 <|
  consChunk 288 0x800000000021786ea9a8ad08800000000004e8606fea75058000000000039dfea41c197a <|
  consChunk 288 0x800000000019686fabfdad5b80000000000514732e16bcdf800000000016626c50270778 <|
  consChunk 288 0x8000000000170ce6c4ee21ca80000000001558e85ca1d8ba8000000000157f70dbeb5f4b <|
  consChunk 288 0x800000000007ec78f10de19080000000000f06c4f606890c80000000000a910428cbd7c1 <|
  consChunk 288 0x80000000000000001be6705b800000000005f7d4cbfa261d8000000000050b2ee2103559 <|
  0x8000000000004b70d2ea6bd58000000000004c17d11373ec800000000000000001bff190

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `205` pass. -/
theorem node0205_first : firstCheck 205 node0205 = true := by
  cega

/-- The fields `13` to `24` of the node `205` pass. -/
theorem node0205_second : fieldsCheck 13 12 205 node0205 = true := by
  cega

/-- The stored value of the node `206`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0206 : ℕ :=
  consChunk 288 0x800000000000002829a0cf48800000000000003d8a7a5c107fffffffffffffbd5b12f9ef <|
  consChunk 288 0x7ffffffffffffff5e0c4abee7ffffffffffffffe93ac8d767fffffffffffffedb6778498 <|
  consChunk 288 0x80000000000000101cb749e57ffffffffffffff97785c5bb800000000000000f46e5a0e6 <|
  consChunk 288 0x7fffffffffffffff62626c8c8000000000000005a7f375047ffffffffffffff42d0ec301 <|
  consChunk 288 0x7ffffffffffffff8bf295b457ffffffffffffffe4c0baacd8000000000000000b44b5b51 <|
  consChunk 288 0x7ffffffffffffff94e72f4658000000000000008a7ee36df800000000000000231a66975 <|
  consChunk 288 0x80000000000000041e8ade2480000000000000088eed90857ffffffffffffffad253e0bc <|
  consChunk 288 0x80000000000000002c50174d8000000000000003c784e2b57ffffffffffffffb1bb5756d <|
  consChunk 288 0x80000000029444589b17c05d80000000030fe3f149da05057ffffffffffffffd75bf520a <|
  consChunk 288 0x800000000014d1e56ec0ee1680000000003bc9e11deea09380000000011856961aa1bd27 <|
  consChunk 288 0x80000000000d766e3338fab480000000004af1d247aaf2a780000000003777625253d276 <|
  consChunk 288 0x800000000008a329d8ed0952800000000020b3ae2618928a800000000044d378d2787709 <|
  consChunk 288 0x8000000000218c593dc80a138000000000053298bf4edc95800000000003cd0ce05c4e8f <|
  consChunk 288 0x800000000019ca640ec703f2800000000005102b018b73548000000000176e2b131eac0c <|
  consChunk 288 0x8000000000167a2946ae685e800000000015641eae8d85f9800000000015aec9e49a7418 <|
  consChunk 288 0x800000000007e862253d141b80000000000e0b6c4743ac6680000000000a8cb5e5598243 <|
  consChunk 288 0x80000000000000001c04678d800000000005f674c605a7ae800000000004dd6644214340 <|
  0x8000000000004bbe710bf8f68000000000004c65445045c7800000000000000001c18710

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `206` pass. -/
theorem node0206_first : firstCheck 206 node0206 = true := by
  cega

/-- The fields `13` to `24` of the node `206` pass. -/
theorem node0206_second : fieldsCheck 13 12 206 node0206 = true := by
  cega

/-- The stored value of the node `207`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0207 : ℕ :=
  consChunk 288 0x8000000000000027fbd274dd800000000000003d930879b37fffffffffffffbd33dbb1f3 <|
  consChunk 288 0x7ffffffffffffff58f2f09547ffffffffffffffef1d136837fffffffffffffee07f05268 <|
  consChunk 288 0x8000000000000010168d750c7ffffffffffffff96ddc194a800000000000000f7366977d <|
  consChunk 288 0x7fffffffffffffff94f48eb780000000000000055ed7458d7ffffffffffffff46093bc93 <|
  consChunk 288 0x7ffffffffffffff87f1d87817ffffffffffffffe366ce35c8000000000000001063aa1e4 <|
  consChunk 288 0x7ffffffffffffff9367b80448000000000000008bc290e2280000000000000021664223c <|
  consChunk 288 0x80000000000000041ef6aabf80000000000000087c5692b77ffffffffffffffaee55fcaf <|
  consChunk 288 0x80000000000000007e8bdc9e8000000000000003af1dcc8f7ffffffffffffffb61baefc8 <|
  consChunk 288 0x800000000294ee359796e6f780000000031393d3cef4a49a7ffffffffffffffd9c150182 <|
  consChunk 288 0x80000000001537ad19e874f9800000000039f8f1b1b4bcb9800000000115b2fed62a89e5 <|
  consChunk 288 0x80000000000d87f168cb113080000000004bdaec073c865e8000000000391d6493ebdc32 <|
  consChunk 288 0x80000000000806ff91c57e5280000000001f7105102be2a18000000000442d19bc5a423a <|
  consChunk 288 0x8000000000219e67a0a90a3480000000000588e01e7b24a2800000000004023016673926 <|
  consChunk 288 0x80000000001a249b2770831e8000000000050cec0b08e5488000000000187976761ccf71 <|
  consChunk 288 0x800000000015db2d672e284b8000000000156e7af621850a800000000015d3e3bb83104f <|
  consChunk 288 0x800000000007e5323d348e3c80000000000d15a4b8ea6e0a80000000000a86192cf7cb82 <|
  consChunk 288 0x80000000000000001c22108c800000000005f7a2f79ab2af800000000004c06748909814 <|
  0x8000000000004c0c7a39a30a8000000000004cb31eecd598800000000000000001c31927

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `207` pass. -/
theorem node0207_first : firstCheck 207 node0207 = true := by
  cega

/-- The fields `13` to `24` of the node `207` pass. -/
theorem node0207_second : fieldsCheck 13 12 207 node0207 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

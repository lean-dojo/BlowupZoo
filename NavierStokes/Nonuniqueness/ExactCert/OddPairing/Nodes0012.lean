/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0000
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `96` to `103` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `96` to `103`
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

* `node0096` to `node0103`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0096_first`, `_second` to `node0103_first`, `_second`: the two tests of a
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

/-- The stored value of the node `96`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0096 : ℕ :=
  consChunk 288 0x8000000000000019e3f97bfe800000000000001c7bc8e33e7fffffffffffffe517524514 <|
  consChunk 288 0x800000000000000f7811f83a7fffffffffffffed8bd50bff7fffffffffffffea23f71cb1 <|
  consChunk 288 0x7ffffffffffffff70b754f0380000000000000038b7e6e237ffffffffffffff4055c5930 <|
  consChunk 288 0x8000000000000002727d24d47ffffffffffffffd494d7f108000000000000005fe2ddf4e <|
  consChunk 288 0x8000000000000001745c034f8000000000000008e42dd8927fffffffffffffffbe1e4d31 <|
  consChunk 288 0x8000000000000000ad3943797ffffffffffffffb906e7f287ffffffffffffffec92e03da <|
  consChunk 288 0x7fffffffffffffff3280b9037ffffffffffffffb7cda78998000000000000000a6ce7c6f <|
  consChunk 288 0x8000000000000002d2bc34707ffffffffffffffc546195fd8000000000000003f6c4c742 <|
  consChunk 288 0x80000000013c95e5ae296bf780000000011b0db46afb95db800000000000000417dda62b <|
  consChunk 288 0x8000000000871b80d6bc1ed68000000000bd3375616fad8480000000010af891c2c74440 <|
  consChunk 288 0x8000000000056205b427098a80000000003af0d816b6ae4b80000000005fc90d3d39950d <|
  consChunk 288 0x80000000000a967d30b6f32b800000000014e50a94eedac98000000000243bbe8407baa5 <|
  consChunk 288 0x800000000023a795eabd2bec80000000000ac90ab72ee80e800000000005778c630a6c37 <|
  consChunk 288 0x8000000000123a04e1300b3480000000000147609a63ef2380000000000c8b401721872e <|
  consChunk 288 0x8000000000169245b50243a4800000000000f080f794ff248000000000068c9810ab0b6f <|
  consChunk 288 0x800000000008ddcde9e451fa800000000011ac4181bdf6028000000000015a72ba635c8b <|
  consChunk 288 0x80000000000000000a31d0fe800000000009b4e3ee73365780000000000b48cfaec2fd0c <|
  0x80000000000027b43937293c80000000000028340f6ac6bd800000000000000000e18692

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `96` pass. -/
theorem node0096_first : firstCheck 96 node0096 = true := by
  cega

/-- The fields `13` to `24` of the node `96` pass. -/
theorem node0096_second : fieldsCheck 13 12 96 node0096 = true := by
  cega

/-- The stored value of the node `97`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0097 : ℕ :=
  consChunk 288 0x800000000000001a4119a99c800000000000001cee5a8e2a7fffffffffffffe4a59a5411 <|
  consChunk 288 0x800000000000000f88b6fd837fffffffffffffed636e2d6c7fffffffffffffe9e266e027 <|
  consChunk 288 0x7ffffffffffffff727948c928000000000000003851b14737ffffffffffffff40aff368d <|
  consChunk 288 0x80000000000000024fbf08977ffffffffffffffd7cdad3308000000000000005d1ad470f <|
  consChunk 288 0x8000000000000001ac4315728000000000000008e54104c87fffffffffffffff808a9591 <|
  consChunk 288 0x8000000000000000e7610ee07ffffffffffffffb750a04c77ffffffffffffffef46bf214 <|
  consChunk 288 0x7fffffffffffffff036bee257ffffffffffffffb491e6c3d80000000000000008aa97e0f <|
  consChunk 288 0x8000000000000002d371e58e7ffffffffffffffc2268ac598000000000000004071a7d7a <|
  consChunk 288 0x800000000141553500f9fc2580000000011fc1fc0e65fd6380000000000000043f5ab6c7 <|
  consChunk 288 0x80000000008732e172079fc88000000000be81e9866be33680000000010e14595d667c76 <|
  consChunk 288 0x80000000000541fb159a149a800000000039ebc062e2b60d80000000005f1407e840576c <|
  consChunk 288 0x80000000000a7127d58d844d8000000000142a8eaf9169cc8000000000232d22d650682d <|
  consChunk 288 0x8000000000235a1a6f27faff80000000000b387b6556fe99800000000005495282abe4d9 <|
  consChunk 288 0x800000000012bd6b35154cc380000000000120dc9834c17380000000000d1ea2e98a2e5b <|
  consChunk 288 0x8000000000175282e6daccef800000000000e8a6d46ebf06800000000006c37b13a6773d <|
  consChunk 288 0x8000000000094f5996d30e57800000000011d04c7f2f6039800000000001752a34b88a14 <|
  consChunk 288 0x80000000000000000a5e6a7280000000000a062e4049b07580000000000b3232cf8fb9ff <|
  0x800000000000280ea5a6cefb800000000000288f95bc1b64800000000000000000e3d02f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `97` pass. -/
theorem node0097_first : firstCheck 97 node0097 = true := by
  cega

/-- The fields `13` to `24` of the node `97` pass. -/
theorem node0097_second : fieldsCheck 13 12 97 node0097 = true := by
  cega

/-- The stored value of the node `98`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0098 : ℕ :=
  consChunk 288 0x800000000000001a9d3eaceb800000000000001d605e442a7fffffffffffffe434303162 <|
  consChunk 288 0x800000000000000f975338be7fffffffffffffed3cbc41827fffffffffffffe9a22fb65a <|
  consChunk 288 0x7ffffffffffffff745f8ccce80000000000000037dec697d7ffffffffffffff412c93fc5 <|
  consChunk 288 0x80000000000000022bf87a917ffffffffffffffdb204f2ad8000000000000005a3112509 <|
  consChunk 288 0x8000000000000001e4a429b48000000000000008e559f9c37fffffffffffffff41df4f21 <|
  consChunk 288 0x800000000000000121b0c93b7ffffffffffffffb5a28e42d7fffffffffffffff20680422 <|
  consChunk 288 0x7ffffffffffffffed49948277ffffffffffffffb164d374880000000000000006de67f6d <|
  consChunk 288 0x8000000000000002d26afc7b7ffffffffffffffbf184b44c800000000000000415edae37 <|
  consChunk 288 0x8000000001460d4f8e9016388000000001247491070aa70a8000000000000004654b9388 <|
  consChunk 288 0x8000000000873976ae55f62f8000000000bfbf03a15b130280000000011121652bb5c0df <|
  consChunk 288 0x80000000000521dd7d663d86800000000038e0be596b493080000000005e51e06240e079 <|
  consChunk 288 0x80000000000a58563d809b648000000000137a730ccfb11a800000000022218667257210 <|
  consChunk 288 0x8000000000230acadffe5e7280000000000bb58d7b0f609c800000000005207a0280593e <|
  consChunk 288 0x8000000000133e7328d98b7b80000000000100c1f919739080000000000dba5fbf3fa4de <|
  consChunk 288 0x8000000000180e4a3585ab4f800000000000e3815d1f1e2580000000000702273b28a6d9 <|
  consChunk 288 0x800000000009bf62b6e99208800000000011ebc5760b798980000000000194d6f5e7a529 <|
  consChunk 288 0x80000000000000000a8b280180000000000a5231284319c780000000000b15f5fabf56d9 <|
  0x8000000000002865c41f536e80000000000028e7cc3e6890800000000000000000e6194c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `98` pass. -/
theorem node0098_first : firstCheck 98 node0098 = true := by
  cega

/-- The fields `13` to `24` of the node `98` pass. -/
theorem node0098_second : fieldsCheck 13 12 98 node0098 = true := by
  cega

/-- The stored value of the node `99`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0099 : ℕ :=
  consChunk 288 0x800000000000001af88b0da4800000000000001dd1f8c12f7fffffffffffffe3c2efdf97 <|
  consChunk 288 0x800000000000000fa40003587fffffffffffffed17a4d32a7fffffffffffffe963344c18 <|
  consChunk 288 0x7ffffffffffffff76687efa8800000000000000375fb6ba17ffffffffffffff41ca26f71 <|
  consChunk 288 0x8000000000000002073d2d8c7ffffffffffffffde8b004768000000000000005727577aa <|
  consChunk 288 0x80000000000000021d5e896c8000000000000008e4792e7b7fffffffffffffff023c3a4d <|
  consChunk 288 0x80000000000000015c06ded27ffffffffffffffb3fe030457fffffffffffffff4d101ef3 <|
  consChunk 288 0x7ffffffffffffffea622d7be7ffffffffffffffae48ae1ad8000000000000000508a95d6 <|
  consChunk 288 0x8000000000000002cf9953337ffffffffffffffbc1d4298a80000000000000042327dac7 <|
  consChunk 288 0x80000000014ac0db4a9ca1d680000000012927e957661a018000000000000004899517af <|
  consChunk 288 0x800000000087308500a4fe818000000000c0ec60de7b7b4080000000011421f63f8809dc <|
  consChunk 288 0x80000000000501c2eb5a4c5a800000000037d0a8830c324b80000000005d83aa58b097cd <|
  consChunk 288 0x80000000000a4bd7891672e2800000000012d4fc9d8d641780000000002119899a922ce5 <|
  consChunk 288 0x800000000022b9e0bcc0edb380000000000c3f766c8e2b8c800000000004fcf2eb2b2b8a <|
  consChunk 288 0x800000000013bc66808bf616800000000000e701821a385f80000000000e5d665b8bb72e <|
  consChunk 288 0x800000000018c428d76dadd5800000000000e11e4a0ffdfb80000000000747b7cb69cbc4 <|
  consChunk 288 0x80000000000a2cf6dff14fa8800000000011fe52276c187d800000000001b8f0a3655a90 <|
  consChunk 288 0x80000000000000000ab8080a80000000000a9838c175b24680000000000af45522a6a2fd <|
  0x80000000000028bac7004cb6800000000000293de54ca087800000000000000000e861e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `99` pass. -/
theorem node0099_first : firstCheck 99 node0099 = true := by
  cega

/-- The fields `13` to `24` of the node `99` pass. -/
theorem node0099_second : fieldsCheck 13 12 99 node0099 = true := by
  cega

/-- The stored value of the node `100`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0100 : ℕ :=
  consChunk 288 0x800000000000001b5335c4fc800000000000001e43646e187fffffffffffffe351a05f32 <|
  consChunk 288 0x800000000000000faee442967fffffffffffffecf3fe40cf7fffffffffffffe92545fe10 <|
  consChunk 288 0x7ffffffffffffff7891db7e280000000000000036d550bb07ffffffffffffff42867650f <|
  consChunk 288 0x8000000000000001e1a4e2217ffffffffffffffe20b98ad780000000000000053ffec5d5 <|
  consChunk 288 0x8000000000000002564cbfc18000000000000008e29e07c97ffffffffffffffec1c68e9d <|
  consChunk 288 0x8000000000000001963f16647ffffffffffffffb26484f2d7fffffffffffffff7a512099 <|
  consChunk 288 0x7ffffffffffffffe7822f0cf7ffffffffffffffab3fe4162800000000000000032998470 <|
  consChunk 288 0x8000000000000002caeda51d7ffffffffffffffb9375930280000000000000042eb06e2e <|
  consChunk 288 0x80000000014f7318e969636d80000000012ddf0f95dcc1278000000000000004ac1c8376 <|
  consChunk 288 0x800000000087194ec7d7c6d48000000000c20bcf5238b46e80000000011718bdc9289ef8 <|
  consChunk 288 0x800000000004e1b384ea9e0a800000000036bc061fb6ab8b80000000005caa48b5ba9c31 <|
  consChunk 288 0x80000000000a4b09375cd18680000000001239ed35909ffd800000000020155748851b21 <|
  consChunk 288 0x8000000000226795313c0f7b80000000000cd4fab44994cd800000000004de7f76765e28 <|
  consChunk 288 0x8000000000143667f9479b89800000000000d37ac7348d3580000000000f0649ad96d217 <|
  consChunk 288 0x800000000019727d11a39cd9800000000000e189c6d3353180000000000793149768fe3e <|
  consChunk 288 0x80000000000a971aed2aaeb980000000001207922dceeaed800000000001e0e20d879c64 <|
  consChunk 288 0x80000000000000000ae508f080000000000ad793fb42581180000000000acd93e140cc35 <|
  0x800000000000290f3c5e416b80000000000029936ef6c55b800000000000000000eaa9f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `100` pass. -/
theorem node0100_first : firstCheck 100 node0100 = true := by
  cega

/-- The fields `13` to `24` of the node `100` pass. -/
theorem node0100_second : fieldsCheck 13 12 100 node0100 = true := by
  cega

/-- The stored value of the node `101`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0101 : ℕ :=
  consChunk 288 0x800000000000001bad7d0820800000000000001eb4e3982e7fffffffffffffe2e000ef58 <|
  consChunk 288 0x800000000000000fb82b1b747fffffffffffffecd199f2d57fffffffffffffe8e8304384 <|
  consChunk 288 0x7ffffffffffffff7ad92f8498000000000000003640765c87ffffffffffffff435f15448 <|
  consChunk 288 0x8000000000000001bb4869ad7ffffffffffffffe59fd370f80000000000000050bd3fb00 <|
  consChunk 288 0x80000000000000028f4822fe8000000000000008dfc747507ffffffffffffffe80a4eb6d <|
  consChunk 288 0x8000000000000001d034eeab7ffffffffffffffb0d7aa8037fffffffffffffffa817ffb7 <|
  consChunk 288 0x7ffffffffffffffe4ab342327ffffffffffffffa84ce7efc8000000000000000141645e6 <|
  consChunk 288 0x8000000000000002c458c3f17ffffffffffffffb668681a98000000000000004386e87b5 <|
  consChunk 288 0x800000000154270d0730e5f98000000001329cdeb65bf0978000000000000004ccc85071 <|
  consChunk 288 0x800000000086f4c516b980408000000000c31ed26ff6974a80000000011a0825390723a3 <|
  consChunk 288 0x800000000004c1ab2351a0db800000000035a307120a157b80000000005bc643c85918ae <|
  consChunk 288 0x80000000000a55035644ae4b800000000011a8abfe6860b480000000001f14ba9dca56ad <|
  consChunk 288 0x800000000022142092eb9d1b80000000000d74a23abb19f9800000000004c4c52b210ee6 <|
  consChunk 288 0x800000000014ab8e419a719d800000000000c601ca21919a80000000000fb370343d207d <|
  consChunk 288 0x80000000001a179e465ee775800000000000e4ce573d8434800000000007e30e61591a8e <|
  consChunk 288 0x80000000000afcd9dabcc95b80000000001207302ac2bc608000000000020c11b5cd337b <|
  consChunk 288 0x80000000000000000b12291a80000000000b0f9febd2782880000000000aa202f1738d40 <|
  0x8000000000002964ba3855f780000000000029e9ff377d66800000000000000000ecf17e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `101` pass. -/
theorem node0101_first : firstCheck 101 node0101 = true := by
  cega

/-- The fields `13` to `24` of the node `101` pass. -/
theorem node0101_second : fieldsCheck 13 12 101 node0101 = true := by
  cega

/-- The stored value of the node `102`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0102 : ℕ :=
  consChunk 288 0x800000000000001c07973b2f800000000000001f26b0a6be7fffffffffffffe26dd846f8 <|
  consChunk 288 0x800000000000000fbff997c97fffffffffffffecb04fd2e27fffffffffffffe8abc598ce <|
  consChunk 288 0x7ffffffffffffff7d3c56f8a80000000000000035a1eb2897ffffffffffffff4451ec874 <|
  consChunk 288 0x8000000000000001943e71497ffffffffffffffe945a1fc78000000000000004d617bbec <|
  consChunk 288 0x8000000000000002c82ca4f48000000000000008dbf3ac997ffffffffffffffe3efafcb9 <|
  consChunk 288 0x800000000000000209c6132c7ffffffffffffffaf58f085d7fffffffffffffffd652dd2f <|
  consChunk 288 0x7ffffffffffffffe1dec037b7ffffffffffffffa572067fa7ffffffffffffffff503cfe0 <|
  consChunk 288 0x8000000000000002bbcd08ea7ffffffffffffffb3b229eab8000000000000004404b07cb <|
  consChunk 288 0x800000000158dec3d6f36fd6800000000137635400433d318000000000000004eb80f964 <|
  consChunk 288 0x800000000086c355aa9e3f548000000000c42643d39c923480000000011cf1b3cebf192e <|
  consChunk 288 0x800000000004a19ebe36761d80000000003485980867946d80000000005ad7be593cf021 <|
  consChunk 288 0x80000000000a68d63f06771d8000000000112086e8674d3a80000000001e1751b7253f45 <|
  consChunk 288 0x800000000021bfb9f074151680000000000e1cfa909a1601800000000004af64d15512d1 <|
  consChunk 288 0x8000000000151b02917b4169800000000000be662c03616b800000000010634e56ebefe9 <|
  consChunk 288 0x80000000001ab2086e4eedc5800000000000eaf4b5d70cac800000000008367f86016737 <|
  consChunk 288 0x80000000000b5d53bd7165c7800000000011fcf3556a571580000000000239eac9e25ac7 <|
  consChunk 288 0x80000000000000000b3f66f080000000000b3fd29f150ab880000000000a72052cae4dfb <|
  0x80000000000029bc76d963d98000000000002a42cc55107b800000000000000000ef3879

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `102` pass. -/
theorem node0102_first : firstCheck 102 node0102 = true := by
  cega

/-- The fields `13` to `24` of the node `102` pass. -/
theorem node0102_second : fieldsCheck 13 12 102 node0102 = true := by
  cega

/-- The stored value of the node `103`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0103 : ℕ :=
  consChunk 288 0x800000000000001c61a5590c800000000000001f98efc45a7fffffffffffffe1fb0270e4 <|
  consChunk 288 0x800000000000000fc66582997fffffffffffffec900880127fffffffffffffe86feb14bd <|
  consChunk 288 0x7ffffffffffffff7fb9e98d780000000000000034fa29c9e7ffffffffffffff455db4fa4 <|
  consChunk 288 0x80000000000000016c98c8a57ffffffffffffffecfb735ad80000000000000049ee2aac3 <|
  consChunk 288 0x800000000000000300dc15898000000000000008d722a5617ffffffffffffffdfce5c7e7 <|
  consChunk 288 0x800000000000000242d460357ffffffffffffffade99522b800000000000000004f1cc97 <|
  consChunk 288 0x7ffffffffffffffdf1e3650a7ffffffffffffffa2b1422577fffffffffffffffd565e580 <|
  consChunk 288 0x8000000000000002b13fb3ae7ffffffffffffffb1162fb65800000000000000446326ec0 <|
  consChunk 288 0x80000000015d9adb4a41aca680000000013c331fd4229961800000000000000508318c62 <|
  consChunk 288 0x80000000008684e20ea191d08000000000c52226c5e6d87280000000011fd5b5b6f35e83 <|
  consChunk 288 0x800000000004818484a70cec800000000033638eaa2580c1800000000059de8caf5d7d4e <|
  consChunk 288 0x80000000000a85cbe9790d52800000000010a0fe59b5c22f80000000001d1cd1b657d62d <|
  consChunk 288 0x8000000000216a96c6c8239780000000000eccd8074bb5d38000000000049e13c9104e9b <|
  consChunk 288 0x800000000015841c1de86802800000000000bc7a41738f7d800000000011149d96e437ab <|
  consChunk 288 0x80000000001b40815dae73a3800000000000f403b55716e68000000000088c69974c8f10 <|
  consChunk 288 0x80000000000bb7c99db7729b800000000011e8cd7f14f42180000000000269e49d58752d <|
  consChunk 288 0x80000000000000000b6cc0d880000000000b67c30bd5d6f080000000000a3e12cda8f024 <|
  0x8000000000002a1702453dce8000000000002a9e664e9682800000000000000000f17ee3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `103` pass. -/
theorem node0103_first : firstCheck 103 node0103 = true := by
  cega

/-- The fields `13` to `24` of the node `103` pass. -/
theorem node0103_second : fieldsCheck 13 12 103 node0103 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

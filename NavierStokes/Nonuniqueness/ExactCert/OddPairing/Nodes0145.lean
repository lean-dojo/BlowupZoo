/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0133
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1160` to `1167` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1160` to `1167`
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

* `node1160` to `node1167`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1160_first`, `_second` to `node1167_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1160`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1160 : ℕ :=
  consChunk 288 0x800000000000005568a09cce8000000000000182afff39957ffffffffffffe7e33379851 <|
  consChunk 288 0x80000000000000336dd65d7f7fffffffffffffa50fb9b0367fffffffffffff98c76b22f5 <|
  consChunk 288 0x7fffffffffffffe3563136f580000000000000179fc76e2b7fffffffffffffc69cee89d1 <|
  consChunk 288 0x8000000000000012569789ae7ffffffffffffff79f44fe408000000000000028f8b7abb2 <|
  consChunk 288 0x7ffffffffffffffcc200bb257ffffffffffffff2095c53628000000000000018dd31b792 <|
  consChunk 288 0x7ffffffffffffff68c1642d48000000000000014782390e87ffffffffffffffee0238ac1 <|
  consChunk 288 0x80000000000000020daf94f98000000000000000d28984867ffffffffffffff6ca0df0d7 <|
  consChunk 288 0x7ffffffffffffffe504912747ffffffffffffffd481769027ffffffffffffff09ea51ab6 <|
  consChunk 288 0x80000000000054f4b6fbbbef80000000000094d6f7dd985e8000000000000002b5e4434d <|
  consChunk 288 0x80000000000014ddf30172ba800000000000183f65c8cac2800000000000226d501b0892 <|
  consChunk 288 0x800000000000178c6c89c4148000000000001c4d38289c8d80000000000013098068ca0b <|
  consChunk 288 0x800000000000152d0aba33898000000000000fc799ddcacf8000000000000956900e1378 <|
  consChunk 288 0x800000000000004e358cc57c80000000000016b936ff5970800000000000024261b8baf0 <|
  consChunk 288 0x8000000000000760b54199ad800000000000009c22b40c128000000000001d768933b244 <|
  consChunk 288 0x80000000000015a2ffeb62d680000000000000bc5d7a80908000000000000b54b11ede3f <|
  consChunk 288 0x800000000000005648388ae88000000000000a9c286e036c80000000000004761865ef62 <|
  consChunk 288 0x8000000000000029efb795b5800000000000048ebc595957800000000000085ca3bcb507 <|
  0x800000000000046abb7ca13b80000000000022fb662931a7800000000000000039afdd98

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1160` pass. -/
theorem node1160_first : firstCheck 1160 node1160 = true := by
  cega

/-- The fields `13` to `24` of the node `1160` pass. -/
theorem node1160_second : fieldsCheck 13 12 1160 node1160 = true := by
  cega

/-- The stored value of the node `1161`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1161 : ℕ :=
  consChunk 288 0x800000000000005353519b79800000000000017ad019dbb47ffffffffffffe8703af8b2a <|
  consChunk 288 0x800000000000003280051fd07fffffffffffffa73328b0cd7fffffffffffff9ac942b9b7 <|
  consChunk 288 0x7fffffffffffffe3d3afcce8800000000000001741c6bb467fffffffffffffc80b0d3666 <|
  consChunk 288 0x8000000000000011e58d40dd7ffffffffffffff79f08962d8000000000000027efad4bee <|
  consChunk 288 0x7ffffffffffffffca61c155b7ffffffffffffff25b10022080000000000000182dfcbc83 <|
  consChunk 288 0x7ffffffffffffff6d7e20f178000000000000013eff6c5227ffffffffffffffeeb07780b <|
  consChunk 288 0x8000000000000001f3ffde3c8000000000000000f0266c587ffffffffffffff700f8cfa9 <|
  consChunk 288 0x7ffffffffffffffe442f6e257ffffffffffffffd584accf37ffffffffffffff10b7055bc <|
  consChunk 288 0x800000000000501ec96372b28000000000008c2eba4c0c3a80000000000000029cb5eff0 <|
  consChunk 288 0x80000000000013ba1edebd1380000000000016e7cd6f4e4e8000000000002081288ec3c7 <|
  consChunk 288 0x8000000000001661b2b30b488000000000001ad4810ae92680000000000012020e31334f <|
  consChunk 288 0x800000000000140e6fae48018000000000000ef303efd88780000000000008d39c3c1695 <|
  consChunk 288 0x800000000000004a014a71dc8000000000001594c53d40c38000000000000212e4f798ec <|
  consChunk 288 0x8000000000000705c0f9fc5c8000000000000090ace82fce8000000000001c0488dab16e <|
  consChunk 288 0x800000000000149837ee302b80000000000000b370c280238000000000000ac005e93825 <|
  consChunk 288 0x800000000000004fc839ae048000000000000a1a155151368000000000000443d9adb873 <|
  consChunk 288 0x800000000000002909fa21db80000000000004529393479a80000000000007f596a5fa7c <|
  0x800000000000044d3a80d5858000000000002283d91f0be880000000000000003900478e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1161` pass. -/
theorem node1161_first : firstCheck 1161 node1161 = true := by
  cega

/-- The fields `13` to `24` of the node `1161` pass. -/
theorem node1161_second : fieldsCheck 13 12 1161 node1161 = true := by
  cega

/-- The stored value of the node `1162`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1162 : ℕ :=
  consChunk 288 0x80000000000000514d9544c68000000000000173226f61007ffffffffffffe8f9a28e9b7 <|
  consChunk 288 0x8000000000000031995ac9077fffffffffffffa94732e6fe7fffffffffffff9cbd280980 <|
  consChunk 288 0x7fffffffffffffe44cee7a5d8000000000000016e69ce11b7fffffffffffffc96e9728b7 <|
  consChunk 288 0x800000000000001177c7dfc27ffffffffffffff79de3c1278000000000000026ee6f24be <|
  consChunk 288 0x7ffffffffffffffc8a2335597ffffffffffffff2aadc4953800000000000001783f7d1f6 <|
  consChunk 288 0x7ffffffffffffff72131de7480000000000000136b62b98e7ffffffffffffffef57f2293 <|
  consChunk 288 0x8000000000000001db07499d80000000000000010d9a19f57ffffffffffffff736a2bd1d <|
  consChunk 288 0x7ffffffffffffffe383c0c307ffffffffffffffd688c063f7ffffffffffffff175600012 <|
  consChunk 288 0x8000000000004b8353dbfc9480000000000083dc668ea93c800000000000000283d809a4 <|
  consChunk 288 0x800000000000129f0ed809a480000000000015a1370d74318000000000001ea4e2a131ae <|
  consChunk 288 0x800000000000154207fe2f908000000000001966f04813c3800000000000110720435f09 <|
  consChunk 288 0x80000000000012fb855284748000000000000e247ae9dce580000000000008572446d2a0 <|
  consChunk 288 0x8000000000000045f3226b17800000000000147988e9b67980000000000001e618a8724d <|
  consChunk 288 0x80000000000006ad162935c68000000000000085c6da10168000000000001a9f916a757a <|
  consChunk 288 0x8000000000001396a8a6a6e580000000000000aad279207e8000000000000a3093f433c3 <|
  consChunk 288 0x8000000000000049ba698ed6800000000000099bdd1250f58000000000000412ac071717 <|
  consChunk 288 0x800000000000002829d13e7c8000000000000418fb72dbb08000000000000791fe6fcca2 <|
  0x800000000000042fbade3f1c800000000000220df66eac408000000000000000385362ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1162` pass. -/
theorem node1162_first : firstCheck 1162 node1162 = true := by
  cega

/-- The fields `13` to `24` of the node `1162` pass. -/
theorem node1162_second : fieldsCheck 13 12 1162 node1162 = true := by
  cega

/-- The stored value of the node `1163`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1163 : ℕ :=
  consChunk 288 0x800000000000004f56d1412b800000000000016ba56dc9d37ffffffffffffe97f85efd60 <|
  consChunk 288 0x8000000000000030b97b26597fffffffffffffab4c67c2a57fffffffffffff9ea3a82e25 <|
  consChunk 288 0x7fffffffffffffe4c2311a6c80000000000000168e2b65fb7fffffffffffffcac7f1faf7 <|
  consChunk 288 0x80000000000000110d2753207ffffffffffffff79bfcd4ad8000000000000025f4b2a4a8 <|
  consChunk 288 0x7ffffffffffffffc6e2d3d2f7ffffffffffffff2f8cc2ddb8000000000000016deefca5c <|
  consChunk 288 0x7ffffffffffffff76823cb288000000000000012ea49c1587ffffffffffffffeff92e34e <|
  consChunk 288 0x8000000000000001c2bbc80280000000000000012ad824417ffffffffffffff76b141911 <|
  consChunk 288 0x7ffffffffffffffe2c7296347ffffffffffffffd78d1ad917ffffffffffffff1dc8b8a59 <|
  consChunk 288 0x800000000000471ea58474fa8000000000007bdffd10bdc880000000000000026b4e7a7e <|
  consChunk 288 0x800000000000118d4aab6562800000000000146a58fd01c28000000000001cd9411960a3 <|
  consChunk 288 0x800000000000142cf24539a28000000000001804ec5f229a8000000000001017d6f341e2 <|
  consChunk 288 0x80000000000011f3bd82b16f8000000000000d5c49b82cd180000000000007e0b1c249d6 <|
  consChunk 288 0x80000000000000420b75cf4b80000000000013678aaafdee80000000000001bbf1ad87d1 <|
  consChunk 288 0x8000000000000656cb9789ec800000000000007b6df73c5e8000000000001947262dac84 <|
  consChunk 288 0x800000000000129dfe41520680000000000000a280a6aa5b80000000000009a646291704 <|
  consChunk 288 0x8000000000000044174119258000000000000921825e77a680000000000003e295605a59 <|
  consChunk 288 0x80000000000000274f15b24e80000000000003e1d4ec2c0a8000000000000731c1e39ce5 <|
  0x8000000000000412ab3c5ad4800000000000219a1c751835800000000000000037a921ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1163` pass. -/
theorem node1163_first : firstCheck 1163 node1163 = true := by
  cega

/-- The fields `13` to `24` of the node `1163` pass. -/
theorem node1163_second : fieldsCheck 13 12 1163 node1163 = true := by
  cega

/-- The stored value of the node `1164`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1164 : ℕ :=
  consChunk 288 0x800000000000004d6e07dacf8000000000000164572512417ffffffffffffea020628d85 <|
  consChunk 288 0x800000000000002fdfbacbfb7fffffffffffffad43a9af977fffffffffffffa07da95b9a <|
  consChunk 288 0x7fffffffffffffe533fe01d38000000000000016383a32c97fffffffffffffcc17c91343 <|
  consChunk 288 0x8000000000000010a56e8d1e7ffffffffffffff799aa8968800000000000002501f3644f <|
  consChunk 288 0x7ffffffffffffffc527497a47ffffffffffffff344e8872b80000000000000163e8989f3 <|
  consChunk 288 0x7ffffffffffffff7acefa61f80000000000000126c7b64537fffffffffffffff095b0a06 <|
  consChunk 288 0x8000000000000001ab051926800000000000000147bc27a57ffffffffffffff79e535260 <|
  consChunk 288 0x7ffffffffffffffe20dc49bd7ffffffffffffffd89044a467ffffffffffffff24117596b <|
  consChunk 288 0x80000000000042ec2c547c23800000000000743a81728df180000000000000025328d129 <|
  consChunk 288 0x8000000000001085b4c4564a80000000000013417abb736a8000000000001b1f84cbb831 <|
  consChunk 288 0x8000000000001321e45246bf80000000000016af3989da1f8000000000000f32ffb469e3 <|
  consChunk 288 0x80000000000010f654cc73368000000000000c9afbf9267f800000000000076f9dc3a3e5 <|
  consChunk 288 0x800000000000003e49faec7e800000000000125f046e69ec80000000000001946f353629 <|
  consChunk 288 0x8000000000000603037b096f8000000000000071a35b003a80000000000017fa9faef06e <|
  consChunk 288 0x80000000000011adcc801b0b800000000000009a78d0c6c080000000000009211da4d0c0 <|
  consChunk 288 0x800000000000003ed6e1150780000000000008ab0f6270ab80000000000003b3a32bfa30 <|
  consChunk 288 0x800000000000002679a178f080000000000003acfd12274980000000000006d4c3701d12 <|
  0x80000000000003f5c0ab53b48000000000002127b6ed73b1800000000000000037017889

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1164` pass. -/
theorem node1164_first : firstCheck 1164 node1164 = true := by
  cega

/-- The fields `13` to `24` of the node `1164` pass. -/
theorem node1164_second : fieldsCheck 13 12 1164 node1164 = true := by
  cega

/-- The stored value of the node `1165`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1165 : ℕ :=
  consChunk 288 0x800000000000004b91fd6f13800000000000015d356972f07ffffffffffffea814753771 <|
  consChunk 288 0x800000000000002f0b3ba4397fffffffffffffaf2e0f4be27fffffffffffffa24c4b58c2 <|
  consChunk 288 0x7fffffffffffffe5a30586108000000000000015e4800d607fffffffffffffcd5ef42d69 <|
  consChunk 288 0x8000000000000010404e7c1e7ffffffffffffff7976276b180000000000000241587d634 <|
  consChunk 288 0x7ffffffffffffffc374a95f47ffffffffffffff38f38a0a38000000000000015a25065fa <|
  consChunk 288 0x7ffffffffffffff7efdd5bfb8000000000000011f1bb7cc77fffffffffffffff12f9c9d2 <|
  consChunk 288 0x800000000000000193c2427c80000000000000016411cea47ffffffffffffff7d0656a73 <|
  consChunk 288 0x7ffffffffffffffe158649fe7ffffffffffffffd990388ff7ffffffffffffff2a32fbc31 <|
  consChunk 288 0x8000000000003ee7328fb2688000000000006ced2affcd9980000000000000023b7e461a <|
  consChunk 288 0x8000000000000f893dc3e53e8000000000001224c0fa9d228000000000001978fd16825a <|
  consChunk 288 0x80000000000012204f0f908a8000000000001566b37056898000000000000e5748757066 <|
  consChunk 288 0x800000000000100273dbace48000000000000be12efd0c9580000000000007032bdeaa37 <|
  consChunk 288 0x800000000000003aadcfc6498000000000001160425f2098800000000000016f9272e70b <|
  consChunk 288 0x80000000000005b1e2908d938000000000000068698e856f80000000000016b9478956a8 <|
  consChunk 288 0x80000000000010c59f1a11b88000000000000092b8378e7980000000000008a1262c0e7b <|
  consChunk 288 0x8000000000000039f11a73598000000000000838900467bf8000000000000385e6bcaadb <|
  consChunk 288 0x8000000000000025a94fb86c800000000000037a4ff2a762800000000000067ae4efd0d8 <|
  0x80000000000003d9861a210180000000000020b72c32a1b38000000000000000365c59d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1165` pass. -/
theorem node1165_first : firstCheck 1165 node1165 = true := by
  cega

/-- The fields `13` to `24` of the node `1165` pass. -/
theorem node1165_second : fieldsCheck 13 12 1165 node1165 = true := by
  cega

/-- The stored value of the node `1166`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1166 : ℕ :=
  consChunk 288 0x8000000000000049c16b377280000000000001563e04375b7ffffffffffffeafd6d86926 <|
  consChunk 288 0x800000000000002e3b1437d57fffffffffffffb10cb93dd17fffffffffffffa410bb7f9d <|
  consChunk 288 0x7fffffffffffffe61000b76f800000000000001592aeb5b27fffffffffffffce9e544fb0 <|
  consChunk 288 0x800000000000000fdd74c9327ffffffffffffff795a128ee80000000000000232ebdf1f4 <|
  consChunk 288 0x7ffffffffffffffc1d0654477ffffffffffffff3d7c31952800000000000001509ca04a2 <|
  consChunk 288 0x7ffffffffffffff83137ebb8800000000000001179cbdb8e7fffffffffffffff1c932271 <|
  consChunk 288 0x80000000000000017cd0d16d80000000000000017fa025e87ffffffffffffff8014eb55f <|
  consChunk 288 0x7ffffffffffffffe0a7f1c067ffffffffffffffda8ad46b27ffffffffffffff3030229bd <|
  consChunk 288 0x8000000000003b0ba4902cdb80000000000065f8a6444998800000000000000224682cc7 <|
  consChunk 288 0x8000000000000e98a013226280000000000011128410436e80000000000017e6a840fc18 <|
  consChunk 288 0x8000000000001127b2f8d0e5800000000000142c09a1dc7a8000000000000d837af9e0ce <|
  consChunk 288 0x8000000000000f1753d8335b8000000000000b2f63869b00800000000000069aaa3dba20 <|
  consChunk 288 0x800000000000003735b851a1800000000000106b82c85c8d800000000000014d56f13617 <|
  consChunk 288 0x8000000000000563876b3536800000000000005fc2281fcc8000000000001582764f8e9b <|
  consChunk 288 0x8000000000000fe50b3bb8fa800000000000008b3c2ff1c680000000000008266977105c <|
  consChunk 288 0x80000000000000355d998f7d80000000000007ca0c448bec800000000000035970f3c23f <|
  consChunk 288 0x8000000000000024ddfcb71b8000000000000349abbc807080000000000006240b765ca2 <|
  0x80000000000003bd86e3050d8000000000002047d15b2c47800000000000000035b9b998

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1166` pass. -/
theorem node1166_first : firstCheck 1166 node1166 = true := by
  cega

/-- The fields `13` to `24` of the node `1166` pass. -/
theorem node1166_second : fieldsCheck 13 12 1166 node1166 = true := by
  cega

/-- The stored value of the node `1167`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1167 : ℕ :=
  consChunk 288 0x8000000000000047fb345d07800000000000014f6ee870b97ffffffffffffeb7699ab637 <|
  consChunk 288 0x800000000000002d6e7923377fffffffffffffb2e0a5d9b67fffffffffffffa5cc05db09 <|
  consChunk 288 0x7fffffffffffffe67b8e896e8000000000000015427fffc07fffffffffffffcfd6aecd46 <|
  consChunk 288 0x800000000000000f7c9b2a837ffffffffffffff794d105a480000000000000224cf99b4c <|
  consChunk 288 0x7ffffffffffffffc03f29db77ffffffffffffff41e8ed1d58000000000000014748b68ff <|
  consChunk 288 0x7ffffffffffffff8713fc4f88000000000000011047659587fffffffffffffff2644875d <|
  consChunk 288 0x8000000000000001661456a480000000000000019a35c4367ffffffffffffff83113ac67 <|
  consChunk 288 0x7ffffffffffffffdffd3da237ffffffffffffffdb7e4e7ce7ffffffffffffff360b63ffa <|
  consChunk 288 0x8000000000003756ae63c1d78000000000005f5c8a091ad280000000000000020dfc0619 <|
  consChunk 288 0x8000000000000db432da016880000000000010099ce854df8000000000001668f44b3f0e <|
  consChunk 288 0x8000000000001037ae50b0a480000000000012ff8fe045fb8000000000000cb6b503be86 <|
  consChunk 288 0x8000000000000e345f8ecac98000000000000a85dd03129580000000000006359280ca1c <|
  consChunk 288 0x8000000000000033e0643ea18000000000000f80dd723596800000000000012dadf49297 <|
  consChunk 288 0x800000000000051803e73d0a8000000000000057ac36996d8000000000001455adef2184 <|
  consChunk 288 0x8000000000000f0bbebf72bf8000000000000084026ae7d280000000000007b0e4f91f95 <|
  consChunk 288 0x80000000000000311479b624800000000000075f83dfe916800000000000032e4e8f27eb <|
  consChunk 288 0x80000000000000241785d1ea800000000000031af3b1067580000000000005d02226cbd0 <|
  0x80000000000003a21ca8d8e68000000000001fd9fed0a9cc800000000000000035198be3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1167` pass. -/
theorem node1167_first : firstCheck 1167 node1167 = true := by
  cega

/-- The fields `13` to `24` of the node `1167` pass. -/
theorem node1167_second : fieldsCheck 13 12 1167 node1167 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

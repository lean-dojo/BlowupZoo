/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0479
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3928` to `3935` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3928` to `3935`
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

* `node3928` to `node3935`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3928_first`, `_second` to `node3935_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3928`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3928 : ℕ :=
  consChunk 288 0x7ffffffffffffe1b63e01b417ffffffffffffdee4ff11a1880000000000002060f1793fd <|
  consChunk 288 0x7ffffffffffffee65ed805e9800000000000014b87c3a7eb800000000000018b95f700c2 <|
  consChunk 288 0x80000000000000b83e83b0497fffffffffffffb4d55797e980000000000000de3fe49d4f <|
  consChunk 288 0x7fffffffffffffc3c8489ed28000000000000068d8a1469e7fffffffffffff701e09705b <|
  consChunk 288 0x80000000000000469a88511c8000000000000023e7b11edf7fffffffffffffb0753bb798 <|
  consChunk 288 0x800000000000001cb815393a7fffffffffffffc33b5a6a787ffffffffffffffcdb82b009 <|
  consChunk 288 0x8000000000000008c8371e1a7fffffffffffffd4aff692778000000000000028531807f4 <|
  consChunk 288 0x8000000000000024072af98c800000000000000592b7fcc0800000000000002e3497520f <|
  consChunk 288 0x800000021697f2aa97b4a16180000001fdd0a7414b354a2b7ffffffffffffffb53b32b3c <|
  consChunk 288 0x80000000d6fbc02dd06a4da2800000012ea461c471c8d8ce80000001c1eda59bd1c246e0 <|
  consChunk 288 0x800000000b80e5f337ca11088000000063bc9ab0c167c3f4800000009d4b27eadb25162b <|
  consChunk 288 0x8000000018151266e5235b6b800000002c14219f0efc3855800000004629bbb783e2ed2a <|
  consChunk 288 0x800000000258e7b7c7bdcfdd800000000e87dd9b03b670b880000000083e634cbd2f1802 <|
  consChunk 288 0x80000000078fdc6ced83729580000000006b69cf97576600800000000b5e0e2b2ff862d0 <|
  consChunk 288 0x8000000004b4c8851485a108800000000302837edf9d95428000000002cc743db6538cbd <|
  consChunk 288 0x80000000006b4a92f7f8c31980000000048bc622ac28a016800000000075a936a4f1a112 <|
  consChunk 288 0x800000000000000008d2e04280000000004d472f48583b928000000002be5a15d36e9164 <|
  0x800000000003aec903a722aa800000000003ae523c7d2641800000000000000000cf28e3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3928` pass. -/
theorem node3928_first : firstCheck 3928 node3928 = true := by
  cega

/-- The fields `13` to `24` of the node `3928` pass. -/
theorem node3928_second : fieldsCheck 13 12 3928 node3928 = true := by
  cega

/-- The stored value of the node `3929`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3929 : ℕ :=
  consChunk 288 0x7ffffffffffffe22a77b3eea7ffffffffffffdf67202497780000000000001fe02f38cd5 <|
  consChunk 288 0x7ffffffffffffeea26f2a6ed8000000000000146e4a0b8778000000000000185d83aafed <|
  consChunk 288 0x80000000000000b60194565d7fffffffffffffb5c6fc462480000000000000db674ffc43 <|
  consChunk 288 0x7fffffffffffffc467f5cac98000000000000067b0d4c0e27fffffffffffff71c4ca0377 <|
  consChunk 288 0x8000000000000045d36bf3128000000000000023365252ea7fffffffffffffb14a612c5f <|
  consChunk 288 0x800000000000001c8a46b4f07fffffffffffffc40be546947ffffffffffffffd1f0bbcd5 <|
  consChunk 288 0x8000000000000008851975bf7fffffffffffffd52633bf298000000000000027a779d77b <|
  consChunk 288 0x800000000000002392ed71dc8000000000000005628530da800000000000002d9ce9e17c <|
  consChunk 288 0x800000020f0a27abceba371180000001f67c3a2193842e257ffffffffffffffb76e446f9 <|
  consChunk 288 0x80000000d451e76b8edbf27a800000012ab2fef1b10e9e0a80000001bbca8e57dd8806fe <|
  consChunk 288 0x800000000b60cdeffa0089798000000062a07a6c70f8f8fc800000009b71b5825f93b657 <|
  consChunk 288 0x8000000017d7bc89da095cd8800000002ba1e687c1bb07d180000000456bf63cf56ab1f6 <|
  consChunk 288 0x80000000024c9d311bb64381800000000e63201104e8e66d800000000829e50269aa6243 <|
  consChunk 288 0x8000000007790152a43086f2800000000067e26e66250efc800000000b403e1b4ac69bad <|
  consChunk 288 0x8000000004a8ac95e2e45c5e8000000002f6343d9721a1038000000002c50b706afda003 <|
  consChunk 288 0x800000000069737457857ed180000000047f2816d6cb7f37800000000072d09ead1f090b <|
  consChunk 288 0x800000000000000008a7d69b80000000004c6acbd549af508000000002b74f74b23794fd <|
  0x800000000003a468af4c6484800000000003a3f311b28eb3800000000000000000ccdb3b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3929` pass. -/
theorem node3929_first : firstCheck 3929 node3929 = true := by
  cega

/-- The fields `13` to `24` of the node `3929` pass. -/
theorem node3929_second : fieldsCheck 13 12 3929 node3929 = true := by
  cega

/-- The stored value of the node `3930`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3930 : ℕ :=
  consChunk 288 0x7ffffffffffffe29f4a9ac957ffffffffffffdfe9ca3667880000000000001f5ef5f1681 <|
  consChunk 288 0x7ffffffffffffeedf87db178800000000000014237e77e2a800000000000018010e6bc49 <|
  consChunk 288 0x80000000000000b3bccc7dd87fffffffffffffb6bba1a4f580000000000000d8863c2964 <|
  consChunk 288 0x7fffffffffffffc50acb2322800000000000006683f93add7fffffffffffff73723b5370 <|
  consChunk 288 0x80000000000000450920c4d18000000000000022856c888e7fffffffffffffb2237f32c5 <|
  consChunk 288 0x800000000000001c5a677ef97fffffffffffffc4de50b9407ffffffffffffffd6150ed02 <|
  consChunk 288 0x80000000000000084245711d7fffffffffffffd59e921eb48000000000000026fb1b0e9c <|
  consChunk 288 0x80000000000000231c8949798000000000000005328ce2a3800000000000002d031f5d9e <|
  consChunk 288 0x800000020772b82b5e2e42cc80000001ef1f8bed23ee14f47ffffffffffffffb99fb4763 <|
  consChunk 288 0x80000000d1a1e29ca796b4b08000000126b9f41df1fc71d180000001b59dcec71af30f35 <|
  consChunk 288 0x800000000b4052a43fb65b7480000000618108e022b6475580000000999353d34f745215 <|
  consChunk 288 0x80000000179994e36fb2fdfe800000002b2e2a752905194c8000000044abcd5a34754009 <|
  consChunk 288 0x8000000002405e254e9e0078800000000e3ddbad2b8f62028000000008151dc1c1b51b2d <|
  consChunk 288 0x800000000761dbcd9438b3228000000000646145d20394cd800000000b21f9760a4f8a69 <|
  consChunk 288 0x80000000049c38d95064606d8000000002e9cf00bb9c47ce8000000002bd73e06dedb8db <|
  consChunk 288 0x8000000000678105236d866180000000047234195e220a1780000000006fe6fe9a0247a8 <|
  consChunk 288 0x8000000000000000087d01b980000000004b7593c34f7c2b8000000002affd2f31da4e01 <|
  0x8000000000039a03392ab18c800000000003998ec6c658ed800000000000000000ca8d2d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3930` pass. -/
theorem node3930_first : firstCheck 3930 node3930 = true := by
  cega

/-- The fields `13` to `24` of the node `3930` pass. -/
theorem node3930_second : fieldsCheck 13 12 3930 node3930 = true := by
  cega

/-- The stored value of the node `3931`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3931 : ℕ :=
  consChunk 288 0x7ffffffffffffe314aaad6a07ffffffffffffe06cf05e72f80000000000001edd5224b6c <|
  consChunk 288 0x7ffffffffffffef1d307af70800000000000013d821e8277800000000000017a409ab620 <|
  consChunk 288 0x80000000000000b17071cd667fffffffffffffb7b32a733780000000000000d59d00cd76 <|
  consChunk 288 0x7fffffffffffffc5b0b544dd80000000000000655231d5ae7fffffffffffff75262a0839 <|
  consChunk 288 0x80000000000000443bbdc9e68000000000000021d5107f857fffffffffffffb3007d042c <|
  consChunk 288 0x800000000000001c287df18d7fffffffffffffc5b28390767ffffffffffffffda24b5810 <|
  consChunk 288 0x8000000000000007ffc44a747fffffffffffffd618ffd03380000000000000264e12e690 <|
  consChunk 288 0x8000000000000022a4182d40800000000000000502d4a1f2800000000000002c6752aa6d <|
  consChunk 288 0x80000001ffd22da2a330a18e80000001e7bb201b115f24957ffffffffffffffbbcf4e0ff <|
  consChunk 288 0x80000000ceebe7145ab2f5fa8000000122b98e462e99467380000001af67daec183894da <|
  consChunk 288 0x800000000b1f76ba799c898180000000605e5d35704402178000000097b028870112d379 <|
  consChunk 288 0x80000000175aa300b6c5b38e800000002ab8f8d91f59f7b58000000043e9518f05625cf7 <|
  consChunk 288 0x8000000002342b99f432e2e0800000000e1816ddbc73cf4080000000080010a11b31df6d <|
  consChunk 288 0x80000000074a6f54e6da6b41800000000060e7aae1f328ca800000000b034621d948d2bb <|
  consChunk 288 0x80000000048f71bca5b6ac508000000002dd552218da72d68000000002b5b130f7e4ebf0 <|
  consChunk 288 0x8000000000657402baf8fbef800000000464ed9eb88a639780000000006ced6a58191839 <|
  consChunk 288 0x80000000000000000852634580000000004a67a494f1a8368000000002a86583cf479343 <|
  0x8000000000038f9a4b68682b8000000000038f2705da7d60800000000000000000c83eb9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3931` pass. -/
theorem node3931_first : firstCheck 3931 node3931 = true := by
  cega

/-- The fields `13` to `24` of the node `3931` pass. -/
theorem node3931_second : fieldsCheck 13 12 3931 node3931 = true := by
  cega

/-- The stored value of the node `3932`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3932 : ℕ :=
  consChunk 288 0x7ffffffffffffe38a8bf48e77ffffffffffffe0f085cd77480000000000001e5b503888b <|
  consChunk 288 0x7ffffffffffffef5b61ec1d78000000000000138c3cc51aa800000000000017467f5b2b6 <|
  consChunk 288 0x80000000000000af1ccac9e37fffffffffffffb8ad79273f80000000000000d2abf63eac <|
  consChunk 288 0x7fffffffffffffc659a0508980000000000000641ba26ef17fffffffffffff76e061e316 <|
  consChunk 288 0x80000000000000436b5a57e18000000000000021254e6fc47fffffffffffffb3e141437c <|
  consChunk 288 0x800000000000001bf490c9a37fffffffffffffc68864cb767ffffffffffffffde1f4a38c <|
  consChunk 288 0x8000000000000007bd9ede4b7fffffffffffffd6956aee1c8000000000000025a0781810 <|
  consChunk 288 0x800000000000002229b398b98000000000000004d361baeb800000000000002bc99e621a <|
  consChunk 288 0x80000001f8291ad92735fd8580000001e04f82add457c2067ffffffffffffffbdfce003f <|
  consChunk 288 0x80000000cc302ebe64377306800000011eb2206698a847cc80000001a9292f0fc3388e91 <|
  consChunk 288 0x800000000afe3d296d3cd7a4800000005f3891148681c98b8000000095c85ce9bd8df91c <|
  consChunk 288 0x80000000171aef332b654e1d800000002a425e718fa2df0a80000000432495413db4b5bf <|
  consChunk 288 0x80000000022806968ce20dab800000000df1d89d16ee79b78000000007eac0ff0ba1e5d4 <|
  consChunk 288 0x800000000732bf924bf9232c80000000005d77036caa2da5800000000ae42a767692fc43 <|
  consChunk 288 0x8000000004825c02ce2deaae8000000002d0c806c2d629de8000000002adc74d1d28981b <|
  consChunk 288 0x8000000000634d64cced31c4800000000457584b83de8da3800000000069e51f0b4c2fd5 <|
  consChunk 288 0x80000000000000000827fced80000000004941504a3d2b738000000002a08ad7638e3a21 <|
  0x800000000003852fbd1709a680000000000384bda5fc191c800000000000000000c5efe4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3932` pass. -/
theorem node3932_first : firstCheck 3932 node3932 = true := by
  cega

/-- The fields `13` to `24` of the node `3932` pass. -/
theorem node3932_second : fieldsCheck 13 12 3932 node3932 = true := by
  cega

/-- The stored value of the node `3933`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3933 : ℕ :=
  consChunk 288 0x7ffffffffffffe400e34a7e07ffffffffffffe1747e962c480000000000001dd8fbb5c67 <|
  consChunk 288 0x7ffffffffffffef9a15902c68000000000000133fd6e3f93800000000000016e878bf347 <|
  consChunk 288 0x80000000000000acc21869f77fffffffffffffb9aa726ca980000000000000cfb36e5f87 <|
  consChunk 288 0x7fffffffffffffc7057a8d678000000000000062e06b58de7fffffffffffff78a0b336ce <|
  consChunk 288 0x8000000000000042980af9c78000000000000020763593f27fffffffffffffb4c5b59108 <|
  consChunk 288 0x800000000000001bbea521177fffffffffffffc75fddaf417ffffffffffffffe20461690 <|
  consChunk 288 0x80000000000000077bde605f7fffffffffffffd713c3b6bb8000000000000024f2604dd7 <|
  consChunk 288 0x8000000000000021ad73bc2e8000000000000004a43a0190800000000000002b2a1b3b13 <|
  consChunk 288 0x80000001f0780a90c638ac0080000001d8dd38550c3adf8d7ffffffffffffffc02832276 <|
  consChunk 288 0x80000000c96eee19a1c801e5800000011aa3f71ae9363afa80000001a2e23f84b3c4bc80 <|
  consChunk 288 0x800000000adca879759f40ca800000005e0fbaa1e568d72d8000000093dc15965a36529b <|
  consChunk 288 0x8000000016da809b08191b378000000029ca65ed245c2d8680000000425da7f35e2c46ca <|
  consChunk 288 0x80000000021bf0255cc508c7800000000dcb273099dcbbb28000000007d531c8f115eac4 <|
  consChunk 288 0x80000000071acffe82ade80980000000005a10bfe68f8385800000000ac4ac57bb29ad0b <|
  consChunk 288 0x800000000474fc6e71fa03ca8000000002c429220abb1eba8000000002a5ba1f8aa2f629 <|
  consChunk 288 0x8000000000610e6f8abbe3bc80000000044977c0e7781799800000000066cf927b91c253 <|
  consChunk 288 0x800000000000000007fdd05e800000000048032e76d16c228000000002986fa005e760db <|
  0x8000000000037ac5208b58d68000000000037a54397b6f6b800000000000000000c3a0ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3933` pass. -/
theorem node3933_first : firstCheck 3933 node3933 = true := by
  cega

/-- The fields `13` to `24` of the node `3933` pass. -/
theorem node3933_second : fieldsCheck 13 12 3933 node3933 = true := by
  cega

/-- The stored value of the node `3934`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3934 : ℕ :=
  consChunk 288 0x7ffffffffffffe477a6e11887ffffffffffffe1f8d0385ea80000000000001d565ec30a5 <|
  consChunk 288 0x7ffffffffffffefd945a8c1d800000000000012f2f71d54180000000000001689fdf99b5 <|
  consChunk 288 0x80000000000000aa609160757fffffffffffffbaa9fef58480000000000000ccb3af71a8 <|
  consChunk 288 0x7fffffffffffffc7b43662688000000000000061a0a62ae27fffffffffffff7a66f6f36b <|
  consChunk 288 0x8000000000000041c1df2002800000000000001fc7d3ea787fffffffffffffb5adc9381e <|
  consChunk 288 0x800000000000001b86bcdfc97fffffffffffffc838db41b97ffffffffffffffe5d37d2f8 <|
  consChunk 288 0x80000000000000073a8cfa1c7fffffffffffffd793fe2472800000000000002443dfda09 <|
  consChunk 288 0x80000000000000212f6ec5eb800000000000000475647da2800000000000002a88deed7d <|
  consChunk 288 0x80000001e8bf71397367afaf80000001d164b154a3732b557ffffffffffffffc250fc972 <|
  consChunk 288 0x80000000c6a84c055faa126c80000001168f4e7c36590890800000019c936b51b2708fcf <|
  consChunk 288 0x800000000ababa2a29f98b32800000005ce3e78b2fcc97db8000000091eb6ba2153c3c3a <|
  consChunk 288 0x8000000016995b79a1ca56dc80000000295115174c3f57708000000041949249cc1a8d0e <|
  consChunk 288 0x80000000020fe9538d9c7da6800000000da4070d7fb0e8098000000007bf64da513de28a <|
  consChunk 288 0x800000000702a38ad1849519800000000056b6505434779e800000000aa4d0688a8a6379 <|
  consChunk 288 0x800000000467576e35335c998000000002b779f736b062cc80000000029d8d481438aa91 <|
  consChunk 288 0x80000000005eb8b98fa1b2dc80000000043b4f6e716b47a7800000000063ae77e96906c8 <|
  consChunk 288 0x800000000000000007d3df4c800000000046ae235bb3a23980000000029016523f2c1713 <|
  0x800000000003705b6a7ac8d48000000000036febb5093fe1800000000000000000c15119

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3934` pass. -/
theorem node3934_first : firstCheck 3934 node3934 = true := by
  cega

/-- The fields `13` to `24` of the node `3934` pass. -/
theorem node3934_second : fieldsCheck 13 12 3934 node3934 = true := by
  cega

/-- The stored value of the node `3935`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3935 : ℕ :=
  consChunk 288 0x7ffffffffffffe4eece723697ffffffffffffe27d71d1ba380000000000001cd381f67cf <|
  consChunk 288 0x7fffffffffffff018ed7e09b800000000000012a5a3246568000000000000162b15def09 <|
  consChunk 288 0x80000000000000a7f8601b057fffffffffffffbbac0c3d4980000000000000c9acf1f268 <|
  consChunk 288 0x7fffffffffffffc865cb39f280000000000000605c6457547fffffffffffff7c33106ae2 <|
  consChunk 288 0x8000000000000040e8e01a53800000000000001f1a3638e77fffffffffffffb6997264c3 <|
  consChunk 288 0x800000000000001b4cd5f9207fffffffffffffc9134edc3c7ffffffffffffffe98c05fec <|
  consChunk 288 0x8000000000000006f9b62f947fffffffffffffd816129fa680000000000000239509bc4e <|
  consChunk 288 0x8000000000000020afb8b24d800000000000000446e9d1978000000000000029e5fbd1d8 <|
  consChunk 288 0x80000001e0ffa4a17b9e653d80000001c9e641e659a2f4fb7ffffffffffffffc476e27c5 <|
  consChunk 288 0x80000000c3dc5d162121e2c08000000112744c56a81835f580000001963cf486445cd11a <|
  consChunk 288 0x800000000a987258d8a34c14800000005bb51a2cd4310347800000008ff668b5e276a045 <|
  consChunk 288 0x8000000016578026de442b298000000028d66b24b02c93b18000000040c953b547922c45 <|
  consChunk 288 0x800000000203f33080b4f388800000000d7c7a1fc53d563e8000000007a95a972719ee08 <|
  consChunk 288 0x8000000006ea3c6978b919c88000000000536916cba4f467800000000a8499814204a001 <|
  consChunk 288 0x80000000045970dc83c8fc038000000002aabc197d9df3b780000000029543deca139b11 <|
  consChunk 288 0x80000000005c4e2423afdc5580000000042ce272ca22855480000000006083b931350604 <|
  consChunk 288 0x800000000000000007aa2b6a800000000045435b7870872080000000028781542ade0868 <|
  0x80000000000365f2b8bf0a868000000000036584367a471c800000000000000000bf0128

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3935` pass. -/
theorem node3935_first : firstCheck 3935 node3935 = true := by
  cega

/-- The fields `13` to `24` of the node `3935` pass. -/
theorem node3935_second : fieldsCheck 13 12 3935 node3935 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

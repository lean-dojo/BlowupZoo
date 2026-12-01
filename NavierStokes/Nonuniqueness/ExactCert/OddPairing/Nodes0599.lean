/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0587
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4792` to `4799` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4792` to `4799`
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

* `node4792` to `node4799`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4792_first`, `_second` to `node4799_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4792`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4792 : ℕ :=
  consChunk 288 0x7fffffffffff7a2f941828ad7ffffffffffec00b3c7bd73b800000000000e220e6785a68 <|
  consChunk 288 0x7fffffffffffc444fdac21198000000000006a5b13c2222680000000000056ed310a1b83 <|
  consChunk 288 0x800000000000337aabfed3007fffffffffffe595b4f23ecd8000000000002c4922313e69 <|
  consChunk 288 0x7ffffffffffff1610b62c31a800000000000184acd89b6d47fffffffffffe8a4f726d9a0 <|
  consChunk 288 0x80000000000009b731cc8e918000000000000c47c9a6bdfd7fffffffffffe948040029fd <|
  consChunk 288 0x8000000000000747789a3e767fffffffffffef9e141bbbf27ffffffffffffb3b8630d795 <|
  consChunk 288 0x80000000000003ae0f9536fd7ffffffffffff3e3360182f1800000000000067a7f1005a1 <|
  consChunk 288 0x8000000000000a1935abb4e680000000000004b991677ef8800000000000078179f0b5f3 <|
  consChunk 288 0x8000000ab7619ea82706a96480000005a53e88ea94e6350580000000000001d5aaa425bf <|
  consChunk 288 0x8000000168b8b96fbc9daa6980000001984612d81752a87c80000003f84048ac231238be <|
  consChunk 288 0x8000000011a91bdc2637d2878000000065fe738359e72a1680000000cb2a5053089d1b28 <|
  consChunk 288 0x800000001554fcf8d75eec39800000002a3c634db4405b168000000057a43e3e64efb879 <|
  consChunk 288 0x80000000078db0cb6d366fe380000000120c0c7668465c4680000000078673319b680b3f <|
  consChunk 288 0x80000000090fcee8559207d780000000004aa46f97b3715e8000000008a2c0c702c38721 <|
  consChunk 288 0x8000000005045c7d8c58f8cc80000000042ffc2587b77c3c800000000179c1a426614150 <|
  consChunk 288 0x800000000067d910721dea2980000000034f01c14ee26177800000000032eab1f18726c4 <|
  consChunk 288 0x800000000000027b44657f2f80000000001aa785459579228000000003204b7222035f46 <|
  0x80000000001a3db6694872eb80000000001a471e92ee334080000000000000013a1e808d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4792` pass. -/
theorem node4792_first : firstCheck 4792 node4792 = true := by
  cega

/-- The fields `13` to `24` of the node `4792` pass. -/
theorem node4792_second : fieldsCheck 13 12 4792 node4792 = true := by
  cega

/-- The stored value of the node `4793`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4793 : ℕ :=
  consChunk 288 0x7fffffffffff75c81bc7c96c7ffffffffffeb70995c7e7ea800000000000e88b9d031325 <|
  consChunk 288 0x7fffffffffffc285933554c38000000000006d918e631d0e80000000000059f690baa060 <|
  consChunk 288 0x80000000000034e8397708777fffffffffffe4d26d12575d8000000000002e0d179ca150 <|
  consChunk 288 0x7ffffffffffff0df79db1508800000000000195550bedead7fffffffffffe7f476b567be <|
  consChunk 288 0x8000000000000a0c394ee8da8000000000000cb32153a9977fffffffffffe8d7708bb560 <|
  consChunk 288 0x80000000000007ab999d0ff47fffffffffffef0188003cb07ffffffffffffb29f8a1297f <|
  consChunk 288 0x80000000000003eeedde9a6d7ffffffffffff3b795f3279c80000000000006b3102ab10c <|
  consChunk 288 0x8000000000000a69e88054bd80000000000004ac3600042880000000000007d211a674df <|
  consChunk 288 0x8000000adb9d3f69922bf33480000005b6a9decebf42f33280000000000001f26f3f4395 <|
  consChunk 288 0x800000016cebfc3ea5234ddf800000019b961bc0b8ad691e80000003fed50c1cb6b6cb94 <|
  consChunk 288 0x8000000011f2e9f2cf39559180000000670764fb0217aa9a80000000cc3f738d32c1528c <|
  consChunk 288 0x8000000015b2c8b6cf9a4a36800000002a60730710bbe904800000005879c061639d25ac <|
  consChunk 288 0x80000000079e19422328397280000000122232b98cda271280000000079f53e6bf8320eb <|
  consChunk 288 0x8000000009364cf6286ad56d80000000004b38f793a81e508000000008a61e83f8ad59a3 <|
  consChunk 288 0x8000000005052b3a2d6adbe0800000000434654e25f2ce3b80000000018574dc983a2ee7 <|
  consChunk 288 0x800000000066132976dbfb058000000003557d645258817a8000000000367fcad00139b4 <|
  consChunk 288 0x800000000000028d1156bf8980000000001bbe51b83fa1f580000000032dd7338fbd8eb7 <|
  0x80000000001a711c0b515df880000000001a79092ce2240a80000000000000014008c831

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4793` pass. -/
theorem node4793_first : firstCheck 4793 node4793 = true := by
  cega

/-- The fields `13` to `24` of the node `4793` pass. -/
theorem node4793_second : fieldsCheck 13 12 4793 node4793 = true := by
  cega

/-- The stored value of the node `4794`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4794 : ℕ :=
  consChunk 288 0x7fffffffffff714f3a8db20a7ffffffffffeade5cfc3f85b800000000000ef14e1dcbfc4 <|
  consChunk 288 0x7fffffffffffc0c03b964f4880000000000070d4337c8bc08000000000005d0cbb3a0a06 <|
  consChunk 288 0x800000000000365917ee8f647fffffffffffe40d65a0cf7c8000000000002fdab54c1b2d <|
  consChunk 288 0x7ffffffffffff05d50b19c7f8000000000001a65f0a266677fffffffffffe74053275730 <|
  consChunk 288 0x8000000000000a64a5b994d88000000000000d2026a66d677fffffffffffe867f3510efe <|
  consChunk 288 0x8000000000000810d317c8877fffffffffffee61cf3fdaeb7ffffffffffffb19aa6996fd <|
  consChunk 288 0x80000000000004306fbe46e57ffffffffffff38e04869d8680000000000006ecd2e98763 <|
  consChunk 288 0x8000000000000aba50526711800000000000049c4073e02d80000000000008264bf4c8c9 <|
  consChunk 288 0x8000000afff37db595e60cb280000005c841ae5ff5e073fd800000000000020dd6483973 <|
  consChunk 288 0x8000000171223ae26dc1a486800000019eeda28d6ac2604b80000004057074631be927d6 <|
  consChunk 288 0x80000000123c939b094705cb8000000068159a9ec160deaf80000000cd53bf9e7e3f51d1 <|
  consChunk 288 0x80000000161301090f6894df800000002a8516dbd9b3c5ad80000000594d0a9942cc9770 <|
  consChunk 288 0x8000000007ae97d1c3501d41800000001236d85381efcdf58000000007b7f813239c1dd5 <|
  consChunk 288 0x80000000095d8a1bc3af565680000000004bae8e1814c3b78000000008a9ffe9271e6808 <|
  consChunk 288 0x800000000505360cc0107b54800000000438cf8f0da463008000000001915ccdba93f63a <|
  consChunk 288 0x8000000000642353a12b19a680000000035c8f5dad2cc2b380000000003a3c887926c741 <|
  consChunk 288 0x800000000000029f57cd0e4280000000001cd8bd56f5147c80000000033b1ee33116d7e9 <|
  0x80000000001aa50010032bfb80000000001aab627f382007800000000000000146007aae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4794` pass. -/
theorem node4794_first : firstCheck 4794 node4794 = true := by
  cega

/-- The fields `13` to `24` of the node `4794` pass. -/
theorem node4794_second : fieldsCheck 13 12 4794 node4794 = true := by
  cega

/-- The stored value of the node `4795`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4795 : ℕ :=
  consChunk 288 0x7fffffffffff6cc5aaa97a6a7ffffffffffea4a14be85a6a800000000000f5bc09ba592a <|
  consChunk 288 0x7fffffffffffbef5456d284e800000000000742284bf0e19800000000000602f3d0954ba <|
  consChunk 288 0x80000000000037ccf91542757fffffffffffe346ce5f599c80000000000031b1d29db576 <|
  consChunk 288 0x7fffffffffffefdabf75b8fb8000000000001b7c903b2f5b7fffffffffffe68890d63d0c <|
  consChunk 288 0x8000000000000ac091f5a2788000000000000d8ec47b0e007fffffffffffe7f9ad32da8b <|
  consChunk 288 0x8000000000000876f93781eb7fffffffffffedbf0725b52f7ffffffffffffb0aac8686f6 <|
  consChunk 288 0x8000000000000472722d981f7ffffffffffff366903b2c1a8000000000000727c04f4772 <|
  consChunk 288 0x8000000000000b0a3b93fc418000000000000489ab067170800000000000087e3b60f456 <|
  consChunk 288 0x8000000b2458d5efb119b8c880000005da01c4b1136d14128000000000000227b8413f18 <|
  consChunk 288 0x80000001755a1219425a917880000001a24b928dc19530b9800000040c1036dfe352b412 <|
  consChunk 288 0x800000001285f8c89691d11a800000006928d6745847c1d080000000ce66d3bce7c3b39f <|
  consChunk 288 0x8000000016758f40af4d59aa800000002aaa4d36ab6245f8800000005a1dc3b70c161600 <|
  consChunk 288 0x8000000007bf261eb4c8e988800000001249f7aa78ad66e28000000007d04ed8f0a4d52d <|
  consChunk 288 0x80000000098578841ce6075b80000000004c04c495ad179c8000000008ae6a9675268368 <|
  consChunk 288 0x8000000005048142f4c0d45680000000043d3a22705b45b480000000019d6f40bf66bf35 <|
  consChunk 288 0x8000000000620d8b2e1bb5208000000003643c71eb22fcbc80000000003e1ce18d503e34 <|
  consChunk 288 0x80000000000002b21a4b403280000000001df3b6c1c46c8f80000000034815fba72dbc93 <|
  0x80000000001ad96093d71cd980000000001ade283afc78ba80000000000000014c0536b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4795` pass. -/
theorem node4795_first : firstCheck 4795 node4795 = true := by
  cega

/-- The fields `13` to `24` of the node `4795` pass. -/
theorem node4795_second : fieldsCheck 13 12 4795 node4795 = true := by
  cega

/-- The stored value of the node `4796`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4796 : ℕ :=
  consChunk 288 0x7fffffffffff682c34bc96457ffffffffffe9b3d88f12a1e800000000000fc8054249b19 <|
  consChunk 288 0x7fffffffffffbd25048c3dcc800000000000777bf9cde6d1800000000000635d99044767 <|
  consChunk 288 0x80000000000039438a91bc6e7fffffffffffe27ed9d3fb6a800000000000339241468e7f <|
  consChunk 288 0x7fffffffffffef57f7d532c88000000000001c990e502f057fffffffffffe5cd357bd4d2 <|
  consChunk 288 0x8000000000000b201858a38f8000000000000dfee403d6267fffffffffffe78cbea31c4d <|
  consChunk 288 0x80000000000008ddddce417c7fffffffffffed19503441127ffffffffffffafd0f71ca74 <|
  consChunk 288 0x80000000000004b4d069286c7ffffffffffff341455178798000000000000763d081157d <|
  consChunk 288 0x8000000000000b5977788a1980000000000004747267b65f80000000000008d9f0412a74 <|
  consChunk 288 0x8000000b48c13769192740b680000005ebe59de2a4a84689800000000000023fedc2a153 <|
  consChunk 288 0x800000017992102e04e6c61180000001a5aecbe276eb4dd28000000412b1f73f48a490a1 <|
  consChunk 288 0x8000000012cef8839e9f7015800000006a40d553c1fc4c6d80000000cf784e785423a7dd <|
  consChunk 288 0x8000000016da59dc888b4e8e800000002ad014992e781395800000005aeb91c5a19cf019 <|
  consChunk 288 0x8000000007cfbd86ef9b82d980000000125b8c7636135c0e8000000007e847370c643291 <|
  consChunk 288 0x8000000009ae090f590c052e80000000004c3b5862d94ce08000000008b3642a8434501a <|
  consChunk 288 0x8000000005031218ad60bab9800000000441a44079bb4a358000000001a9a16a0f60b65c <|
  consChunk 288 0x80000000005fd60e1fb2fe5780000000036c8922109bf2cc8000000000421c6e3bd2bb29 <|
  consChunk 288 0x80000000000002c55b57ad2680000000001f0c3d0c2ff059800000000354b023809d60f6 <|
  0x80000000001b0e3b71b29ed380000000001b1157cde3948580000000000000015217259b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4796` pass. -/
theorem node4796_first : firstCheck 4796 node4796 = true := by
  cega

/-- The fields `13` to `24` of the node `4796` pass. -/
theorem node4796_second : fieldsCheck 13 12 4796 node4796 = true := by
  cega

/-- The stored value of the node `4797`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4797 : ℕ :=
  consChunk 288 0x7fffffffffff6383b228fd857ffffffffffe91bc2582c6f28000000000010360e8b11788 <|
  consChunk 288 0x7fffffffffffbb4fd3cd59e18000000000007adffe37ade5800000000000669746373f3e <|
  consChunk 288 0x8000000000003abc7487e5a67fffffffffffe1b5bdd94f06800000000000357bcb8d11c4 <|
  consChunk 288 0x7fffffffffffeed52e4084538000000000001dbb44381aef7fffffffffffe50e499cc66b <|
  consChunk 288 0x8000000000000b8351b2c7a28000000000000e706ccfe7807fffffffffffe721487076ea <|
  consChunk 288 0x80000000000009454fcb99457fffffffffffec70cea1b8437ffffffffffffaf0e2aba1cc <|
  consChunk 288 0x80000000000004f76458abb57ffffffffffff31e2e31498480000000000007a0fac7e812 <|
  consChunk 288 0x8000000000000ba7cffccbb6800000000000045c9625d61b8000000000000939783b4287 <|
  consChunk 288 0x8000000b6d1ffd4562f0575480000005fde85c65c1b44db480000000000002564f699381 <|
  consChunk 288 0x800000017dc8b2dc7224d1a580000001a91621df7178d0ec800000041953460cbdb5e087 <|
  consChunk 288 0x80000000131770c5fa04bf70800000006b5d4dfc5c9e1d0b80000000d087cce5490ca453 <|
  consChunk 288 0x800000001741441e9eba83f6800000002af66b4c0bf649f8800000005bb619586aaaebfa <|
  consChunk 288 0x8000000007e05726fb3cbcc480000000126b938ab9430b6e8000000007ffd00080ee5670 <|
  consChunk 288 0x8000000009d72b394e94412580000000004c523ab05c5fcd8000000008b8f2290eb9bf73 <|
  consChunk 288 0x800000000500ee9d23e088a58000000004460d1f58b31c668000000001b5e7e6644b0c9f <|
  consChunk 288 0x80000000005d81581463c2b480000000037579956f735b9280000000004636739bdb612d <|
  consChunk 288 0x80000000000002d91d7bec158000000000201f6683b6ff09800000000360e141d558209b <|
  0x80000000001b438e40c258f380000000001b44ee6028771580000000000000015835075c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4797` pass. -/
theorem node4797_first : firstCheck 4797 node4797 = true := by
  cega

/-- The fields `13` to `24` of the node `4797` pass. -/
theorem node4797_second : fieldsCheck 13 12 4797 node4797 = true := by
  cega

/-- The stored value of the node `4798`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4798 : ℕ :=
  consChunk 288 0x7fffffffffff5ecd0f108d9c7ffffffffffe881ee27020c38000000000010a5cd49b47c2 <|
  consChunk 288 0x7fffffffffffb97616a46be08000000000007e4defb7d2dd80000000000069dbadfdc895 <|
  consChunk 288 0x8000000000003c375854cc347fffffffffffe0ebb414d087800000000000376e32b93210 <|
  consChunk 288 0x7fffffffffffee529a743c6e8000000000001ee304cd7ad37fffffffffffe44bd9c7f307 <|
  consChunk 288 0x8000000000000bea5473f1588000000000000ee344d34e597fffffffffffe6b76c758ba9 <|
  consChunk 288 0x80000000000009ad1acbddee7fffffffffffebc5aac31f6b7ffffffffffffae6344f66c9 <|
  consChunk 288 0x800000000000053a06f01c4f7ffffffffffff2fd53bfe17980000000000007df359240fb <|
  consChunk 288 0x8000000000000bf50ff76eb780000000000004421911c481800000000000099cddcc956a <|
  consChunk 288 0x8000000b9167e91f962cfb44800000061004c0f3b5f8f797800000000000026ab5cef3aa <|
  consChunk 288 0x8000000181fc656a92d3b2cc80000001ac80595ca88a641a800000041ff19f31cc52c8b5 <|
  consChunk 288 0x80000000135f3e62e5b7a92e800000006c7df019e8d88dd980000000d194e9c7f3f9e141 <|
  consChunk 288 0x8000000017aa2da0b68ac834800000002b1d4f0a1ac69d75800000005c7cfceef033db47 <|
  consChunk 288 0x8000000007f0ebdefcfa2fbe80000000127a0aabea5effcc800000000816d7d52877a331 <|
  consChunk 288 0x800000000a00cd028f25d22780000000004c4996561fce268000000008bf19dd7196b3bf <|
  consChunk 288 0x8000000004fe1d99dd9f3f3a80000000044a73f2b2ead3d08000000001c236b811346f57 <|
  consChunk 288 0x80000000005b141ab8f727a780000000037f1181979e5ecf80000000004a65f084f4132e <|
  consChunk 288 0x80000000000002ed634495348000000000212a6787db5b5880000000036c9d934259f0b9 <|
  0x80000000001b79565227a17080000000001b78e8d23e553980000000000000015e6cfcc2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4798` pass. -/
theorem node4798_first : firstCheck 4798 node4798 = true := by
  cega

/-- The fields `13` to `24` of the node `4798` pass. -/
theorem node4798_second : fieldsCheck 13 12 4798 node4798 = true := by
  cega

/-- The stored value of the node `4799`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4799 : ℕ :=
  consChunk 288 0x7fffffffffff5a094b7a65ce7ffffffffffe7e67a42483e6800000000001117309352788 <|
  consChunk 288 0x7fffffffffffb7983a11b56680000000000081c51d26f4498000000000006d2a2ad851e0 <|
  consChunk 288 0x8000000000003db3cfcf53ab7fffffffffffe020fa35c19080000000000039692e106d61 <|
  consChunk 288 0x7fffffffffffedd077c345c280000000000020101bbf4e7e7fffffffffffe385f763815f <|
  consChunk 288 0x8000000000000c5534111b488000000000000f57506f4fc07fffffffffffe64f4dfa3852 <|
  consChunk 288 0x8000000000000a1506dd0a137fffffffffffeb18114f1ba17ffffffffffffadd10c7106e <|
  consChunk 288 0x800000000000057c9079630d7ffffffffffff2debd8ac4b0800000000000081e767571fc <|
  consChunk 288 0x8000000000000c41013a7b32800000000000042501865ea38000000000000a0427ea6444 <|
  consChunk 288 0x8000000bb58b21f86ff2169e80000006223524ff64122ae0800000000000027cf993a622 <|
  consChunk 288 0x80000001862b7f9ebdabb14b80000001afec27963295a91080000004268a69663669aeba <|
  consChunk 288 0x8000000013a63d057cab0486800000006da263772b7ead5c80000000d29f3d1403d8e493 <|
  consChunk 288 0x800000001814f1ff53db6f81800000002b44bcbc6408cffd800000005d3fdca8805469ff <|
  consChunk 288 0x800000000801745831bdc2e6800000001286f07807f6261380000000082d4d2371ed36ad <|
  consChunk 288 0x800000000a2adae24d19d87580000000004c21d22aaeeefd8000000008c5e03e7e2bf22c <|
  consChunk 288 0x8000000004faa67f75ca350a80000000044ed7eb0e4007cf8000000001ce8148ec630785 <|
  consChunk 288 0x80000000005893323c10a9d6800000000389541288834a1180000000004ea5aa5f0b3986 <|
  consChunk 288 0x80000000000003022f410b268000000000222a9a19056b07800000000377d9c0838c7958 <|
  0x80000000001baf90ae6b0d0780000000001bad43ba47e755800000000000000164dc7ac2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4799` pass. -/
theorem node4799_first : firstCheck 4799 node4799 = true := by
  cega

/-- The fields `13` to `24` of the node `4799` pass. -/
theorem node4799_second : fieldsCheck 13 12 4799 node4799 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

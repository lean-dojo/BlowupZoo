/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0477
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3912` to `3919` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3912` to `3919`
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

* `node3912` to `node3919`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3912_first`, `_second` to `node3919_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3912`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3912 : ℕ :=
  consChunk 288 0x7ffffffffffffdadbbd7318f7ffffffffffffd725a756a1a800000000000028148cec622 <|
  consChunk 288 0x7ffffffffffffeafa28e54ac800000000000018face44b3980000000000001e128952aa2 <|
  consChunk 288 0x80000000000000d785da56137fffffffffffffa77e7426e18000000000000106bdd4ff07 <|
  consChunk 288 0x7fffffffffffffbb84f857b7800000000000007889f9aaad7fffffffffffff597607e44a <|
  consChunk 288 0x80000000000000514c554c12800000000000002f103d5d957fffffffffffffa549263ab4 <|
  consChunk 288 0x800000000000001e8c189b007fffffffffffffb75c08d7fc7ffffffffffffff81dc5439c <|
  consChunk 288 0x800000000000000cf98c342c7fffffffffffffce80156117800000000000003268828d5e <|
  consChunk 288 0x8000000000000029eec5ff4880000000000000089784c24b8000000000000036599d5a85 <|
  consChunk 288 0x8000000289e86d533ca904b6800000026e3fc40ff622402d7ffffffffffffff9278113ad <|
  consChunk 288 0x80000000fe5f6ed0b697a84580000001699abae083165170800000021ebe785ad0abff85 <|
  consChunk 288 0x800000000d518755ba1ea7a88000000073d93899b843ca0680000000b85fd28ddc575c03 <|
  consChunk 288 0x800000001b7ffb47ec3d077e80000000327b28c39869ca598000000050db705a552e8098 <|
  consChunk 288 0x80000000032069d790f8d6ad80000000108936903a29567d80000000096004817205cf6e <|
  consChunk 288 0x8000000008d1488c50f1ffa08000000000a2e55e65ba7006800000000cf722de8747bfa1 <|
  consChunk 288 0x80000000053fdab8a82a0d098000000003b7ed2c04f7fe6a800000000322a6918f1597fd <|
  consChunk 288 0x8000000000785b5eb677b673800000000521a02254e810b5800000000096ad403fa27fcb <|
  consChunk 288 0x80000000000000000b9a353a80000000004e14909ddd1166800000000305045adf4fa2d7 <|
  0x80000000000452a8c2e453218000000000045220524336ab800000000000000000f3c4ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3912` pass. -/
theorem node3912_first : firstCheck 3912 node3912 = true := by
  cega

/-- The fields `13` to `24` of the node `3912` pass. -/
theorem node3912_second : fieldsCheck 13 12 3912 node3912 = true := by
  cega

/-- The stored value of the node `3913`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3913 : ℕ :=
  consChunk 288 0x7ffffffffffffdb427fd4da97ffffffffffffd79af54777e8000000000000279f63d2bc8 <|
  consChunk 288 0x7ffffffffffffeb2b41d38be800000000000018bcb32379180000000000001dc3633595d <|
  consChunk 288 0x80000000000000d5d55bbf5f7fffffffffffffa8391889c080000000000001048332c557 <|
  consChunk 288 0x7fffffffffffffbbf08c95508000000000000077b778212d7fffffffffffff5aa9182c12 <|
  consChunk 288 0x8000000000000050baa420be800000000000002e5ee060677fffffffffffffa5dd25c24c <|
  consChunk 288 0x800000000000001e7cc1f5c97fffffffffffffb807942cc57ffffffffffffff86f265cae <|
  consChunk 288 0x800000000000000cb8414b337fffffffffffffced12ea2df8000000000000031d31d4ad5 <|
  consChunk 288 0x8000000000000029a5d12fb98000000000000008686b23e38000000000000035ec9ce848 <|
  consChunk 288 0x8000000283077ddfd6811a86800000026783518a088798bb7ffffffffffffff948f2aab7 <|
  consChunk 288 0x80000000fc1693afdf51b945800000016626b95dc88337c9800000021940e5ed6ca20620 <|
  consChunk 288 0x800000000d3711eccc79d2208000000072edc3ef2bf3914c80000000b6d11f8c708addea <|
  consChunk 288 0x800000001b4f484f04e89da780000000321edee494384f308000000050401bec0a98fdc3 <|
  consChunk 288 0x800000000313f08243a645d680000000106da0bd2df1f68e800000000950250f008f6c7b <|
  consChunk 288 0x8000000008bfe84e282ca1b880000000009fb263f0021d54800000000ce1c492875442c6 <|
  consChunk 288 0x80000000053a8cf0136318c18000000003ad9a06b0adef4a80000000031f70155dc3adbc <|
  consChunk 288 0x80000000007873375e2e1b8e80000000051b61cb51ca52c48000000000956a30a4f97a67 <|
  consChunk 288 0x80000000000000000b6cc0d880000000004ea8ad635ca84a80000000030305198d144c23 <|
  0x8000000000044888280fb69b8000000000044800c4082fae800000000000000000f17ee3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3913` pass. -/
theorem node3913_first : firstCheck 3913 node3913 = true := by
  cega

/-- The fields `13` to `24` of the node `3913` pass. -/
theorem node3913_second : fieldsCheck 13 12 3913 node3913 = true := by
  cega

/-- The stored value of the node `3914`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3914 : ℕ :=
  consChunk 288 0x7ffffffffffffdbaa55360097ffffffffffffd81151baaf88000000000000272941503d2 <|
  consChunk 288 0x7ffffffffffffeb5d2fa96308000000000000187db03a99980000000000001d7342137ff <|
  consChunk 288 0x80000000000000d41b2474aa7fffffffffffffa8f79ae81080000000000001023d596eaa <|
  consChunk 288 0x7fffffffffffffbc5f8a9f828000000000000076df499f0a7fffffffffffff5be3fac6d3 <|
  consChunk 288 0x8000000000000050255d6553800000000000002dad12c38b7fffffffffffffa6756a0d07 <|
  consChunk 288 0x800000000000001e6b9273957fffffffffffffb8b5e4c0007ffffffffffffff8bffa3a3e <|
  consChunk 288 0x800000000000000c768be94f7fffffffffffffcf24da07d480000000000000313bc576ea <|
  consChunk 288 0x800000000000002959b6b5b2800000000000000839098c0480000000000000357c6fa0f1 <|
  consChunk 288 0x800000027c1a41b62dd51bfc8000000260bbd8cf3f8a922a7ffffffffffffff96aa8a155 <|
  consChunk 288 0x80000000f9c76a030e32de318000000162aa571e1f1f8b828000000213b7e8c5b60e7362 <|
  consChunk 288 0x800000000d1c41ea927105878000000071ff404c7ba6f6a480000000b53daa7972083081 <|
  consChunk 288 0x800000001b1db4cddd0dcd458000000031c124eb80061f21800000004fa2996e0b6b1621 <|
  consChunk 288 0x800000000307731b7bd3566e8000000010515bea3937c05880000000093fefcade8ad2f9 <|
  consChunk 288 0x8000000008ae212e6faa34d680000000009c70c8992e2abc800000000ccbc38ffc3828e7 <|
  consChunk 288 0x800000000534c1ac9d5a604e8000000003a320b1424666e480000000031be48d7356356c <|
  consChunk 288 0x8000000000786fc3cf3bc514800000000514b2ab6a89f3fa8000000000940ba80c76b04f <|
  consChunk 288 0x80000000000000000b3f66f080000000004f2d1682de6430800000000300b275a7deae19 <|
  0x8000000000043e60bf48e5a68000000000043dda69cec842800000000000000000ef3879

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3914` pass. -/
theorem node3914_first : firstCheck 3914 node3914 = true := by
  cega

/-- The fields `13` to `24` of the node `3914` pass. -/
theorem node3914_second : fieldsCheck 13 12 3914 node3914 = true := by
  cega

/-- The stored value of the node `3915`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3915 : ℕ :=
  consChunk 288 0x7ffffffffffffdc1336a3eed7ffffffffffffd888b4f1506800000000000026b22d0485b <|
  consChunk 288 0x7ffffffffffffeb8fef386718000000000000183dc9c160780000000000001d222b59390 <|
  consChunk 288 0x80000000000000d2574947fb7fffffffffffffa9b9f0fbbb80000000000000ffec6a78f5 <|
  consChunk 288 0x7fffffffffffffbcd1f1898b800000000000007601729e707fffffffffffff5d26a537b8 <|
  consChunk 288 0x800000000000004f8c8513dd800000000000002cfae3ef247fffffffffffffa711f20bc3 <|
  consChunk 288 0x800000000000001e58851bdd7fffffffffffffb966ed4a197ffffffffffffff910343c84 <|
  consChunk 288 0x800000000000000c347782f57fffffffffffffcf7b1210318000000000000030a28dbe1c <|
  consChunk 288 0x80000000000000290a8230fa80000000000000080968a60d8000000000000035092400cd <|
  consChunk 288 0x800000027520bdf8a238a8fd8000000259e9639cb34492297ffffffffffffff98c9c081e <|
  consChunk 288 0x80000000f771e322ee14a517800000015f258883c2a67d2b800000020e237c151df25fa6 <|
  consChunk 288 0x800000000d0115f20d1a2d4c80000000710da237defe2cc880000000b3a5645425d6c30d <|
  consChunk 288 0x800000001aeb4046e239c429800000003161f7320bf637aa800000004f02e0e9db27f6af <|
  consChunk 288 0x8000000002faf27faea4bb41800000001034695f1ba0695080000000092f64fe0828108f <|
  consChunk 288 0x80000000089bf425a56102b4800000000099217b4544a662800000000cb52161f8a94ec3 <|
  consChunk 288 0x80000000052e796dac288e6580000000039881ca21ada0348000000003180502ca7f95fc <|
  consChunk 288 0x8000000000784fd22f9e00bb80000000050d9305da9928dc800000000092915c20cb81b6 <|
  consChunk 288 0x80000000000000000b12291a80000000004fa04dc004ce2f8000000002fe0bdfc6ac2865 <|
  0x80000000000434327d37b0ad80000000000433ad3839df1e800000000000000000ecf17e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3915` pass. -/
theorem node3915_first : firstCheck 3915 node3915 = true := by
  cega

/-- The fields `13` to `24` of the node `3915` pass. -/
theorem node3915_second : fieldsCheck 13 12 3915 node3915 = true := by
  cega

/-- The stored value of the node `3916`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3916 : ℕ :=
  consChunk 288 0x7ffffffffffffdc7d1b29e907ffffffffffffd9011514a788000000000000263a3091a02 <|
  consChunk 288 0x7ffffffffffffebc37be7d41800000000000017fd057d6b380000000000001cd02630b39 <|
  consChunk 288 0x80000000000000d089f058507fffffffffffffaa8009c4e580000000000000fd909aa569 <|
  consChunk 288 0x7fffffffffffffbd47b9703b80000000000000751e02f5857fffffffffffff5e70fe5d51 <|
  consChunk 288 0x800000000000004ef0273c9e800000000000002c48647d7e7fffffffffffffa7b2b35094 <|
  consChunk 288 0x800000000000001e439a231d7fffffffffffffba1a9b124a7ffffffffffffff95fca164c <|
  consChunk 288 0x800000000000000bf20de2567fffffffffffffcfd3cb95698000000000000030078a6f97 <|
  consChunk 288 0x8000000000000028b842c8bf8000000000000007d98f2688800000000000003492cd095c <|
  consChunk 288 0x800000026e1b2708d5132dac80000002530c270e211909f67ffffffffffffff9aec7a271 <|
  consChunk 288 0x80000000f5160aadceb27e6a800000015b9862f48d45bcb8800000020883c6f17a126dda <|
  consChunk 288 0x800000000ce58e7357ffc1ec800000007018ed3ac79ef25080000000b208537a6dc3cabd <|
  consChunk 288 0x800000001ab7eeb6bf034e1380000000310159ef672c1a54800000004e60f5fef4e4240f <|
  consChunk 288 0x8000000002ee6f8b0a4d864a800000001016cd3128e64b0f80000000091e86915e3258de <|
  consChunk 288 0x8000000008896325fe9837a5800000000095c56ab07f2c07800000000c9de19fb667db26 <|
  consChunk 288 0x800000000527b58cd5ead88380000000038dbdf3d1082d21800000000313d31ce2a64eb3 <|
  consChunk 288 0x800000000078120bc7ab7e0f80000000050603b8ed4c773d800000000090fae0de051d66 <|
  consChunk 288 0x80000000000000000ae508f080000000005000b06f8902e78000000002fb111cae0ebac5 <|
  0x80000000000429fe0fa2f05d8000000000042979dd0b90d0800000000000000000eaa9f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3916` pass. -/
theorem node3916_first : firstCheck 3916 node3916 = true := by
  cega

/-- The fields `13` to `24` of the node `3916` pass. -/
theorem node3916_second : fieldsCheck 13 12 3916 node3916 = true := by
  cega

/-- The stored value of the node `3917`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3917 : ℕ :=
  consChunk 288 0x7ffffffffffffdce7f8687017ffffffffffffd97a66d7248800000000000025c157000ac <|
  consChunk 288 0x7ffffffffffffebf7d017158800000000000017bb6a535f180000000000001c7d3b013fe <|
  consChunk 288 0x80000000000000ceb34c98e67fffffffffffffab49cf4c7b80000000000000fb2a2cdebb <|
  consChunk 288 0x7fffffffffffffbdc0d5347080000000000000743512fbdf7fffffffffffff5fc2e2274a <|
  consChunk 288 0x800000000000004e5055f0dc800000000000002b95a5a9247fffffffffffffa8579c6666 <|
  consChunk 288 0x800000000000001e2cd5b5477fffffffffffffbad0d780f17ffffffffffffff9aeb36cf2 <|
  consChunk 288 0x800000000000000baf5760a67fffffffffffffd02ef744d3800000000000002f6ad0cb96 <|
  consChunk 288 0x8000000000000028630a24548000000000000007a9821ddd80000000000000341980efd5 <|
  consChunk 288 0x800000026709d89767f0dd20800000024c247c55802306c67ffffffffffffff9d127a0a2 <|
  consChunk 288 0x80000000f2b401ef5346283a800000015803171cd5a3a92e8000000202d914cbf1951a07 <|
  consChunk 288 0x800000000cc9ad5e221835d1800000006f21315257706fdc80000000b0668ff242911a09 <|
  consChunk 288 0x800000001a83c7f61d716d3280000000309f58046301c567800000004dbce5fcca6f1702 <|
  consChunk 288 0x8000000002e1eb1b4dd844b4800000000ff88df5b66eebbd80000000090d57d900617cfa <|
  consChunk 288 0x80000000087670fc78262c838000000000925d9676a57f0a800000000c8609bb60a2f1cc <|
  consChunk 288 0x800000000520783e81ede27c800000000382d5d806a93b5880000000030f512fe7287f8e <|
  consChunk 288 0x800000000077b5167fc958298000000004fe06323d0b39ce80000000008f47c5d9815b43 <|
  consChunk 288 0x80000000000000000ab8080a8000000000504c9230bd2a948000000002f7c24112cec340 <|
  0x8000000000041fc4b30628088000000000041f4194bacdf8800000000000000000e861e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3917` pass. -/
theorem node3917_first : firstCheck 3917 node3917 = true := by
  cega

/-- The fields `13` to `24` of the node `3917` pass. -/
theorem node3917_second : fieldsCheck 13 12 3917 node3917 = true := by
  cega

/-- The stored value of the node `3918`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3918 : ℕ :=
  consChunk 288 0x7ffffffffffffdd53c371b9a7ffffffffffffd9f49e5cd5f80000000000002547abde214 <|
  consChunk 288 0x7ffffffffffffec2ce5b24de80000000000001778ffa13b380000000000001c2972b385f <|
  consChunk 288 0x80000000000000ccd396e3f87fffffffffffffac172958ec80000000000000f8b96a6e89 <|
  consChunk 288 0x7fffffffffffffbe3d353ee5800000000000007346bf04847fffffffffffff611c2769d2 <|
  consChunk 288 0x800000000000004dad25f6cf800000000000002ae2b89daa7fffffffffffffa900989100 <|
  consChunk 288 0x800000000000001e143decdb7fffffffffffffbb898a76647ffffffffffffff9fce90ca2 <|
  consChunk 288 0x800000000000000b6c5b75c47fffffffffffffd08c83efaf800000000000002ecc762f22 <|
  consChunk 288 0x80000000000000280aeb0a3d80000000000000077945a73a80000000000000339d573c05 <|
  consChunk 288 0x800000025fed45d44f36973e800000024532d23bb0c95c5d7ffffffffffffff9f3b90f9e <|
  consChunk 288 0x80000000f04bf6cf3a7f9646800000015465e5a55f2ca0e680000001fd23c694ab0f6c76 <|
  consChunk 288 0x800000000cad7581312e925b800000006e2685b49edebc3180000000aec03bfe526263c6 <|
  consChunk 288 0x800000001a4ed63b9e7f9eee80000000303c00495e725532800000004d16c3dc870b1046 <|
  consChunk 288 0x8000000002d5661226cee861800000000fd9b3e48f1b73128000000008fbdd0cf9ff2fec <|
  consChunk 288 0x800000000863210531f9d9c680000000008eeb1d693c20fe800000000c6da069a0273d7c <|
  consChunk 288 0x800000000518c46bdd5f1d45800000000377ca2c2aa8fd7580000000030a8229fa671a20 <|
  consChunk 288 0x80000000007737bd5b0c2fea8000000004f59c4cb57f2a3380000000008d77b9a18e09e1 <|
  consChunk 288 0x80000000000000000a8b2801800000000050825e3284777e8000000002f41fa4d9193faa <|
  0x8000000000041587ef8e1db88000000000041505e7738e26800000000000000000e6194c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3918` pass. -/
theorem node3918_first : firstCheck 3918 node3918 = true := by
  cega

/-- The fields `13` to `24` of the node `3918` pass. -/
theorem node3918_second : fieldsCheck 13 12 3918 node3918 = true := by
  cega

/-- The stored value of the node `3919`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3919 : ℕ :=
  consChunk 288 0x7ffffffffffffddc071b9fae7ffffffffffffda6fb037951800000000000024cd3a4d094 <|
  consChunk 288 0x7ffffffffffffec62b6d790f80000000000001735cc875e580000000000001bd4d5e34c6 <|
  consChunk 288 0x80000000000000caeb0627747ffffffffffffface800796580000000000000f63e9a419e <|
  consChunk 288 0x7fffffffffffffbebccaadd08000000000000072532231497fffffffffffff627ca67f06 <|
  consChunk 288 0x800000000000004d06ab048f800000000000002a2fadd1937fffffffffffffa9ad941d16 <|
  consChunk 288 0x800000000000001df9d86c017fffffffffffffbc449ce08b7ffffffffffffffa4a63dfbc <|
  consChunk 288 0x800000000000000b29217d757fffffffffffffd0ec612c1f800000000000002e2c8f4b89 <|
  consChunk 288 0x8000000000000027aff7f2b9800000000000000748ddcc4580000000000000331e66c1e0 <|
  consChunk 288 0x8000000258c5e56ad4e6a1d7800000023e379ac73d6870447ffffffffffffffa16791e5a <|
  consChunk 288 0x80000000edde1860e1381d898000000150c110fa0a5664d080000001f7643ffd2b972e25 <|
  consChunk 288 0x800000000c90e9bc12516987800000006d2902207a4cd29a80000000ad157ab5901ca067 <|
  consChunk 288 0x800000001a192415ebd7254e800000002fd761fd39cce9fc800000004c6ea308c8590509 <|
  consChunk 288 0x8000000002c8e1577f634b40800000000fba479d1089914c8000000008ea1a8e47964ae1 <|
  consChunk 288 0x80000000084f76c454db5aa080000000008b6f45bc15db2f800000000c54acc4980f7553 <|
  consChunk 288 0x8000000005109d6e94c60f1e80000000036c9bb62fe4fac1800000000305696395ba8d70 <|
  consChunk 288 0x8000000000769916e9ba6c0a8000000004ecc81ff7f28d4580000000008b8aab250aaa31 <|
  consChunk 288 0x80000000000000000a5e6a72800000000050a0b7c80ea2e88000000002f029d0bbaf0846 <|
  0x8000000000040b4957b80d858000000000040ac867a6a695800000000000000000e3d02f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3919` pass. -/
theorem node3919_first : firstCheck 3919 node3919 = true := by
  cega

/-- The fields `13` to `24` of the node `3919` pass. -/
theorem node3919_second : fieldsCheck 13 12 3919 node3919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

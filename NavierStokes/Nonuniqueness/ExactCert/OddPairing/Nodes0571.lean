/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0559
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4568` to `4575` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4568` to `4575`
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

* `node4568` to `node4575`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4568_first`, `_second` to `node4575_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4568`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4568 : ℕ :=
  consChunk 288 0x7ffffffffffffc23af63ace57ffffffffffffae93af3eda6800000000000048fd2a66a24 <|
  consChunk 288 0x7ffffffffffffe992d8d9c96800000000000011cac56eb1a80000000000001db11a8b767 <|
  consChunk 288 0x80000000000000c329cab8d07fffffffffffff95e3cf38dd800000000000015ee17b94e8 <|
  consChunk 288 0x7fffffffffffffae21ecf0898000000000000073c93cc8617fffffffffffffa10ad0fe2b <|
  consChunk 288 0x800000000000004f2367d890800000000000004d6c2285647fffffffffffff76c179a48a <|
  consChunk 288 0x7fffffffffffffff932eb8b67fffffffffffffe29b0ad62c80000000000000074df3ca78 <|
  consChunk 288 0x80000000000000149e9619187fffffffffffffd057158f8180000000000000410d3e4d18 <|
  consChunk 288 0x800000000000000b9655dc9c7fffffffffffffed85fae0248000000000000054dfde2956 <|
  consChunk 288 0x80000002ec08a5a60e7e75e380000003426117cbf03ced1b800000000000000d5e1e1b92 <|
  consChunk 288 0x800000007f11a30eeacb4f8280000000f7c1dab5ce876af980000001fa969e3239fdc510 <|
  consChunk 288 0x800000000647482f59bea3b3800000003be94d6c2c88def38000000057f4e320344d0292 <|
  consChunk 288 0x800000000a04bbcfe641d0f480000000129aa7984f883a94800000002486acadec05c558 <|
  consChunk 288 0x80000000039c5504459b8717800000000737b30735272b408000000003789db277983317 <|
  consChunk 288 0x80000000037f52868b3692708000000000295114117d5001800000000589080220f315b0 <|
  consChunk 288 0x8000000001a1e98c600ce7098000000001e10395b10e12fb80000000009f71a0f49bc9a5 <|
  consChunk 288 0x800000000014349a423706b180000000027bf1a433c3d72280000000003a3c6eb660a59f <|
  consChunk 288 0x80000000000000041220938a80000000000e32a0bde2dc6c800000000110eea2a3bc0929 <|
  0x800000000008c7610237fea3800000000008c1354ee621ed80000000000000000f0a6860

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4568` pass. -/
theorem node4568_first : firstCheck 4568 node4568 = true := by
  cega

/-- The fields `13` to `24` of the node `4568` pass. -/
theorem node4568_second : fieldsCheck 13 12 4568 node4568 = true := by
  cega

/-- The stored value of the node `4569`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4569 : ℕ :=
  consChunk 288 0x7ffffffffffffc10c3a8c9697ffffffffffffac955eb468780000000000004b3fd80cbe9 <|
  consChunk 288 0x7ffffffffffffe8f50d80c03800000000000012516490f8880000000000001e442c1b74d <|
  consChunk 288 0x80000000000000c604feabd07fffffffffffff94114260918000000000000165735f443b <|
  consChunk 288 0x7fffffffffffffac159867258000000000000077fabc0bac7fffffffffffff9de2d4135c <|
  consChunk 288 0x800000000000004f6f6afefa800000000000004f14c843f67fffffffffffff745cafa1fd <|
  consChunk 288 0x7fffffffffffffffed4fbec37fffffffffffffe1a670871b8000000000000006ea931272 <|
  consChunk 288 0x800000000000001446fe9d597fffffffffffffcddb0547278000000000000042cafa9990 <|
  consChunk 288 0x800000000000000afb8066e07fffffffffffffed6f64d835800000000000005606a5e598 <|
  consChunk 288 0x80000002eaa2a1cc0e6be85d800000033e835ed98d5e3e04800000000000000caea5e2fc <|
  consChunk 288 0x800000007ef766c27ab3ccf080000000f7c440ca4ea74c0180000001fad619e6e2f75d7a <|
  consChunk 288 0x800000000646f7d0401d8254800000003bfb9e3227a73c908000000058024e9de05ba019 <|
  consChunk 288 0x800000000a08a71d29f464e880000000129448caa9b511538000000024791b5a571460e2 <|
  consChunk 288 0x80000000039c54ae81d2468180000000073aa2b856bd620a80000000037d9802e2e78838 <|
  consChunk 288 0x80000000037d402d43ba8584800000000029a36370ac24498000000005855d0ae609b895 <|
  consChunk 288 0x8000000001a34ce5eb327b4f8000000001e14f931823885780000000009eaec071918312 <|
  consChunk 288 0x80000000001440079928e2bd80000000027dead213f2ca28800000000039704a8b656605 <|
  consChunk 288 0x8000000000000004259befc480000000000de61eb6f7832d80000000010f6123b593064b <|
  0x800000000008be076aacd3a5800000000008b7c1e5e61ff280000000000000000f3511a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4569` pass. -/
theorem node4569_first : firstCheck 4569 node4569 = true := by
  cega

/-- The fields `13` to `24` of the node `4569` pass. -/
theorem node4569_second : fieldsCheck 13 12 4569 node4569 = true := by
  cega

/-- The stored value of the node `4570`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4570 : ℕ :=
  consChunk 288 0x7ffffffffffffbfdf9bbb6677ffffffffffffaa9699fab6480000000000004d84d38eccf <|
  consChunk 288 0x7ffffffffffffe857766f008800000000000012d76850d6a80000000000001ed535895c7 <|
  consChunk 288 0x80000000000000c8d0b216d37fffffffffffff9245874e26800000000000016bf39d66d2 <|
  consChunk 288 0x7fffffffffffffaa0e8e1fb4800000000000007c2fb91fa87fffffffffffff9ab6d348a5 <|
  consChunk 288 0x800000000000004fafaef6f38000000000000050bbff099c7fffffffffffff72054c832e <|
  consChunk 288 0x8000000000000000507da4c17fffffffffffffe0ae893d12800000000000000688793086 <|
  consChunk 288 0x8000000000000013ef8644527fffffffffffffcb58c196bd800000000000004488f5c04d <|
  consChunk 288 0x800000000000000a5cc5304a7fffffffffffffed60f48a2680000000000000571daf6dba <|
  consChunk 288 0x80000002e94bd5b497cca3ff800000033ab076ebf14b2a02800000000000000bfc4bb147 <|
  consChunk 288 0x800000007edf215107f721c380000000f7c9860b146153bf80000001fb1eadd1c85ff0ce <|
  consChunk 288 0x800000000646b66791a2d78e800000003c0ebb5a147ead7d800000005811adb09e7656e9 <|
  consChunk 288 0x800000000a0cf59882bce8b780000000128e5797eca820fe80000000246be27c2cebe467 <|
  consChunk 288 0x80000000039c678c70e50a8a80000000073d82437deb642c800000000382a7e826128770 <|
  consChunk 288 0x80000000037b3ce7e2371e18800000000029f93bfeba8a9a800000000581ad85358a7c07 <|
  consChunk 288 0x8000000001a4dcd2f480a5f08000000001e1a03b09be8bb680000000009df07232ce0eb7 <|
  consChunk 288 0x800000000014490c5d7c6dcb80000000027fd826363c666e800000000038a81a33ef32c6 <|
  consChunk 288 0x800000000000000439766be980000000000d9e7932d06f8d80000000010dd2014f56e455 <|
  0x800000000008b491a300936b800000000008ae3200d9b62580000000000000000f601e6f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4570` pass. -/
theorem node4570_first : firstCheck 4570 node4570 = true := by
  cega

/-- The fields `13` to `24` of the node `4570` pass. -/
theorem node4570_second : fieldsCheck 13 12 4570 node4570 = true := by
  cega

/-- The stored value of the node `4571`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4571 : ℕ :=
  consChunk 288 0x7ffffffffffffbeb52d6c16c7ffffffffffffa897717ec5b80000000000004fcc110aa30 <|
  consChunk 288 0x7ffffffffffffe7ba1a2ba4e8000000000000135ccb7f84780000000000001f642b3464b <|
  consChunk 288 0x80000000000000cb8cdad20c7fffffffffffff9080bda7e8800000000000017261bae9f1 <|
  consChunk 288 0x7fffffffffffffa80d159a56800000000000008067f6af347fffffffffffff9786a9457c <|
  consChunk 288 0x800000000000004fe465980f800000000000005261a34cfa7fffffffffffff6fbb950b35 <|
  consChunk 288 0x8000000000000000bcfe533e7fffffffffffffdfb31cb002800000000000000627f026bd <|
  consChunk 288 0x80000000000000139862b6607fffffffffffffc8d0b6619d8000000000000046471161af <|
  consChunk 288 0x8000000000000009baa427b27fffffffffffffed5aa3bad68000000000000058248edad2 <|
  consChunk 288 0x80000002e8048aeb306648618000000336e8b0dee4950278800000000000000b477d9de6 <|
  consChunk 288 0x800000007ec8e207ca2066eb80000000f7d1ba7c6247717680000001fb7079b225851de0 <|
  consChunk 288 0x80000000064684a4dfe7ada7800000003c22ab166486a9ff8000000058230d7dbd4e81ec <|
  consChunk 288 0x800000000a11a9680b1cd957800000001288d8b6afe7862880000000245f077187d3838a <|
  consChunk 288 0x80000000039c8db42ac46dcb8000000007405218a6068362800000000387cd34ea0e9798 <|
  consChunk 288 0x80000000037949a714a0f4e180000000002a5257c9853a8280000000057dfb6dbeea2299 <|
  consChunk 288 0x8000000001a69a3f01be580e8000000001e1f5b55a03d5d880000000009d371414eef755 <|
  consChunk 288 0x8000000000144fdcfc2aea9a800000000281b847ea58e1ee800000000037e3cdc83a2d46 <|
  consChunk 288 0x80000000000000044db1f5be80000000000d5bd802436b3c80000000010c4215601faaed <|
  0x800000000008aaffc04e4ddc800000000008a485b40a9e9880000000000000000f8b8f96

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4571` pass. -/
theorem node4571_first : firstCheck 4571 node4571 = true := by
  cega

/-- The fields `13` to `24` of the node `4571` pass. -/
theorem node4571_second : fieldsCheck 13 12 4571 node4571 = true := by
  cega

/-- The stored value of the node `4572`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4572 : ℕ :=
  consChunk 288 0x7ffffffffffffbd8d0272a977ffffffffffffa697f4a7cf9800000000000052158572efd <|
  consChunk 288 0x7ffffffffffffe71cfebdb43800000000000013e1898d1df80000000000001ff1023895d <|
  consChunk 288 0x80000000000000ce397625927fffffffffffff8ec30281478000000000000178bd43bd72 <|
  consChunk 288 0x7fffffffffffffa6117500718000000000000084a339490a7fffffffffffff94522ca978 <|
  consChunk 288 0x80000000000000500dc68d768000000000000054059214ac7fffffffffffff6d7fc9380b <|
  consChunk 288 0x8000000000000001331612c37fffffffffffffdeb3f0caea8000000000000005c942f196 <|
  consChunk 288 0x800000000000001341c9698d7fffffffffffffc64352604480000000000000480530517d <|
  consChunk 288 0x800000000000000915a295807fffffffffffffed5c6731db80000000000000591ade3abe <|
  consChunk 288 0x80000002e6cceed6d151750280000003332c3eaa6b7bb950800000000000000a90abe114 <|
  consChunk 288 0x800000007eb4b2ae71dff32780000000f7dce61d1a6e8eac80000001fbcb8bf6e90eb926 <|
  consChunk 288 0x80000000064662ca2fc13a20800000003c376f93c59ed11b80000000583675a552f3eda2 <|
  consChunk 288 0x800000000a16c39d3a3fd045800000001283cf916eb4a7698000000024528d302eade706 <|
  consChunk 288 0x80000000039cc73ac46c585480000000074311dee241a92680000000038d075cd31b2dc0 <|
  consChunk 288 0x800000000377672ef8ebb22b80000000002aae669da6cc6580000000057a4845c7c8aef5 <|
  consChunk 288 0x8000000001a885c73c281ae18000000001e2502b0a503fac80000000009c8301e8b61ecf <|
  consChunk 288 0x80000000001454af86f4199080000000028389ca0ff07868800000000037235dbb980a85 <|
  consChunk 288 0x80000000000000046250865780000000000d1e4f9e1da72580000000010ab229c669c75c <|
  0x800000000008a151da3748d58000000000089abd1646b92480000000000000000fb765e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4572` pass. -/
theorem node4572_first : firstCheck 4572 node4572 = true := by
  cega

/-- The fields `13` to `24` of the node `4572` pass. -/
theorem node4572_second : fieldsCheck 13 12 4572 node4572 = true := by
  cega

/-- The stored value of the node `4573`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4573 : ℕ :=
  consChunk 288 0x7ffffffffffffbc672d759a77ffffffffffffa4983268be1800000000000054612602b54 <|
  consChunk 288 0x7ffffffffffffe6802a4d369800000000000014659de83758000000000000207bafd2c1d <|
  consChunk 288 0x80000000000000d0d67f349d7fffffffffffff8d0c73d00f800000000000017f05c1456c <|
  consChunk 288 0x7fffffffffffffa41bf5f30f8000000000000088e14008067fffffffffffff911938d893 <|
  consChunk 288 0x80000000000000502c09e4ad8000000000000055a7aa5ec87fffffffffffff6b522a93eb <|
  consChunk 288 0x8000000000000001b302af807fffffffffffffddb0cc079580000000000000056cb9f5e0 <|
  consChunk 288 0x8000000000000012ebf2c89b7fffffffffffffc3b10aa57c8000000000000049c3382893 <|
  consChunk 288 0x80000000000000086e4b01447fffffffffffffed6631dcf1800000000000005a003c9123 <|
  consChunk 288 0x80000002e5a50cbd755c43f4800000032f7b2ec651bf8ef98000000000000009d8460f0e <|
  consChunk 288 0x800000007ea2957ecf3580db80000000f7eb0599bf3a0a6080000001fc2fdc40e6759df4 <|
  consChunk 288 0x800000000646508e7290abb9800000003c4d05e3d6d72a4b80000000584be6b48ca498df <|
  consChunk 288 0x800000000a1c43f0209f017480000000127f3dde536731e38000000024467398c2f07b40 <|
  consChunk 288 0x80000000039d142d7d71099b800000000745c045bbf6f2b380000000039255586158cee3 <|
  consChunk 288 0x8000000003759604a34c265c80000000002b0d11cb5d511780000000057694f3e2da78e3 <|
  consChunk 288 0x8000000001aa9faa4774ee1c8000000001e2afc15297614380000000009bd49263dcc4ca <|
  consChunk 288 0x80000000001457ba5599e9898000000002854b1eb311df9d80000000003666c985cbe197 <|
  consChunk 288 0x80000000000000047754226180000000000ce5e2cf7c535b80000000010922f12957d3d4 <|
  0x80000000000897880a0cc72280000000000890d84009d0a680000000000000000fe3a22b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4573` pass. -/
theorem node4573_first : firstCheck 4573 node4573 = true := by
  cega

/-- The fields `13` to `24` of the node `4573` pass. -/
theorem node4573_second : fieldsCheck 13 12 4573 node4573 = true := by
  cega

/-- The stored value of the node `4574`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4574 : ℕ :=
  consChunk 288 0x7ffffffffffffbb43c1a48d07ffffffffffffa29839ef4da800000000000056aee79b1c3 <|
  consChunk 288 0x7ffffffffffffe5e3a3c4e49800000000000014e903580b88000000000000210428b72c5 <|
  consChunk 288 0x80000000000000d363e5e2067fffffffffffff8b5d33bac380000000000001853ab10ab9 <|
  consChunk 288 0x7fffffffffffffa22ce9d803800000000000008d21bdc8fe7fffffffffffff8ddbb62885 <|
  consChunk 288 0x80000000000000503f6308bc800000000000005747ce03a37fffffffffffff693301f3e3 <|
  consChunk 288 0x80000000000000023cf73da67fffffffffffffdca977dc54800000000000000512981dc5 <|
  consChunk 288 0x8000000000000012971cac817fffffffffffffc11a5dda3d800000000000004b81123a15 <|
  consChunk 288 0x8000000000000007c52cb32a7fffffffffffffed77f75824800000000000005ad44c9918 <|
  consChunk 288 0x80000002e48ccf1ec37aeea8800000032bd56f3c3dcd1c9e80000000000000091eb8c95b <|
  consChunk 288 0x800000007e9284c0f84309a480000000f7fc097352e41c9680000001fc9d4ac60890b763 <|
  consChunk 288 0x8000000006464d1e727fe418800000003c636601598133928000000058635a1c8454b497 <|
  consChunk 288 0x800000000a2228c12466728c80000000127b2396e98c1c3f80000000243ab7767f40d7d8 <|
  consChunk 288 0x80000000039d748c568df7788000000007485b0fe57a9856800000000397b5a244dcddda <|
  consChunk 288 0x800000000373d66a0d1d341680000000002b6e0093d7597e800000000572e1c692313f31 <|
  consChunk 288 0x8000000001ace7c5dd75fddf8000000001e314959cefb34380000000009b2c178c8fcd45 <|
  consChunk 288 0x8000000000145934c1b1d003800000000286fa95d1c061f0800000000035ae1445a3be8d <|
  consChunk 288 0x80000000000000048cbeda6e80000000000cb285a24798828000000001079503253a83db <|
  0x8000000000088da269fe800c80000000000886d74aac1133800000000000000010104538

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4574` pass. -/
theorem node4574_first : firstCheck 4574 node4574 = true := by
  cega

/-- The fields `13` to `24` of the node `4574` pass. -/
theorem node4574_second : fieldsCheck 13 12 4574 node4574 = true := by
  cega

/-- The stored value of the node `4575`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4575 : ℕ :=
  consChunk 288 0x7ffffffffffffba22d3546107ffffffffffffa0981b4428e800000000000058febe35303 <|
  consChunk 288 0x7ffffffffffffe547734ca5a8000000000000156bb37a4868000000000000218a6085158 <|
  consChunk 288 0x80000000000000d5e18864357fffffffffffff89b56af1aa800000000000018b5b7df1d3 <|
  consChunk 288 0x7fffffffffffffa044ac98f180000000000000916454925a7fffffffffffff8a999f75e1 <|
  consChunk 288 0x800000000000005047fd5d418000000000000058e5e1e3627fffffffffffff6722a33d07 <|
  consChunk 288 0x8000000000000002d119790d7fffffffffffffdb9dc2a7108000000000000004bb194f8c <|
  consChunk 288 0x8000000000000012438b8c1f7fffffffffffffbe7fd6610f800000000000004d3eabb697 <|
  consChunk 288 0x80000000000000071adae74e7fffffffffffffed91ad3f84800000000000005b96b3a3a4 <|
  consChunk 288 0x80000002e384080233e1ba9f80000003283ad7a5f39dff8b8000000000000008646c622f <|
  consChunk 288 0x800000007e84741a9aa297a880000000f80fd7bcf5cfa04780000001fd13a4a30dded4c4 <|
  consChunk 288 0x800000000646573b6b977dc2800000003c7a83e86677e39880000000587cc3aaa323b02c <|
  consChunk 288 0x800000000a286f605fb537fc8000000012777f4fcf21114e80000000242f53277546760c <|
  consChunk 288 0x80000000039de8473819822f80000000074adf541d54534c80000000039d264e95c7c922 <|
  consChunk 288 0x80000000037228690418f8a480000000002bd0dc3aef581080000000056f2e970b7fa0b9 <|
  consChunk 288 0x8000000001af5da292e5d60e8000000001e37ebb51540f3080000000009a89e26393d938 <|
  consChunk 288 0x8000000000145959ac3c25908000000002889667af0f8d3b800000000034f94060ff2a0e <|
  consChunk 288 0x8000000000000004a292cb4580000000000c8420dfeb7fb680000000010608dc5e42278e <|
  0x80000000000883a11350c7bd8000000000087cba4e982f5e8000000000000000103d4fdd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4575` pass. -/
theorem node4575_first : firstCheck 4575 node4575 = true := by
  cega

/-- The fields `13` to `24` of the node `4575` pass. -/
theorem node4575_second : fieldsCheck 13 12 4575 node4575 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

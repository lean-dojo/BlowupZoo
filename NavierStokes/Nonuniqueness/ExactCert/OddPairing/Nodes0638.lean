/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0626
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5104` to `5111` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5104` to `5111`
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

* `node5104` to `node5111`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5104_first`, `_second` to `node5111_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5104`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5104 : ℕ :=
  consChunk 288 0x8000000000000215f35c6ed0800000000000086f29d9e63e7ffffffffffff6222d48c9dc <|
  consChunk 288 0x80000000000001084d33ce077ffffffffffffdd05665854f7ffffffffffffdd59021e256 <|
  consChunk 288 0x7fffffffffffff6eca4eee4c8000000000000074e99004e87ffffffffffffe955f229cc5 <|
  consChunk 288 0x800000000000005f39288b967fffffffffffffe066e4a4438000000000000100b7b4b1aa <|
  consChunk 288 0x7ffffffffffffffdfdcfa5e57fffffffffffffb0e3f9386080000000000000a733762946 <|
  consChunk 288 0x7fffffffffffffb7c67e48a48000000000000077e455c66b80000000000000036d172efe <|
  consChunk 288 0x80000000000000088cf5ee3f7ffffffffffffff92a8c40e97fffffffffffffc98a621783 <|
  consChunk 288 0x7ffffffffffffffb88918aab7ffffffffffffff7cd81d4967fffffffffffffa16dcc2367 <|
  consChunk 288 0x8000000000347a722a51f1b58000000004bf6938e19dfe6380000000000000129c661b6b <|
  consChunk 288 0x800000000005e46f7d9d0cb2800000000003d0d4b3f571c080000000000c91078d2f6a4d <|
  consChunk 288 0x800000000001eca71b7afc6d8000000000051d836447eb43800000000001777485f73e62 <|
  consChunk 288 0x800000000000fc3a757728558000000000025f7c8913712f800000000000933a2c61d452 <|
  consChunk 288 0x8000000000001feb5ef5034d80000000000241a253e86ab48000000000009f3a378daa1e <|
  consChunk 288 0x800000000000972a6d80769f80000000000021c600aff7f280000000000161951bdb3e5d <|
  consChunk 288 0x800000000001022468f3d2f8800000000000187d9de9ae8980000000000108767ebba359 <|
  consChunk 288 0x80000000000025135365997a800000000000b26df9aacdae80000000000023e5cf9d2331 <|
  consChunk 288 0x80000000000000f6c36629678000000000006db62cd2e7ba8000000000005887bbea7922 <|
  0x800000000001123160ae7b00800000000000e79dcb0a2de88000000000000000ae264d87

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5104` pass. -/
theorem node5104_first : firstCheck 5104 node5104 = true := by
  cega

/-- The fields `13` to `24` of the node `5104` pass. -/
theorem node5104_second : fieldsCheck 13 12 5104 node5104 = true := by
  cega

/-- The stored value of the node `5105`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5105 : ℕ :=
  consChunk 288 0x8000000000000206e51a1a2b8000000000000831c9bd51747ffffffffffff6620e3025f0 <|
  consChunk 288 0x8000000000000100d3404eb27ffffffffffffde018f1e36b7ffffffffffffde52ea39b95 <|
  consChunk 288 0x7fffffffffffff72fd6ffc268000000000000071c43f7d127ffffffffffffe9f982f7f48 <|
  consChunk 288 0x800000000000005cfb65d10d7fffffffffffffe1aa67ded380000000000000f9a5035bf1 <|
  consChunk 288 0x7ffffffffffffffe649e62377fffffffffffffb303a7fe4e80000000000000a289de2ae8 <|
  consChunk 288 0x7fffffffffffffb9d26f059d8000000000000074d5e5385580000000000000030ebdeeba <|
  consChunk 288 0x80000000000000089a1683c77ffffffffffffff90e61f4067fffffffffffffcb0adca3f1 <|
  consChunk 288 0x7ffffffffffffffbeadbb10b7ffffffffffffff7d96a7b6e7fffffffffffffa3d1c8d97c <|
  consChunk 288 0x8000000000342100ec0281ec8000000004b8278a69c4777380000000000000122e63ba3d <|
  consChunk 288 0x800000000005ae59d1d2ca6b800000000003c520348bf70980000000000c1b09e6553400 <|
  consChunk 288 0x800000000001ded158b3b4fc800000000004f1723fc4f4a880000000000170359c730a0f <|
  consChunk 288 0x800000000000f4ff038984008000000000024b1472d6c60e800000000000905007ff9f0e <|
  consChunk 288 0x8000000000001f1d87e41db28000000000022df75677d64a800000000000996614408d28 <|
  consChunk 288 0x80000000000093c19f41619880000000000020190862c88580000000000157fe9368965d <|
  consChunk 288 0x800000000000fbc0cc83c8d580000000000017e8cee31442800000000000ff3206387a60 <|
  consChunk 288 0x80000000000022fea261131c800000000000ae2aad16614080000000000023458935f19e <|
  consChunk 288 0x80000000000000efe286f9448000000000006974b26e9bef80000000000056a8f4c9c2cc <|
  0x800000000001119ead5ff054800000000000e5a4135198458000000000000000acd33b53

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5105` pass. -/
theorem node5105_first : firstCheck 5105 node5105 = true := by
  cega

/-- The fields `13` to `24` of the node `5105` pass. -/
theorem node5105_second : fieldsCheck 13 12 5105 node5105 = true := by
  cega

/-- The stored value of the node `5106`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5106 : ℕ :=
  consChunk 288 0x80000000000001f8507fcc5380000000000007f66cde2fef7ffffffffffff6a00564993a <|
  consChunk 288 0x80000000000000f997c3685e7ffffffffffffdef5bb4bb387ffffffffffffdf44b4b2e56 <|
  consChunk 288 0x7fffffffffffff770cfb2ec6800000000000006eb9d68f8b7ffffffffffffea97ffd2a23 <|
  consChunk 288 0x800000000000005acbcf68777fffffffffffffe2df6c29ea80000000000000f2c8cfd5b7 <|
  consChunk 288 0x7ffffffffffffffec3ba83497fffffffffffffb51296b22d800000000000009e039f3a04 <|
  consChunk 288 0x7fffffffffffffbbcfa1ea6c8000000000000071dcd311e08000000000000002b5fbda3a <|
  consChunk 288 0x8000000000000008a31345467ffffffffffffff8f74e1e527fffffffffffffcc7f797055 <|
  consChunk 288 0x7ffffffffffffffc465a18607ffffffffffffff7e61a77027fffffffffffffa6260ed30f <|
  consChunk 288 0x800000000033c782c61063d28000000004b0ea17232b02298000000000000011c2d91925 <|
  consChunk 288 0x8000000000057a8dc0fd3212800000000003b9a4fec6304d80000000000baa07f6011f4d <|
  consChunk 288 0x800000000001d16401da380e800000000004c7235befb1e1800000000001692aeec2dc18 <|
  consChunk 288 0x800000000000ede6c9dc971980000000000237791050d5da8000000000008d78c563864c <|
  consChunk 288 0x8000000000001e54114585b38000000000021b0b0eadc9d280000000000093cac0dc86be <|
  consChunk 288 0x80000000000090694ef2720b8000000000001e82caac56188000000000014e960e80b3f0 <|
  consChunk 288 0x800000000000f5727ca29877800000000000175734b3fbf5800000000000f6459c0e086a <|
  consChunk 288 0x8000000000002107a1de5d80800000000000a9fa3117560e80000000000022a9813c4baf <|
  consChunk 288 0x80000000000000e93a750259800000000000655c4560533780000000000054cb60b174b9 <|
  0x800000000001110c33202099800000000000e3b23faeb53f8000000000000000ab83a48e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5106` pass. -/
theorem node5106_first : firstCheck 5106 node5106 = true := by
  cega

/-- The fields `13` to `24` of the node `5106` pass. -/
theorem node5106_second : fieldsCheck 13 12 5106 node5106 = true := by
  cega

/-- The stored value of the node `5107`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5107 : ℕ :=
  consChunk 288 0x80000000000001ea3280801380000000000007bd0125bd9a7ffffffffffff6dc22bb8158 <|
  consChunk 288 0x80000000000000f2996cd2737ffffffffffffdfe223c78c67ffffffffffffe02e9d5c6bc <|
  consChunk 288 0x7fffffffffffff7af9630ffe800000000000006bc993cae67ffffffffffffeb31891981f <|
  consChunk 288 0x8000000000000058aa610c837fffffffffffffe405f59c6080000000000000ec21e68f85 <|
  consChunk 288 0x7fffffffffffffff1b2184517fffffffffffffb71162dd338000000000000099a003e70c <|
  consChunk 288 0x7fffffffffffffbdbe315fd0800000000000006ef8b3fad780000000000000026253fa04 <|
  consChunk 288 0x8000000000000008a86227d27ffffffffffffff8e53ccfde7fffffffffffffcde8a5544c <|
  consChunk 288 0x7ffffffffffffffc9b6122f97ffffffffffffff7f3b627dc7fffffffffffffa86adf02cd <|
  consChunk 288 0x8000000000336dee23913cf38000000004a9b1a9ea33b62f8000000000000011599dd546 <|
  consChunk 288 0x80000000000548dba29aceb8800000000003ae625473840180000000000b3da463b25ee1 <|
  consChunk 288 0x800000000001c45e229da0a48000000000049e72678fb17a80000000000162564c49e24e <|
  consChunk 288 0x800000000000e6f6c522523d80000000000224983fb0b25d8000000000008ab6b354059d <|
  consChunk 288 0x8000000000001d8ef18539e380000000000208cff90d1bc48000000000008e647acd4144 <|
  consChunk 288 0x8000000000008d1fca54ab388000000000001d01e8e194ac800000000001455f07a3ac1c <|
  consChunk 288 0x800000000000ef3bfdb4013d80000000000016c8c64eddc4800000000000edabe652ce90 <|
  consChunk 288 0x8000000000001f2cac6a6d35800000000000a5db83af6ca08000000000002210eb36814a <|
  consChunk 288 0x80000000000000e2c918349f800000000000616bc8b4439580000000000052efce9f77d1 <|
  0x8000000000011079d563157f800000000000e1c8012a8e268000000000000000aa3797f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5107` pass. -/
theorem node5107_first : firstCheck 5107 node5107 = true := by
  cega

/-- The fields `13` to `24` of the node `5107` pass. -/
theorem node5107_second : fieldsCheck 13 12 5107 node5107 = true := by
  cega

/-- The stored value of the node `5108`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5108 : ℕ :=
  consChunk 288 0x80000000000001dc8865a20b8000000000000785758a6e557ffffffffffff7167539e930 <|
  consChunk 288 0x80000000000000ebd728bd147ffffffffffffe0c6fbf4a4d7ffffffffffffe110d9ddfb6 <|
  consChunk 288 0x7fffffffffffff7ec2f139fe8000000000000068f2d1545a7ffffffffffffebc63b13e6b <|
  consChunk 288 0x8000000000000056972444d77fffffffffffffe51deb719280000000000000e5af461d9a <|
  consChunk 288 0x7fffffffffffffff6ab982cb7fffffffffffffb900a5367e80000000000000955e76efa6 <|
  consChunk 288 0x7fffffffffffffbf9e2a514d800000000000006c292acab580000000000000021346da3b <|
  consChunk 288 0x8000000000000008aa7b5e3d7ffffffffffffff8d82d5ef17fffffffffffffcf46caccdf <|
  consChunk 288 0x7ffffffffffffffcea3c6f6e7ffffffffffffff802666d767fffffffffffffaaa071e674 <|
  consChunk 288 0x8000000000331427e49c29138000000004a27f42fe371d678000000000000010f2817731 <|
  consChunk 288 0x800000000005190c80aa1c17800000000003a3537ee3ad6a80000000000ad574f5630307 <|
  consChunk 288 0x800000000001b7bf76f15f348000000000047735cadd2b498000000000015bb87f4443a2 <|
  consChunk 288 0x800000000000e03548d51601800000000002125c72c11936800000000000880c088ef6a3 <|
  consChunk 288 0x8000000000001cce289406bd800000000001f736e4417a80800000000000892ed20ada5b <|
  consChunk 288 0x80000000000089e2bee946068000000000001b9503c0191b8000000000013c5df938bd57 <|
  consChunk 288 0x800000000000e9204bcf2e69800000000000163d809b50ed800000000000e55eef74737d <|
  consChunk 288 0x8000000000001d6c3811d190800000000000a1cd424ed2a9800000000000217adfd0bf73 <|
  consChunk 288 0x80000000000000dc8c6ecc018000000000005da2404ae22480000000000051171a44ec24 <|
  0x8000000000010fe78a02a576800000000000dfe51d1741788000000000000000a8ef1623

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5108` pass. -/
theorem node5108_first : firstCheck 5108 node5108 = true := by
  cega

/-- The fields `13` to `24` of the node `5108` pass. -/
theorem node5108_second : fieldsCheck 13 12 5108 node5108 = true := by
  cega

/-- The stored value of the node `5109`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5109 : ℕ :=
  consChunk 288 0x80000000000001cf4f6fffca800000000000074fb9b2492d7ffffffffffff74f0b78a5bd <|
  consChunk 288 0x80000000000000e54fd93a107ffffffffffffe1a4769a9c37ffffffffffffe1eb9ea1cf2 <|
  consChunk 288 0x7fffffffffffff826a02b573800000000000006634ee0ce97ffffffffffffec5631e3fe4 <|
  consChunk 288 0x80000000000000549215d2ae7fffffffffffffe62743fdcf80000000000000df6fec8a99 <|
  consChunk 288 0x7fffffffffffffffb2708b2e7fffffffffffffbae0f0743e80000000000000913e60b9c9 <|
  consChunk 288 0x7fffffffffffffc16fa2b46880000000000000696dd6c9758000000000000001c86139ae <|
  consChunk 288 0x8000000000000008a9cc5a257ffffffffffffff8d01e2f827fffffffffffffd09a50bcf7 <|
  consChunk 288 0x7ffffffffffffffd333311c27ffffffffffffff8124c5bb87fffffffffffffacc7043050 <|
  consChunk 288 0x800000000032ba0c0a8b7fa980000000049b53e99e281c3880000000000000108d54e4e1 <|
  consChunk 288 0x800000000004eae9c5453b0e800000000003987089c65dd580000000000a711012a64742 <|
  consChunk 288 0x800000000001ab879df41fd780000000000451447c2706e18000000000015550960fdf5c <|
  consChunk 288 0x800000000000d9a84a54772380000000000200b0239e8cd9800000000000857a26f2b112 <|
  consChunk 288 0x8000000000001c11bb3bb82f800000000001e630e55af85e80000000000084253f36a8e9 <|
  consChunk 288 0x80000000000086afc6a0cefc8000000000001a3ac5622cfb80000000000133971de18dba <|
  consChunk 288 0x800000000000e32236bedfae80000000000015b562cc85a2800000000000dd58d855b20c <|
  consChunk 288 0x8000000000001bc4d41055928000000000009dce02a7ee1080000000000020e67d8704e4 <|
  consChunk 288 0x80000000000000d6828c477880000000000059feb513ff918000000000004f421419e24a <|
  0x8000000000010f5560168fa5800000000000de096ab1101a8000000000000000a7aa134d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5109` pass. -/
theorem node5109_first : firstCheck 5109 node5109 = true := by
  cega

/-- The fields `13` to `24` of the node `5109` pass. -/
theorem node5109_second : fieldsCheck 13 12 5109 node5109 = true := by
  cega

/-- The stored value of the node `5110`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5110 : ℕ :=
  consChunk 288 0x80000000000001c284862e26800000000000071bbd9b91f17ffffffffffff785f3f8b0cc <|
  consChunk 288 0x80000000000000df021831e47ffffffffffffe27aca3457b7ffffffffffffe2bf2347c97 <|
  consChunk 288 0x7fffffffffffff85ef3c174e80000000000000638f389e9c7ffffffffffffece18d0c069 <|
  consChunk 288 0x80000000000000529b0f2a0a7fffffffffffffe7222ae72e80000000000000d962a9a717 <|
  consChunk 288 0x7ffffffffffffffff25854217fffffffffffffbcb2d020da800000000000008d3f083605 <|
  consChunk 288 0x7fffffffffffffc332cd24f48000000000000066c6445bb98000000000000001814863c7 <|
  consChunk 288 0x8000000000000008a6acbcdc7ffffffffffffff8ccfa2ba67fffffffffffffd1e3991e9a <|
  consChunk 288 0x7ffffffffffffffd768ba9317ffffffffffffff82376c6387fffffffffffffaedee18abb <|
  consChunk 288 0x8000000000325f7861fd8322800000000494307bbe30e87a800000000000001029f333b6 <|
  consChunk 288 0x800000000004be44ba254aa28000000000038dafd7c305a380000000000a101a048cff63 <|
  consChunk 288 0x8000000000019fb5654601cb8000000000042c7ba56cf6998000000000014f1bb370dd40 <|
  consChunk 288 0x800000000000d353d99f7574800000000001ef81357d838d800000000000830125e5c6b2 <|
  consChunk 288 0x8000000000001b59ad7cc4c5800000000001d5b1395f2be88000000000007f43c06baaf4 <|
  consChunk 288 0x8000000000008384f3599efa80000000000018f1edc2a7f48000000000012b0d4d7d75db <|
  consChunk 288 0x800000000000dd43cbabac6280000000000015306a669011800000000000d59483da0173 <|
  consChunk 288 0x8000000000001a35256c7a1080000000000099dca8bad0ae80000000000020530a262e1f <|
  consChunk 288 0x80000000000000d0a9986dc780000000000056801b3c7a0f8000000000004d716add7009 <|
  0x8000000000010ec39104fa36800000000000dc350cf031198000000000000000a6684b6a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5110` pass. -/
theorem node5110_first : firstCheck 5110 node5110 = true := by
  cega

/-- The fields `13` to `24` of the node `5110` pass. -/
theorem node5110_second : fieldsCheck 13 12 5110 node5110 = true := by
  cega

/-- The stored value of the node `5111`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5111 : ℕ :=
  consChunk 288 0x80000000000001b62400fad080000000000006e9715c6baf7ffffffffffff7bb3d57f000 <|
  consChunk 288 0x80000000000000d8ec0eb4057ffffffffffffe34a33c48107ffffffffffffe38ba5b4a3f <|
  consChunk 288 0x7fffffffffffff8953aa98bc800000000000006100e0c0247ffffffffffffed6871cbc24 <|
  consChunk 288 0x8000000000000050b1b89f2e7fffffffffffffe80f19b59880000000000000d385ffd5dc <|
  consChunk 288 0x80000000000000002ab8a52e7fffffffffffffbe76c7c4d280000000000000895f7daa51 <|
  consChunk 288 0x7fffffffffffffc4e80577e7800000000000006431e3412180000000000000013dc19f17 <|
  consChunk 288 0x8000000000000008a1578cb57ffffffffffffff8ce8bca4a7fffffffffffffd322fff87b <|
  consChunk 288 0x7ffffffffffffffdb48f80b97ffffffffffffff835dbd5b97fffffffffffffb0e86b3dd9 <|
  consChunk 288 0x8000000000320456c44736d580000000048d15864adde276800000000000000fc847fc41 <|
  consChunk 288 0x80000000000492fc3e2dd1ec80000000000383082bae5051800000000009b24f1a84521b <|
  consChunk 288 0x8000000000019446516e956d80000000000408c2e525d65b800000000001491566755463 <|
  consChunk 288 0x800000000000cd3918be575e800000000001dec387cbce29800000000000809fb7dd34b2 <|
  consChunk 288 0x8000000000001aa5fd32e02f800000000001c5aead249b4c8000000000007a8759bfa98b <|
  consChunk 288 0x80000000000080613b1a9aac80000000000017b95e8b733b80000000000122c133c4ec34 <|
  consChunk 288 0x800000000000d785ec3a1fe680000000000014ae8fcbf92c800000000000ce0e17595171 <|
  consChunk 288 0x80000000000018bbe31b92a180000000000095f8a7b44c688000000000001fc00d8fca5e <|
  consChunk 288 0x80000000000000caffce5f0a80000000000053253fb197308000000000004ba59b68d821 <|
  0x8000000000010e31e5807290800000000000da6799c4dbc38000000000000000a529e5ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5111` pass. -/
theorem node5111_first : firstCheck 5111 node5111 = true := by
  cega

/-- The fields `13` to `24` of the node `5111` pass. -/
theorem node5111_second : fieldsCheck 13 12 5111 node5111 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

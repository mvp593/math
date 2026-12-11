# Deterministic integer 3SUM

The Lean theorem `Race.bound` proves the Big O Speedrun word-RAM bound
$O(n^{1.920279408184742849641292904807179067})$. The exact exponent is
`1920279408184742849641292904807179067/1000000000000000000000000000000000000` (= $1.920279408184742849641292904807179067$). This improves the previous published exponent $1.920279408184742852448318176341826334$ by $2807025271534647267/1000000000000000000000000000000000000\approx2.81\times10^{-18}$.
Continuation of the same retune sequence: the ternary profile counts (on the $3\times10^{17}$ grid) and cut slope were re-optimised at the $V$ Gibbs roots (continuous counts optimum, bank/query balanced), with all logarithm intervals regenerated at the $10^{-36}$ grid, and the margins carried through the deterministic solver's running-time proof.
[Big O Speedrun leaderboard](https://bigospeedrun.com/3sum)

## Build

This directory contains the Lean solver and all its project-local proof
modules. The pinned Lake dependencies include Mathlib. With the pinned Lean
4.33.1 toolchain in a Docker environment, run these commands from this directory.

```sh
lake exe cache get
lake build +Submission:olean
```

In the math workspace, the same commands can run through the shared cache.

```sh
./lean-docker math-repo/3sum lake exe cache get
./lean-docker math-repo/3sum lake build +Submission:olean
```

The entry point is [Submission.lean](Submission.lean). Lean reports that
`Race.bound` depends on `propext`, `Classical.choice`, and `Quot.sound`.

## Source credit

The solver uses Wang Jiong-han's weighted cache in the pinned upstream proof and
floration's prior refinement of c0ldzy17's ternary construction, with
numerical certificates and parameter refinements from Joshua Wharton and
Hrishik Sai Bojnal.
Anthropic supplied the word-RAM formalization of the work by Josh Alman and
Virginia Vassilevska Williams. The packaged proof is based on
`floration/bigOspeedrunning` at `9434eabeaa4a9a598459d58dcf557ab9b39ace8c`.
[Pinned source](https://github.com/floration/bigOspeedrunning/tree/9434eabeaa4a9a598459d58dcf557ab9b39ace8c)

<details>
<summary>Third-party attribution and license text</summary>

```text
Inherited source and license provenance
======================================

The license text below is copied from benchmark/LICENSE in the
verified source project. It accompanies the inherited sources bearing
the original Apache-2.0 copyright/license notices. Those notices have
been preserved byte-for-byte. In the inherited benchmark files, staging
changes only local import paths. Additional ThreeSum proof modules also
contain compatibility edits for the verifier's pinned Lean version.

The inherited benchmark sources are EndStatement.lean,
PaperStatements.lean, and the ThreeSumApsp/ directory, now beneath
Submission/. Their recorded upstream is the 3sum-apsp source tree
vendored by qawbecrdtey/ImprovedExponents at commit
0725f2477587d67212936777b8a264c9793ac7bb. Original Anthropic, PBC
copyright notices and source credits are retained.

This staging notice does not assign a new author, copyright owner,
or license to any additional project source.

Changes for the 1.920279408184742849641292904807179067 bound
=================================================
Submission.lean exports the refined Race.bound. The following inherited
files were modified to tighten the weighted runtime estimates and margins.
The ternary profile counts (on the 300000000000000000 grid), the cut slope,
and the Gibbs roots were retuned at fixed digit costs 1369/2740, all
logarithm interval bounds in Parameters.lean were regenerated at a
$10^{-36}$ grid, the slack-chain unit was shrunk to $2\times10^{-36}$ by
raising the profile threshold to $K\ge10^{37}$, and the derived schedule
numerals were updated accordingly:

  Submission/Weighted/Parameters.lean
  Submission/Weighted/GlobalParameters.lean
  Submission/Weighted/GlobalLocalParameters.lean
  Submission/Weighted/Schedule.lean
  Submission/Weighted/Global/DimensionBounds.lean
  Submission/Weighted/Global/LightTernaryPrefixSetup.lean
  Submission/Weighted/Global/TernaryActualColoredRuntime.lean
  Submission/Weighted/Global/TernaryActualPrefixRuntime.lean
  Submission/Weighted/Global/TernaryActualSeedRuntime.lean
  Submission/Weighted/Global/TernaryArenaCountReady.lean
  Submission/Weighted/Global/TernaryArenaPrefixFootprints.lean
  Submission/Weighted/Global/TernaryArenaPrefixPrepareAllocation.lean
  Submission/Weighted/Global/TernaryCoverCapParameters.lean
  Submission/Weighted/Global/TernaryCoverFrequency.lean
  Submission/Weighted/Global/TernaryCoverScale.lean
  Submission/Weighted/Global/TernaryEntropyRates.lean
  Submission/Weighted/Global/TernaryGoodOutputCatalog.lean
  Submission/Weighted/Global/TernaryOversizeOverhead.lean
  Submission/Weighted/Global/TernaryOversizePrime.lean
  Submission/Weighted/Global/TernaryOversizeRates.lean
  Submission/Weighted/Global/TernaryPartitionCount.lean
  Submission/Weighted/Global/TernaryPrefixSetupResources.lean
  Submission/Weighted/Global/CountFrontendBudget.lean
  Submission/Weighted/Global/TernaryConcreteProfile.lean
  Submission/Weighted/Global/TernaryActualRuntimeParameters.lean
  Submission/Weighted/Global/TernaryArenaFixedParameters.lean
  Submission/Weighted/Global/TernaryPairedCollisionRate.lean
  Submission/Weighted/Global/TernaryPairedFamilyMargin.lean
  Submission/Weighted/Global/TernarySignedParameters.lean

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

</details>

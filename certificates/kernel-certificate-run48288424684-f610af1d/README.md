# Official CI kernel certificate: run 48288424684 on commit f610af1d

`kernel-certificate-run48288424684.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 16278870196) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/metriplectic-world-model/actions/runs/48288424684 (conclusion: success)
- Commit: f610af1dfa8aaddc56301c4aa578bcae8c3acecc (main, "Merge pull request #11 from BenFrohman/fix/lean-version-statements-20261209")
- Run date: 2026-12-09 05:08 CT (11:08 UTC)
- Artifact expires on GitHub: 2027-03-09
- Zip SHA-256: 6cc0a5443ea9e3efc13cc891afa521cc1de71150a0c5cbfc2ed535decbcc69c1

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at f610af1d are identical to those on `main` when this file was added.

Contents (16 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, lake-manifest.json, lake-manifest.json.sha256, lake-manifest.json.sha256sum, lean-toolchain, lean-toolchain.sha256, lean-toolchain.sha256sum, leanchecker.txt, mathlib-rev.txt, modules.txt, sorry-scan.txt, versions.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8309 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 765 theorems in 43 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 45 of 45 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 43937867300) are unchanged and kept as history.

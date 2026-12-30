# Sharp Size Bounds for Exact MCSP in DNNF and Read-Once Nondeterministic Branching Programs

James W. E. Kavanagh · 30 December 2026 · preprint and verification package 1.1.0

[alphaXiv preprint](https://www.alphaxiv.org/abs/2612.exact-mcsp-dnnf-branching-programs) · [DOI: 10.83249/1ejs-bv02](https://doi.org/10.83249/1ejs-bv02) · [Citation](#citation)

[Paper](Readers.pdf) · [TeX](Readers.tex) · [References](references.tex) · [Audit](AUDIT.md)

## Result

For fixed arity $n$ and cap $s$, exact MCSP accepts a complete $2^n$-bit truth table precisely when a circuit of at most $s$ gates computes it. All 16 binary Boolean functions are available at unit cost. Inputs, constants and fanout are free. The output selects a wire without free negation.

Let $W$ denote the minimum number of vertices, counted separately in each model.

- **DNNF** uses binary conjunctions with disjoint variable supports and unrestricted binary disjunctions over literals and constants.
- **Syntactic read-once nondeterministic branching programs** allow binary guesses and adaptive queries. No path may query the same table position twice.

In each model, uniformly as $n$ tends to infinity,

$$
\log_2 W=s\log_2 s+O(s\log\log s),
\qquad \lceil n/2\rceil\le s\le 2^n/n^4.
$$

Listing the accepted tables gives the right leading term even when the recognizer can share subcomputations. The lower bound uses almost orthogonal tables and counts collisions across an entire rectangle cover, allowing each rectangle its own partition. The result does not extend by this argument to unrestricted circuits or semantic read-once programs and has no conclusion about P versus NP.

## Verification

Clean project builds on Windows x64 and Linux x86-64 (WSL2) matched all 127 named reports across 23 modules and the [dependency audit](reference/closure.stdout). The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. The compiler and external dependency builds remain trusted.

The [release](https://github.com/jwekavanagh/sharp-mcsp-dnnf-read-once-bounds/releases/tag/v1.1.0) contains the original [standalone ZIP](https://github.com/jwekavanagh/sharp-mcsp-dnnf-read-once-bounds/releases/download/v1.1.0/mcsp-readers-1.1.0.zip) and [SHA-256 file](https://github.com/jwekavanagh/sharp-mcsp-dnnf-read-once-bounds/releases/download/v1.1.0/mcsp-readers-1.1.0.zip.sha256). The repository updates documentation, citation metadata and file checksums. The paper, proofs, scripts and reference data are identical. Use the manifest supplied with your copy.

## Reproduction

Keep the files byte-for-byte as extracted. Use Git, Python 3.10 or newer with the standard library, and elan on x86-64. The pinned toolchain is Lean 4.37.0-rc1 at commit 0b77e12952ad39077d80d8bd6b66d601f225c321. The Lake manifest pins Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 and eight transitive repositories. Run from the extracted mcsp-readers directory. For a network setup leave MCSP_PACKAGES unset. Use the shipped manifest unchanged.

### Windows x64

Use a short writable extraction path, Git, Python 3.14.3, elan and the pinned Windows GNU build of Lean 4.37.0-rc1 with Lake. Run from the extracted directory in PowerShell. With elan installed, the first Lean command may download the pinned toolchain. The fetch step needs network access to the upstream repositories and Mathlib cache.

```powershell
python -X utf8 -B check.py
lean --version
python -X utf8 -B fetch.py
python -X utf8 -B replay.py replay1
python -X utf8 -B check.py replay1
```

### Linux x86-64

Use the official GNU/Linux release with elan on a glibc host, Git, Python 3, tar, curl and zstd. Use a native Linux filesystem and Linux dependency builds. Run the following from a fresh extraction.

```bash
set -eu
unset MCSP_PACKAGES
sha256sum -c SHA256SUMS
python3 -X utf8 -B check.py
lean --version
python3 -X utf8 -B fetch.py
python3 -X utf8 -B replay.py replay1
python3 -X utf8 -B check.py replay1
```

Linux uses a file lock, a single Lean thread and a timeout per step. Use host or cgroup controls for memory limits on Linux. The release check accepts the pinned version and commit with the Linux target triple. The bundled reference data come from Windows. The platform string is checked separately on Linux. Both systems must match the same named reports and closure.

### Replay details

Use a new output directory each time. Run one verification at a time. The Windows job guard uses one Lean thread, a 5 GiB aggregate job limit, a 3 GiB reserve for available physical memory and commit, and 1800 seconds per step. Allow additional system headroom. The lock applies within one extraction. After successful setup skip fetch.py for repeats. If setup fails, retain the logs in .lake/setup and retry in a fresh extraction.

For offline use with the toolchain installed, skip fetch.py and set the process environment variable MCSP_PACKAGES to the directory of already built pinned Git checkouts. Leave it unset for the normal path. The runner checks dependency revisions and tracked modifications. It compiles every project source into a new temporary object tree using the external build caches. No project objects are shipped. The external libraries and compiler are trusted. The Windows runner checks the exact platform version string.

Success gives 127 named reports in 23 modules. Audit.lean walks dependencies from all imported project declarations. The last command compares the named reports, closure and guard status to reference data. Timings need not match. SHA256SUMS checks file integrity against the supplied inventory, without authenticating the publisher.

## Read the statements

Start in [ReaderAsymptotic](Research/Circuits/ReaderAsymptotic.lean) with Research.ReaderAsymptotic.uniform and predecessor. The hypothesis n ≤ 2s is equivalent to ⌈n/2⌉ ≤ s. At s = n − 1 no further cap hypothesis is needed in predecessor. [SharpReader](Research/Circuits/SharpReader.lean) proves the full finite inequalities in sharpWide and preserves the stronger constants from n + 3 in sharp. Follow [ExactReader](Research/Circuits/ExactReader.lean) and [MinimumReader](Research/Circuits/MinimumReader.lean) to the actual minimum and [SupportDescent](Research/Circuits/SupportDescent.lean) for local graph rules. The circuit predicate is in [B2](Research/Foundations/B2.lean). Section 6 of the paper maps the remaining arguments.

To typeset a separate copy, copy Readers.tex and references.tex into a working directory and run `tectonic Readers.tex` there. Rebuilding the PDF can change its byte hash. See NOTICE for reused materials.

## Citation

Cite the preprint for the mathematical results. Cite the verification software separately using [CITATION.cff](CITATION.cff). Include the archive digest when identifying the exact copy.

```bibtex
@misc{kavanagh2026readers,
  author = {Kavanagh, James W. E.},
  title = {{Sharp Size Bounds for Exact MCSP in DNNF and Read-Once Nondeterministic Branching Programs}},
  year = {2026},
  publisher = {alphaXiv},
  note = {Preprint},
  doi = {10.83249/1ejs-bv02},
  url = {https://www.alphaxiv.org/abs/2612.exact-mcsp-dnnf-branching-programs}
}
@software{kavanagh2026readerslean,
  author = {Kavanagh, James W. E.},
  title = {{Lean verification for Sharp Size Bounds for Exact MCSP in DNNF and Read-Once Nondeterministic Branching Programs}},
  year = {2026},
  version = {1.1.0},
  url = {https://github.com/jwekavanagh/sharp-mcsp-dnnf-read-once-bounds/releases/tag/v1.1.0}
}
```

## Licensing and disclosure

The manuscript, its source and bibliography use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification materials use [Apache 2.0](LICENSE). See [NOTICE](NOTICE).

OpenAI Codex assisted with proof development, integration of the supplement, Lean formalization, literature searches, verification and drafting. See the disclosure in the paper. Machine checking covers the formal statements. Model interpretation, attribution and priority require human review.

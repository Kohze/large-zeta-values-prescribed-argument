# Large zeta values with prescribed argument

Robin Gounder and Samuel Schmidt · 15 December 2026

[Paper](angle/Large-Zeta-Values-with-Prescribed-Argument.pdf) · [LaTeX](angle/Large-Zeta-Values-with-Prescribed-Argument.tex) · [Lean guide](angle/lean/README.md) · [Verification output](angle/checks.txt) · [Release](https://github.com/Kohze/large-zeta-values-prescribed-argument/releases/tag/v1.0.0)

The paper compares a large critical-line value of the Riemann zeta function with nearby values on every prescribed ray. It also treats repeated alternating values on opposite rays in a single shrinking interval.

The [residue proof](supplement/A-Residue-Proof-of-the-Ray-Comparison.pdf) gives a second derivation at the exact generalized Gram points. Its [contour checks](supplement/checks.txt) run with the other finite tests.

Lean checks the local comparison and positive ray gain under analytic hypotheses. The analytic estimates, global peak selection, repeated hits and alternative contour proof rely on the written arguments.

Research preprint prepared with OpenAI assistance. It has not been independently peer reviewed.

## Quick checks

Extract the ZIP before running commands. Use a short directory on Windows. The commands below run from the extracted directory containing this file.

```text
python -B verify.py
python -m pip install mpmath==1.3.0
python -B verify.py --checks
```

The first command requires only Python 3.10 or later. It checks all listed SHA-256 digests, the project source inventories, the named theorem reports and the recorded kernel replay coverage. The optional final command also repeats the finite tests. Run in normal Python mode with assertions enabled. These commands do not run Lean. Manifest hashes identify bytes and help detect changes. They provide no independent timestamp or guarantee of authorship.

Each project's `check.py` can also be run separately. The stored outputs use Python 3.11.5 and mpmath 1.3.0. Slight changes in floating-point output across systems are possible. A test failure exits with a nonzero status. The tests cover particular identities and examples. They cannot establish limiting estimates, novelty or computability classifications.

## Replaying Lean

Use Git, elan, the pinned Lean 4.34.1 toolchain and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The dependencies and compiled libraries are external. In each relevant `lean` directory, follow its own `README.md`. A prebuilt clean Mathlib checkout can be shared across the projects. For example, from a project's Lean directory run

```text
python -B replay.py --mathlib /path/to/clean/prebuilt/mathlib
```

The scripts build the project modules, inspect named declarations for dependencies on axioms and run the toolchain's kernel checker on the project modules. The allowed standard dependencies are propositional extensionality, classical choice and quotient soundness. A successful replay certifies the Lean statements under their stated hypotheses. Each paper and the corresponding Lean guide specify the remaining mathematical inputs. This paper does not have a complete end-to-end formal proof.

## Rebuilding the PDFs

Use a working copy. A fresh PDF may have different bytes because of metadata, fonts or TeX versions. Preserve the extracted original for the manifest check.

For a minimal build, enter the paper directory and run XeLaTeX on its main file three times. The main file has the same stem as the PDF. The layout uses Times New Roman, newtxmath, geometry, amsmath, amsthm, booktabs, fontspec, microtype and hyperref. The smaller TeX files are included by the main document.

For the optional automated build, put XeLaTeX and Poppler's `pdftoppm` on PATH, install PyMuPDF and Pillow in Python and run

```text
python -B build.py
```

Give a directory name as an argument to build only that manuscript. The build directory receives TeX logs, extracted text, layout diagnostics and page images. The build replaces the working copy's PDFs. Page renderings, temporary compiler outputs and downloaded literature are excluded from the release archives.

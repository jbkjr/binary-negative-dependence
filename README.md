# Binary negative regression does not imply negative association

Jack Koch · Probability · 21 December 2026

There is a strictly positive law on fourteen bits with the following property.
After any bits have been fixed, changing a fixed zero to a one can only
decrease the probability of every increasing event on the remaining bits.
Nevertheless two increasing events on disjoint halves have **positive**
covariance. In each half, split the seven bits into groups of three and
four and ask if both groups contain a one.

This answers the binary question of [Dubhashi and Ranjan, §4](https://pure.mpg.de/rest/items/item_1819465_5/component/file_2599478/content).
Full negative regression implies conditional negative correlation (CNC).
The fourteen-bit law therefore satisfies CNC and fails even unconditional
negative association. This refutes the strong form of Pemantle's Conjecture 3,
since CNC is equivalent to the hereditary negative lattice condition.
[Pemantle, Conjecture 3](https://arxiv.org/abs/math/0404095) ·
[Kahn and Neiman, Proposition 2(a)](https://arxiv.org/abs/0712.3507)

Swee Hong Chan's concurrent note gives a full-support eight-bit law with
strictly negative covariances for each pair of unfixed bits under every
pinning. His witness uses a single bit and blocks of three and four. The bit
has positive covariance with the event that at least one of the two blocks consists entirely of ones.
That event is more likely when the bit is one than when it is zero, which
violates full negative regression. Our fourteen-bit construction preserves
full negative regression and gives a positive covariance between events
on two disjoint seven-bit groups.
[Chan, Theorem 1.1 and (1.1)](https://sites.math.rutgers.edu/~sc2518/PDFs/CNCnotCNA)

Su and Hu gave a ternary counterexample. The formal statement here concerns
binary coordinate pinning. Rayleigh properties with arbitrary external fields
are outside its scope. [Su and Hu, Table 4.1](https://arxiv.org/abs/2609.23313)

## Reproduce the checks

For exact arithmetic, use Python 3.10 or newer, with no dependencies.

```sh
python3 -I -B verification/check_small.py
python3 -I -B verification/check_labelled.py
```

The first enumerates count rectangles. The second checks labelled
cubes using an integer flow algorithm. Both check the displayed 14-bit
construction and a separate 8-bit construction from the accompanying note
with conditional negative correlation and positive covariance between a bit
and an increasing event on the other bits.
[Details and expected counts](verification/README.md)

For the machine proof, use Elan and the pinned Lean and Mathlib v4.37.0.
From this directory, with dependency downloads available on first use, run

```sh
lake exe cache get
sh scripts/check-lean.sh
```

The default build compiles the proof. The script checks Lean's axiom
reports for both theorems. It exits with an error on a mismatch. The
expected list is `propext`, `Classical.choice`, and `Quot.sound`.

## What to inspect

- [Challenge.lean](Challenge.lean) states the comparison target independently.
  It is for Comparator only. Its deliberate statement placeholder is the
  only `sorry` and is outside the default build. No proof module imports it.
- [Solution.lean](Solution.lean) proves `BinaryNRD.counterexample14`
  and the supplementary `BinaryNRD.counterexample18`.
  [comparator.json](comparator.json) selects the fourteen-bit theorem.
- [Definitions](BinaryNRD/Definitions.lean) defines the cube, coordinate
  dependence, conditional event masses, full regression and negative
  association. The two comparisons are cross-multiplied. Because every
  weight is positive, each conditioning event has positive mass.
- [Seven](BinaryNRD/Seven.lean) specifies the arrays. [Tests](BinaryNRD/Tests.lean)
  and [Lift](BinaryNRD/Lift.lean) turn their finite checks into inequalities
  for all faces. [Minimum](BinaryNRD/Minimum.lean) justifies symmetry by
  taking the largest minimizing upper set. [Abstract](BinaryNRD/Abstract.lean)
  couples the factors and applies the covariance calculation.

The theorem gives positive real weights for every word. This full-support
example suffices to refute the binary implication. Upper events suffice for
regression of all increasing real functions by a finite level-set decomposition.
The proof uses a sufficiently large integer multiplier. The Python files
verify the fixed multiplier in the note. The Lean statement covers the
fourteen-bit existence claim. The accompanying note also treats an eight-bit
example and the minimum-dimension relation.

## Origin and review

Jack Koch initiated and directed the project. AI agents identified the
problem and developed the constructions, proofs, formalization and text.
GPT-6.3 Astra found the two-copy construction and the eighteen-bit example.
Claude Fable 5.2 found the smaller seven-bit factor. GPT-6.3 Astra and
GPT-6.2 Sol formalized the argument and its fourteen-bit instance.
Claude, Gemini and GPT agents performed separate reviews and exact checks
with different scopes. The fourteen-bit factor received independent
Gemini and GPT checks. At the initial release, no human had checked and
understood the mathematics. No human peer review or registry acceptance is claimed.

The literature search also consulted two public proposals concerning these
questions. [Left to Solve #247282](https://github.com/lefttosolve2/open-math-agents/pull/247282) ·
[Left to Solve #247070](https://github.com/lefttosolve2/open-math-agents/pull/247070)

## License

The Lean development, verification code and documentation in this repository
are available under the [Apache License 2.0](LICENSE). The companion research
paper is distributed separately.

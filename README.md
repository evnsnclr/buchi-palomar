# Büchi’s problem over the integers

One positive length works for all integer starts and offsets. If every
value of $(x+n)^2+a$ for $0\le n<M$ is an integer square, then $a=0$.
The length is existential. The result gives neither $M=5$ nor $M=27$.

[Challenge](Challenge.lean) contains the independent target from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Wikipedia/Buchi.lean#L33-L44)
and one comparison placeholder. [Solution](Solution.lean) proves
`Buchi.buchi_problem` without importing Challenge. The solution combines
eight application modules, dropping diagnostic commands and exposing
two helper definitions. The vendored OAI library supplies OpenAI’s
proved bound on rational linear forms. The rest of the proof puts
27-term examples on a fixed algebraic curve. Sufficiently many translates
force one of finitely many offsets. For each nonzero offset a difference
of squares has finitely many integer factorizations. One extra shift
then rules out arbitrarily long nontrivial runs.

Read the [argument](https://github.com/evnsnclr/solved-conjectures/blob/c64ab884c18767ae70b10332d161be6fb77833ed/results/buchi/PROOF.md)
and [contributions](https://github.com/evnsnclr/solved-conjectures/tree/c64ab884c18767ae70b10332d161be6fb77833ed/results/buchi#contributions).
Evan Sinclair Smith directed the research. OpenAI Codex assisted with
proof development, formalization, verification and this port. The statement
comes from aditya-ramabadran and mo271. Hector Pasten and Jack Ryan
supply related arguments as detailed in [formalization.yaml](formalization.yaml).
The separate Pasten specialization is unnecessary for this theorem.

## Reproduction

Use the pinned Lean 4.35.0 toolchain and manifest. With dependency access
and Linux bubblewrap available, run the following in this directory.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build Challenge Solution
bash scripts/verify-comparator.sh
```

The last command uses the bundled comparator. Allow only propext,
Classical.choice and Quot.sound. A local source check or direct compilation
alone does not establish a registry verification result.

## License

Copyright 2026 Evan Sinclair Smith. Original contributions are licensed under
[Apache 2.0](LICENSE). See [NOTICE](NOTICE) and [third-party licenses](licenses/README.md)
for upstream credit and terms.

## Submission note

This commit changes only this file. It was made on 18 December 2026 to submit the package to Palomar again, after the submission of 15 December passed verification and review but did not register. The Lean sources and build files are those of commit `5f62131`.

# Coloring disjoint bases and the Borsuk number of a matroid

Lean proofs for the paper, including Conjecture 7.1 and Question 7.2 of [López-Campos, Meunier and Ramírez Alfonsín, §7](https://arxiv.org/pdf/2506.17082v1#page=14).

## Reproduce the checks

Install [Lean via elan](https://lean-lang.org/install/) and Git. Start from a fresh copy of the exact revision cited with the paper. Run the following commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads precompiled Mathlib dependencies to save build time. It is optional. The initial build needs network access for the pinned toolchain and libraries. Keep the committed manifest unchanged. The default target builds the proofs and the audit. The last command displays the statements and axiom reports again.

For a second check with Lean's bundled kernel replay tool, use the explicit module prefix.

```sh
lake env leanchecker --verbose MatroidPaper
```

[Audit.lean](Audit.lean) prints 36 named declarations and their axiom dependencies, including the external union results. It rejects locally declared axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Look for `AXIOM SCAN OK modules 46`. The scan covers all declarations in the imported proof modules. Kernel replay still trusts the Lean implementation and imported environment.

## Match the statements to the paper

Names below are relative to the namespace `MatroidPaper`. The links lead to the statements and proofs.

| Result | Lean declaration |
|---|---|
| Theorem 1.1, prime powers and unordered packings | [LMR.all_ground_coloring](MatroidPaper/AllGround.lean#L56) |
| Theorem 1.2, exact cyclic-flat formula with ties | [LMR.literal_scores_finite](MatroidPaper/ScoreTransport.lean#L100) |
| Conjecture 7.1, bound for all components | [LMR.conjecture](MatroidPaper/Partitions.lean#L73) |
| Question 7.2, direct-sum equality | [LMR.sum_f](MatroidPaper/Ground.lean#L83) |
| Lemma 2.1, deletion threshold | [Deletion.deletion_formula](MatroidPaper/Deletion.lean#L211) |
| Corollary 2.2, unequal targets | [Converse.mixed_target_iff](MatroidPaper/Converse.lean#L129) |
| Geometric transfer and dimension bound | [LMR.split_iff](MatroidPaper/RealHull.lean#L92), [LMR.geometric_bound](MatroidPaper/RealHull.lean#L144) |
| Disjoint-base graphs of positive-rank sums | [Thesis.question_4](MatroidPaper/Thesis.lean#L95) |

Check the definitions of [edges and colorings](MatroidPaper/Unordered.lean#L11), [partitions and components](MatroidPaper/Partitions.lean#L12) and [cyclic-flat scores](MatroidPaper/Gap.lean#L142). The four main statements allow finite grounds inside arbitrary ambient types. The coloring theorem assumes positive rank. The score formula and component bound require two distinct bases. The sum law includes single-basis factors, whose partition number is infinite. The geometric statements use a finite coordinate type. The unequal-target result assumes finite labels, positive rank and a maximizing deficiency score. Its maximum target must be a prime power.

The formal coloring proof uses a finite cochain obstruction in place of the article's topological genus argument. The formal proofs establish the encoded conclusions. Readers should check the correspondence with the written mathematics and the historical questions separately.

## Dependencies and provenance

[Lean 4.37.0-rc2](lean-toolchain) and the [Lake manifest](lake-manifest.json) pin the environment. The project imports the [matroid union development in CslibFrontier](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Algorithms/Lean/Matroid/Union.lean), which depends on Cslib and Mathlib. OpenAI Codex agents developed the Lean proofs under human research direction. Verification uses Lean and the reproducible checks above.

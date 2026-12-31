# arithmetic-bridge

[![CI](https://github.com/moenarch-research/arithmetic-bridge/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/arithmetic-bridge/actions/workflows/ci.yml)

Theorems on provability, incompleteness and truth, applied to Peano arithmetic and other theories of arithmetic, in Lean 4.

The arithmetic comes from [Foundation](https://github.com/FormalizedFormalLogic/Foundation), a library of the project Formalized Formal Logic by Shogo Saitou and Mashū Noguchi: the coding of syntax, the derivability conditions, the diagonal lemma, Σ₁-completeness and Solovay’s two theorems. The abstract theorems come from [provability-logic](https://github.com/moenarch-research/provability-logic), [computable-inquiry](https://github.com/moenarch-research/computable-inquiry) and [theories-of-truth](https://github.com/moenarch-research/theories-of-truth), which take facts about arithmetic as hypotheses. New here are the proofs that these hypotheses hold for theories of arithmetic, and what follows from both sides together. An independent library, not part of that project.

**[Tour with examples](https://moenarch-research.github.io/arithmetic-bridge/)** · [all definitions and theorems](https://moenarch-research.github.io/arithmetic-bridge/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ArithmeticBridge.Provability`](ArithmeticBridge/Provability.lean) | theories that contain `𝗜𝚺₁` satisfy the derivability conditions and have the fixed points that `ProvabilityLogic` asks for; Löb’s theorem and the second incompleteness theorem as instances |
| [`ArithmeticBridge.Solovay`](ArithmeticBridge/Solovay.lean) | the GL of `ProvabilityLogic` and the GL of Foundation prove the same formulas; Solovay’s theorem; a decision procedure for “`T` proves all readings of this modal formula”; theories of finite height, which prove some sentence “falsity is provable in `T`”, “it is provable that falsity is provable” and so on |
| [`ArithmeticBridge.TrueSchemes`](ArithmeticBridge/TrueSchemes.lean) | the logic S of the modal formulas whose readings are all true in ℕ, its reduction to GL, and its decidability |
| [`ArithmeticBridge.Inquiry`](ArithmeticBridge/Inquiry.lean) | theories that contain `𝗥₀` as formal systems with a computable proof test: Rosser’s theorem, undecidability, no computable bound for the search for a proof; provability is decidable in the limit, truth in ℕ is not |
| [`ArithmeticBridge.Truth`](ArithmeticBridge/Truth.lean) | formulas of arithmetic as candidates for a truth predicate: Curry’s paradox, Montague’s theorem, the paradox of the knower, Tarski’s theorem |

A reading of a modal formula gives a sentence of arithmetic for each atom, and reads `□` as “provable in `T`”. For Σ₁-sound `T` it is decidable whether `T` proves all readings of a formula, although `T` itself is undecidable:

```lean
-- □p → □□p
example : ∀ f : Unit → ArithmeticSentence, 𝗣𝗔 ⊢ reading 𝗣𝗔 f (.imp (.box p) (.box (.box p))) := by
  decide

-- □p → p
example : ∃ f : Unit → ArithmeticSentence, 𝗣𝗔 ⊬ reading 𝗣𝗔 f (.imp (.box p) p) :=
  exists_not_provable_reading (by decide)
```

The second example says that Peano arithmetic leaves some instance unproved. The instance itself is not computed.

Each theorem names the class of theories for which it holds:

| Theorem | Theories |
| --- | --- |
| `loeb_theorem`, `second_incompleteness` (consistent `T`), `provable_reading` | contain `𝗜𝚺₁`, with a Σ₁ presentation |
| `solovay_of_height_eq_top` | the same, and of infinite height: `T` proves none of `□⊥`, `□□⊥`, … |
| `solovay` | the same as in the first row, and Σ₁-sound. This implies infinite height |
| `solovay_true` | the same as in the first row, and true in ℕ |
| `exists_undecided`, `exists_not_halts_not_provable`, `not_computablePred_provable` | contain `𝗥₀`, consistent, recursively enumerable |
| `montague`, `exists_not_provable_tSentence` | contain `𝗜𝚺₁`, consistent |

`𝗣𝗔` and `𝗜𝚺₁` belong to all these classes. `𝗣𝗔` is Foundation’s Peano arithmetic, the axioms `𝗣𝗔⁻` of discretely ordered semirings with induction for all formulas, and “provable in `𝗣𝗔`” uses the Σ₁ presentation of these axioms that Foundation declares as an instance.

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ArithmeticBridge"
git = "https://github.com/moenarch-research/arithmetic-bridge"
rev = "v0.2.0"
```

Then `import ArithmeticBridge`, or a single module. Version 0.2.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

The cache of Mathlib does not contain Foundation. The first build compiles about 190 of its modules, which took seven minutes with two threads.

The names of the libraries overlap: `Formula`, `Theory` and `ProvabilityLogic` also exist in the namespace `FFL` of Foundation. It helps to write `open ModalLogic ProvabilityLogic` before `open FFL`.

## Scope

Missing are:

* decisions about other sentences. `decide` settles modal formulas, and single sentences only if these are built from falsity, implication and “provable in `T`”. No procedure settles all sentences of arithmetic, see `not_computablePred_provable`;
* an unprovable instance as a concrete sentence. `exists_not_provable_reading` states that there is one;
* a typed truth predicate, and Kripke’s fixed points over ℕ. The ground models of `theories-of-truth` have names for sentences but no function symbols, so ℕ with a coding of syntax is not one of them;
* arithmetic with a new predicate symbol for truth or knowledge. `montague` and `montague_knower` are about formulas of the language of arithmetic itself;
* theories in languages other than that of arithmetic, such as set theory.

The decision procedure goes through all truth-value assignments to the atoms and boxes of the formula. It is meant for small formulas.

## Related work

* [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) is the basis of this library and goes much further in arithmetic. It proves Löb’s theorem, both incompleteness theorems, Rosser’s theorem, undecidability of all consistent theories that contain `𝗥₀`, Tarski’s theorem, and Solovay’s theorems for GL and S, also for theories of finite height. That the length of the shortest proofs has no computable bound is contained in its `computablePred_provable_of_minProof_le`. The docstrings here say which of its theorems a statement corresponds to. [FormalizedFormalLogic/ProvabilityLogic](https://github.com/FormalizedFormalLogic/ProvabilityLogic) contains sequent calculi, Solovay’s theorems for GL and S, and the decidability of GL by proof search. [FormalizedFormalLogic/AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri), built on Foundation, has the diagonal lemma over `𝗥₀`, separation of disjoint recursively enumerable sets in the consistent extensions of `𝗥₀`, and Solovay’s theorem over elementary arithmetic.
* [typhdotcom/incomplete](https://github.com/typhdotcom/incomplete) proves Löb’s, Rosser’s and Solovay’s theorems for a specification of Lean’s own type theory.
* In [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), `PaperLib.Logic.Arithmetic.LobIncompleteness` has the diagonal lemma, Tarski’s theorem, incompleteness and Löb’s theorem over Robinson arithmetic, `PaperLib.ModelTheory.Arithmetic.LobIncompleteness` has Löb’s theorem and the second incompleteness theorem for Peano arithmetic, and `PaperLib.Logic.Modal.ProvabilityCompleteness` has soundness and finite completeness of GL.

This library is a small layer between libraries. It adds to Solovay’s theorems a decision procedure that `decide` runs in Lean’s kernel, and it carries the abstract theorems of the other three libraries over to arithmetic, among them Montague’s theorem and the paradox of the knower. We did not find these two in the projects above.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* B. Rosser, *Extensions of some theorems of Gödel and Church*, The Journal of Symbolic Logic 1, 1936
* M. H. Löb, *Solution of a problem of Leon Henkin*, The Journal of Symbolic Logic 20, 1955
* R. Montague, *Syntactical treatments of modality, with corollaries on reflexion principles and finite axiomatizability*, Acta Philosophica Fennica 16, 1963
* R. M. Solovay, *Provability interpretations of modal logic*, Israel Journal of Mathematics 25, 1976
* J. Stern, *Montague’s theorem and modal logic*, Erkenntnis 79, 2014
* V. McGee, *Maximal consistent sets of instances of Tarski’s schema (T)*, Journal of Philosophical Logic 21, 1992
* R. Verbrugge, *Provability Logic*, T. Bolander, *Self-Reference*, and V. Halbach and G. E. Leigh, *Axiomatic Theories of Truth*, Stanford Encyclopedia of Philosophy

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)

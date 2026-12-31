/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ArithmeticBridge

/-!
# What arithmetic knows about its own proofs

A detective has proved that the butler or the gardener did it. Has she then proved it of the butler,
or proved it of the gardener? No: the “or” may be all she has. With “and” it is different. A proof
that both did it gives a proof for each of them.

Such patterns can be studied where “proved” has an exact meaning. **Peano arithmetic** is a list of
axioms for the numbers 0, 1, 2, … with addition and multiplication, together with the principle of
induction. It speaks only about numbers. But sentences and proofs are texts, and texts can be coded
as numbers. So there is a formula of arithmetic that says “the sentence with this number has a proof
in Peano arithmetic”. For a sentence `a` we write `□a` for the claim that `a` has such a proof.
This claim is itself a sentence of arithmetic, and Peano arithmetic may prove it or fail to.

Three patterns will go with us:

* **and**: `□(a ∧ b) → □a ∧ □b`
* **or**: `□(a ∨ b) → □a ∨ □b`
* **nested**: `□(□a ∨ □b) → □a ∨ □b`

The last one says: if it is proved that one of two sentences has a proof, then one of them has a
proof. Which of the three does Peano arithmetic prove, whatever sentences we take for `a` and `b`?
-/

namespace ArithmeticBridgeTest.Tour

open ModalLogic ProvabilityLogic ComputableInquiry Formula
open ArithmeticBridge FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

abbrev a : Formula Bool := .atom false
abbrev b : Formula Bool := .atom true

abbrev andPattern : Formula Bool :=
  .imp (.box (conj a b)) (conj (.box a) (.box b))

abbrev orPattern : Formula Bool :=
  .imp (.box (disj a b)) (disj (.box a) (.box b))

abbrev nestedPattern : Formula Bool :=
  .imp (.box (disj (.box a) (.box b))) (disj (.box a) (.box b))

/-!
# Ask Lean, and it answers yes or no

A pattern is not yet a sentence of arithmetic. It becomes one when we put sentences of arithmetic in
place of its letters. A function `f` chooses them, and `reading 𝗣𝗔 f φ` is the resulting sentence,
with the box read as “provable in Peano arithmetic”. `𝗣𝗔 ⊢ σ` means that Peano arithmetic proves
`σ`, and `𝗣𝗔 ⊬ σ` that it does not.
-/

/-- Peano arithmetic proves the pattern for all choices of sentences. -/
abbrev AlwaysProved {α : Type} (φ : Formula α) : Prop :=
  ∀ f : α → ArithmeticSentence, 𝗣𝗔 ⊢ reading 𝗣𝗔 f φ

/-- There are infinitely many choices for `a` and `b`. `decide` settles all of them at once. -/
example : AlwaysProved andPattern := by decide

example : ¬ AlwaysProved orPattern := by decide

example : ¬ AlwaysProved nestedPattern := by decide

/-!
Here `decide` runs a procedure that ends with yes or no, and Lean's kernel checks the run. This is
possible because of a theorem of Robert Solovay from 1976. The patterns that Peano arithmetic always
proves are exactly the theorems of a small system of rules, the logic **GL**, and for GL there is a
decision procedure. `Proves φ` says that GL proves `φ`. The rules are explained in the tour of
[provability-logic](https://moenarch-research.github.io/provability-logic/).
-/

/-- **Solovay's theorem** for Peano arithmetic. -/
example (φ : Formula ℕ) : Proves φ ↔ AlwaysProved φ := solovay_peano

/-!
For single sentences there is nothing of this kind. No computer program can tell for every sentence
of arithmetic whether Peano arithmetic proves it.
-/

example : ¬ ComputablePred fun σ : ArithmeticSentence => 𝗣𝗔 ⊢ σ :=
  not_computablePred_provable 𝗣𝗔

/-!
# What a “no” means

A “no” is a statement about all choices together: for some `a` and `b`, Peano arithmetic does not
prove the resulting sentence. For others it may well prove it, for example if `a` is `0 = 0`. The
theorem says that a bad choice exists. The library does not compute one.
-/

example : ∃ f : Bool → ArithmeticSentence, 𝗣𝗔 ⊬ reading 𝗣𝗔 f nestedPattern :=
  exists_not_provable_reading (by decide)

/-!
A pattern without letters leaves nothing to choose. It is a single sentence, and here the answer is
about this sentence. `□⊥` says that Peano arithmetic proves a contradiction, so `¬□⊥` says that
it is free of contradictions. That Peano arithmetic does not prove this is Gödel's second
incompleteness theorem. Lean finds this case of it by the same calculation.
-/

abbrev noLetters : Empty → ArithmeticSentence := nofun

example : 𝗣𝗔 ⊬ reading 𝗣𝗔 noLetters (neg (.box .falsum)) := by decide

/-!
# True is another question

“Not proved” is not “false”. A sentence of arithmetic is true if it holds for the numbers 0, 1, 2, …
themselves; Lean writes `ℕ↓[ℒₒᵣ] ⊧ σ`. So we can ask of a pattern whether it is always true. This is
decidable too, and the answers differ.
-/

/-- The pattern is true for all choices of sentences. -/
abbrev AlwaysTrue {α : Type} (φ : Formula α) : Prop :=
  ∀ f : α → ArithmeticSentence, ℕ↓[ℒₒᵣ] ⊧ reading 𝗣𝗔 f φ

example : AlwaysTrue andPattern := by decide

example : AlwaysTrue nestedPattern := by decide

example : ¬ AlwaysTrue orPattern := by decide

/-!
![Three nested areas with the three patterns](docs/patterns.svg)

The **or** pattern fails as it does for the detective. Take a sentence that Peano arithmetic neither
proves nor refutes, and for `b` its negation. Then “`a` or `b`” is proved, but neither of the two.

The **nested** pattern is always true, because what Peano arithmetic proves is true. If it proves
that `a` or `b` has a proof, then one of them has. We can see this from outside. Peano arithmetic
cannot always follow, because it does not prove of itself that all its theorems are true.

Solovay's second theorem describes the patterns that are always true. `withReflection φ` is `φ` with
extra assumptions: for each box `□ψ` that occurs in `φ`, the assumption `□ψ → ψ`.
-/

/-- **Solovay's second theorem**, in the form that makes the question decidable. -/
example (φ : Formula ℕ) : Proves (withReflection φ) ↔ AlwaysTrue φ := solovay_true

/-!
# No formula behaves like “true”

Two rules seem right for a word such as “true”, “certain” or “known”:

1. what has been proved is certain;
2. what is certain is the case.

The box obeys the first rule. For the second, Peano arithmetic would have to prove `□σ → σ` for each
sentence `σ`. It proves this only where it could do without, namely when it proves `σ` itself.
-/

example (σ : ArithmeticSentence) (h : 𝗣𝗔 ⊢ σ) : 𝗣𝗔 ⊢ box 𝗣𝗔 σ := hbl.d1 h

/-- Löb's theorem, with its easy converse. -/
example (σ : ArithmeticSentence) : 𝗣𝗔 ⊢ box 𝗣𝗔 σ 🡒 σ ↔ 𝗣𝗔 ⊢ σ :=
  provable_reflection_iff

/-!
Is the box just a bad choice? Richard Montague showed in 1963 that every choice fails. Let `τ` be
any formula of arithmetic about one number, and read `τ/[⌜σ⌝]` as “`τ` holds of the number of
`σ`”. Then Peano arithmetic does not prove both rules for `τ`.
-/

/-- **Montague's theorem** for Peano arithmetic. -/
example (τ : ArithmeticSemisentence 1) :
    ¬ ((∀ σ : ArithmeticSentence, 𝗣𝗔 ⊢ τ/[⌜σ⌝] 🡒 σ) ∧
      ∀ σ : ArithmeticSentence, 𝗣𝗔 ⊢ σ → 𝗣𝗔 ⊢ τ/[⌜σ⌝]) :=
  montague_peano τ

/-!
The reason is a sentence that says of itself “`τ` does not hold of me”. The two rules together turn
it into a contradiction. The abstract form of the argument is in
[theories-of-truth](https://moenarch-research.github.io/theories-of-truth/).

# How long must one search for a proof?

To find out whether a sentence has a proof, one can go through all proofs, one after the other. If
there is a proof, the search ends. If there is none, it never ends. It would help to know when to
give up: a computable function `f` such that each provable sentence `σ` has a proof with a number of
at most `f σ`. The function might grow as fast as we like. There is still none.
-/

/-- Each computable bound is exceeded: some theorem has only proofs beyond it. -/
example (f : ArithmeticSentence → ℕ) (hf : Computable f) :
    ∃ σ : ArithmeticSentence, 𝗣𝗔 ⊢ σ ∧ ∀ n : ℕ, Proof 𝗣𝗔 n (⌜σ⌝ : ℕ) → f σ < n :=
  exists_peano_provable_forall_proof_gt hf

/-!
Otherwise one could search up to the bound and then answer “no”, and we have seen that no program
can answer this question for every sentence. The argument is in
[computable-inquiry](https://moenarch-research.github.io/computable-inquiry/).

# Who proved what

The hard work on arithmetic was done elsewhere. The coding of sentences and proofs as numbers, the
box, the sentences that speak about themselves and both of Solovay's theorems come from
[Foundation](https://github.com/FormalizedFormalLogic/Foundation), a Lean library by Shogo Saitou
and Mashū Noguchi. This library is independent of their project. It connects Foundation with three
libraries of ours that prove theorems about provability, computation and truth in general. The
decision procedure behind `decide` comes from `provability-logic`.

Most theorems here hold for many theories besides Peano arithmetic. The README lists which
assumptions each of them needs.
-/

end ArithmeticBridgeTest.Tour

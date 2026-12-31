/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ArithmeticBridge.Provability
public import Foundation.FirstOrder.Arithmetic.TA.Basic
public import TheoriesOfTruth.Paradox

/-!
# Truth predicates in theories of arithmetic

A formula `τ(x)` of arithmetic is taken as a candidate for a truth predicate: `τ(⌜σ⌝)` is to say
that `σ` is true. A theory `T` with such a formula is a `TheoriesOfTruth.Theory`, and it has the
diagonal property that the paradoxes need, by the diagonal lemma. So the paradoxes become theorems
about all theories in the language of arithmetic that contain `𝗜𝚺₁`. No presentation of the axioms
is needed, so they hold for the set of all true sentences as well.

In the literature Robinson arithmetic is enough. `𝗜𝚺₁` is assumed here because Foundation proves the
diagonal lemma for it. Theories with a new predicate symbol for truth or knowledge are not covered.

## Main definitions

* `ArithmeticBridge.truthTheory`: `T` with the formula `τ`.

## Main statements

* `ArithmeticBridge.diagonal_truthTheory`: the diagonal property.
* `ArithmeticBridge.curry`: each sentence `A` follows in `T` from a T-biconditional.
* `ArithmeticBridge.exists_iff_tSentence`: each sentence is even equivalent in `T` to a
  T-biconditional.
* `ArithmeticBridge.exists_not_provable_tSentence`: a consistent theory does not prove all
  T-biconditionals. Foundation has this as `not_exists_tarski_predicate`.
* `ArithmeticBridge.montague`: **Montague's theorem**. No formula has reflection and necessitation
  in a consistent theory.
* `ArithmeticBridge.montague_knower`: the version of the theorem about knowability, without a rule
  of necessitation.
* `ArithmeticBridge.not_defines_truth`: no formula defines truth in `ℕ`. Foundation has this as
  `undefinability_of_truth`.
* `ArithmeticBridge.box_necessitation_not_reflection`: the provability predicate has necessitation,
  so it lacks reflection.

## References

* R. Montague, *Syntactical treatments of modality, with corollaries on reflexion principles and
  finite axiomatizability*, Acta Philosophica Fennica 16, 1963
* J. Stern, *Montague's theorem and modal logic*, Erkenntnis 79, 2014, for the statement of
  Montague's theorem with a rule of necessitation
* T. Bolander, *Self-Reference*, Stanford Encyclopedia of Philosophy, for the paradox of the knower
  and the version of the theorem without that rule
* V. Halbach and G. E. Leigh, *Axiomatic Theories of Truth*, Stanford Encyclopedia of Philosophy
* V. McGee, *Maximal consistent sets of instances of Tarski's schema (T)*, Journal of Philosophical
  Logic 21, 1992
-/

@[expose] public section

namespace ArithmeticBridge

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Bounding

/-- A theory of arithmetic, together with a formula `τ(x)` that is read as "`x` is true". -/
def truthTheory (T : ArithmeticTheory) (τ : ArithmeticSemisentence 1) :
    TheoriesOfTruth.Theory ArithmeticSentence where
  imp σ π := σ 🡒 π
  T σ := τ/[⌜σ⌝]
  Pr σ := T ⊢ σ
  mp h h' := h ⨀ h'
  ax₁ _ _ := implyK
  ax₂ _ _ _ := implyS

section General

variable {T : ArithmeticTheory} {τ : ArithmeticSemisentence 1}

/-- Equivalence in `truthTheory T τ` is a biconditional that `T` proves. -/
theorem equiv_truthTheory {σ π : ArithmeticSentence} :
    (truthTheory T τ).Equiv σ π ↔ T ⊢ σ 🡘 π :=
  ⟨fun h => E_intro h.1 h.2, fun h => ⟨K_left h, K_right h⟩⟩

/-- The T-biconditional for `σ` is the sentence `τ(⌜σ⌝) ↔ σ`. -/
theorem tSentence_truthTheory {σ : ArithmeticSentence} :
    (truthTheory T τ).TSentence σ ↔ T ⊢ τ/[⌜σ⌝] 🡘 σ := equiv_truthTheory

variable [𝗜𝚺₁ ⪯ T]

variable (T τ) in
/-- A sentence `γ` with `γ ↔ (τ(⌜γ⌝) → A)`, provably in `𝗜𝚺₁`. From Foundation's `diagonal`. -/
theorem exists_curry_sentence (A : ArithmeticSentence) :
    ∃ γ : ArithmeticSentence, T ⊢ γ 🡘 (τ/[⌜γ⌝] 🡒 A) := by
  refine ⟨fixedpoint “x. !τ x → !A”, ?_⟩
  have h := diagonal (T := T) “x. !τ x → !A”
  simpa [← TransitiveRewriting.comp_app, Rew.subst_comp_subst] using h

variable (T τ) in
/-- **Theories of arithmetic have the diagonal property** for each formula `τ`. -/
theorem diagonal_truthTheory : (truthTheory T τ).Diagonal := fun A =>
  (exists_curry_sentence T τ A).imp fun _ h => equiv_truthTheory.mpr h

variable (T τ) in
/-- **Curry's paradox in arithmetic.** For each sentence `A` there is a T-biconditional from which
`T` proves `A`. The theory may be inconsistent, and `A` may be false. -/
theorem curry (A : ArithmeticSentence) :
    ∃ γ : ArithmeticSentence, T ⊢ (τ/[⌜γ⌝] 🡘 γ) 🡒 A := by
  obtain ⟨γ, hγ⟩ := exists_curry_sentence T τ A
  refine ⟨γ, deduction_iff.mp ?_⟩
  have : 𝗜𝚺₁ ⪯ insert (τ/[⌜γ⌝] 🡘 γ) T :=
    WeakerThan.trans (𝓣 := T) inferInstance (Axiomatized.le_of_subset (Set.subset_insert _ _))
  refine TheoriesOfTruth.Theory.curry (Θ := truthTheory (insert (τ/[⌜γ⌝] 🡘 γ) T) τ) (C := γ) ?_ ?_
  · exact equiv_truthTheory.mpr
      (WeakerThan.pbl (𝓢 := T) (h := Axiomatized.le_of_subset (Set.subset_insert _ _)) hγ)
  · exact tSentence_truthTheory.mpr (by_axm (Set.mem_insert _ _))

variable (T τ) in
/-- **Each sentence is equivalent to a T-biconditional**, provably in `T`. So if `T` leaves `A`
undecided, then there is a T-biconditional consistent with `T` from which `A` follows, and another
one from which `¬A` follows. This observation is from McGee (1992). -/
theorem exists_iff_tSentence (A : ArithmeticSentence) :
    ∃ γ : ArithmeticSentence, T ⊢ A 🡘 (τ/[⌜γ⌝] 🡘 γ) := by
  have h := diagonal (T := T) “x. !τ x ↔ !A”
  refine ⟨fixedpoint “x. !τ x ↔ !A”, ?_⟩
  generalize fixedpoint “x. !τ x ↔ !A” = γ at h
  have h : T ⊢ γ 🡘 (τ/[⌜γ⌝] 🡘 A) := by
    simpa [← TransitiveRewriting.comp_app, Rew.subst_comp_subst] using h
  cl_prover [h]

/-! ### Consistent theories -/

variable [Consistent T]

variable (T τ) in
/-- **A consistent theory does not prove all T-biconditionals** for a formula `τ`. From
`TheoriesOfTruth.Theory.not_tSchema`; Foundation has the same as `not_exists_tarski_predicate`. -/
theorem exists_not_provable_tSentence : ∃ σ : ArithmeticSentence, T ⊬ τ/[⌜σ⌝] 🡘 σ :=
  (TheoriesOfTruth.Theory.not_tSchema (diagonal_truthTheory T τ) (A := ⊥)
    (Consistent.not_bot (𝓢 := T))).imp fun _ h h' => h (tSentence_truthTheory.mpr h')

variable (T τ) in
/-- **Montague's theorem.** Let `T` be a consistent theory of arithmetic that contains `𝗜𝚺₁`. Then
no formula `τ(x)` has both properties:

* reflection: `T` proves `τ(⌜σ⌝) → σ` for all `σ`;
* necessitation: if `T` proves `σ`, then it proves `τ(⌜σ⌝)`.

Foundation does not have this theorem. The proof is that of `TheoriesOfTruth.Theory.montague`. -/
theorem montague : ¬ ((∀ σ : ArithmeticSentence, T ⊢ τ/[⌜σ⌝] 🡒 σ) ∧
    ∀ σ : ArithmeticSentence, T ⊢ σ → T ⊢ τ/[⌜σ⌝]) := by
  rintro ⟨hrefl, hnec⟩
  obtain ⟨γ, hγ⟩ := diagonal_truthTheory T τ ⊥
  exact (Consistent.not_bot (𝓢 := T)) (TheoriesOfTruth.Theory.montague hγ (hrefl γ) hnec)

/-- With necessitation, reflection fails for some sentence. -/
theorem exists_not_provable_reflection
    (hnec : ∀ σ : ArithmeticSentence, T ⊢ σ → T ⊢ τ/[⌜σ⌝]) :
    ∃ σ : ArithmeticSentence, T ⊬ τ/[⌜σ⌝] 🡒 σ :=
  not_forall.mp fun h => montague T τ ⟨h, hnec⟩

variable (T τ) in
/-- **Montague's theorem for knowability**, the paradox of the knower. There is no formula `κ(x)`
such that a consistent `T` proves, for all sentences:

* what is known is true;
* this principle is itself known;
* the theorems of `𝗜𝚺₁` are known;
* what is known is closed under modus ponens.

These are the principles A1 to A4 in Bolander's article, with two differences: `𝗜𝚺₁` stands for
first-order arithmetic, and `κ` is a formula of arithmetic instead of a new predicate symbol.
Necessitation for the theorems of `T` itself is not assumed. -/
theorem montague_knower : ¬ ((∀ σ : ArithmeticSentence, T ⊢ τ/[⌜σ⌝] 🡒 σ) ∧
    (∀ σ : ArithmeticSentence, T ⊢ τ/[⌜(τ/[⌜σ⌝] 🡒 σ : ArithmeticSentence)⌝]) ∧
    (∀ σ : ArithmeticSentence, 𝗜𝚺₁ ⊢ σ → T ⊢ τ/[⌜σ⌝]) ∧
    ∀ σ π : ArithmeticSentence, T ⊢ τ/[⌜σ 🡒 π⌝] 🡒 τ/[⌜σ⌝] 🡒 τ/[⌜π⌝]) := by
  rintro ⟨hrefl, hrefl', harith, himp⟩
  -- `γ` says that it is not known.
  obtain ⟨γ, hγ⟩ := exists_curry_sentence 𝗜𝚺₁ τ ⊥
  have h : 𝗜𝚺₁ ⊢ (τ/[⌜γ⌝] 🡒 γ) 🡒 γ := by cl_prover [hγ]
  have h₁ : T ⊢ τ/[⌜γ⌝] := himp _ _ ⨀ harith _ h ⨀ hrefl' γ
  have h₂ : T ⊢ γ := hrefl γ ⨀ h₁
  have h₃ : T ⊢ γ 🡘 (τ/[⌜γ⌝] 🡒 ⊥) := WeakerThan.pbl (𝓢 := 𝗜𝚺₁) hγ
  exact Consistent.not_bot (𝓢 := T) (by cl_prover [h₁, h₂, h₃])

end General

/-! ### Truth in the natural numbers -/

/-- **Tarski's theorem**: no formula of arithmetic defines the set of true sentences. This is the
case of `exists_not_provable_tSentence` in which `T` is the set of all true sentences. Foundation
has the same as `undefinability_of_truth`. -/
theorem not_defines_truth (τ : ArithmeticSemisentence 1) :
    ¬ ∀ σ : ArithmeticSentence, ℕ↓[ℒₒᵣ] ⊧ τ/[⌜σ⌝] ↔ ℕ↓[ℒₒᵣ] ⊧ σ := by
  intro h
  obtain ⟨σ, hσ⟩ := exists_not_provable_tSentence 𝗧𝗔 τ
  exact hσ (TA.provable_iff.mpr (by simpa using h σ))

/-! ### Provability is not truth -/

section Provability

variable (T : ArithmeticTheory) [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [Consistent T]

/-- **Why the provability predicate escapes the paradoxes.** It has necessitation, and so by
Montague's theorem it lacks reflection: some sentence `□σ → σ` is not provable in `T`. By Löb's
theorem these are exactly the sentences `σ` that `T` does not prove, see
`provable_reflection_iff`. -/
theorem box_necessitation_not_reflection :
    (∀ σ : ArithmeticSentence, T ⊢ σ → T ⊢ box T σ) ∧
      ∃ σ : ArithmeticSentence, T ⊬ box T σ 🡒 σ :=
  have h : ∀ σ : ArithmeticSentence, T ⊢ σ → T ⊢ box T σ := fun _ h => hbl.d1 h
  ⟨h, exists_not_provable_reflection (τ := T.standardProvability.prov) h⟩

end Provability

/-! ### Peano arithmetic -/

/-- Montague's theorem for Peano arithmetic. -/
theorem montague_peano (τ : ArithmeticSemisentence 1) :
    ¬ ((∀ σ : ArithmeticSentence, 𝗣𝗔 ⊢ τ/[⌜σ⌝] 🡒 σ) ∧
      ∀ σ : ArithmeticSentence, 𝗣𝗔 ⊢ σ → 𝗣𝗔 ⊢ τ/[⌜σ⌝]) := montague 𝗣𝗔 τ

/-- Peano arithmetic does not prove all T-biconditionals for a formula. -/
theorem exists_not_provable_tSentence_peano (τ : ArithmeticSemisentence 1) :
    ∃ σ : ArithmeticSentence, 𝗣𝗔 ⊬ τ/[⌜σ⌝] 🡘 σ := exists_not_provable_tSentence 𝗣𝗔 τ

end ArithmeticBridge

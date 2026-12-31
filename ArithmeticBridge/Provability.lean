/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Foundation.FirstOrder.Incompleteness.StandardProvability
public import ProvabilityLogic.Arithmetic

/-!
# Theories of arithmetic satisfy the derivability conditions

`ProvabilityLogic.Theory` is an abstract theory: sentences, falsity, implication and theorems. The
theorems of Löb and Gödel are proved there from two hypotheses, the derivability conditions `HBL`
and the fixed points `HasLoebSentences`. This file shows that both hold for each theory `T` in the
language of arithmetic that contains `𝗜𝚺₁` and comes with a `Σ₁` presentation of its axioms.

The arithmetic is from Foundation: the coding of syntax, the derivability conditions
(`provable_D1`, `provable_D2`, `provable_D3`) and the diagonal lemma (`diagonal`).

## Main definitions

* `ArithmeticBridge.logicTheory`: a first-order theory as a `ProvabilityLogic.Theory`.
* `ArithmeticBridge.box`: the sentence "`σ` is provable in `T`".

## Main statements

* `ArithmeticBridge.hbl`: the derivability conditions.
* `ArithmeticBridge.diagonalLemma`, `ArithmeticBridge.hasLoebSentences`: the fixed points.
* `ArithmeticBridge.loeb_theorem`, `ArithmeticBridge.second_incompleteness`: what our abstract
  theorems say about `T`. Foundation proves both as well, as `löb_theorem` and
  `consistent_unprovable`.
* `ArithmeticBridge.provable_reflection_iff`: `T` proves the reflection sentence of `σ` only if it
  proves `σ`.

## References

* M. H. Löb, *Solution of a problem of Leon Henkin*, Journal of Symbolic Logic 20, 1955
-/

@[expose] public section

namespace ArithmeticBridge

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Bounding

/-! ### First-order theories -/

section FirstOrder

variable {L : Language} (T : FirstOrder.Theory L)

/-- A first-order theory as an abstract theory in the sense of `ProvabilityLogic`. Its sentences
are the first-order sentences, and its theorems are what `T` proves. -/
def logicTheory : ProvabilityLogic.Theory (Sentence L) where
  bot := ⊥
  imp σ π := σ 🡒 π
  Provable σ := T ⊢ σ
  taut {σ} h := by
    refine Theory.Proof.small_complete (consequence_iff.mpr fun M _ _ _ => ?_)
    exact h (fun σ => M↓[L] ⊧ σ) ⟨by simp, fun σ π => by simp⟩
  mp h h' := h ⨀ h'

/-- Provability in `logicTheory T` is provability in `T`. -/
theorem provable_logicTheory {σ : Sentence L} : (logicTheory T).Provable σ ↔ T ⊢ σ := Iff.rfl

/-- `logicTheory T` is consistent if and only if `T` is. -/
theorem consistent_logicTheory : (logicTheory T).Consistent ↔ Consistent T :=
  consistent_iff_unprovable_bot.symm

/-- Two sentences are equivalent in `logicTheory T` if and only if `T` proves the biconditional. -/
theorem equivalent_logicTheory {σ π : Sentence L} :
    (logicTheory T).Equivalent σ π ↔ T ⊢ σ 🡘 π :=
  ⟨fun h => E_intro h.1 h.2, fun h => ⟨K_left h, K_right h⟩⟩

end FirstOrder

/-! ### Theories of arithmetic -/

section Arithmetic

variable (T : ArithmeticTheory) [T.Presentation 𝚺 1]

/-- The sentence of arithmetic that says that `σ` is provable in `T`. It is Foundation's standard
provability predicate, applied to the numeral for the Gödel number of `σ`. -/
noncomputable def box (σ : ArithmeticSentence) : ArithmeticSentence := T.standardProvability σ

/-- The sentence `box T σ` is true in `ℕ` iff `T` proves `σ`. -/
theorem models_box_iff {σ : ArithmeticSentence} : ℕ↓[ℒₒᵣ] ⊧ box T σ ↔ T ⊢ σ :=
  models_standardProvability_iff

/-- The functions on sentences that are given by a formula `θ(x)`, as `σ ↦ θ(⌜σ⌝)`. -/
def formulaContexts : Set (ArithmeticSentence → ArithmeticSentence) :=
  {F | ∃ θ : ArithmeticSemisentence 1, ∀ σ, F σ = θ/[⌜σ⌝]}

variable {T}

omit [T.Presentation 𝚺 1] in
/-- **The diagonal lemma** in the form that `ProvabilityLogic` uses. The proof is Foundation's
theorem `diagonal`. -/
theorem diagonalLemma [𝗜𝚺₁ ⪯ T] : (logicTheory T).DiagonalLemma formulaContexts := by
  rintro F ⟨θ, hθ⟩
  exact ⟨fixedpoint θ, (equivalent_logicTheory T).mpr (hθ _ ▸ diagonal θ)⟩

/-- For each sentence `π`, the context `σ ↦ (□σ → π)` is given by a formula. -/
theorem box_imp_mem_formulaContexts (π : ArithmeticSentence) :
    (fun σ => (logicTheory T).imp (box T σ) π) ∈ formulaContexts := by
  refine ⟨“x. !T.standardProvability.prov x → !π”, fun σ => ?_⟩
  simp [logicTheory, box, ProvabilityAbstraction.Provability.pr, ← TransitiveRewriting.comp_app,
    Rew.subst_comp_subst]

variable [𝗜𝚺₁ ⪯ T]

/-- **The standard provability predicate satisfies the Hilbert–Bernays–Löb conditions.** The three
conditions are Foundation's `provable_D1`, `provable_D2` and `provable_D3`. They hold already in
`𝗜𝚺₁`, and here they are used in `T`. -/
theorem hbl : (logicTheory T).HBL (box T) where
  d1 h := WeakerThan.pbl (𝓢 := 𝗜𝚺₁) (provable_D1 h)
  d2 _ _ := WeakerThan.pbl (𝓢 := 𝗜𝚺₁) provable_D2
  d3 _ := WeakerThan.pbl (𝓢 := 𝗜𝚺₁) provable_D3

/-- For each sentence `π` there is a sentence that says "if I am provable in `T`, then `π`". -/
theorem hasLoebSentences : (logicTheory T).HasLoebSentences (box T) :=
  diagonalLemma.hasLoebSentences box_imp_mem_formulaContexts

/-- **Löb's theorem** for `T`, from the abstract theorem in `ProvabilityLogic`. Foundation has the
same theorem as `FFL.FirstOrder.Arithmetic.löb_theorem`. -/
theorem loeb_theorem {σ : ArithmeticSentence} (h : T ⊢ box T σ 🡒 σ) : T ⊢ σ :=
  ProvabilityLogic.Theory.loeb_theorem (T := logicTheory T) hbl hasLoebSentences h

/-- `T` proves the reflection sentence `□σ → σ` only for the sentences that it proves. This is
Löb's theorem with its trivial converse. -/
theorem provable_reflection_iff {σ : ArithmeticSentence} : T ⊢ box T σ 🡒 σ ↔ T ⊢ σ :=
  ⟨loeb_theorem, fun h => C_of_conseq h⟩

variable (T) in
/-- **Gödel's second incompleteness theorem** for `T`, from the abstract theorem in
`ProvabilityLogic`. The consistency of `T` is stated as `□⊥ → ⊥`. Foundation has the theorem for
the equivalent sentence `¬□⊥`, as `FFL.FirstOrder.Arithmetic.consistent_unprovable`. -/
theorem second_incompleteness [Consistent T] : T ⊬ (logicTheory T).con (box T) :=
  ProvabilityLogic.Theory.second_incompleteness hbl hasLoebSentences
    ((consistent_logicTheory T).mpr inferInstance)

/-- All sentences that state their own unprovability in `T` are equivalent in `T` to the
consistency of `T`. Foundation's `gödel_iff_con` says this of the sentence `gödel`. -/
theorem goedelSentence_iff_con {γ : ArithmeticSentence} (h : T ⊢ γ 🡘 ∼box T γ) :
    T ⊢ γ 🡘 (logicTheory T).con (box T) := by
  refine (equivalent_logicTheory T).mp (ProvabilityLogic.Theory.goedelSentence_iff_con hbl ?_)
  exact (equivalent_logicTheory T).mpr (E_trans h (by
    simp only [ProvabilityLogic.Theory.not, logicTheory]; cl_prover))

end Arithmetic

/-! ### Peano arithmetic

`𝗣𝗔` is Foundation's `Peano`: the axioms of the non-negative part of a discretely ordered ring in
the language with `0`, `1`, `+`, `*`, `=` and `<`, and induction for all formulas of this language.
The corollaries about `box 𝗣𝗔` use the `Σ₁` presentation of these axioms that Foundation declares as
an instance. The theorems above hold for every other `Σ₁` presentation as well. -/

/-- Peano arithmetic satisfies the hypotheses of the abstract theorems. -/
theorem hbl_peano : (logicTheory 𝗣𝗔).HBL (box 𝗣𝗔) ∧
    (logicTheory 𝗣𝗔).HasLoebSentences (box 𝗣𝗔) ∧ (logicTheory 𝗣𝗔).Consistent :=
  ⟨hbl, hasLoebSentences, (consistent_logicTheory 𝗣𝗔).mpr inferInstance⟩

/-- Peano arithmetic does not prove its own consistency. -/
theorem peano_not_provable_con : 𝗣𝗔 ⊬ (logicTheory 𝗣𝗔).con (box 𝗣𝗔) := second_incompleteness 𝗣𝗔

end ArithmeticBridge

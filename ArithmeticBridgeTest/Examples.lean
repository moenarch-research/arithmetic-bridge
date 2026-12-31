/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ArithmeticBridge

/-! What Peano arithmetic proves about its own provability, by `decide`. The kernel runs the
decision procedure for GL; the theory itself is never unfolded. -/

namespace ArithmeticBridgeTest.Examples

open ModalLogic ProvabilityLogic Formula
open ArithmeticBridge FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- The atom of the formulas with one atom. -/
abbrev p : Formula Unit := .atom ()

/-- Two different atoms. -/
abbrev a : Formula Bool := .atom false

@[inherit_doc a] abbrev b : Formula Bool := .atom true

/-- Consistency, `¬□⊥`. -/
abbrev con {α : Type} : Formula α := neg (.box .falsum)

/-! ### Schemes that Peano arithmetic proves in all instances -/

-- Löb's scheme `□(□p → p) → □p`
example : ∀ f : Unit → ArithmeticSentence, 𝗣𝗔 ⊢ reading 𝗣𝗔 f (loeb p) := by decide

-- `□p → □□p`
example : ∀ f : Unit → ArithmeticSentence, 𝗣𝗔 ⊢ reading 𝗣𝗔 f (.imp (.box p) (.box (.box p))) := by
  decide

-- `□(a → b) → (□a → □b)`
example : ∀ f : Bool → ArithmeticSentence,
    𝗣𝗔 ⊢ reading 𝗣𝗔 f (.imp (.box (.imp a b)) (.imp (.box a) (.box b))) := by decide

-- `□a ∨ □b → □(a ∨ b)`
example : ∀ f : Bool → ArithmeticSentence,
    𝗣𝗔 ⊢ reading 𝗣𝗔 f (.imp (disj (.box a) (.box b)) (.box (disj a b))) := by decide

-- A sentence that is provably equivalent to its own unprovability is provably equivalent to
-- consistency: `□(p ↔ ¬□p) → □(p ↔ ¬□⊥)`.
example : ∀ f : Unit → ArithmeticSentence,
    𝗣𝗔 ⊢ reading 𝗣𝗔 f (.imp (.box (biimp p (neg (.box p)))) (.box (biimp p con))) := by decide

-- The first half of Gödel's theorem inside `𝗣𝗔`: `□(p ↔ ¬□p) → (¬□⊥ → ¬□p)`.
example : ∀ f : Unit → ArithmeticSentence, 𝗣𝗔 ⊢ reading 𝗣𝗔 f
    (.imp (.box (biimp p (neg (.box p)))) (.imp con (neg (.box p)))) := by decide

/-! ### Schemes with an instance that Peano arithmetic does not prove -/

-- Reflection `□p → p`
example : ∃ f : Unit → ArithmeticSentence, 𝗣𝗔 ⊬ reading 𝗣𝗔 f (.imp (.box p) p) :=
  exists_not_provable_reading (by decide)

-- The same with `decide` for the statement about `𝗣𝗔`
example : ¬ ∀ f : Unit → ArithmeticSentence, 𝗣𝗔 ⊢ reading 𝗣𝗔 f (.imp (.box p) p) := by decide

-- `□(a ∨ b) → □a ∨ □b`
example : ∃ f : Bool → ArithmeticSentence,
    𝗣𝗔 ⊬ reading 𝗣𝗔 f (.imp (.box (disj a b)) (disj (.box a) (.box b))) :=
  exists_not_provable_reading (by decide)

-- The second half of Gödel's theorem needs more than consistency:
-- `□(p ↔ ¬□p) → (¬□⊥ → ¬□¬p)` has an unprovable instance,
example : ¬ ∀ f : Unit → ArithmeticSentence, 𝗣𝗔 ⊢ reading 𝗣𝗔 f
    (.imp (.box (biimp p (neg (.box p)))) (.imp con (neg (.box (neg p))))) := by decide

-- while the consistency of `𝗣𝗔 + Con(𝗣𝗔)` is enough: `□(p ↔ ¬□p) → (¬□□⊥ → ¬□¬p)`.
example : ∀ f : Unit → ArithmeticSentence, 𝗣𝗔 ⊢ reading 𝗣𝗔 f
    (.imp (.box (biimp p (neg (.box p))))
      (.imp (neg (.box (.box .falsum))) (neg (.box (neg p))))) := by
  decide

/-! ### Single sentences: consistency statements

Formulas without atoms have one reading, so `decide` settles whether `𝗣𝗔` proves a given
sentence of arithmetic. -/

/-- The only way to read no atoms. -/
abbrev noAtoms : Empty → ArithmeticSentence := nofun

-- The second incompleteness theorem, `𝗣𝗔 ⊬ Con(𝗣𝗔)`
example : 𝗣𝗔 ⊬ reading 𝗣𝗔 noAtoms con := by decide

-- `𝗣𝗔` does not refute its consistency.
example : 𝗣𝗔 ⊬ reading 𝗣𝗔 noAtoms (neg con) := by decide

-- The second incompleteness theorem inside `𝗣𝗔`: `Con → ¬□Con`
example : 𝗣𝗔 ⊢ reading 𝗣𝗔 noAtoms (.imp con (neg (.box con))) := by decide

-- `𝗣𝗔` does not prove from its consistency that its consistency cannot be refuted.
example : 𝗣𝗔 ⊬ reading 𝗣𝗔 noAtoms (.imp con (neg (.box (neg con)))) := by decide

-- `Con(𝗣𝗔)` does not imply the consistency of `𝗣𝗔 + Con(𝗣𝗔)`, `¬□¬Con`; the converse holds.
example : 𝗣𝗔 ⊢ reading 𝗣𝗔 noAtoms (.imp (neg (.box (neg con))) con) := by decide

-- The same theorem for `𝗜𝚺₁`
example : 𝗜𝚺₁ ⊬ reading 𝗜𝚺₁ noAtoms con := by decide

/-! ### Truth in the natural numbers -/

-- Reflection is true in all instances,
example : ∀ f : Unit → ArithmeticSentence, ℕ↓[ℒₒᵣ] ⊧ reading 𝗣𝗔 f (.imp (.box p) p) := by decide

-- but "reflection is provable" is not: S has no necessitation.
example : ¬ ∀ f : Unit → ArithmeticSentence,
    ℕ↓[ℒₒᵣ] ⊧ reading 𝗣𝗔 f (.box (.imp (.box p) p)) := by decide

-- Consistency is true, and so is its irrefutability.
example : ℕ↓[ℒₒᵣ] ⊧ reading 𝗣𝗔 noAtoms con := by decide
example : ℕ↓[ℒₒᵣ] ⊧ reading 𝗣𝗔 noAtoms (.imp con (neg (.box (neg con)))) := by decide

/-- The incompleteness of Peano arithmetic, read off from the fact that `□p ∨ □¬p` is not a
theorem of S. -/
theorem peano_incomplete : ∃ σ : ArithmeticSentence, 𝗣𝗔 ⊬ σ ∧ 𝗣𝗔 ⊬ ∼σ := by
  have h : ¬ ∀ f : Unit → ArithmeticSentence,
      ℕ↓[ℒₒᵣ] ⊧ reading 𝗣𝗔 f (.imp (neg (.box p)) (.box (neg p))) := by decide
  obtain ⟨f, hf⟩ := not_forall.mp h
  rw [reading_imp, reading_box, neg, neg, reading_imp, reading_imp, reading_box, reading_falsum,
    reading_atom, Semantics.Imp.models_imply, Semantics.Imp.models_imply, models_box_iff,
    models_box_iff] at hf
  refine ⟨f (), fun h => hf fun h' => absurd (h' h) (by simp), fun h => hf fun _ => ?_⟩
  exact N_iff_CO.mp h

/-! ### A theory that is not `Σ₁`-sound -/

/-- `𝗣𝗔` with the axiom that `𝗣𝗔` is inconsistent proves all sentences of the form `□σ`, for its
own provability. -/
example : ∀ f : Unit → ArithmeticSentence,
    𝗣𝗔 ∪ 𝗣𝗔.Incon ⊢ reading (𝗣𝗔 ∪ 𝗣𝗔.Incon) f (.box p) :=
  forall_provable_reading_peano_incon_iff.mpr (by decide)

/-- It does not prove all sentences. -/
example : ¬ ∀ f : Unit → ArithmeticSentence,
    𝗣𝗔 ∪ 𝗣𝗔.Incon ⊢ reading (𝗣𝗔 ∪ 𝗣𝗔.Incon) f p :=
  forall_provable_reading_peano_incon_iff.not.mpr (by decide)

end ArithmeticBridgeTest.Examples

/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ArithmeticBridge.Solovay
public import Foundation.ProvabilityLogic.S.Arithmetic

/-!
# The modal schemes that are true in the natural numbers

Reflection `□φ → φ` is true in `ℕ` under all readings, if `T` is sound, but in general it is not
provable in `T`. Solovay's second theorem describes all modal formulas whose readings are true. They
are the theorems of the logic S: its axioms are the theorems of GL and the reflection scheme, and
its only rule is modus ponens. Necessitation is missing.

S reduces to GL. A formula `φ` is a theorem of S iff GL proves it from the reflection formulas
`□ψ → ψ` of the boxes `□ψ` that occur in `φ`. So it is decidable whether all readings of `φ` are
true, although truth in `ℕ` is not even definable in arithmetic.

## Main definitions

* `ArithmeticBridge.ProvesS`: derivability in S.
* `ArithmeticBridge.reflections`, `ArithmeticBridge.withReflection`: the reflection formulas of the
  boxes in a formula, and their implication to the formula.

## Main statements

* `ArithmeticBridge.solovay_true`: **Solovay's second theorem**, with the reduction to GL.
* `ArithmeticBridge.provesS_iff_forall_models`, `ArithmeticBridge.provesS_iff`: the same for the
  calculus.
* `ArithmeticBridge.decidableForallModels`, `ArithmeticBridge.decidableProvesS`: decidability.

Foundation has the theorem for its own calculus `𝐒`, as `Logic.S.arithmetical_completeness_iff`,
and the reduction as `Logic.S.iff_provable_GL`. The difficult directions here are taken from these
two theorems. The decision procedure comes from `ProvabilityLogic`.

## References

* R. M. Solovay, *Provability interpretations of modal logic*, Israel Journal of Mathematics
  25, 1976
-/

@[expose] public section

universe u

namespace ArithmeticBridge

open ModalLogic ProvabilityLogic
open ModalLogic.Formula (impList)
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Bounding

variable {α : Type u}

/-! ### The logic S -/

/-- Derivability in the logic S. -/
inductive ProvesS : Formula α → Prop
  /-- The theorems of GL. -/
  | gl {φ : Formula α} : Proves φ → ProvesS φ
  /-- Reflection, `□φ → φ`. -/
  | reflection (φ : Formula α) : ProvesS (.imp (.box φ) φ)
  /-- Modus ponens. -/
  | mp {φ ψ : Formula α} : ProvesS (.imp φ ψ) → ProvesS φ → ProvesS ψ

/-- The reflection formulas for the boxes that occur in a formula. A diamond `◇φ` counts as
`¬□¬φ`. -/
def reflections : Formula α → List (Formula α)
  | .atom _ => []
  | .falsum => []
  | .imp φ ψ => reflections φ ++ reflections ψ
  | .box φ => .imp (.box φ) φ :: reflections φ
  | .diamond φ => .imp (.box φ.neg) φ.neg :: reflections φ

/-- The formula with the reflection formulas of its boxes as premises. -/
def withReflection (φ : Formula α) : Formula α := impList (reflections φ) φ

/-- Each member of `reflections φ` is a reflection formula `□χ → χ`. -/
theorem exists_of_mem_reflections {φ ψ : Formula α} (h : ψ ∈ reflections φ) :
    ∃ χ, ψ = .imp (.box χ) χ := by
  induction φ with
  | atom a => simp [reflections] at h
  | falsum => simp [reflections] at h
  | imp φ₁ φ₂ ih₁ ih₂ => exact (List.mem_append.mp h).elim ih₁ ih₂
  | box φ ih => exact (List.mem_cons.mp h).elim (fun h => ⟨_, h⟩) ih
  | diamond φ ih => exact (List.mem_cons.mp h).elim (fun h => ⟨_, h⟩) ih

/-- What GL proves from reflection is a theorem of S. -/
theorem provesS_of_proves_withReflection {φ : Formula α} (h : Proves (withReflection φ)) :
    ProvesS φ := by
  have key : ∀ L : List (Formula α), (∀ ψ ∈ L, ProvesS ψ) → ProvesS (impList L φ) → ProvesS φ := by
    intro L
    induction L with
    | nil => exact fun _ h => h
    | cons ψ L ih =>
      exact fun hL h => ih (fun χ hχ => hL χ (List.mem_cons_of_mem _ hχ))
        (h.mp (hL ψ List.mem_cons_self))
  refine key _ (fun ψ hψ => ?_) (.gl h)
  obtain ⟨χ, rfl⟩ := exists_of_mem_reflections hψ
  exact .reflection χ

/-! ### Comparison with Foundation -/

section Comparison

open scoped FFL.ProvabilityLogic FFL.ProvabilityLogic.Kripke.Model.World

/-- The translations of the reflection formulas contain Foundation's. -/
theorem mem_reflections_of_box_mem_subfmls [DecidableEq α] {φ : ModalLogic.Formula α}
    {B : FFL.ProvabilityLogic.Formula α} (h : .box B ∈ (toFFL φ).subfmls) :
    ∃ ψ ∈ reflections φ, toFFL ψ = .imp (.box B) B := by
  induction φ with
  | atom a => exact absurd h (by simp [toFFL, FFL.ProvabilityLogic.Formula.subfmls])
  | falsum => exact absurd h (by simp [toFFL, FFL.ProvabilityLogic.Formula.subfmls])
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have h : .box B ∈ (toFFL φ₁).subfmls ∨ .box B ∈ (toFFL φ₂).subfmls := by
      simpa [toFFL, FFL.ProvabilityLogic.Formula.subfmls] using h
    rcases h with h | h
    · obtain ⟨ψ, hψ, h⟩ := ih₁ h
      exact ⟨ψ, List.mem_append_left _ hψ, h⟩
    · obtain ⟨ψ, hψ, h⟩ := ih₂ h
      exact ⟨ψ, List.mem_append_right _ hψ, h⟩
  | box φ ih =>
    have h : B = toFFL φ ∨ .box B ∈ (toFFL φ).subfmls := by
      simp only [toFFL, FFL.ProvabilityLogic.Formula.subfmls, Finset.mem_insert] at h
      exact h.imp_left FFL.ProvabilityLogic.Formula.box.inj
    rcases h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨ψ, hψ, h⟩ := ih h
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, h⟩
  | diamond φ ih =>
    have h : B = .imp (toFFL φ) .falsum ∨ .box B ∈ (toFFL φ).subfmls := by
      simp only [toFFL, FFL.ProvabilityLogic.Formula.subfmls, Finset.mem_insert,
        Finset.mem_union, Finset.mem_singleton, reduceCtorEq, false_or, or_false] at h
      exact h.imp_left FFL.ProvabilityLogic.Formula.box.inj
    rcases h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨ψ, hψ, h⟩ := ih h
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, h⟩

/-- If Foundation's logic `𝐒` proves the translation of `φ`, then GL proves `φ` from reflection. -/
theorem proves_withReflection_of_S {φ : ModalLogic.Formula α} (h : 𝐒 ⊢ toFFL φ) :
    Proves (withReflection φ) := by
  classical
  refine proves_iff_toFFL.mpr ?_
  refine FFL.ProvabilityLogic.Logic.GL.iff_valid_finite.mpr fun M _ x => ?_
  have hx := FFL.ProvabilityLogic.Logic.GL.iff_valid_finite.mp
    (FFL.ProvabilityLogic.Logic.S.iff_provable_GL.mp h) M x
  have key : ∀ L : List (ModalLogic.Formula α),
      ((∀ ψ ∈ L, x ⊩ toFFL ψ) → x ⊩ toFFL φ) → x ⊩ toFFL (impList L φ) := by
    intro L
    induction L with
    | nil => exact fun h => h (by simp)
    | cons ψ L ih =>
      exact fun h hψ => ih fun hL => h (List.forall_mem_cons.mpr ⟨hψ, hL⟩)
  refine key _ fun hrefl => hx ?_
  refine FFL.ProvabilityLogic.Kripke.Model.World.forces_conj.mpr fun C hC => ?_
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨ψ, hψ, h⟩ :=
    mem_reflections_of_box_mem_subfmls (FFL.ProvabilityLogic.FormulaFinset.mem_prebox.mp hB)
  have hx' := hrefl ψ hψ
  rwa [h] at hx'

end Comparison

/-! ### Truth of all readings -/

section Truth

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [ℕ↓[ℒₒᵣ] ⊧* T] {φ : Formula α}

/-- The theorems of S are true in `ℕ` under all readings in a true theory. -/
theorem models_reading_of_provesS (h : ProvesS φ) (f : α → ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ reading T f φ := by
  induction h with
  | gl h => exact models_of_provable inferInstance (provable_reading h f)
  | reflection φ =>
    rw [reading_imp, reading_box]
    refine Semantics.Imp.models_imply.mpr fun h => ?_
    exact models_of_provable inferInstance ((models_box_iff T).mp h)
  | mp _ _ ih₁ ih₂ =>
    rw [reading_imp] at ih₁
    exact Semantics.Imp.models_imply.mp ih₁ ih₂

/-- **Solovay's second theorem, with its reduction to GL.** Let `T` be a theory of arithmetic that
is true in `ℕ`, contains `𝗜𝚺₁` and has a `Σ₁` presentation. All readings of `φ` are true in `ℕ` iff
GL proves `φ` from the reflection formulas of the boxes that occur in `φ`. -/
theorem solovay_true :
    Proves (withReflection φ) ↔ ∀ f : α → ArithmeticSentence, ℕ↓[ℒₒᵣ] ⊧ reading T f φ := by
  refine ⟨fun h => models_reading_of_provesS (provesS_of_proves_withReflection h), fun h => ?_⟩
  refine proves_withReflection_of_S ?_
  refine (FFL.ProvabilityLogic.Logic.S.arithmetical_completeness_iff (T := T)).mpr fun f => ?_
  exact (congrArg (ℕ↓[ℒₒᵣ] ⊧ ·) (interpret_toFFL T f.val φ)).mpr (h f.val)

variable (T) in
/-- **Solovay's second theorem.** S proves exactly the modal formulas all of whose readings are
true in `ℕ`. -/
theorem provesS_iff_forall_models :
    ProvesS φ ↔ ∀ f : α → ArithmeticSentence, ℕ↓[ℒₒᵣ] ⊧ reading T f φ :=
  ⟨models_reading_of_provesS, fun h => provesS_of_proves_withReflection (solovay_true.mpr h)⟩

/-- **It is decidable whether all readings of a modal formula are true in `ℕ`.** -/
instance decidableForallModels [DecidableEq α] (φ : Formula α) :
    Decidable (∀ f : α → ArithmeticSentence, ℕ↓[ℒₒᵣ] ⊧ reading T f φ) :=
  decidable_of_iff _ solovay_true

/-- A modal formula without atoms has only one reading, and its truth in `ℕ` is decidable. -/
theorem models_reading_iff [IsEmpty α] (f : α → ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ reading T f φ ↔ Proves (withReflection φ) := by
  refine ⟨fun h => (solovay_true (T := T)).mpr fun g => ?_, fun h => solovay_true.mp h f⟩
  rwa [Subsingleton.elim g f]

/-- The truth in `ℕ` of the sentence that a modal formula without atoms expresses is decidable. -/
instance decidableModelsReading [IsEmpty α] [DecidableEq α] (f : α → ArithmeticSentence)
    (φ : Formula α) : Decidable (ℕ↓[ℒₒᵣ] ⊧ reading T f φ) :=
  decidable_of_iff _ (models_reading_iff f).symm

end Truth

/-- **S reduces to GL.** This is a statement about modal logic alone. The proof goes through Peano
arithmetic. -/
theorem provesS_iff {φ : Formula α} : ProvesS φ ↔ Proves (withReflection φ) :=
  (provesS_iff_forall_models 𝗣𝗔).trans solovay_true.symm

/-- Theoremhood in S is decidable. -/
instance decidableProvesS [DecidableEq α] (φ : Formula α) : Decidable (ProvesS φ) :=
  decidable_of_iff _ provesS_iff.symm

/-- GL and S agree on boxed formulas: `T` proves all readings of `φ` iff all readings of `□φ` are
true. -/
theorem provesS_box_iff {φ : Formula α} : ProvesS (.box φ) ↔ Proves φ := by
  refine ⟨fun h => solovay_peano.mpr fun f => ?_, fun h => .gl h.nec⟩
  have h' := models_reading_of_provesS (T := 𝗣𝗔) h f
  rw [reading_box] at h'
  exact (models_box_iff 𝗣𝗔).mp h'

end ArithmeticBridge

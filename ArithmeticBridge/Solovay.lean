/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ArithmeticBridge.Provability
public import Foundation.ProvabilityLogic.GL.Arithmetic
public import ProvabilityLogic.Completeness

/-!
# Solovay's theorem, and deciding what arithmetic proves about its own provability

A modal formula is read in a theory `T` of arithmetic by giving a sentence for each atom and
reading `□` as "provable in `T`". Solovay's theorem says that GL proves exactly the formulas all of
whose readings are provable in `T`. Foundation proves it for its own calculus of GL. Here that
calculus is compared with `ProvabilityLogic.Proves`, and the theorem is carried over.

`ProvabilityLogic` has a decision procedure for `Proves φ`. The two together decide whether `T`
proves all readings of a modal formula, and `decide` runs this in Lean's kernel. If the
answer is no, then some reading is not provable in `T`.

## Main definitions

* `ArithmeticBridge.reading`: the sentence that a modal formula expresses in `T`.
* `ArithmeticBridge.toFFL`, `ArithmeticBridge.ofFFL`: translations between `ModalLogic.Formula` and
  the modal formulas of Foundation, which have no primitive diamond.

## Main statements

* `ArithmeticBridge.proves_iff_toFFL`: the two calculi of GL prove the same formulas.
* `ArithmeticBridge.solovay`: **Solovay's theorem** for `ProvabilityLogic.Proves`, and
  `ArithmeticBridge.solovay_of_height_eq_top`, with a weaker hypothesis than `Σ₁`-soundness.
* `ArithmeticBridge.decidableForallReading`: provability of all readings is decidable.
* `ArithmeticBridge.provable_reading_iff`: for a formula without atoms, a single sentence is
  decided.
* `ArithmeticBridge.forall_provable_reading_iff_of_height`: the case of theories that prove an
  iterated inconsistency statement. Foundation has it as
  `Logic.GLPlusBoxBot.arithmetical_completeness_iff`.

## References

* R. M. Solovay, *Provability interpretations of modal logic*, Israel Journal of Mathematics
  25, 1976
* R. Verbrugge, *Provability Logic*, Stanford Encyclopedia of Philosophy, section 4
-/

@[expose] public section

universe u

namespace ArithmeticBridge

open ModalLogic ProvabilityLogic
open ModalLogic.Formula (biimp disj)
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Bounding

variable {α : Type u}

/-! ### Translation of the formulas -/

/-- The formula in the language of Foundation. A diamond `◇φ` becomes `¬□¬φ`. -/
def toFFL : Formula α → FFL.ProvabilityLogic.Formula α
  | .atom a => .atom a
  | .falsum => .falsum
  | .imp φ ψ => .imp (toFFL φ) (toFFL ψ)
  | .box φ => .box (toFFL φ)
  | .diamond φ => .imp (.box (.imp (toFFL φ) .falsum)) .falsum

/-- The formula in the language of `ModalLogic`. -/
def ofFFL : FFL.ProvabilityLogic.Formula α → Formula α
  | .atom a => .atom a
  | .falsum => .falsum
  | .imp A B => .imp (ofFFL A) (ofFFL B)
  | .box A => .box (ofFFL A)

/-- Translating into the language of `ModalLogic` and back gives the same formula. -/
@[simp] theorem toFFL_ofFFL (A : FFL.ProvabilityLogic.Formula α) : toFFL (ofFFL A) = A := by
  induction A with
  | atom a => rfl
  | falsum => rfl
  | imp A B ihA ihB => exact congrArg₂ FFL.ProvabilityLogic.Formula.imp ihA ihB
  | box A ih => exact congrArg FFL.ProvabilityLogic.Formula.box ih

/-- Up to equivalence in GL, nothing is lost by the translation. -/
theorem proves_biimp_ofFFL_toFFL (φ : Formula α) : Proves (biimp φ (ofFFL (toFFL φ))) := by
  induction φ with
  | atom a => exact .taut fun v hv => (hv.biimp_iff _ _).mpr Iff.rfl
  | falsum => exact .taut fun v hv => (hv.biimp_iff _ _).mpr Iff.rfl
  | imp φ ψ ih₁ ih₂ =>
    refine ih₁.of₂ ih₂ fun v hv h₁ h₂ => ?_
    rw [hv.biimp_iff] at *
    simp only [toFFL, ofFFL, hv.imp_iff, h₁, h₂]
  | box φ ih => exact ih.box_congr
  | diamond φ ih =>
    have h : Proves (biimp φ.neg (.imp (ofFFL (toFFL φ)) .falsum)) := ih.of₁ fun v hv h => by
      rw [hv.biimp_iff] at *
      rw [Formula.neg, hv.imp_iff, hv.imp_iff, h]
    refine (Proves.dual φ).of₂ h.box_congr fun v hv h₁ h₂ => ?_
    rw [hv.biimp_iff] at *
    simp only [toFFL, ofFFL, hv.imp_iff, h₁, ← h₂, Formula.neg]

/-! ### The two calculi -/

section Calculi

open scoped FFL.ProvabilityLogic FFL.ProvabilityLogic.Kripke.Model.World

/-- What GL proves in `ProvabilityLogic`, it proves in Foundation. -/
theorem toFFL_of_proves {φ : Formula α} (h : Proves φ) : 𝐆𝐋 ⊢ toFFL φ := by
  induction h with
  | taut h =>
    refine FFL.ProvabilityLogic.Logic.GL.iff_valid_finite.mpr fun M _ x => ?_
    exact h.map toFFL rfl (fun _ _ => rfl) (fun A => x ⊩ A) ⟨id, fun _ _ => Iff.rfl⟩
  | axiomK φ ψ => exact FFL.ProvabilityLogic.Logic.normalOf.axiomK
  | ax h =>
    obtain ⟨φ, rfl⟩ := h
    exact FFL.ProvabilityLogic.Logic.GL.axiomL
  | dual φ =>
    refine FFL.ProvabilityLogic.Logic.GL.iff_valid_finite.mpr fun M _ x => ?_
    exact fun h => h (fun h => h) fun h => h
  | mp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | nec _ ih => exact FFL.ProvabilityLogic.Logic.normalOf.nec ih

/-- What GL proves in Foundation, it proves in `ProvabilityLogic`. -/
theorem proves_ofFFL {A : FFL.ProvabilityLogic.Formula α} (h : 𝐆𝐋 ⊢ A) : Proves (ofFFL A) := by
  have h' : FFL.ProvabilityLogic.Logic.NormalOf _ A := h
  clear h
  induction h' with
  | axm hA =>
    rcases hA with ⟨B, rfl⟩ | ⟨B, rfl⟩
    · exact .axiom4 _
    · exact .loeb _
  | mdp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.nec
  | axiomK => exact .axiomK _ _
  | verum => exact .taut fun v hv => (hv.imp_iff _ _).mpr id
  | _ =>
    refine .taut fun v hv => ?_
    have hbot := hv.not_bot
    have himp : ∀ B C : FFL.ProvabilityLogic.Formula α,
        v (ofFFL (B 🡒 C)) ↔ (v (ofFFL B) → v (ofFFL C)) := fun _ _ => hv.imp_iff _ _
    have hneg : ∀ B : FFL.ProvabilityLogic.Formula α, v (ofFFL (∼B)) ↔ ¬ v (ofFFL B) :=
      fun B => (himp B ⊥).trans (imp_congr_right fun _ => iff_false_intro hbot)
    have hand : ∀ B C : FFL.ProvabilityLogic.Formula α,
        v (ofFFL (B ⋏ C)) ↔ v (ofFFL B) ∧ v (ofFFL C) := fun B C =>
      (hneg (B 🡒 ∼C)).trans (by rw [himp, hneg]; tauto)
    have hor : ∀ B C : FFL.ProvabilityLogic.Formula α,
        v (ofFFL (B ⋎ C)) ↔ v (ofFFL B) ∨ v (ofFFL C) := fun B C =>
      (himp (∼B) C).trans (by rw [hneg]; tauto)
    simp only [Axioms.ImplyK, Axioms.ImplyS, Axioms.AndElim₁, Axioms.AndElim₂,
      Axioms.AndInst, Axioms.OrInst₁, Axioms.OrInst₂, Axioms.OrElim, Axioms.DNE, himp, hneg, hand,
      hor]
    tauto

/-- **The two calculi of GL prove the same formulas.** -/
theorem proves_iff_toFFL {φ : ModalLogic.Formula α} : Proves φ ↔ 𝐆𝐋 ⊢ toFFL φ := by
  refine ⟨toFFL_of_proves, fun h => ?_⟩
  refine (proves_biimp_ofFFL_toFFL φ).of₂ (proves_ofFFL h) fun v hv h₁ h₂ => ?_
  exact ((hv.biimp_iff _ _).mp h₁).mpr h₂

/-- The same comparison, starting from the formulas of Foundation. -/
theorem proves_ofFFL_iff {A : FFL.ProvabilityLogic.Formula α} : Proves (ofFFL A) ↔ 𝐆𝐋 ⊢ A := by
  rw [proves_iff_toFFL, toFFL_ofFFL]

/-- Theoremhood in Foundation's GL is decidable, by the procedure of `ProvabilityLogic`. -/
@[implicit_reducible]
def decidableProvableGL [DecidableEq α] (A : FFL.ProvabilityLogic.Formula α) :
    Decidable (𝐆𝐋 ⊢ A) :=
  decidable_of_iff _ proves_ofFFL_iff

end Calculi

/-! ### Readings -/

section Reading

variable (T : ArithmeticTheory) [T.Presentation 𝚺 1]

/-- **The reading of a modal formula in a theory of arithmetic.** The atoms stand for the sentences
that `f` gives, `□φ` says that the reading of `φ` is provable in `T`, and `◇φ` says that its
negation is not. -/
noncomputable def reading (f : α → ArithmeticSentence) (φ : Formula α) : ArithmeticSentence :=
  (logicTheory T).realize (box T) f φ

variable (f : α → ArithmeticSentence) (φ ψ : Formula α)

/-- The reading of an atom is the sentence that `f` gives. -/
@[simp] theorem reading_atom (a : α) : reading T f (.atom a) = f a := by
  rw [reading, ProvabilityLogic.Theory.realize]

/-- The reading of falsity is falsity. -/
@[simp] theorem reading_falsum : reading T f .falsum = ⊥ := by
  rw [reading, ProvabilityLogic.Theory.realize, logicTheory]

/-- The reading of an implication is the implication of the readings. -/
@[simp] theorem reading_imp : reading T f (.imp φ ψ) = (reading T f φ 🡒 reading T f ψ) := by
  rw [reading, ProvabilityLogic.Theory.realize, reading, reading, logicTheory]

/-- The reading of `□φ` says that the reading of `φ` is provable in `T`. -/
@[simp] theorem reading_box : reading T f (.box φ) = box T (reading T f φ) := by
  rw [reading, ProvabilityLogic.Theory.realize, reading]

/-- The reading of `◇φ` says that the negation of the reading of `φ` is not provable in `T`. -/
@[simp] theorem reading_diamond :
    reading T f (.diamond φ) = (box T (reading T f φ 🡒 ⊥) 🡒 ⊥) := by
  rw [reading, ProvabilityLogic.Theory.realize, reading]
  simp only [ProvabilityLogic.Theory.not, logicTheory]

/-- Readings agree with the standard interpretations in Foundation. -/
theorem interpret_toFFL :
    (toFFL φ).interpret ⟨f⟩ T.standardProvability = reading T f φ := by
  induction φ with
  | atom a => rw [toFFL, reading_atom, FFL.ProvabilityLogic.Formula.interpret]
  | falsum => rw [toFFL, reading_falsum, FFL.ProvabilityLogic.Formula.interpret]
  | imp φ ψ ih₁ ih₂ =>
    rw [toFFL, reading_imp, FFL.ProvabilityLogic.Formula.interpret, ih₁, ih₂]
  | box φ ih => rw [toFFL, reading_box, FFL.ProvabilityLogic.Formula.interpret, ih, box]
  | diamond φ ih =>
    simp only [toFFL, reading_diamond, FFL.ProvabilityLogic.Formula.interpret, ih, box]

/-- Substituting formulas for atoms and then reading is the same as reading with other sentences
for the atoms. -/
theorem reading_subst {β : Type*} (s : α → Formula β) (g : β → ArithmeticSentence) :
    reading T g (φ.subst s) = reading T (fun a => reading T g (s a)) φ := by
  induction φ with
  | atom a => rw [Formula.subst, reading_atom]
  | falsum => rw [Formula.subst, reading_falsum, reading_falsum]
  | imp φ ψ ih₁ ih₂ => rw [Formula.subst, reading_imp, reading_imp, ih₁, ih₂]
  | box φ ih => rw [Formula.subst, reading_box, reading_box, ih]
  | diamond φ ih => rw [Formula.subst, reading_diamond, reading_diamond, ih]

end Reading

section Solovay

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {φ : Formula α}

/-- Theorems of GL are provable in `T` under all readings. Of `T` no soundness is assumed, not even
consistency. -/
theorem provable_reading (h : Proves φ) (f : α → ArithmeticSentence) : T ⊢ reading T f φ :=
  h.arithmetical_soundness (T := logicTheory T) hbl hasLoebSentences f

/-! ### Solovay's theorem -/

/-- **Solovay's theorem**, for theories of infinite height. Let `T` be a theory of arithmetic that
contains `𝗜𝚺₁`, has a `Σ₁` presentation and proves none of the sentences `⊥`, `□⊥`, `□□⊥`, … . GL
proves a modal formula iff `T` proves all its readings.

The difficult direction is Foundation's
`Logic.GL.arithmetical_completeness_of_height_eq_top`, transferred along `proves_iff_toFFL`. -/
theorem solovay_of_height_eq_top (hT : T.height = ⊤) :
    Proves φ ↔ ∀ f : α → ArithmeticSentence, T ⊢ reading T f φ := by
  refine ⟨provable_reading, fun h => proves_iff_toFFL.mpr ?_⟩
  refine FFL.ProvabilityLogic.Logic.GL.arithmetical_completeness_of_height_eq_top hT fun f => ?_
  exact (congrArg (T ⊢ ·) (interpret_toFFL T f.val φ)).mpr (h f.val)

/-- **Solovay's theorem.** Let `T` be a `Σ₁`-sound theory of arithmetic that contains `𝗜𝚺₁` and has
a `Σ₁` presentation. GL proves a modal formula iff `T` proves all its readings. Foundation has this
for its own calculus, as `Logic.GL.arithmetical_completeness_iff`. -/
theorem solovay [T.SoundOnHierarchy 𝚺 1] :
    Proves φ ↔ ∀ f : α → ArithmeticSentence, T ⊢ reading T f φ :=
  solovay_of_height_eq_top (height_eq_top_of_sigma1_sound T)

/-- **It is decidable whether `T` proves all readings of a modal formula.** The theory `T` itself is
undecidable. The procedure looks only at the formula, so `decide` can run
it in the kernel. -/
instance decidableForallReading [DecidableEq α] [T.SoundOnHierarchy 𝚺 1] (φ : Formula α) :
    Decidable (∀ f : α → ArithmeticSentence, T ⊢ reading T f φ) :=
  decidable_of_iff _ (solovay (T := T))

/-- If GL does not prove `φ`, then `T` leaves some reading of `φ` unproved. -/
theorem exists_not_provable_reading [T.SoundOnHierarchy 𝚺 1] (h : ¬ Proves φ) :
    ∃ f : α → ArithmeticSentence, T ⊬ reading T f φ :=
  not_forall.mp fun h' => h ((solovay (T := T)).mpr h')

/-- All such theories prove the readings of the same modal formulas. -/
theorem forall_provable_reading_congr {U : ArithmeticTheory} [U.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ U]
    [T.SoundOnHierarchy 𝚺 1] [U.SoundOnHierarchy 𝚺 1] :
    (∀ f : α → ArithmeticSentence, T ⊢ reading T f φ) ↔
      ∀ f : α → ArithmeticSentence, U ⊢ reading U f φ :=
  solovay.symm.trans solovay

/-- **The disjunction property.** If `T` proves all readings of `□φ ∨ □ψ`, then it proves all
readings of `φ` or all readings of `ψ`. From the modal disjunction property in `ProvabilityLogic`
and Solovay's theorem. -/
theorem forall_provable_or_of_box_disj_box [T.SoundOnHierarchy 𝚺 1] {ψ : Formula α}
    (h : ∀ f : α → ArithmeticSentence, T ⊢ reading T f (disj (.box φ) (.box ψ))) :
    (∀ f : α → ArithmeticSentence, T ⊢ reading T f φ) ∨
      ∀ f : α → ArithmeticSentence, T ⊢ reading T f ψ :=
  (proves_or_of_proves_box_disj_box ((solovay (T := T)).mpr h)).imp solovay.mp solovay.mp

/-! ### Single sentences -/

/-- A modal formula without atoms has only one reading. So `T` proves this sentence iff GL proves
the formula. Such sentences are built from "`T` proves a contradiction", as iterated consistency
statements are. -/
theorem provable_reading_iff [IsEmpty α] [T.SoundOnHierarchy 𝚺 1] (f : α → ArithmeticSentence) :
    T ⊢ reading T f φ ↔ Proves φ := by
  refine ⟨fun h => (solovay (T := T)).mpr fun g => ?_, fun h => provable_reading h f⟩
  rwa [Subsingleton.elim g f]

/-- **It is decidable whether `T` proves the sentence** that a modal formula without atoms
expresses. -/
instance decidableProvableReading [IsEmpty α] [DecidableEq α] [T.SoundOnHierarchy 𝚺 1]
    (f : α → ArithmeticSentence) (φ : Formula α) : Decidable (T ⊢ reading T f φ) :=
  decidable_of_iff _ (provable_reading_iff f).symm

/-! ### Theories of finite height

A theory that proves one of the sentences `□⊥`, `□□⊥`, … is not `Σ₁`-sound. It proves more readings
than GL has theorems. -/

/-- `n` boxes in front of a formula. -/
def boxes (n : ℕ) (φ : Formula α) : Formula α := Formula.box^[n] φ

/-- The translation takes `n` boxes to the `n` boxes of Foundation. -/
theorem toFFL_boxes (n : ℕ) (φ : Formula α) :
    toFFL (boxes n φ) = FFL.ProvabilityLogic.Formula.boxItr n (toFFL φ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [boxes, Function.iterate_succ_apply', FFL.ProvabilityLogic.Formula.boxItr_succ, ← ih]
    rfl

/-- **Solovay's theorem for theories of finite height.** The height of `T` is the least `n` such
that `T` proves the `n` times iterated inconsistency statement `□ⁿ⊥`. If it is `n`, then `T` proves
all readings of `φ` iff GL proves `□ⁿ⊥ → φ`. This is Foundation's
`Logic.GLPlusBoxBot.arithmetical_completeness_iff` together with
`Logic.GLPlusBoxBot.iff_provable_GL`, for our calculus of GL. -/
theorem forall_provable_reading_iff_of_height {n : ℕ} (hT : T.height = n) :
    (∀ f : α → ArithmeticSentence, T ⊢ reading T f φ) ↔
      Proves (.imp (boxes n .falsum) φ) := by
  constructor
  · intro h
    refine proves_iff_toFFL.mpr ?_
    rw [toFFL, toFFL_boxes]
    refine FFL.ProvabilityLogic.Logic.GL.arithmetical_completeness_of_le_height hT.ge fun f => ?_
    exact (congrArg (T ⊢ ·) (interpret_toFFL T f.val φ)).mpr (h f.val)
  · intro h f
    have h' := provable_reading (T := T) h f
    rw [reading_imp] at h'
    refine h' ⨀ ?_
    rw [← interpret_toFFL, toFFL_boxes, FFL.ProvabilityLogic.Formula.interpret_boxItr]
    exact ProvabilityAbstraction.Provability.height_le_iff_boxBot.mp hT.le

/-- For theories of a known finite height, too, it is decidable whether all readings of a modal
formula are provable. -/
@[implicit_reducible]
def decidableForallReadingOfHeight [DecidableEq α] {n : ℕ} (hT : T.height = n) (φ : Formula α) :
    Decidable (∀ f : α → ArithmeticSentence, T ⊢ reading T f φ) :=
  decidable_of_iff _ (forall_provable_reading_iff_of_height hT).symm

end Solovay

/-! ### Peano arithmetic -/

/-- **Solovay's theorem for Peano arithmetic.** Foundation has this as
`provabilityLogic_equiv_GL_peano`. -/
theorem solovay_peano {φ : Formula α} :
    Proves φ ↔ ∀ f : α → ArithmeticSentence, 𝗣𝗔 ⊢ reading 𝗣𝗔 f φ := solovay

/-- Peano arithmetic together with its own inconsistency proves all readings of `φ` iff GL proves
`□⊥ → φ`. This theory is consistent but not `Σ₁`-sound. Foundation has this as
`provabilityLogic_add_incon_equiv_GLPlusBoxBot_one_peano`. -/
theorem forall_provable_reading_peano_incon_iff {φ : Formula α} :
    (∀ f : α → ArithmeticSentence, 𝗣𝗔 ∪ 𝗣𝗔.Incon ⊢ reading (𝗣𝗔 ∪ 𝗣𝗔.Incon) f φ) ↔
      Proves (.imp (.box .falsum) φ) :=
  forall_provable_reading_iff_of_height (n := 1) (by simpa using height_union_incon_eq_one)

end ArithmeticBridge

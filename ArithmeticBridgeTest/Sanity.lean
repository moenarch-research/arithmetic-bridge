/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ArithmeticBridge

/-! Positive and negative instances of the definitions, and models of the hypotheses. -/

namespace ArithmeticBridgeTest.Sanity

open ModalLogic ProvabilityLogic ComputableInquiry
open ModalLogic.Formula (biimp disj)
open ArithmeticBridge FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Nat.Partrec (Code)

/-! ### The classes of theories are inhabited -/

example : Nonempty (𝗣𝗔.Presentation 𝚺 1) := ⟨inferInstance⟩
example : Nonempty (𝗜𝚺₁.Presentation 𝚺 1) := ⟨inferInstance⟩
example : 𝗜𝚺₁ ⪯ 𝗣𝗔 := inferInstance
example : 𝗥₀ ⪯ 𝗣𝗔 := inferInstance
example : 𝗣𝗔.SoundOnHierarchy 𝚺 1 := inferInstance
example : 𝗜𝚺₁.SoundOnHierarchy 𝚺 1 := inferInstance
example : 𝗣𝗔.RE := inferInstance
example : 𝗜𝚺₁.RE := .of_sigma1_presentation _
example : ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔 := inferInstance
example : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
example : Consistent 𝗣𝗔 := inferInstance
example : Consistent 𝗜𝚺₁ := inferInstance
example : 𝗥₀ ⪯ 𝗜𝚺₁ := inferInstance

-- `Σ₁`-soundness is used in `solovay`: `𝗣𝗔` with its own inconsistency is consistent and proves all
-- instances of `□p`, which is not a theorem of GL.
example : Consistent (𝗣𝗔 ∪ 𝗣𝗔.Incon) := by
  refine Consistent.of_unprovable (φ := ⊥) fun h => ?_
  exact absurd (forall_provable_reading_peano_incon_iff.mp
    (fun _ => of_O h : ∀ f : Unit → ArithmeticSentence, _ ⊢ reading _ f (.atom ()))) (by decide)

example : ¬ Proves (.box (.atom ()) : Formula Unit) := by decide

example : ∃ c, 𝗣𝗔 ⊬ returnsZero c ∧ 𝗣𝗔 ⊬ ∼returnsZero c := exists_undecided 𝗣𝗔
example : ¬ ComputablePred fun σ : ArithmeticSentence => 𝗣𝗔 ⊢ σ := not_computablePred_provable 𝗣𝗔
example : ¬ Refutable fun σ : ArithmeticSentence => 𝗣𝗔 ⊢ σ := not_refutable_provable 𝗣𝗔
example : LimitDecidable fun σ : ArithmeticSentence => 𝗣𝗔 ⊢ σ := limitDecidable_provable 𝗣𝗔

/-! ### Readings -/

variable (f : Bool → ArithmeticSentence)

example : reading 𝗣𝗔 f (.atom true) = f true := by simp
example : reading 𝗣𝗔 f (.box (.atom true)) = box 𝗣𝗔 (f true) := by simp
example : reading 𝗣𝗔 f (.imp (.atom true) (.atom false)) = (f true 🡒 f false) := by simp
example : reading 𝗣𝗔 f .falsum = ⊥ := by simp

-- The sentence `□σ` is true iff `σ` is provable.
example : ℕ↓[ℒₒᵣ] ⊧ box 𝗣𝗔 (⊤ : ArithmeticSentence) := (models_box_iff 𝗣𝗔).mpr verum
example : ¬ ℕ↓[ℒₒᵣ] ⊧ box 𝗣𝗔 (⊥ : ArithmeticSentence) :=
  (models_box_iff 𝗣𝗔).not.mpr (Consistent.not_bot (𝓢 := 𝗣𝗔))

-- The abstract consistency statement `□⊥ → ⊥` is equivalent to Foundation's `¬□⊥`.
example : 𝗣𝗔 ⊢ (logicTheory 𝗣𝗔).con (box 𝗣𝗔) 🡘 𝗣𝗔.consistent.val := by
  have h : 𝗣𝗔.consistent.val = ∼box 𝗣𝗔 ⊥ := Bootstrapping.consistent_eq 𝗣𝗔
  have h' : (logicTheory 𝗣𝗔).con (box 𝗣𝗔) = (box 𝗣𝗔 ⊥ 🡒 ⊥) := rfl
  rw [h, h']
  generalize box 𝗣𝗔 ⊥ = σ
  cl_prover

/-! ### The translation

It takes the defined connectives of `ModalLogic` to those of Foundation. -/

section Translation

open scoped FFL.ProvabilityLogic

variable (φ ψ : Formula ℕ)

example : toFFL (Formula.neg φ) = ∼toFFL φ := rfl
example : toFFL (Formula.conj φ ψ) = toFFL φ ⋏ toFFL ψ := rfl
example : toFFL (disj φ ψ) = toFFL φ ⋎ toFFL ψ := rfl
example : toFFL (biimp φ ψ) = toFFL φ 🡘 toFFL ψ := rfl
example : toFFL (.diamond φ) = ◇toFFL φ := rfl
example : toFFL (ModalLogic.Formula.verum : Formula ℕ) = ⊤ := rfl

end Translation

example : toFFL (.diamond (.atom 0) : Formula ℕ) = .imp (.box (.imp (.atom 0) .falsum)) .falsum :=
  rfl
example : ofFFL (.box (.atom 0) : FFL.ProvabilityLogic.Formula ℕ) = .box (.atom 0) := rfl

/-! ### The logic S -/

-- Reflection is in S and not in GL. Its necessitation is not in S.
example : ProvesS (.imp (.box (.atom ())) (.atom ()) : Formula Unit) := by decide
example : ¬ Proves (.imp (.box (.atom ())) (.atom ()) : Formula Unit) := by decide
example : ¬ ProvesS (.box (.imp (.box (.atom ())) (.atom ())) : Formula Unit) := by decide
example : ¬ ProvesS (.falsum : Formula Unit) := by decide

example : reflections (.box (.imp (.box (.atom ())) .falsum) : Formula Unit) =
    [.imp (.box (.imp (.box (.atom ())) .falsum)) (.imp (.box (.atom ())) .falsum),
      .imp (.box (.atom ())) (.atom ())] := rfl

/-! ### The other decision procedures -/

section Decidability

open scoped FFL.ProvabilityLogic

/-- Foundation's GL proves Löb's scheme and not reflection, by the procedure of `ProvabilityLogic`. -/
example : 𝐆𝐋 ⊢ (.imp (.box (.imp (.box (.atom ())) (.atom ()))) (.box (.atom ())) :
    FFL.ProvabilityLogic.Formula Unit) :=
  @of_decide_eq_true _ (decidableProvableGL _) (by decide)

example : ¬ 𝐆𝐋 ⊢ (.imp (.box (.atom ())) (.atom ()) : FFL.ProvabilityLogic.Formula Unit) :=
  @of_decide_eq_false _ (decidableProvableGL _) (by decide)

/-- Peano arithmetic with its own inconsistency has height 1. -/
theorem height_peano_incon : (𝗣𝗔 ∪ 𝗣𝗔.Incon).height = (1 : ℕ) := by
  simpa using height_union_incon_eq_one

/-- So it proves all instances of `□p` and not all of `p`. For a theory of height 0, which is
inconsistent, the procedure would say yes to both. -/
example : ∀ f : Unit → ArithmeticSentence,
    𝗣𝗔 ∪ 𝗣𝗔.Incon ⊢ reading (𝗣𝗔 ∪ 𝗣𝗔.Incon) f (.box (.atom ())) :=
  @of_decide_eq_true _ (decidableForallReadingOfHeight height_peano_incon _) (by decide)

example : ¬ ∀ f : Unit → ArithmeticSentence,
    𝗣𝗔 ∪ 𝗣𝗔.Incon ⊢ reading (𝗣𝗔 ∪ 𝗣𝗔.Incon) f (.atom ()) :=
  @of_decide_eq_false _ (decidableForallReadingOfHeight height_peano_incon _) (by decide)

end Decidability

/-! ### Sentences about programs -/

-- The program `zero` halts on all inputs and returns 0.
example : 𝗣𝗔 ⊢ halts .zero := provable_halts (by simp [Nat.Partrec.Code.eval]; trivial)
example : ℕ↓[ℒₒᵣ] ⊧ total .zero :=
  models_total_iff.mpr fun _ => by simp [Nat.Partrec.Code.eval]; trivial

example : 𝗣𝗔 ⊢ returnsZero .zero :=
  ((presents_formalSystem 𝗣𝗔).provable_iff _).mp
    ((represents_returnsZero (presents_formalSystem 𝗣𝗔) .zero).1
      (by simp [Nat.Partrec.Code.eval, pure, PFun.pure]))

-- The program `succ` returns 1.
example : 𝗣𝗔 ⊢ ∼returnsZero .succ :=
  ((presents_formalSystem 𝗣𝗔).provable_iff _).mp
    ((represents_returnsZero (presents_formalSystem 𝗣𝗔) .succ).2 (by simp [Nat.Partrec.Code.eval]))

-- The numbers of programs are not mixed up: `returnsZero` does not hold of all programs.
example : ¬ 𝗣𝗔 ⊢ returnsZero .succ := fun h =>
  Consistent.not_bot (𝓢 := 𝗣𝗔) (N_iff_CO.mp (((presents_formalSystem 𝗣𝗔).provable_iff _).mp
    ((represents_returnsZero (presents_formalSystem 𝗣𝗔) .succ).2
      (by simp [Nat.Partrec.Code.eval]))) ⨀ h)

-- A program that does not halt gives a false sentence.
example : ∃ c, ¬ ℕ↓[ℒₒᵣ] ⊧ halts c :=
  (exists_not_halts_not_provable_peano).imp fun _ h => models_halts_iff.not.mpr h.1

/-! ### Montague's theorem: each of the two hypotheses alone can be satisfied -/

-- Reflection without necessitation: the formula that is false of everything.
example : ∀ σ : ArithmeticSentence,
    𝗣𝗔 ⊢ (⊥ : ArithmeticSemisentence 1)/[⌜σ⌝] 🡒 σ := fun σ => by simp

-- Necessitation without reflection: the formula that is true of everything.
example : ∀ σ : ArithmeticSentence, 𝗣𝗔 ⊢ σ →
    𝗣𝗔 ⊢ (⊤ : ArithmeticSemisentence 1)/[⌜σ⌝] := fun σ _ => by simp

-- The knower: all principles except "what is known is true" hold of the formula that is true of
-- everything.
example (τ : ArithmeticSemisentence 1) (hτ : τ = ⊤) :
    (∀ σ : ArithmeticSentence, 𝗣𝗔 ⊢ τ/[⌜(τ/[⌜σ⌝] 🡒 σ : ArithmeticSentence)⌝]) ∧
    (∀ σ : ArithmeticSentence, 𝗜𝚺₁ ⊢ σ → 𝗣𝗔 ⊢ τ/[⌜σ⌝]) ∧
    ∀ σ π : ArithmeticSentence, 𝗣𝗔 ⊢ τ/[⌜σ 🡒 π⌝] 🡒 τ/[⌜σ⌝] 🡒 τ/[⌜π⌝] := by
  subst hτ
  exact ⟨fun σ => by simp, fun σ _ => by simp, fun σ π => by simp⟩

-- An inconsistent theory proves all T-biconditionals.
example (τ : ArithmeticSemisentence 1) (σ : ArithmeticSentence) :
    ({⊥} : ArithmeticTheory) ⊢ τ/[⌜σ⌝] 🡘 σ := of_O (by_axm rfl)

end ArithmeticBridgeTest.Sanity

/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ComputableInquiry.FormalSystem
public import ComputableInquiry.Limit
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.FixedPoint
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import Foundation.FirstOrder.Arithmetic.R0.Cobham
public import Foundation.FirstOrder.Arithmetic.TA.Basic
public import Foundation.FirstOrder.Incompleteness.Speedup

/-!
# Theories of arithmetic as formal systems

`ComputableInquiry.FormalSystem` keeps of a formal system only a computable negation and a
computable test whether a number codes a proof. Its theorems need sentences about programs, and
they take these as hypotheses. This file supplies them for the language of arithmetic and for all
consistent recursively enumerable theories that contain `𝗥₀`, the weakest theory for which
Foundation proves `Σ₁`-completeness.

The proofs in Foundation that are used are the representation of recursively enumerable sets by
`Σ₁` formulas, `Σ₁`-completeness of `𝗥₀`, Cobham's order in models of `𝗥₀`, and the coding of
syntax and proofs. Foundation also proves undecidability and incompleteness of these theories, as
`R0.undecidable_of_consistent` and `essentiallyUndecidable_iff_essentiallyIncomplete`, and that a
theory with a computable bound for its least proofs is decidable, as
`Bootstrapping.computablePred_provable_of_minProof_le`.

## Main definitions

* `ArithmeticBridge.Presents`: a formal system has the theorems of a first-order theory.
* `ArithmeticBridge.formalSystem`: the formal system whose proofs are Foundation's codes of proofs.
* `ArithmeticBridge.halts`, `ArithmeticBridge.total`: sentences that say that a program halts on
  input 0, or on all inputs.
* `ArithmeticBridge.returnsZero`: sentences that separate the programs that return 0 from those that
  return 1.

## Main statements

* `ArithmeticBridge.exists_separating_formula`: `𝗥₀` separates disjoint recursively enumerable
  sets.
* `ArithmeticBridge.represents_returnsZero`: the hypothesis of the abstract form of Rosser's
  theorem.
* `ArithmeticBridge.exists_not_halts_not_provable`: some program does not halt, and `T` does not
  prove this.
* `ArithmeticBridge.exists_provable_forall_proof_gt`: **no computable function bounds the search
  for a proof** in `T`.
* `ArithmeticBridge.not_refutable_provable`, `ArithmeticBridge.limitDecidable_provable`:
  provability in `T` can be verified and decided in the limit, but not refuted.
* `ArithmeticBridge.not_limitDecidable_models`: truth in `ℕ` is not even decidable in the limit.

## References

* B. Rosser, *Extensions of some theorems of Gödel and Church*, Journal of Symbolic Logic 1, 1936
-/

@[expose] public section

namespace ArithmeticBridge

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open ComputableInquiry Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval)
open scoped FFL.FirstOrder.Bounding

/-! ### Formal systems for theories of arithmetic -/

/-- The formal system `F` has the negation of first-order logic and exactly the theorems of `T`.
How proofs are coded is left open. -/
structure Presents (F : FormalSystem ArithmeticSentence) (T : ArithmeticTheory) : Prop where
  /-- The negation of the system is that of first-order logic. -/
  neg_eq (σ : ArithmeticSentence) : F.neg σ = ∼σ
  /-- The theorems are those of `T`. -/
  provable_iff (σ : ArithmeticSentence) : F.Provable σ ↔ T ⊢ σ

/-- The theorems of a recursively enumerable theory are recursively enumerable. This is
Foundation's `rePred_theory`. -/
theorem verifiable_provable (T : ArithmeticTheory) [T.RE] : Verifiable fun σ => T ⊢ σ :=
  verifiable_iff_rePred.mpr Theory.rePred_theory

/-- **Each recursively enumerable theory of arithmetic is given by a formal system.** -/
theorem exists_presents (T : ArithmeticTheory) [T.RE] :
    ∃ F : FormalSystem ArithmeticSentence, Presents F T := by
  obtain ⟨F, hneg, h⟩ := (FormalSystem.exists_formalSystem_iff Sentence.computable_neg).mpr
    (verifiable_iff_rePred.mp (verifiable_provable T))
  exact ⟨F, fun σ => congrFun hneg σ, h⟩

open scoped Classical in
/-- A theory with a `Σ₁` presentation as a formal system. The number `n` codes a proof of `σ` if it
does so in Foundation's arithmetization of syntax. -/
noncomputable def formalSystem (T : ArithmeticTheory) [T.Presentation 𝚺 1] :
    FormalSystem ArithmeticSentence where
  neg σ := ∼σ
  computable_neg := Sentence.computable_neg
  checks σ n := decide (Proof T n (⌜σ⌝ : ℕ))
  computable_checks := by
    have h : Computable fun p : ℕ × ℕ => decide (Proof T p.1 p.2) :=
      (computablePred_proof (T := T)).decide
    refine (h.comp (Computable.snd.pair (Computable.encode.comp Computable.fst))).of_eq fun p => ?_
    simp [Sentence.quote_eq_encode_nat]

/-- `formalSystem T` proves the same sentences as `T`. -/
theorem presents_formalSystem (T : ArithmeticTheory) [T.Presentation 𝚺 1] :
    Presents (formalSystem T) T where
  neg_eq _ := rfl
  provable_iff σ := by
    simp only [FormalSystem.Provable, formalSystem, decide_eq_true_eq]
    exact provable_iff_provable

/-- A formal system that presents a consistent theory is consistent. -/
theorem Presents.consistent {F : FormalSystem ArithmeticSentence} {T : ArithmeticTheory}
    (hF : Presents F T) [Consistent T] : F.Consistent := by
  rintro σ ⟨h, h'⟩
  rw [hF.neg_eq, hF.provable_iff] at h'
  exact Consistent.not_bot (𝓢 := T) (N_iff_CO.mp h' ⨀ (hF.provable_iff σ).mp h)

/-! ### Sentences about programs -/

/-- Putting numerals into a formula is computable. -/
theorem computable_subst_numeral (φ : ArithmeticSemisentence 1) :
    Computable fun n : ℕ => (φ/[↑n] : ArithmeticSentence) := by
  refine computable_iff_sigma1_simulate (f := fun n => Arithmetic.substNumeral (V := ℕ) ⌜φ⌝ n)
    (by definability) fun n => ?_
  simp [← Sentence.quote_eq_encode_nat, Arithmetic.substNumeral, Sentence.quote_def,
    Semiformula.quote_def, Rewriting.emb_subst_eq_subst_coe₁]

/-- The program with the number `n`, started on input 0. -/
theorem partrec_eval_zero : Partrec fun n : ℕ => eval (Denumerable.ofNat Code n) 0 :=
  Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)

/-- That the program with the number `n` halts on input 0 is recursively enumerable. -/
theorem rePred_halts : REPred fun n : ℕ => (eval (Denumerable.ofNat Code n) 0).Dom :=
  partrec_eval_zero.dom_re

/-- The sentence of arithmetic that says that the program `c` halts on input 0. -/
noncomputable def halts (c : Code) : ArithmeticSentence :=
  (codeOfREPred fun n => (eval (Denumerable.ofNat Code n) 0).Dom)/[↑(encode c)]

/-- The sentence `halts c` is computed from the program `c`. -/
theorem computable_halts : Computable halts :=
  (computable_subst_numeral _).comp Computable.encode

/-- The sentence `halts c` is true iff the program `c` halts on input 0. -/
theorem models_halts_iff {c : Code} : ℕ↓[ℒₒᵣ] ⊧ halts c ↔ (eval c 0).Dom := by
  simpa [halts, Matrix.constant_eq_singleton] using
    codeOfREPred_spec rePred_halts (x := encode c)

/-- `halts c` is a `Σ₁` sentence. -/
theorem sigma_halts (c : Code) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (halts c) := by
  simp [halts, codeOfREPred, codeOfPartrec']

/-- If a program halts, then `𝗥₀` proves it. -/
theorem provable_halts {T : ArithmeticTheory} [𝗥₀ ⪯ T] {c : Code} (h : (eval c 0).Dom) :
    T ⊢ halts c :=
  sigma_one_completeness (sigma_halts c) (models_halts_iff.mpr h)

/-! ### Separation -/

/-- A recursively enumerable set of numbers is the projection of a set that is defined by a formula
with bounded quantifiers. -/
theorem exists_matrix {p : ℕ → Prop} (hp : REPred p) :
    ∃ θ : 𝚺ᴬ₀.Semisentence 2, ∀ n, p n ↔ ∃ k, ℕ ⊧/![k, n] θ.val := by
  have hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (codeOfREPred p) := by simp [codeOfREPred, codeOfPartrec']
  refine ⟨.mkSigma hσ.prenex.sigmaInv.val, fun n => ?_⟩
  have := (codeOfREPred_spec hp (x := n)).symm.trans
    (((Bounding.Prenex.models_exists_prenex.{_, 0} (Γ' := 𝚺) hσ).choose_spec ℕ ![n]
      Empty.elim).trans (hσ.prenex.models_sigmaInv _))
  simpa using this

/-- "A witness for `θ` is found no later than all witnesses for `ψ`", with Cobham's order in place
of the usual one. -/
def comparison (θ ψ : 𝚺ᴬ₀.Semisentence 2) : ArithmeticSemisentence 1 :=
  “x. ∃ w, (∃ v, !cobhamLEDef v w ∧ !θ v x) ∧ ∀ u, !cobhamLEDef u w → ¬!ψ u x”

/-- The truth condition of `comparison θ ψ`: there is a bound `w` below which there is a witness for
`θ` and none for `ψ`. -/
theorem models_comparison {V : Type*} [ORingStructure V] {θ ψ : 𝚺ᴬ₀.Semisentence 2} {x : V} :
    V ⊧/![x] (comparison θ ψ) ↔
      ∃ w, (∃ v, v ≤ᶜ w ∧ V ⊧/![v, x] θ.val) ∧ ∀ u, u ≤ᶜ w → ¬ V ⊧/![u, x] ψ.val := by
  simp [comparison]

/-- **`𝗥₀` separates disjoint recursively enumerable sets.** One formula is provable for all
members of `p` and refutable for all members of `q`. This is Rosser's method, with Cobham's order
from Foundation, because `𝗥₀` does not prove that the usual order is total. -/
theorem exists_separating_formula {p q : ℕ → Prop} (hp : REPred p) (hq : REPred q)
    (hpq : ∀ n, p n → ¬ q n) :
    ∃ σ : ArithmeticSemisentence 1, ∀ n : ℕ,
      (p n → 𝗥₀ ⊢ (σ/[↑n] : ArithmeticSentence)) ∧
        (q n → 𝗥₀ ⊢ ∼(σ/[↑n] : ArithmeticSentence)) := by
  obtain ⟨θ, hθ⟩ := exists_matrix hp
  obtain ⟨ψ, hψ⟩ := exists_matrix hq
  refine ⟨comparison θ ψ, fun n => ⟨fun h => ?_, fun h => ?_⟩⟩
  all_goals
    refine complete.{0} 𝗥₀ _ fun V _ _ => ?_
    -- Formulas with bounded quantifiers have the same truth value in `V` and in `ℕ`.
    have habs (χ : 𝚺ᴬ₀.Semisentence 2) (k : ℕ) :
        V ⊧/![ORingStructure.numeral k, ORingStructure.numeral n] χ.val ↔ ℕ ⊧/![k, n] χ.val := by
      simpa using R0.models_iff_of_Sigma0 (M := V) (σ := χ.val) (by simp) (bv := ![k, n])
  · obtain ⟨k, hk⟩ := (hθ n).mp h
    suffices V ⊧/![ORingStructure.numeral n] (comparison θ ψ) by
      simpa [Matrix.constant_eq_singleton] using this
    refine models_comparison.mpr ⟨ORingStructure.numeral k,
      ⟨_, cobhamLE_refl _, (habs θ k).mpr hk⟩, fun u hu hu' => ?_⟩
    obtain ⟨i, _, rfl⟩ := eq_numeral_of_cobhamLE_numeral hu
    exact hpq n h ((hψ n).mpr ⟨i, (habs ψ i).mp hu'⟩)
  · obtain ⟨k, hk⟩ := (hψ n).mp h
    suffices ¬ V ⊧/![ORingStructure.numeral n] (comparison θ ψ) by
      simpa [Matrix.constant_eq_singleton] using this
    rw [models_comparison]
    rintro ⟨w, ⟨v, hv, hv'⟩, hw⟩
    rcases cobhamLE_numeral_or (x := w) k with hwk | hwk
    · obtain ⟨i, _, rfl⟩ := eq_numeral_of_cobhamLE_numeral hwk
      obtain ⟨j, _, rfl⟩ := eq_numeral_of_cobhamLE_numeral hv
      exact hpq n ((hθ n).mpr ⟨j, (habs θ j).mp hv'⟩) h
    · exact hw _ hwk ((habs ψ k).mpr hk)

/-- That a program returns `m` on input 0 is recursively enumerable. -/
theorem rePred_returns (m : ℕ) : REPred fun n : ℕ => m ∈ eval (Denumerable.ofNat Code n) 0 := by
  have h : Partrec fun n : ℕ => (eval (Denumerable.ofNat Code n) 0).bind fun r =>
      (Part.assert (r = m) fun _ => Part.some () : Part Unit) := by
    refine partrec_eval_zero.bind (Partrec.comp (f := fun r : ℕ =>
      (Part.assert (r = m) fun _ => Part.some () : Part Unit)) ?_ Computable.snd)
    exact ((Primrec.eq.comp Primrec.id (Primrec.const m)).computablePred
      (p := fun r : ℕ => r = m)).to_re
  refine h.dom_re.of_eq fun n => ?_
  simp [Part.bind_dom, Part.assert, Part.mem_eq]

/-- There is a formula that `𝗥₀` proves of the programs that return 0 on input 0, and refutes of the
programs that return 1. -/
theorem exists_returnsZeroFormula :
    ∃ σ : ArithmeticSemisentence 1, ∀ n : ℕ,
      (0 ∈ eval (Denumerable.ofNat Code n) 0 → 𝗥₀ ⊢ (σ/[↑n] : ArithmeticSentence)) ∧
        (1 ∈ eval (Denumerable.ofNat Code n) 0 → 𝗥₀ ⊢ ∼(σ/[↑n] : ArithmeticSentence)) :=
  exists_separating_formula (rePred_returns 0) (rePred_returns 1) fun _ h h' =>
    zero_ne_one (Part.mem_unique h h')

/-- A sentence for each program `c`: provable in `𝗥₀` if `c` returns 0 on input 0, and refutable in
`𝗥₀` if `c` returns 1. The formula is chosen from `exists_returnsZeroFormula`, so this is all that
is known about it. Nothing is claimed for other programs, not even which truth value the sentence
has. -/
noncomputable def returnsZero (c : Code) : ArithmeticSentence :=
  exists_returnsZeroFormula.choose/[↑(encode c)]

/-- The sentence `returnsZero c` is computed from the program `c`. -/
theorem computable_returnsZero : Computable returnsZero :=
  (computable_subst_numeral _).comp Computable.encode

section Theories

variable {F : FormalSystem ArithmeticSentence} {T : ArithmeticTheory} [𝗥₀ ⪯ T]

/-- **The hypothesis of the abstract form of Rosser's theorem** holds for all theories that contain
`𝗥₀`: the sentence `returnsZero c` is provable if `c` returns 0, and refutable if `c` returns 1. -/
theorem represents_returnsZero (hF : Presents F T) : F.Represents returnsZero := fun c => by
  have h := exists_returnsZeroFormula.choose_spec (encode c)
  rw [Denumerable.ofNat_encode] at h
  rw [hF.neg_eq, hF.provable_iff, hF.provable_iff]
  exact ⟨fun h' => WeakerThan.pbl (𝓢 := 𝗥₀) (h.1 h'), fun h' => WeakerThan.pbl (𝓢 := 𝗥₀) (h.2 h')⟩

/-! ### Incompleteness and undecidability -/

variable (T) [T.RE] [Consistent T]

/-- **Rosser's theorem**, for consistent recursively enumerable theories that contain `𝗥₀`: some
sentence of the form `returnsZero c` is neither provable nor refutable. From the abstract theorem
in `ComputableInquiry`. Foundation has incompleteness for the same theories, by
`essentiallyUndecidable_iff_essentiallyIncomplete` and the essential undecidability of `𝗥₀`. -/
theorem exists_undecided : ∃ c : Code, T ⊬ returnsZero c ∧ T ⊬ ∼returnsZero c := by
  obtain ⟨F, hF⟩ := exists_presents T
  obtain ⟨c, h, h'⟩ := FormalSystem.exists_undecided_of_represents hF.consistent
    computable_returnsZero (represents_returnsZero hF)
  rw [hF.provable_iff] at h
  rw [hF.neg_eq, hF.provable_iff] at h'
  exact ⟨c, h, h'⟩

/-- **Some program does not halt, but `T` does not prove this.** The theory need not be sound. The
sentence `¬ halts c` is then true and not provable. From the abstract form of Gödel's first
theorem, after Kleene, in `ComputableInquiry`. Foundation has a true unprovable sentence, without
the link to programs, as `exists_true_but_unprovable_sentence_of_RE_of_consistent` for theories that
contain `𝗜𝚺₁`. -/
theorem exists_not_halts_not_provable : ∃ c : Code, ¬ (eval c 0).Dom ∧ T ⊬ ∼halts c := by
  obtain ⟨F, hF⟩ := exists_presents T
  obtain ⟨c, h, h'⟩ := FormalSystem.exists_not_halts_not_provable hF.consistent computable_halts
    fun c hc => (hF.provable_iff _).mpr (provable_halts hc)
  rw [hF.neg_eq, hF.provable_iff] at h'
  exact ⟨c, h, h'⟩

/-- **Undecidability** of consistent recursively enumerable theories that contain `𝗥₀`. From the
abstract theorem in `ComputableInquiry`. Foundation proves it without the hypothesis that the
theory is recursively enumerable, as `R0.undecidable_of_consistent`. -/
theorem not_computablePred_provable : ¬ ComputablePred fun σ : ArithmeticSentence => T ⊢ σ := by
  obtain ⟨F, hF⟩ := exists_presents T
  intro h
  exact FormalSystem.not_computablePred_provable hF.consistent computable_returnsZero
    (represents_returnsZero hF) (h.of_eq fun σ => (hF.provable_iff σ).symm)

/-! ### The search for proofs -/

omit [T.RE] in
variable {T} in
/-- **No computable function bounds the search for a proof**, whatever system of proofs is used for
`T`. For each computable `f` there is a theorem `σ` of `T` all of whose proofs have codes greater
than `f σ`. The proof is the one in `ComputableInquiry`: a bound would make `T` decidable. -/
theorem Presents.exists_provable_forall_bound_lt (hF : Presents F T) {f : ArithmeticSentence → ℕ}
    (hf : Computable f) :
    ∃ σ : ArithmeticSentence, T ⊢ σ ∧ ∀ n, F.checks σ n = true → f σ < n := by
  obtain ⟨σ, h, h'⟩ := FormalSystem.exists_provable_forall_bound_lt
    (FormalSystem.not_computablePred_provable hF.consistent computable_returnsZero
      (represents_returnsZero hF)) hf
  exact ⟨σ, (hF.provable_iff σ).mp h, h'⟩

/-- **Provability in `T` cannot be refuted by a computable test** in all cases where it fails. -/
theorem not_refutable_provable : ¬ Refutable fun σ : ArithmeticSentence => T ⊢ σ := fun h =>
  not_computablePred_provable T
    (computablePred_iff_verifiable_and_refutable.mpr ⟨verifiable_provable T, h⟩)

omit [𝗥₀ ⪯ T] [Consistent T] in
/-- **Provability in `T` is decidable in the limit**: a computable sequence of guesses is right from
some point on. -/
theorem limitDecidable_provable : LimitDecidable fun σ : ArithmeticSentence => T ⊢ σ :=
  (verifiable_provable T).limitDecidable

end Theories

/-- No computable function bounds the codes of proofs in Foundation's arithmetization of syntax. For
each computable `f` there is a theorem `σ` of `T` all of whose proofs have codes greater than
`f σ`. Foundation has the reason for this, that a computable bound for `Theory.minProof` makes `T`
decidable, as `Bootstrapping.computablePred_provable_of_minProof_le`. -/
theorem exists_provable_forall_proof_gt (T : ArithmeticTheory) [T.Presentation 𝚺 1] [𝗥₀ ⪯ T]
    [Consistent T] {f : ArithmeticSentence → ℕ} (hf : Computable f) :
    ∃ σ : ArithmeticSentence, T ⊢ σ ∧ ∀ n : ℕ, Proof T n (⌜σ⌝ : ℕ) → f σ < n := by
  obtain ⟨σ, h, h'⟩ := (presents_formalSystem T).exists_provable_forall_bound_lt hf
  exact ⟨σ, h, fun n hn => h' n (by simpa [formalSystem] using hn)⟩

/-! ### Truth in the natural numbers -/

/-- The partial function that runs the program with the number `v 0` on the input `v 1`. -/
theorem partrec_eval_vector : Partrec fun v : List.Vector ℕ 2 =>
    eval (Denumerable.ofNat Code (v.get 0)) (v.get 1) :=
  Code.eval_part.comp
    ((Computable.ofNat Code).comp (Primrec.vector_get.comp Primrec.id (Primrec.const 0)).to_comp)
    (Primrec.vector_get.comp Primrec.id (Primrec.const 1)).to_comp

/-- The formula `y = {n}(x)`: the program with the number `n` returns `y` on the input `x`. -/
noncomputable def evalFormula : ArithmeticSemisentence 3 :=
  codeOfPartrec' fun v : List.Vector ℕ 2 => eval (Denumerable.ofNat Code (v.get 0)) (v.get 1)

/-- `evalFormula` defines the results of programs: `c` returns `y` on input `x`. -/
theorem eval_evalFormula {c : Code} {x y : ℕ} :
    ℕ ⊧/![y, encode c, x] evalFormula ↔ y ∈ eval c x := by
  have h := codeOfPartrec'_spec (Nat.Partrec'.of_part partrec_eval_vector) (y := y)
    (v := ![encode c, x])
  simpa only [List.Vector.get_ofFn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Denumerable.ofNat_encode, evalFormula] using h

/-- The formula "the program with the number `n` halts on all inputs". -/
noncomputable def totalFormula : ArithmeticSemisentence 1 :=
  “n. ∀ x, ∃ y, !evalFormula y n x”

/-- `totalFormula` defines the programs that halt on all inputs. -/
theorem eval_totalFormula {c : Code} :
    ℕ ⊧/![encode c] totalFormula ↔ ∀ x, (eval c x).Dom := by
  simp [totalFormula, eval_evalFormula, Part.dom_iff_mem]

/-- The sentence of arithmetic that says that the program `c` halts on all inputs. -/
noncomputable def total (c : Code) : ArithmeticSentence := totalFormula/[↑(encode c)]

/-- The sentence `total c` is computed from the program `c`. -/
theorem computable_total : Computable total :=
  (computable_subst_numeral _).comp Computable.encode

/-- The sentence `total c` is true iff the program `c` halts on all inputs. -/
theorem models_total_iff {c : Code} : ℕ↓[ℒₒᵣ] ⊧ total c ↔ ∀ n, (eval c n).Dom := by
  rw [← eval_totalFormula]
  simp [total, models_iff]

/-- **Truth in `ℕ` is not decidable in the limit.** No computable sequence of guesses settles, for
each sentence of arithmetic, on its truth value. Provability in a recursively enumerable theory is
decidable in the limit, see `limitDecidable_provable`. The proof uses the sentences `total c`. The
result also follows from Tarski's theorem, because properties that are decidable in the limit are
definable in arithmetic, but that way is not taken here. -/
theorem not_limitDecidable_models :
    ¬ LimitDecidable fun σ : ArithmeticSentence => ℕ↓[ℒₒᵣ] ⊧ σ := by
  rintro ⟨g, hg, h⟩
  refine not_limitDecidable_total ⟨fun c n => g (total c) n,
    hg.comp (computable_total.comp Computable.fst) Computable.snd, fun c => ?_⟩
  exact (h (total c)).imp fun N hN n hn => (hN n hn).trans models_total_iff

/-- Truth in `ℕ` is not verifiable, that is, not recursively enumerable. -/
theorem not_verifiable_models : ¬ Verifiable fun σ : ArithmeticSentence => ℕ↓[ℒₒᵣ] ⊧ σ :=
  fun h => not_limitDecidable_models h.limitDecidable

/-- Truth in `ℕ` is not refutable either. -/
theorem not_refutable_models : ¬ Refutable fun σ : ArithmeticSentence => ℕ↓[ℒₒᵣ] ⊧ σ :=
  fun h => not_limitDecidable_models
    (by simpa using
      (Verifiable.limitDecidable (p := fun σ : ArithmeticSentence => ¬ ℕ↓[ℒₒᵣ] ⊧ σ) h).not)

/-! ### Peano arithmetic -/

/-- Some program does not halt, and Peano arithmetic does not prove this. -/
theorem exists_not_halts_not_provable_peano :
    ∃ c : Code, ¬ (eval c 0).Dom ∧ 𝗣𝗔 ⊬ ∼halts c := exists_not_halts_not_provable 𝗣𝗔

/-- For each computable `f` there is a theorem `σ` of Peano arithmetic all of whose proofs have
codes greater than `f σ`. -/
theorem exists_peano_provable_forall_proof_gt {f : ArithmeticSentence → ℕ} (hf : Computable f) :
    ∃ σ : ArithmeticSentence, 𝗣𝗔 ⊢ σ ∧ ∀ n : ℕ, Proof 𝗣𝗔 n (⌜σ⌝ : ℕ) → f σ < n :=
  exists_provable_forall_proof_gt 𝗣𝗔 hf

end ArithmeticBridge

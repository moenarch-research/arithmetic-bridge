/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ArithmeticBridge

/-! The decision procedures against a direct computation, for all small formulas without atoms.

The value of such a formula can be computed in the linear order of the natural numbers, where `n`
sees the smaller numbers. The test compares two answers: whether the sentence is provable, with
whether the formula holds at all `n`; and whether the sentence is true, with whether the formula
holds from some `n` on. The value does not change any more from the depth of the formula on. That
the answers agree in general is a known fact that is not proved here. -/

namespace ArithmeticBridgeTest.Exhaustive

open ArithmeticBridge ModalLogic ProvabilityLogic

/-- The value of a formula without atoms at the number `n`. -/
def value : Formula Empty → ℕ → Bool
  | .falsum, _ => false
  | .imp φ ψ, n => !value φ n || value ψ n
  | .box φ, n => (List.range n).all fun m => value φ m
  | .diamond φ, n => (List.range n).any fun m => value φ m

/-- How deep the modalities are nested. -/
def depth : Formula Empty → ℕ
  | .falsum => 0
  | .imp φ ψ => max (depth φ) (depth ψ)
  | .box φ => depth φ + 1
  | .diamond φ => depth φ + 1

/-- Formulas of at most the given size of construction. -/
def formulas : ℕ → List (Formula Empty)
  | 0 => [.falsum]
  | n + 1 => formulas n ++ (formulas n).flatMap (fun φ => [.box φ, .diamond φ]) ++
      (formulas n).flatMap fun φ => (formulas n).map (.imp φ)

/-- The two procedures agree on theorems of GL. -/
def agreesGL (φ : Formula Empty) : Bool :=
  decide (Proves φ) == (List.range (depth φ + 1)).all (value φ)

/-- The two procedures agree on theorems of S. -/
def agreesS (φ : Formula Empty) : Bool := decide (ProvesS φ) == value φ (depth φ)

#guard (formulas 2).length = 28
#guard (formulas 2).all agreesGL
#guard (formulas 2).all agreesS
#guard (formulas 2).all fun φ => [Formula.box φ, .diamond φ].all fun ψ => agreesGL ψ && agreesS ψ
#guard (formulas 2).all fun φ => (formulas 1).all fun ψ =>
  agreesGL (.imp φ ψ) && agreesS (.imp φ ψ)

end ArithmeticBridgeTest.Exhaustive

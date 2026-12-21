/-
Copyright (c) 2026 Александр. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Александр
-/

import Mathlib.Data.Nat.Basic

/-!
# DoublingRules

Формализация алгебр удвоения структур различными методами.

Основные определения.
-/

namespace DoublingRules

class DoublingAlgebra (α : Type) extends Add α, Mul α, Neg α

inductive Number (α : Type) : ℕ → Type where
  | ofBase (a : α) : Number α 0
  | btree {n : ℕ} (a b : Number α n) : Number α (n + 1)

namespace CharacteristicsRules

inductive Branch where
  | left
  | right

inductive Placement where
  | left
  | right

inductive Swap where
  | normal
  | swapped

inductive Sign where
  | positive
  | negative

inductive Conj where
  | normal
  | doConj

end CharacteristicsRules

structure Rule where
  leftHandBranch : CharacteristicsRules.Branch
  rightHandBranch : CharacteristicsRules.Branch

  swap : CharacteristicsRules.Swap

  sign : CharacteristicsRules.Sign

  leftHandConj : CharacteristicsRules.Conj
  rightHandConj : CharacteristicsRules.Conj

  wherePut : CharacteristicsRules.Placement

structure Rules where
  rulesList : List Rule
  A : Type
  [algebra : DoublingAlgebra A]
  conj {n : ℕ} : Number A n -> Number A n

end DoublingRules


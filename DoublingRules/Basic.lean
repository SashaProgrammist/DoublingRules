/-
Copyright (c) 2026 Александр. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Александр
-/

import Mathlib.Basic.Real.Basic

/-!
# DoublingRules

Формализация алгебр удвоения структур различными методами.

Основные определения.
-/

namespace DoublingRules

class DoublingAlgebra (α : Type) extends Add α, Mul α, Neg α

inductive Number (α : Type) [DoublingAlgebra α] : ℕ → Type where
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
  left_hand_branch : CharacteristicsRules.Branch
  right_hand_branch : CharacteristicsRules.Branch

  isDoSwap : CharacteristicsRules.Swap

  isDoNeg : CharacteristicsRules.Sign

  left_hand_conj : CharacteristicsRules.Conj
  right_hand_conj : CharacteristicsRules.Conj

  where_put : CharacteristicsRules.Placement

def Rules := List Rule

end DoublingRules


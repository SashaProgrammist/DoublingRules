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

class DoublingAlgebra (α : Type u)
  extends Add α, Mul α, Neg α, Zero α

inductive Number (α : Type u) : ℕ → Type u where
  | ofBase (a : α) : Number α 0
  | btree {n : ℕ} (left right : Number α n) : Number α (n + 1)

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

inductive Conjugation where
  | normal
  | conjugated

end CharacteristicsRules

structure Rule where
  leftHandBranch : CharacteristicsRules.Branch
  rightHandBranch : CharacteristicsRules.Branch

  swap : CharacteristicsRules.Swap

  sign : CharacteristicsRules.Sign

  leftHandConjugation : CharacteristicsRules.Conjugation
  rightHandConjugation : CharacteristicsRules.Conjugation

  placement : CharacteristicsRules.Placement

structure Rules where
  rulesList : List Rule
  α : Type u
  algebra : DoublingAlgebra α
  conj {n : ℕ} : Number α n → Number α n

structure BaseComm (r : Rules) : Prop where
  add_comm : ∀ a b : r.α,
    r.algebra.add a b = r.algebra.add b a

structure BaseZero (r : Rules) : Prop where
  add_zero : ∀ a : r.α,
    r.algebra.add a r.algebra.zero = a
  zero_add : ∀ a : r.α,
    r.algebra.add r.algebra.zero a = a

  add_neg_cancel : ∀ a : r.α,
    r.algebra.add a (r.algebra.neg a) = r.algebra.zero
  neg_add_cancel : ∀ a : r.α,
    r.algebra.add (r.algebra.neg a) a = r.algebra.zero

structure BaseAssoc (r : Rules) : Prop where
  add_assoc : ∀ a b c : r.α,
    r.algebra.add (r.algebra.add a b) c =
    r.algebra.add a (r.algebra.add b c)

structure BaseAdd (r : Rules) : Prop where
  comm : BaseComm r
  zero : BaseZero r
  assoc : BaseAssoc r

end DoublingRules


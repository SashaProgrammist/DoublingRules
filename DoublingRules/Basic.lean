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

class DoublingAlgebraAdd (α : Type u)
  extends Add α, Neg α, Zero α

class DoublingAlgebra (a : Type u)
  extends DoublingAlgebraAdd a, Mul a

inductive Number (Base : Type u) : ℕ → Type u where
  | ofBase (a : Base) : Number Base 0
  | btree {n : ℕ} (left right : Number Base n) : Number Base (n + 1)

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
  Base : Type u
  algebra : DoublingAlgebra Base
  conj {n : ℕ} : Number Base n → Number Base n

structure BaseComm {Base : Type u} (alg : DoublingAlgebraAdd Base) : Prop where
  add_comm : ∀ a b : Base,
    alg.add a b = alg.add b a

structure BaseZero {Base : Type u} (alg : DoublingAlgebraAdd Base) : Prop where
  add_zero : ∀ a : Base,
    alg.add a alg.zero = a
  zero_add : ∀ a : Base,
    alg.add alg.zero a = a

structure BaseNeg {Base : Type u} (alg : DoublingAlgebraAdd Base) : Prop where
  add_neg_cancel : ∀ a : Base,
    alg.add a (alg.neg a) = alg.zero
  neg_add_cancel : ∀ a : Base,
    alg.add (alg.neg a) a = alg.zero

structure BaseAssoc {Base : Type u} (alg : DoublingAlgebraAdd Base) : Prop where
  add_assoc : ∀ a b c : Base,
    alg.add (alg.add a b) c =
    alg.add a (alg.add b c)

structure BaseAdditive {Base : Type u} (alg : DoublingAlgebraAdd Base) : Prop where
  comm  : BaseComm  alg
  zero  : BaseZero  alg
  neg   : BaseNeg   alg
  assoc : BaseAssoc alg

end DoublingRules


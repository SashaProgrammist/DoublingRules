/-
Copyright (c) 2026 Александр. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Александр
-/

import DoublingRules.Operations.Add.Basic

/-!
# DoublingRules Mul

базовые операции, связанные со умножением.
-/

namespace DoublingRules.Mul

def getHandBranch (branch : CharacteristicsRules.Branch) {Base : Type u} {n : ℕ}
    (left right : Number Base n) : Number Base n :=
  match branch with
  | .left => left
  | .right => right

def appHandConj (conjugation : CharacteristicsRules.Conjugation)
    {Base : Type u} {n : ℕ}
    (conj : {m : ℕ} → Number Base m → Number Base m)
    (α : Number Base n) : Number Base n :=
  match conjugation with
  | .normal => α
  | .conjugated => conj α

def swapHand (swap : CharacteristicsRules.Swap)
    {number : Type u} (hands : number × number) : number × number :=
  match swap with
  | .normal => hands
  | .swapped => hands.swap

def signResult (sign : CharacteristicsRules.Sign)
    {Base : Type u} {n : ℕ}
    (alg : DoublingAlgebraAdd Base)
    (α : Number Base n) : Number Base n :=
  match sign with
  | .positive => α
  | .negative => Add.neg alg α

def placementResult (placement : CharacteristicsRules.Placement)
    {Base : Type u} {n : ℕ}
    (alg : DoublingAlgebraAdd Base)
    (α : Number Base n) : Number Base (n + 1) :=
  match placement with
  | .left => Number.btree α (Add.zero alg n)
  | .right => Number.btree (Add.zero alg n) α

private def evalMulRules (rules : Rules) (rule_list : List Rule)
    {n : ℕ} (α β : Number rules.Base n) : Number rules.Base n :=
  match α, β with
  | .ofBase a, .ofBase b => .ofBase (rules.algebra.mul a b)
  | .btree lα rα, .btree lβ rβ =>
    match rule_list with
    | [] => Add.zero rules.algebra.toDoublingAlgebraAdd _
    | rule :: rule_list' =>
      let α' := getHandBranch rule.leftHandBranch lα rα
      let β' := getHandBranch rule.rightHandBranch lβ rβ
      let conjα := appHandConj rule.leftHandConjugation rules.conj α'
      let conjβ := appHandConj rule.rightHandConjugation rules.conj β'
      let hands := swapHand rule.swap (conjα, conjβ)
      let result := evalMulRules rules rules.rulesList hands.fst hands.snd
      let sig_result := signResult rule.sign rules.algebra.toDoublingAlgebraAdd result
      let lift_result := 
        placementResult rule.placement rules.algebra.toDoublingAlgebraAdd sig_result
      Add.add rules.algebra.toDoublingAlgebraAdd 
        lift_result (evalMulRules rules rule_list'
          (Number.btree lα rα) (Number.btree lβ rβ))
  termination_by (n, rule_list)

def mul (rules : Rules) {n : ℕ} (α β : Number rules.Base n) : Number rules.Base n :=
  evalMulRules rules rules.rulesList α β

end DoublingRules.Mul


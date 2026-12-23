import DoublingRules.Basic

/-!
# DoublingRules Add

базовые операции, связанные со сложением.
-/

namespace DoublingRules.Add

def add (rules : Rules) {n : ℕ}
    (α β : Number rules.α n) : Number rules.α n :=
  match α, β with
  | Number.ofBase a, Number.ofBase b =>
      Number.ofBase (rules.algebra.add a b)
  | Number.btree lα rα, Number.btree lβ rβ =>
      Number.btree (add rules lα lβ) (add rules rα rβ)

def neg (rules : Rules) {n : ℕ}
    (α : Number rules.α n) : Number rules.α n :=
  match α with
  | Number.ofBase a =>
    Number.ofBase (rules.algebra.neg a)
  | Number.btree lα rα =>
    Number.btree (neg rules lα) (neg rules rα)

def zero (rules : Rules) (n : ℕ) : Number rules.α n :=
  match n with
  | .zero => Number.ofBase rules.algebra.zero
  | .succ n' => Number.btree (zero rules n') (zero rules n')

end DoublingRules.Add



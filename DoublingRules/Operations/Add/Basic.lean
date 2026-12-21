import DoublingRules.Basic

/-!
# DublingRules Add

базовая реализация сложения
-/

namespace DoublingRulesAdd

open DoublingRules

def add (rules : Rules) {n : ℕ}
    (α β : Number rules.A n) : Number rules.A n :=
  letI : DoublingAlgebra rules.A := rules.algebra
  match α, β with
  | Number.ofBase a, Number.ofBase b =>
      Number.ofBase (a + b)
  | Number.btree lα rα, Number.btree lβ rβ =>
      Number.btree (add rules lα lβ) (add rules rα rβ)

def neg (rules : Rules) {n : ℕ}
    (α : Number rules.A n) : Number rules.A n :=
  letI : DoublingAlgebra rules.A := rules.algebra
  match α with
  | Number.ofBase a =>
    Number.ofBase (-a)
  | Number.btree lα rα =>
    Number.btree (neg rules lα) (neg rules rα)

end DoublingRulesAdd



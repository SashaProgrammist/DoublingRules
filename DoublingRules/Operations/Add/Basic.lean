/-
Copyright (c) 2026 Александр. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Александр
-/

import DoublingRules.Basic

/-!
# DoublingRules Add

базовые операции, связанные со сложением.
-/

namespace DoublingRules.Add

def add {Base : Type u} (alg : DoublingAlgebraAdd Base) {n : ℕ}
    (α β : Number Base n) : Number Base n :=
  match α, β with
  | Number.ofBase a, Number.ofBase b =>
      Number.ofBase (alg.add a b)
  | Number.btree lα rα, Number.btree lβ rβ =>
      Number.btree (add alg lα lβ) (add alg rα rβ)

def neg {Base : Type u} (alg : DoublingAlgebraAdd Base) {n : ℕ}
    (α : Number Base n) : Number Base n :=
  match α with
  | Number.ofBase a =>
    Number.ofBase (alg.neg a)
  | Number.btree lα rα =>
    Number.btree (neg alg lα) (neg alg rα)

def zero {Base : Type u} (alg : DoublingAlgebraAdd Base) (n : ℕ)
    : Number Base n :=
  match n with
  | .zero => Number.ofBase alg.zero
  | .succ n' => Number.btree (zero alg n') (zero alg n')

end DoublingRules.Add



/-
Copyright (c) 2026 Александр. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Александр
-/

import DoublingRules.Operations.Add.Basic

import Mathlib.Tactic.NthRewrite

/-!
# DoublingRules Add lemmas

леммы о сложении.
-/

namespace DoublingRules.Add.Lemmas

theorem add_comm {Base : Type u} (alg : DoublingAlgebraAdd Base)
    (Hcomm : BaseComm alg) (n : ℕ) (α β : Number Base n)
    : add alg α β = add alg β α := by
  induction n with
  | zero =>
    cases α with | ofBase a
    cases β with | ofBase b
    simp only [add, Hcomm.add_comm a b]
  | succ n' IHn' =>
    cases α with | btree lα rα
    cases β with | btree lβ rβ
    simp only [add, IHn' lα lβ, IHn' rα rβ]

theorem add_zero {Base : Type u} (alg : DoublingAlgebraAdd Base)
    (Hzero : BaseZero alg) (n : ℕ) (α : Number Base n)
    : add alg α (zero alg n) = α := by
  induction n with
  | zero =>
    cases α with | ofBase a
    simp only [add, zero, Hzero.add_zero]
  | succ n' IHn' =>
    cases α with | btree lα rα
    simp only [add, zero, IHn']

theorem zero_add {Base : Type u} (alg : DoublingAlgebraAdd Base)
    (Hzero : BaseZero alg) (n : ℕ) (α : Number Base n)
    : add alg (zero alg n) α = α := by
  induction n with
  | zero =>
    cases α with | ofBase a
    simp only [add, zero, Hzero.zero_add]
  | succ n' IHn' =>
    cases α with | btree lα rα
    simp only [add, zero, IHn']

theorem add_neg_cancel {Base : Type u} (alg : DoublingAlgebraAdd Base)
    (Hneg : BaseNeg alg) (n : ℕ) (α : Number Base n)
    : add alg α (neg alg α) = zero alg n := by
  induction n with
  | zero =>
    cases α with | ofBase a
    simp only [add, zero, neg, Hneg.add_neg_cancel]
  | succ n' IHn' =>
    cases α with | btree lα rα
    simp only [add, zero, neg, IHn']

theorem neg_add_cancel {Base : Type u} (alg : DoublingAlgebraAdd Base)
    (Hneg : BaseNeg alg) (n : ℕ) (α : Number Base n)
    : add alg (neg alg α) α = zero alg n := by
  induction n with
  | zero =>
    cases α with | ofBase a
    simp only [add, zero, neg, Hneg.neg_add_cancel]
  | succ n' IHn' =>
    cases α with | btree lα rα
    simp only [add, zero, neg, IHn']

theorem add_assoc {Base : Type u} (alg : DoublingAlgebraAdd Base)
    (Hassoc : BaseAssoc alg)
    (n : ℕ) (α β γ : Number Base n)
    : add alg (add alg α β) γ = add alg α (add alg β γ) := by
  induction n with
  | zero =>
    cases α with | ofBase a
    cases β with | ofBase b
    cases γ with | ofBase y
    simp only [add, Hassoc.add_assoc]
  | succ n' IHn' =>
    cases α with | btree lα rα
    cases β with | btree lβ rβ
    cases γ with | btree lγ rγ
    simp only [add, IHn']

theorem base_neg_neg {Base : Type u} (alg : DoublingAlgebraAdd Base)
    (Hzero : BaseZero alg) (Hneg : BaseNeg alg) (Hassoc : BaseAssoc alg)
    : ∀ (a : Base), alg.neg (alg.neg a) = a := by
  intro a
  nth_rw 2 [← Hzero.add_zero a]
  rw [← Hzero.add_zero (alg.neg (alg.neg a)), ← Hneg.add_neg_cancel (alg.neg a),
      ← Hassoc.add_assoc, ← Hassoc.add_assoc,
      Hneg.add_neg_cancel, Hneg.neg_add_cancel]

theorem neg_neg {Base : Type u} (alg : DoublingAlgebraAdd Base)
    (Hzero : BaseZero alg) (Hneg : BaseNeg alg) (Hassoc : BaseAssoc alg)
    (n : ℕ) (α : Number Base n)
    : neg alg (neg alg α) = α := by
  induction n with
  | zero =>
    cases α with | ofBase a
    simp only [neg, base_neg_neg alg Hzero Hneg Hassoc a]
  | succ n' IHn' =>
    cases α with | btree lα rα
    simp only [neg, IHn']

end DoublingRules.Add.Lemmas


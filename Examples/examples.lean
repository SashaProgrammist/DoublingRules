/-
Copyright (c) 2026 Александр. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Александр
-/

import DoublingRules

/-!
# DoublingRules Examples

примеры правил.
-/

namespace DoublingRules.Examples

example : rule_ll>+nn_l =
  Rule.mk .left .left .normal .positive .normal .normal .left := rfl

example : rule_lr<-yn_r =
    Rule.mk .left .right .swapped .negative .conjugated .normal .right := rfl

example : rule_lr < - yn_r = rule_lr<-yn_r := rfl

example (rule_ll x : Int) : (rule_ll < -x) = LT.lt rule_ll (-x) := rfl

namespace Cayley_Dickson

/-- (a, b) · (c, d) = (a · c − conj(d) · b, d · a + b · conj(c)). -/
def rulesList : List Rule :=
  [rule_ll>+nn_l, rule_rr<-ny_l, rule_lr<+nn_r, rule_rl>+ny_r]

end Cayley_Dickson

end DoublingRules.Examples


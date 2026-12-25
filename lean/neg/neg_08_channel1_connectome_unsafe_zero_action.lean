/-
  neg_08_channel1_connectome_unsafe_zero_action — Negative Control (MUST FAIL with rc=1).
  Invokes `channel1FilterU` on an active Channel-1 Connectome Evergreen barrier state
  (`h_now = 20`, `alpha = 1/5`, `h_next_nom = 10` => `b_cbf = 6 > 0`) and falsely asserts
  the zero intervention `u = 0` is returned.
-/
import CbfFilterCert

open ConstellationCore
open CbfFilterCert.Spec

private def negActiveEvergreen : Channel1EvergreenState where
  hNow := RatQ.ofInt 20
  alpha := ⟨1, 5, Nat.zero_lt_succ 4⟩
  hNextNom := RatQ.ofInt 10
  uMin := RatQ.ofInt (-5)
  uMax := RatQ.ofInt 15
  hNow_nonneg := by decide
  alpha_pos := by decide
  alpha_le_one := by decide
  box_valid := by decide
  uMin_nonpos := by decide
  uMax_nonneg := by decide
  feasible_M := by decide

theorem neg_08_false_zero_intervention :
    RatQ.eqv (channel1FilterU negActiveEvergreen) RatQ.zero := by
  decide

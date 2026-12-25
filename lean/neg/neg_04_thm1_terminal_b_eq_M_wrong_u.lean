/-
  neg_04_thm1_terminal_b_eq_M_wrong_u — Negative Control (MUST FAIL with rc=1).
  Invokes `algo1BreakpointSweep` at the exact terminal boundary `b = M = 2` and falsely
  claims coordinate 0 equals `0` instead of the forced aligned bound `u_bar_0 = 1`.
-/
import CbfFilterCert

open ConstellationCore
open CbfFilterCert.Core
open CbfFilterCert.Spec

private def negTerminalProb : CbfProblem 2 where
  a := fun _ => RatQ.one
  b := RatQ.ofInt 2
  uMin := fun _ => RatQ.zero
  uMax := fun _ => RatQ.one
  uNom := fun _ => RatQ.zero
  w := fun _ => RatQ.one
  box_valid := fun _ => by decide
  w_pos := fun _ => by decide

theorem neg_04_false_terminal_coord :
    RatQ.eqv ((algo1BreakpointSweep negTerminalProb).u ⟨0, Nat.zero_lt_succ 1⟩) RatQ.zero := by
  decide

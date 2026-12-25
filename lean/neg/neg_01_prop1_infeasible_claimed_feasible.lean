/-
  neg_01_prop1_infeasible_claimed_feasible — Negative Control (MUST FAIL with rc=1).
  Invokes `algo1BreakpointSweep` on an infeasible 2D CBF-QP (`M = 2 < b = 5`) and
  falsely asserts `feasible = true`.
-/
import CbfFilterCert

open ConstellationCore
open CbfFilterCert.Core
open CbfFilterCert.Spec

private def negInfeasibleProb : CbfProblem 2 where
  a := fun _ => RatQ.one
  b := RatQ.ofInt 5
  uMin := fun _ => RatQ.zero
  uMax := fun _ => RatQ.one
  uNom := fun _ => RatQ.zero
  w := fun _ => RatQ.one
  box_valid := fun _ => by decide
  w_pos := fun _ => by decide

theorem neg_01_false_feasible : (algo1BreakpointSweep negInfeasibleProb).feasible = true := by
  decide

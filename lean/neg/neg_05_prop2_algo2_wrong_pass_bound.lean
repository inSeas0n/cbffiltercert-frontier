/-
  neg_05_prop2_algo2_wrong_pass_bound — Negative Control (MUST FAIL with rc=1).
  Invokes `algo2SaturationRedistribution` on a 2-pass cascading saturation instance
  (`a = (3, 1)`, `b = 7/2`, `U = [0, 1]^2`, `u_nom = (0, 0)`, `w = (1, 1)`) where pass 1
  saturates coord 0 at `1` and pass 2 redistributes the remaining deficit `1/2` to coord 1;
  falsely asserts `passes = 1`.
-/
import CbfFilterCert

open ConstellationCore
open CbfFilterCert.Core
open CbfFilterCert.Spec

private def negTwoPassProb : CbfProblem 2 where
  a := fun i => match i.val with | 0 => RatQ.ofInt 3 | _ => RatQ.one
  b := ⟨7, 2, Nat.zero_lt_succ 1⟩
  uMin := fun _ => RatQ.zero
  uMax := fun _ => RatQ.one
  uNom := fun _ => RatQ.zero
  w := fun _ => RatQ.one
  box_valid := fun _ => by decide
  w_pos := fun _ => by decide

theorem neg_05_false_single_pass :
    (algo2SaturationRedistribution negTwoPassProb).passes = 1 := by
  decide

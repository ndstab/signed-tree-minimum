#!/usr/bin/env bash
set -euo pipefail
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Data.Fintype.BigOperators \
  Mathlib.Data.Nat.Sqrt Mathlib.Data.Real.Sqrt Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.IntervalCases Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Positivity Mathlib.Tactic.Ring

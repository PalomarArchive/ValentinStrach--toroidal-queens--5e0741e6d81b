/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Queens on a toroidal chessboard: definitions

Rows, columns and both families of diagonals are read modulo `n`.
-/

@[expose] public section

namespace ToroidalQueens

/-- Square `q` attacks square `s` on the `n × n` torus: same row, column or diagonal (every square attacks itself). -/
def Attacks (n : ℕ) (q s : ZMod n × ZMod n) : Prop :=
  q.1 = s.1 ∨ q.2 = s.2 ∨ q.1 - q.2 = s.1 - s.2 ∨ q.1 + q.2 = s.1 + s.2

/-- The set `D` of queens dominates the `n × n` torus: every square is occupied or attacked. -/
def IsDominating (n : ℕ) (D : Finset (ZMod n × ZMod n)) : Prop :=
  ∀ s : ZMod n × ZMod n, ∃ q ∈ D, Attacks n q s

/-- The least number of queens that dominate the `n × n` torus (OEIS A279402). -/
noncomputable def gamma (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset (ZMod n × ZMod n), D.card = k ∧ IsDominating n D}

end ToroidalQueens

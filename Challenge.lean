/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Queens on a toroidal chessboard of prime side

Opposite edges of an `n × n` chessboard are glued: rows, columns and both families of diagonals are read
modulo `n`. `gamma n` is the least number of queens such that every square is occupied or attacked
(OEIS A279402).

* `lower_bound`: if `p` is prime and `p ≡ 1 (mod 4)`, at least `(p + 1) / 2` queens are needed;
* `gamma_29`, `gamma_41`: 15 and 21 queens are the exact minima for `n = 29` and `n = 41`.

The value `gamma 23 = 12` was proved in Lean by drdedge (Left to Solve, 2026); it is neither used nor proved here.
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

/-- **Lower bound.** If `p` is prime and `p ≡ 1 (mod 4)`, at least `(p + 1) / 2` queens are needed. -/
theorem lower_bound {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (D : Finset (ZMod p × ZMod p))
    (hD : IsDominating p D) : (p + 1) / 2 ≤ D.card := by sorry

/-- The 29 × 29 torus needs exactly 15 queens. -/
theorem gamma_29 : gamma 29 = 15 := by sorry

/-- The 41 × 41 torus needs exactly 21 queens. -/
theorem gamma_41 : gamma 41 = 21 := by sorry

end ToroidalQueens

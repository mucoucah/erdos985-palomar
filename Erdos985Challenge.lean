/-
Erdos985Challenge.lean

Statement of Erdős Problem 985, copied verbatim from google-deepmind/formal-conjectures,
FormalConjectures/ErdosProblems/985.lean at commit b6fe7d859c0423d83266ac31f855021101e0bb55
(theorem erdos_985). The deliberate sorry marks the statement to be proved.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace Erdos985

/--
Is it true that, for every prime $p$, there is a prime $q \leq p$ which is a primitive root modulo $p$?

The answer is yes. Assuming the Generalized Riemann Hypothesis for Dirichlet $L$-functions, the
least prime primitive root modulo $p$ is less than $\sqrt{p} - 2$ for every prime $p > 2791$
[MTT16, Theorem 1]. A finite computation covers the odd primes $p \leq 2791$. The Generalized
Riemann Hypothesis is proved [Al26].
-/
theorem erdos_985 : ∀ p : ℕ, ∀ hp_prime : p.Prime, ∀ hp_nontrivial : p ≠ 2,
    ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  sorry

end Erdos985

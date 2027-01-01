/-
Erdos985Solution.lean

Proof of the Challenge statement Erdos985.erdos_985 (Erdős Problem 985: for every odd prime p
there is a prime q < p that is a primitive root modulo p), imported from the library Erdos985.

Credits:
- Proof: K. McGown, E. Treviño, T. Trudgian (2016), Resolving Grosswald's conjecture on GRH.
- Explicit bounds: E. Bach (1997), Comments on search procedures for primitive roots.
- RH and Dirichlet GRH: openai/math (commits 0a7d702 and a2bbc6f, family 389, not peer reviewed),
  ported to Lean v4.36.0 via markprizmic1-source/artin-lean (PALOMAR-2026-12-15-000073).
- Statement: google-deepmind/formal-conjectures @ b6fe7d859c0423d83266ac31f855021101e0bb55.
- Lean assembly: mucoucah, with AI assistance.
-/

module

public import Erdos985

@[expose] public section

namespace Erdos985

/-- **Erdős Problem 985**: for every odd prime $p$ there is a prime $q < p$ that is a
primitive root modulo $p$. -/
theorem erdos_985 : ∀ p : ℕ, ∀ hp_prime : p.Prime, ∀ hp_nontrivial : p ≠ 2,
    ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 :=
  erdos_985_proved

end Erdos985

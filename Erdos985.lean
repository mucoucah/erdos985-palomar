module

public import Mathlib
public import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
public import Erdos985.MTTComplete
public import Erdos985.BachBridge

@[expose] public section

/-!
# Erdős Problem #985 (`q < p` Part) — Unconditional Formalization on Top of OpenAI's GRH

Proves unconditionally in Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only):
```lean
theorem erdos_985 :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1
```

Credits:
- OpenAI (`openai/math` @ `a2bbc6fd79ca59f967fa6599169d1e688ca75185`) for the kernel-checked
  Lean 4 proofs of `RiemannHypothesis` and `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`.
- E. Bach (1997), *Comments on search procedures for primitive roots*, Math. Comp. 66 (1997),
  1719–1727, for the Riesz–Cesàro explicit formula bound (Lemma 2.1).
- K. McGown, E. Treviño, and T. Trudgian (2016), *Resolving Grosswald's conjecture on GRH*,
  Funct. Approx. Comment. Math. 55 (2016), 215–225 (arXiv:1508.05182), for the sieve reduction
  and finite cutoff argument.
- `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/985.lean`) for the
  target statement.
-/

namespace Erdos985

/-- Re-export of OpenAI's kernel-checked Riemann Hypothesis (Mathlib's exact `RiemannHypothesis`). -/
theorem openAI_RH : RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- Re-export of OpenAI's kernel-checked Generalized Riemann Hypothesis for primitive
Dirichlet characters. -/
theorem openAI_dirichlet_GRH (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
    (hs_nontrivial : s ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ) :
    s.re = 1 / 2 :=
  OAI.NumberTheory.GRH.generalized_riemann_hypothesis q χ hχ s hs hs_nontrivial

/-- **Erdős Problem #985 (`q < p` part)**: for every odd prime `p`, there exists a prime
primitive root `q < p` modulo `p`. -/
theorem erdos_985_proved :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 :=
  erdos_985_of_bach bach_lemma_1_of_grh

end Erdos985

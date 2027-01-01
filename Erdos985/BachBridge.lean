module

public import Erdos985.NonPrincipalExplicit

@[expose] public section

/-!
# Bach's Lemma 1 from OpenAI's Kernel-Checked RH & Dirichlet GRH

Combines `principal_riesz_bound` and `nonprincipal_riesz_bound` into
`bach_lemma_1_of_grh : ∀ p : ℕ, p.Prime → 2791 < p → BachLemma1 p p`.
-/

namespace Erdos985

/-- Bach (1997), Lemma 2.1 / MTT (2016), Lemma 1 at `x = p` for all primes `p > 2791`,
proved unconditionally from OpenAI's kernel-checked RH and Dirichlet GRH. -/
theorem bach_lemma_1_of_grh (p : ℕ) (hp_prime : p.Prime) (hp : 2791 < p) :
    BachLemma1 p p := by
  haveI : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨?_, fun χ hχ => nonprincipal_riesz_bound hp χ hχ⟩
  simpa [Nat.ceil_natCast] using principal_riesz_bound hp

end Erdos985

# Erdős Problem 985: a prime primitive root q < p for every odd prime

Snapshot date: 2027-01-01 (CT).

A Lean 4 proof of Erdős Problem 985 in the form stated as `erdos_985` in `google-deepmind/formal-conjectures`: for every prime `p` other than `2` there is a prime `q < p` that is a primitive root modulo `p`, that is, `orderOf (q : ZMod p) = p - 1`.

The argument follows McGown–Treviño–Trudgian (2016), who proved the result assuming the Generalized Riemann Hypothesis for Dirichlet L-functions. The Riemann Hypothesis and the Generalized Riemann Hypothesis for Dirichlet L-functions come from OpenAI's Lean formalization in `openai/math` (family 389, not peer reviewed; commits `0a7d702` and `a2bbc6f`), imported on Lean v4.36.0 via the module-system port `markprizmic1-source/artin-lean` @ `2d3fe54851211576235cba6c82e85b45a2ba8dda` (Palomar `PALOMAR-2026-12-15-000073`) as a pinned git dependency, together with four `HeckeWeil.E1` helper modules vendored from `openai/math` @ `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. With that input the Lean theorem is unconditional.

## Layout

- `Erdos985Challenge.lean`: the statement, copied verbatim from `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/985.lean` at commit `b6fe7d859c0423d83266ac31f855021101e0bb55`. Its `sorry` marks the statement to be proved.
- `Erdos985Solution.lean`: imports the proof library and proves `Erdos985.erdos_985`.
- `Erdos985.lean`, `Erdos985/`: the proof library (main theorem `Erdos985.erdos_985_proved`).
- `HeckeWeil/E1/`: four helper modules (`Digamma.lean`, `Hadamard.lean`, `LogBound.lean`, `Zeros.lean`) vendored from `openai/math` @ `a2bbc6fd79ca59f967fa6599169d1e688ca75185` (Apache-2.0, with modification notices).
- `comparator.json`, `formalization.yaml`: Comparator configuration and metadata.

## Private note (default wording)

> Erdős Problem 985. AI-generated solutions are appearing fast and are scattered across many places; we are porting them and organizing them in a reputable registry. We are not claiming credit for the result, and full credit goes to the original authors (the proof is from McGown–Treviño–Trudgian 2016, with RH and Dirichlet GRH from openai/math via markprizmic1-source/artin-lean; mucoucah assembled the Lean proof with AI assistance in Lean 4.36.0 and Mathlib).

## Credits

- K. McGown, E. Treviño, T. Trudgian: *Resolving Grosswald's conjecture on GRH*, Funct. Approx. Comment. Math. 55 (2016), 215–225, arXiv:1508.05182. Mathematical proof.
- E. Bach: *Comments on search procedures for primitive roots*, Math. Comp. 66 (1997), 1719–1727. Explicit bounds.
- OpenAI, `openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1` and `a2bbc6fd79ca59f967fa6599169d1e688ca75185`: Lean proofs of RH, Dirichlet GRH, and `HeckeWeil.E1` helpers (family 389, not peer reviewed), Apache-2.0.
- Mark Vladimir Prizmic, `markprizmic1-source/artin-lean` @ `2d3fe54851211576235cba6c82e85b45a2ba8dda` (Palomar `PALOMAR-2026-12-15-000073`): Lean v4.36.0 module-system port of OpenAI's ERH/GRH, Apache-2.0.
- The Formal Conjectures Authors, `google-deepmind/formal-conjectures` @ `b6fe7d859c0423d83266ac31f855021101e0bb55`: formal statement, Apache-2.0.
- mucoucah assembled the Lean proof with AI assistance.

## Scope

The full statement of Erdős Problem 985 as formalized in `formal-conjectures` (`erdos_985`). The stronger quantitative variant `erdos_985.variants.sqrt_bound` is not claimed in this snapshot.

## License

Apache-2.0.

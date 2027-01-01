module

public import Erdos985.CutoffBase
public import Erdos985.OddPrimes

@[expose] public section

namespace Erdos985

/-- Chunked version of checkLeafList to avoid kernel recursion-depth limits on long lists. -/
def checkAllChunks : List (ℕ × List ℕ) → List (List LeafCert) → Bool
  | [], [] => true
  | ps, c :: cs =>
    let k := c.length
    checkLeafList (ps.take k) c && checkAllChunks (ps.drop k) cs
  | _, _ => false

theorem checkAllChunks_sound : ∀ (cs : List (List LeafCert)) (ps : List (ℕ × List ℕ)),
    checkAllChunks ps cs = true →
    ∀ m fs, (m, fs) ∈ ps → ∃ c, checkLeaf m fs c = true := by
  intro cs
  induction cs with
  | nil =>
    intro ps h m fs hmem
    cases ps with
    | nil => simp at hmem
    | cons _ _ => simp [checkAllChunks] at h
  | cons c cs ih =>
    intro ps h m fs hmem
    cases ps with
    | nil =>
      simp only [checkAllChunks, List.take_nil, List.drop_nil] at h
      simp at hmem
    | cons hd tl =>
      simp only [checkAllChunks, Bool.and_eq_true] at h
      have hsplit : (hd :: tl) = (hd :: tl).take c.length ++ (hd :: tl).drop c.length :=
        (List.take_append_drop c.length (hd :: tl)).symm
      rw [hsplit, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · exact checkLeafList_sound _ c h.1 m fs h1
      · exact ih _ h.2 m fs h2

end Erdos985

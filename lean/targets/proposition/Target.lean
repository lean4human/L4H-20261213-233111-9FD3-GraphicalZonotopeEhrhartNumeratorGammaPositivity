import Mathlib

open scoped BigOperators

private noncomputable def graphicalZonotopeLatticeCount {n : ℕ}
    (G : SimpleGraph (Fin n)) (t : ℕ) : ℕ := by
  classical
  let edges := Finset.univ.filter (fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ G.Adj e.1 e.2)
  -- The segment for an edge contributes t - w at its first endpoint and w at its second.
  exact Set.ncard {x : Fin n → ℤ |
    ∃ w : Fin n × Fin n → ℝ,
      (∀ e ∈ edges, 0 ≤ w e ∧ w e ≤ (t : ℝ)) ∧
      ∀ v : Fin n,
        (x v : ℝ) = ∑ e ∈ edges,
          ((if e.1 = v then (t : ℝ) - w e else 0) +
           (if e.2 = v then w e else 0))}

private noncomputable def graphicalZonotopeHStar {n : ℕ}
    (G : SimpleGraph (Fin n)) : Polynomial ℤ :=
  let r := n - Nat.card G.ConnectedComponent
  -- Extract the numerator by multiplying the Ehrhart series by (1 - X)^(r + 1).
  ∑ j ∈ Finset.range (r + 1),
    Polynomial.C
      (∑ i ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ i * (Nat.choose (r + 1) i : ℤ) *
          (graphicalZonotopeLatticeCount G (j - i) : ℤ)) *
      Polynomial.X ^ j

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let h := graphicalZonotopeHStar G
    let s := h.natDegree
    ∃ gamma : ℕ → ℕ,
      h = ∑ i ∈ Finset.range (s / 2 + 1),
        Polynomial.C (gamma i : ℤ) * Polynomial.X ^ i *
          (1 + Polynomial.X) ^ (s - 2 * i)

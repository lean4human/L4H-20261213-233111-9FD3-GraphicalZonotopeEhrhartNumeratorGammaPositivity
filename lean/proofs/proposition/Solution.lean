import Target

open scoped BigOperators

private def triangleAndEdge : SimpleGraph (Fin 5) where
  Adj v w := v ≠ w ∧ (v.val < 3 ↔ w.val < 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def componentLabel (v : Fin 5) : Bool := decide (v.val < 3)

private theorem same_label (v w : Fin 5) (walk : triangleAndEdge.Walk v w) :
    componentLabel v = componentLabel w := by
  induction walk with
  | nil => rfl
  | @cons a b c ha walk ih =>
    have hs : componentLabel a = componentLabel b := by
      simpa [componentLabel] using ha.2
    exact hs.trans ih

private theorem cardinal_components : Nat.card triangleAndEdge.ConnectedComponent = 2 := by
  let label := SimpleGraph.ConnectedComponent.lift componentLabel
    (fun v w walk _ => same_label v w walk)
  have labels (v : Fin 5) : label (triangleAndEdge.connectedComponentMk v) = componentLabel v :=
    rfl
  have injective : Function.Injective label := by
    intro a b
    induction a using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      induction b using SimpleGraph.ConnectedComponent.ind with
      | h w =>
        rw [labels, labels]
        intro equal
        by_cases h : v = w
        · exact congrArg _ h
        · apply SimpleGraph.ConnectedComponent.sound
          refine ⟨SimpleGraph.Walk.cons ?_ SimpleGraph.Walk.nil⟩
          refine ⟨h, ?_⟩
          simpa [componentLabel] using equal
  have surjective : Function.Surjective label := by
    intro b
    cases b
    · exact ⟨triangleAndEdge.connectedComponentMk 3, rfl⟩
    · exact ⟨triangleAndEdge.connectedComponentMk 0, rfl⟩
  simpa using Nat.card_congr (Equiv.ofBijective label ⟨injective, surjective⟩)

private def edges : Finset (Fin 5 × Fin 5) := {(0,1),(0,2),(1,2),(3,4)}

private theorem edges_eq :
    (by classical exact Finset.univ.filter (fun e : Fin 5 × Fin 5 => e.1 < e.2 ∧ triangleAndEdge.Adj e.1 e.2)) = edges := by
  classical
  ext ⟨v,w⟩
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  fin_cases v <;> fin_cases w <;> simp [triangleAndEdge, edges]

private def zonotopePoints (t : ℕ) : Set (Fin 5 → ℤ) :=
  {x | ∃ w : Fin 5 × Fin 5 → ℝ,
    (∀ e ∈ edges, 0 ≤ w e ∧ w e ≤ (t : ℝ)) ∧
    ∀ v : Fin 5, (x v : ℝ) =
      ∑ e ∈ edges, ((if e.1 = v then (t : ℝ) - w e else 0) +
        (if e.2 = v then w e else 0))}

private def trianglePrismPoints (t : ℕ) : Set (Fin 5 → ℤ) := {x |
  (∀ v : Fin 3, 0 ≤ x ⟨v, by omega⟩ ∧ x ⟨v, by omega⟩ ≤ 2 * (t : ℤ)) ∧
  x 0 + x 1 + x 2 = 3 * (t : ℤ) ∧ 0 ≤ x 4 ∧ x 4 ≤ t ∧ x 3 + x 4 = t}

private theorem zonotopePoints_eq (t : ℕ) : zonotopePoints t = trianglePrismPoints t := by
  ext x
  constructor
  · intro hx
    obtain ⟨w, hw, hx⟩ := hx
    have h01 : 0 ≤ w (0,1) ∧ w (0,1) ≤ t := hw _ (by simp [edges])
    have h02 : 0 ≤ w (0,2) ∧ w (0,2) ≤ t := hw _ (by simp [edges])
    have h12 : 0 ≤ w (1,2) ∧ w (1,2) ≤ t := hw _ (by simp [edges])
    have h34 : 0 ≤ w (3,4) ∧ w (3,4) ≤ t := hw _ (by simp [edges])
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have h4 := hx 4
    simp [edges, Finset.sum_insert] at h0 h1 h2 h3 h4
    change (∀ v : Fin 3, _) ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      have b0 : (0 : ℝ) ≤ x 0 ∧ (x 0 : ℝ) ≤ 2 * (t : ℝ) := ⟨by linarith, by linarith⟩
      have b1 : (0 : ℝ) ≤ x 1 ∧ (x 1 : ℝ) ≤ 2 * (t : ℝ) := ⟨by linarith, by linarith⟩
      have b2 : (0 : ℝ) ≤ x 2 ∧ (x 2 : ℝ) ≤ 2 * (t : ℝ) := ⟨by linarith, by linarith⟩
      fin_cases v
      · exact_mod_cast b0
      · exact_mod_cast b1
      · exact_mod_cast b2
    · exact_mod_cast (show (x 0 : ℝ) + x 1 + x 2 = 3 * (t : ℝ) by linarith)
    · exact_mod_cast (show (0 : ℝ) ≤ x 4 by linarith)
    · exact_mod_cast (show (x 4 : ℝ) ≤ t by linarith)
    · exact_mod_cast (show (x 3 : ℝ) + x 4 = t by linarith)
  · intro hx
    obtain ⟨nonneg, sum, fourthLower, fourthUpper, edgeSum⟩ := hx
    have x0 : (0 : ℝ) ≤ x 0 ∧ (x 0 : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast nonneg 0
    have x1 : (0 : ℝ) ≤ x 1 ∧ (x 1 : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast nonneg 1
    have x2 : (0 : ℝ) ≤ x 2 ∧ (x 2 : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast nonneg 2
    have hsum : (x 0 : ℝ) + x 1 + x 2 = 3 * (t : ℝ) := by exact_mod_cast sum
    have hfourthLower : (0 : ℝ) ≤ x 4 := by exact_mod_cast fourthLower
    have hfourthUpper : (x 4 : ℝ) ≤ t := by exact_mod_cast fourthUpper
    have hedgeSum : (x 3 : ℝ) + x 4 = t := by exact_mod_cast edgeSum
    let a : ℝ := max (max 0 ((t : ℝ) - x 0)) ((x 1 : ℝ) - t)
    let b : ℝ := 2 * t - (x 0 : ℝ) - a
    let c : ℝ := t + a - (x 1 : ℝ)
    have a0 : 0 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
    have a1 : (t : ℝ) - x 0 ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
    have a2 : (x 1 : ℝ) - t ≤ a := le_max_right _ _
    have aUpper : a ≤ t := by
      dsimp [a]
      exact max_le (max_le (by positivity) (by linarith)) (by linarith)
    have ab : a ≤ 2 * t - (x 0 : ℝ) := by
      dsimp [a]
      exact max_le (max_le (by linarith) (by linarith)) (by linarith)
    have ac : a ≤ (x 1 : ℝ) := by
      dsimp [a]
      exact max_le (max_le x1.1 (by linarith)) (by linarith)
    let weights (e : Fin 5 × Fin 5) : ℝ :=
      if e = (0,1) then a else if e = (0,2) then b
      else if e = (1,2) then c else (x 4 : ℝ)
    refine ⟨weights, ?_, ?_⟩
    · intro e he
      simp only [edges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · simpa [weights] using And.intro a0 aUpper
      · simp [weights, b]
        constructor <;> linarith
      · simp [weights, c]
        constructor <;> linarith
      · simpa [weights] using And.intro hfourthLower hfourthUpper
    · intro v
      fin_cases v <;> simp [edges, weights, b, c, Finset.sum_insert] <;> linarith

private def prismIndex (t : ℕ) : Finset (Fin (2*t+1) × Fin (2*t+1) × Fin (t+1)) :=
  Finset.univ.filter fun v => t ≤ v.1.val + v.2.1.val ∧ v.1.val + v.2.1.val ≤ 3*t

private def prismDecode (t : ℕ) (v : Fin (2*t+1) × Fin (2*t+1) × Fin (t+1)) :
    Fin 5 → ℤ :=
  ![v.1.val, v.2.1.val, 3*(t : ℤ) - v.1.val - v.2.1.val, (t : ℤ) - v.2.2.val, v.2.2.val]

private theorem count_eq_prismIndex (t : ℕ) :
    (trianglePrismPoints t).ncard = (prismIndex t).card := by
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun v _ => prismDecode t v)
  · intro v hv
    have h := (Finset.mem_filter.mp hv).2
    have a := v.1.isLt
    have b := v.2.1.isLt
    have c := v.2.2.isLt
    change (∀ i : Fin 3, _) ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [prismDecode] <;> omega
    all_goals (simp [prismDecode]; try omega)
  · intro a b _ _ eq
    have h0 := congrFun eq 0
    have h1 := congrFun eq 1
    have h4 := congrFun eq 4
    simp [prismDecode] at h0 h1 h4
    exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h4))
  · intro x hx
    obtain ⟨bounds, sum, e0, e1, he⟩ := hx
    have b0 := bounds 0
    have b1 := bounds 1
    have b2 := bounds 2
    change 0 ≤ x 0 ∧ x 0 ≤ 2 * (t : ℤ) at b0
    change 0 ≤ x 1 ∧ x 1 ≤ 2 * (t : ℤ) at b1
    change 0 ≤ x 2 ∧ x 2 ≤ 2 * (t : ℤ) at b2
    let v : Fin (2*t+1) × Fin (2*t+1) × Fin (t+1) :=
      ⟨⟨(x 0).toNat, by omega⟩, ⟨(x 1).toNat, by omega⟩, ⟨(x 4).toNat, by omega⟩⟩
    refine ⟨v, ?_, ?_⟩
    · change v ∈ prismIndex t
      simp only [prismIndex, Finset.mem_filter, Finset.mem_univ, true_and, v]
      omega
    · funext i
      fin_cases i <;> simp [prismDecode, v] <;> omega

private theorem count_zero : (zonotopePoints 0).ncard = 1 := by
  rw [zonotopePoints_eq, count_eq_prismIndex]
  decide +kernel

private theorem count_one : (zonotopePoints 1).ncard = 14 := by
  rw [zonotopePoints_eq, count_eq_prismIndex]
  decide +kernel

private theorem count_two : (zonotopePoints 2).ncard = 57 := by
  rw [zonotopePoints_eq, count_eq_prismIndex]
  decide +kernel

private theorem count_three : (zonotopePoints 3).ncard = 148 := by
  rw [zonotopePoints_eq, count_eq_prismIndex]
  decide +kernel

private noncomputable def prismNumerator : Polynomial ℤ :=
  ∑ j ∈ Finset.range (3 + 1),
    Polynomial.C
      (∑ i ∈ Finset.range (j + 1),
        (-1 : ℤ)^i * (Nat.choose (3 + 1) i : ℤ) * ((zonotopePoints (j-i)).ncard : ℤ)) *
      Polynomial.X^j

private theorem prismNumerator_eq :
    prismNumerator = Polynomial.C 7 * Polynomial.X^2 + Polynomial.C 10 * Polynomial.X + 1 := by
  unfold prismNumerator
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [count_zero, count_one, count_two, count_three, Nat.choose]
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have h := claim 5 triangleAndEdge
  let ncard := fun t : ℕ => (zonotopePoints t).ncard
  let r := 5 - Nat.card triangleAndEdge.ConnectedComponent
  let originalCount := fun t : ℕ =>
    (by classical
      let edgeSet := Finset.univ.filter (fun e : Fin 5 × Fin 5 =>
        e.1 < e.2 ∧ triangleAndEdge.Adj e.1 e.2)
      exact Set.ncard {x : Fin 5 → ℤ |
        ∃ w : Fin 5 × Fin 5 → ℝ,
          (∀ e ∈ edgeSet, 0 ≤ w e ∧ w e ≤ (t : ℝ)) ∧
          ∀ v : Fin 5, (x v : ℝ) = ∑ e ∈ edgeSet,
            ((if e.1 = v then (t : ℝ) - w e else 0) + (if e.2 = v then w e else 0))})
  let originalNumerator : Polynomial ℤ :=
    ∑ j ∈ Finset.range (r + 1),
      Polynomial.C
        (∑ i ∈ Finset.range (j + 1),
          (-1 : ℤ)^i * (Nat.choose (r + 1) i : ℤ) * (originalCount (j-i) : ℤ)) *
        Polynomial.X^j
  change ∃ gamma : ℕ → ℕ, originalNumerator =
    ∑ i ∈ Finset.range (originalNumerator.natDegree / 2 + 1),
      Polynomial.C (gamma i : ℤ) * Polynomial.X ^ i *
        (1 + Polynomial.X) ^ (originalNumerator.natDegree - 2*i) at h
  have count_eq : originalCount = ncard := by
    funext t
    dsimp [originalCount, ncard, zonotopePoints]
    rw [edges_eq]
  have hnum : originalNumerator = prismNumerator := by
    dsimp [originalNumerator, r, prismNumerator]
    rw [cardinal_components, count_eq]
  rw [hnum, prismNumerator_eq] at h
  let q : Polynomial ℤ := Polynomial.C 7 * Polynomial.X^2 + Polynomial.C 10 * Polynomial.X + 1
  change ∃ gamma : ℕ → ℕ, q =
    ∑ i ∈ Finset.range (q.natDegree / 2 + 1),
      Polynomial.C (gamma i : ℤ) * Polynomial.X ^ i *
        (1 + Polynomial.X) ^ (q.natDegree - 2*i) at h
  have hd : q.natDegree = 2 := by
    dsimp [q]
    rw [← Polynomial.C_1]
    exact Polynomial.natDegree_quadratic (by decide)
  obtain ⟨gamma, hg⟩ := h
  rw [hd] at hg
  norm_num [Finset.sum_range_succ] at hg
  have h0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hg
  have h2 := congrArg (fun p : Polynomial ℤ => p.coeff 2) hg
  norm_num [q, pow_two, mul_add, add_mul, Polynomial.coeff_add,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_X, Polynomial.coeff_one] at h0 h2
  omega

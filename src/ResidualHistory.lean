import InducedOrderBridge

namespace Thomassen

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

omit [Fintype α] [LinearOrder α] in

/-- If at most `d` elements are removed in each of `j` previous rounds from a fixed
base set, then adjoining a distinguished element outside the base leaves at least
`t * (r - d) + 1` elements, provided the base initially has at least `t*r` elements. -/
theorem card_insert_sdiff_biUnion_ge
    (base : Finset α) (v : α) (j t r d : ℕ)
    (selected : Fin j → Finset α)
    (hv : v ∉ base)
    (hbase : t * r ≤ base.card)
    (hd : d ≤ r) (hj : j ≤ t)
    (hsmall : ∀ i, (selected i).card ≤ d)
    (hsub : ∀ i, selected i ⊆ base) :
    t * (r - d) + 1 ≤
      (insert v (base \ (Finset.univ.biUnion selected))).card := by
  classical
  let removed : Finset α := Finset.univ.biUnion selected
  have hremovedSub : removed ⊆ base := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hix⟩
    exact hsub i hix
  have hremovedCard : removed.card ≤ j * d := by
    calc
      removed.card ≤
          ∑ i ∈ (Finset.univ : Finset (Fin j)), (selected i).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin j)), d := by
        apply Finset.sum_le_sum
        intro i hi
        exact hsmall i
      _ = j * d := by simp
  have hdis : Disjoint (base \ removed) (base ∩ removed) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have hunion : (base \ removed) ∪ (base ∩ removed) = base := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro (⟨hx, hnot⟩ | ⟨hx, _⟩)
      · exact hx
      · exact hx
    · intro hx
      by_cases hxr : x ∈ removed
      · exact Or.inr ⟨hx, hxr⟩
      · exact Or.inl ⟨hx, hxr⟩
  have hinterEq : base ∩ removed = removed := by
    ext x
    simp [hremovedSub]
  have hcardEq : (base \ removed).card + removed.card = base.card := by
    calc
      (base \ removed).card + removed.card =
          (base \ removed).card + (base ∩ removed).card := by rw [hinterEq]
      _ = ((base \ removed) ∪ (base ∩ removed)).card := by
            rw [Finset.card_union_of_disjoint hdis]
      _ = base.card := by rw [hunion]
  have hremovedLe : removed.card ≤ t * d := by
    calc
      removed.card ≤ j * d := hremovedCard
      _ ≤ t * d := Nat.mul_le_mul_right d hj
  have hmul : t * (r - d) + t * d = t * r := by
    calc
      t * (r - d) + t * d = t * ((r - d) + d) := by rw [← Nat.mul_add]
      _ = t * r := by rw [Nat.sub_add_cancel hd]
  have hres : t * (r - d) ≤ (base \ removed).card := by omega
  have hv' : v ∉ base \ removed := by
    intro h
    exact hv (Finset.mem_sdiff.mp h).1
  rw [Finset.card_insert_of_notMem hv']
  omega

/-- In the paper's construction, `A_j(v)` is precisely the set of predecessors of `v`
inside `{v} ∪ N⁺_{E_j}(v)`. -/
theorem inducedRank_eq_card_predecessors_of_insert
    (π : Equiv.Perm α) (base removed : Finset α) (v : α) :
    inducedRank π (insert v (base \ removed))
      (⟨v, Finset.mem_insert_self _ _⟩ : {x // x ∈ insert v (base \ removed)}) =
      ((base \ removed).filter (fun y => π.symm y < π.symm v)).card := by
  classical
  rw [inducedRank_eq_card_predecessors]
  simp [Finset.filter_insert]

/-- Conditional finite-average bound for a fresh uniform ordering after any finite
history of previous selections. The history may select at most `d` elements per round. -/
theorem sum_averageMinInducedRank_ge_of_previous_choices
    [Fintype (Equiv.Perm α)]
    {History : Type*} [Fintype History]
    (base : Finset α) (v : α) (j t r d : ℕ)
    (selected : History → Fin j → Finset α)
    (hv : v ∉ base)
    (hbase : t * r ≤ base.card)
    (hd : d ≤ r) (hj : j ≤ t)
    (hsmall : ∀ h i, (selected h i).card ≤ d)
    (hsub : ∀ h i, selected h i ⊆ base)
    (hdN : d ≤ t * (r - d) + 1) :
    (∑ h : History,
      averageMinInducedRank
        (insert v (base \ (Finset.univ.biUnion (selected h))))
        (⟨v, Finset.mem_insert_self _ _⟩) d) ≥
      (Fintype.card History : ℚ) *
        ((d : ℚ) - (d : ℚ) * (d + 1) /
          (2 * ((t * (r - d) + 1 : ℕ) : ℚ))) := by
  classical
  let N : ℕ := t * (r - d) + 1
  let S : History → Finset α :=
    fun h => insert v (base \ (Finset.univ.biUnion (selected h)))
  let x : ∀ h, {x // x ∈ S h} := fun h => ⟨v, by simp [S]⟩
  have hS : ∀ h, (S h).Nonempty := fun h => ⟨v, by simp [S]⟩
  have hN : 0 < N := by simp [N]
  have hsize : ∀ h, N ≤ (S h).card := by
    intro h
    simpa [N, S] using
      (card_insert_sdiff_biUnion_ge base v j t r d (selected h) hv hbase hd hj
        (hsmall h) (hsub h))
  simpa [N, S, x] using
    (sum_averageMinInducedRank_ge_of_card_le
      (S := S) (x := x) hS d N hdN hN hsize)


/-- The same bound when the original neighbor set itself depends on the finite history.
This is the form needed when the history includes the random subset `U` as well as
all previous rounds. -/
theorem sum_averageMinInducedRank_ge_of_history_dependent_base
    [Fintype (Equiv.Perm α)]
    {History : Type*} [Fintype History]
    (base : History → Finset α) (v : α) (j t r d : ℕ)
    (selected : History → Fin j → Finset α)
    (hv : ∀ h, v ∉ base h)
    (hbase : ∀ h, t * r ≤ (base h).card)
    (hd : d ≤ r) (hj : j ≤ t)
    (hsmall : ∀ h i, (selected h i).card ≤ d)
    (hsub : ∀ h i, selected h i ⊆ base h)
    (hdN : d ≤ t * (r - d) + 1) :
    (∑ h : History,
      averageMinInducedRank
        (insert v (base h \ (Finset.univ.biUnion (selected h))))
        (⟨v, Finset.mem_insert_self _ _⟩) d) ≥
      (Fintype.card History : ℚ) *
        ((d : ℚ) - (d : ℚ) * (d + 1) /
          (2 * ((t * (r - d) + 1 : ℕ) : ℚ))) := by
  classical
  let N : ℕ := t * (r - d) + 1
  let S : History → Finset α :=
    fun h => insert v (base h \ (Finset.univ.biUnion (selected h)))
  let x : ∀ h, {x // x ∈ S h} := fun h => ⟨v, by simp [S]⟩
  have hS : ∀ h, (S h).Nonempty := fun h => ⟨v, by simp [S]⟩
  have hN : 0 < N := by simp [N]
  have hsize : ∀ h, N ≤ (S h).card := by
    intro h
    simpa [N, S] using
      (card_insert_sdiff_biUnion_ge (base h) v j t r d (selected h)
        (hv h) (hbase h) hd hj (hsmall h) (hsub h))
  simpa [N, S, x] using
    (sum_averageMinInducedRank_ge_of_card_le
      (S := S) (x := x) hS d N hdN hN hsize)


end Thomassen

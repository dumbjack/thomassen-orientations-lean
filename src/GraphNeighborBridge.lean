import InducedOrderBridge
import ResidualHistory

namespace Thomassen

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

omit [Fintype α] [LinearOrder α] in
/-- Removing at most `d` elements per round over `j ≤ t` previous rounds from a fixed
base set of size at least `t * r` leaves at least `t * (r - d)` residual elements. -/
theorem card_residualNeighbors_ge
    (base : Finset α) (j t r d : ℕ)
    (selected : Fin j → Finset α)
    (hbase : t * r ≤ base.card)
    (hd : d ≤ r) (hj : j ≤ t)
    (hsmall : ∀ i, (selected i).card ≤ d)
    (hsub : ∀ i, selected i ⊆ base) :
    t * (r - d) ≤ (base \ (Finset.univ.biUnion selected)).card := by
  classical
  let removed : Finset α := Finset.univ.biUnion selected
  have hremovedSub : removed ⊆ base := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hix⟩
    exact hsub i hix
  have hremovedCard : removed.card ≤ j * d := by
    calc
      removed.card ≤ ∑ i ∈ (Finset.univ : Finset (Fin j)), (selected i).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin j)), d := by
        apply Finset.sum_le_sum
        intro i _
        exact hsmall i
      _ = j * d := by simp
  have hdis : Disjoint (base \ removed) removed := by
    apply Finset.disjoint_left.mpr
    intro x hx hxr
    exact (Finset.mem_sdiff.mp hx).2 hxr
  have hunion : (base \ removed) ∪ removed = base := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hx, _⟩ | hxr)
      · exact hx
      · exact hremovedSub hxr
    · intro hx
      by_cases hxr : x ∈ removed
      · exact Or.inr hxr
      · exact Or.inl ⟨hx, hxr⟩
  have hcardEq : (base \ removed).card + removed.card = base.card := by
    rw [← Finset.card_union_of_disjoint hdis, hunion]
  have hremovedLe : removed.card ≤ t * d :=
    le_trans hremovedCard (Nat.mul_le_mul_right d hj)
  have hmul : t * (r - d) + t * d = t * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hd]
  dsimp [removed] at hcardEq hremovedLe
  omega

/-- The capped count of selected predecessors of `v` in `base \ removed` equals
`min d (inducedRank π (insert v (base \ removed)) ⟨v, _⟩)`. -/
theorem selectedCount_eq_min_inducedRank
    (π : Equiv.Perm α) (base removed : Finset α) (v : α) (d : ℕ) :
    min d (inducedRank π (insert v (base \ removed))
      (⟨v, Finset.mem_insert_self _ _⟩ : {x // x ∈ insert v (base \ removed)})) =
    min d ((base \ removed).filter (fun y => π.symm y < π.symm v)).card := by
  rw [inducedRank_eq_card_predecessors_of_insert]

/-- Conditional finite-average lower bound on the sum over a finite history space
with history-dependent base neighborhood `base h` and previous selections `selected h`. -/
theorem sum_avg_selectedCount_ge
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
          (2 * ((t * (r - d) + 1 : ℕ) : ℚ))) :=
  sum_averageMinInducedRank_ge_of_history_dependent_base
    base v j t r d selected hv hbase hd hj hsmall hsub hdN

/-- Restriction of `sum_avg_selectedCount_ge` to any good subset `Q : Finset History`. -/
theorem sum_avg_selectedCount_ge_on_good
    [Fintype (Equiv.Perm α)]
    {History : Type*} [Fintype History] [DecidableEq History]
    (Q : Finset History)
    (base : History → Finset α) (v : α) (j t r d : ℕ)
    (selected : History → Fin j → Finset α)
    (hv : ∀ h ∈ Q, v ∉ base h)
    (hbase : ∀ h ∈ Q, t * r ≤ (base h).card)
    (hd : d ≤ r) (hj : j ≤ t)
    (hsmall : ∀ h ∈ Q, ∀ i, (selected h i).card ≤ d)
    (hsub : ∀ h ∈ Q, ∀ i, selected h i ⊆ base h)
    (hdN : d ≤ t * (r - d) + 1) :
    (∑ h ∈ Q,
      averageMinInducedRank
        (insert v (base h \ (Finset.univ.biUnion (selected h))))
        (⟨v, Finset.mem_insert_self _ _⟩) d) ≥
      (Q.card : ℚ) *
        ((d : ℚ) - (d : ℚ) * (d + 1) /
          (2 * ((t * (r - d) + 1 : ℕ) : ℚ))) := by
  have h := sum_avg_selectedCount_ge (History := {h : History // h ∈ Q})
    (fun h => base h.1) v j t r d (fun h => selected h.1)
    (fun h => hv h.1 h.2) (fun h => hbase h.1 h.2) hd hj
    (fun h i => hsmall h.1 h.2 i) (fun h i => hsub h.1 h.2 i) hdN
  have hcard : Fintype.card {h : History // h ∈ Q} = Q.card := Fintype.card_coe Q
  have hsum :
      (∑ h : {h : History // h ∈ Q},
        averageMinInducedRank
          (insert v (base h.1 \ (Finset.univ.biUnion (selected h.1))))
          (⟨v, Finset.mem_insert_self _ _⟩) d) =
      (∑ h ∈ Q,
        averageMinInducedRank
          (insert v (base h \ (Finset.univ.biUnion (selected h))))
          (⟨v, Finset.mem_insert_self _ _⟩) d) := by
    exact Finset.sum_coe_sort Q (fun h =>
      averageMinInducedRank
        (insert v (base h \ (Finset.univ.biUnion (selected h))))
        (⟨v, Finset.mem_insert_self _ _⟩) d)
  rw [hsum, hcard] at h
  exact h

end Thomassen

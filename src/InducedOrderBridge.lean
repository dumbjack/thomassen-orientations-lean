import InducedOrder
import Mathlib.Data.Finset.Card

namespace Thomassen

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

private theorem idxOf_lt_iff_of_pairwise
    {β γ : Type*} [BEq β] [LawfulBEq β] [LinearOrder γ]
    {l : List β} (f : β → γ) (hf : Function.Injective f)
    (hp : l.Pairwise (fun a b => f a ≤ f b))
    {a b : β} (ha : l.idxOf a < l.length) (hb : l.idxOf b < l.length) :
    l.idxOf a < l.idxOf b ↔ f a < f b := by
  constructor
  · intro hab
    have hfin : (⟨l.idxOf a, ha⟩ : Fin l.length) < ⟨l.idxOf b, hb⟩ :=
      Fin.mk_lt_mk.mpr hab
    have hrel := hp.rel_get_of_lt hfin
    have hrel' : f a ≤ f b := by
      simpa [List.idxOf_get ha, List.idxOf_get hb] using hrel
    have hne : f a ≠ f b := by
      intro heq
      have hab' : a = b := hf heq
      subst b
      exact (Nat.lt_irrefl _ hab)
    exact lt_of_le_of_ne hrel' hne
  · intro hlt
    by_contra hnot
    have hidxne : l.idxOf a ≠ l.idxOf b := by
      intro hEq
      have hgetA : l.get ⟨l.idxOf a, ha⟩ = a := List.idxOf_get ha
      have hgetB : l.get ⟨l.idxOf b, hb⟩ = b := List.idxOf_get hb
      have hgetEq : l.get ⟨l.idxOf a, ha⟩ = l.get ⟨l.idxOf b, hb⟩ := by
        congr 1
        exact Fin.ext hEq
      have hab' : a = b := hgetA.symm.trans (hgetEq.trans hgetB)
      exact (ne_of_lt hlt) (congrArg f hab')
    have hrev : l.idxOf b < l.idxOf a := by omega
    have hfin : (⟨l.idxOf b, hb⟩ : Fin l.length) < ⟨l.idxOf a, ha⟩ :=
      Fin.mk_lt_mk.mpr hrev
    have hrel := hp.rel_get_of_lt hfin
    have hrel' : f b ≤ f a := by
      simpa [List.idxOf_get hb, List.idxOf_get ha] using hrel
    exact (not_lt_of_ge hrel') hlt

/-- The position of `x` in the order induced by `π` is the number of elements of `S`
whose inverse-permutation positions are strictly smaller than that of `x`. -/
theorem inducedRank_eq_card_predecessors_subtype
    (π : Equiv.Perm α) (S : Finset α) (x : {z // z ∈ S}) :
    inducedRank π S x =
      (Finset.univ.filter (fun y : {z // z ∈ S} => π.symm y.1 < π.symm x.1)).card := by
  classical
  let l := inducedOrderList π S
  have hxmem : x ∈ l := inducedOrderList_mem π S x
  have hxlt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hxmem
  have hnodup : l.Nodup := inducedOrderList_nodup π S
  have hp : l.Pairwise (fun a b => π.symm a.1 ≤ π.symm b.1) := by
    unfold l inducedOrderList
    let r := permOrderRel π S
    let : DecidableRel r := Classical.decRel r
    let : IsTrans {z // z ∈ S} r := permOrderRel_isTrans π S
    let : Std.Antisymm r := permOrderRel_antisymm π S
    let : Std.Total r := permOrderRel_total π S
    exact Finset.pairwise_sort Finset.univ r
  have hprefix :
      (l.take (l.idxOf x)).toFinset =
        Finset.univ.filter (fun y : {z // z ∈ S} => π.symm y.1 < π.symm x.1) := by
    ext y
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmemPrefix := List.IsPrefix.mem_iff_idxOf_lt_length
      (l.take_prefix (l.idxOf x)) y
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hxlt)] at hmemPrefix
    constructor
    · intro hy
      have hidx : l.idxOf y < l.idxOf x := hmemPrefix.mp hy
      have hylt : l.idxOf y < l.length := lt_trans hidx hxlt
      exact (idxOf_lt_iff_of_pairwise (fun z : {z // z ∈ S} => π.symm z.1)
        (fun _ _ h => by apply Subtype.ext; exact π.symm.injective h) hp hylt hxlt).mp hidx
    · intro hy
      have hymem : y ∈ l := inducedOrderList_mem π S y
      have hylt : l.idxOf y < l.length := List.idxOf_lt_length_iff.mpr hymem
      have hidx := (idxOf_lt_iff_of_pairwise (fun z : {z // z ∈ S} => π.symm z.1)
        (fun _ _ h => by apply Subtype.ext; exact π.symm.injective h) hp hylt hxlt).mpr hy
      exact hmemPrefix.mpr hidx
  have htakeCard : (l.take (l.idxOf x)).toFinset.card = l.idxOf x := by
    rw [List.toFinset_card_of_nodup hnodup.take]
    simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hxlt)]
  unfold inducedRank
  calc
    l.idxOf x = (l.take (l.idxOf x)).toFinset.card := htakeCard.symm
    _ = (Finset.univ.filter (fun y : {z // z ∈ S} => π.symm y.1 < π.symm x.1)).card := by
      rw [hprefix]

/-- The same predecessor count expressed directly in the ambient vertex type. -/
theorem inducedRank_eq_card_predecessors
    (π : Equiv.Perm α) (S : Finset α) (x : {z // z ∈ S}) :
    inducedRank π S x =
      (S.filter (fun y => π.symm y < π.symm x.1)).card := by
  classical
  rw [inducedRank_eq_card_predecessors_subtype]
  apply Finset.card_bij (fun y _ => y.1)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
  · intro a ha b hb hab
    exact Subtype.ext hab
  · intro b hb
    refine ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩

end Thomassen

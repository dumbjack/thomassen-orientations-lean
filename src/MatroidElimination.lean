import RankCounting
import Mathlib.Combinatorics.Matroid.Rank.ENat

namespace Thomassen
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges remaining after deletion, on a fixed ambient ground set. -/
noncomputable def withoutVertex (E : Finset (Sym2 V)) (z : V) : Finset (Sym2 V) :=
  by classical exact E.filter (fun e => z ∉ e)

/-- Extend an independent edge set to a basis, keeping the finset representation. -/
theorem exists_finset_basis (M : Matroid (Sym2 V)) (F E : Finset (Sym2 V))
    (hF : M.Indep (F : Set (Sym2 V))) (hFE : F ⊆ E) :
    ∃ B : Finset (Sym2 V), M.IsBasis' (B : Set (Sym2 V)) (E : Set (Sym2 V)) ∧ F ⊆ B := by
  classical
  obtain ⟨B,hB,hFB⟩ := hF.subset_isBasis'_of_subset (show (F : Set (Sym2 V)) ⊆ E from hFE)
  let b := (Set.toFinite B).toFinset
  have hb : (b : Set (Sym2 V)) = B := Set.Finite.coe_toFinset _
  refine ⟨b,?_,?_⟩
  · rw [hb]; exact hB
  · intro e he
    change e ∈ (b : Set (Sym2 V))
    rw [hb]; exact hFB he

/-- Conditional deterministic final step of Lemma 3.1, for an actual Mathlib matroid.
`hExtend` is precisely the rank lower bound from zero extensions; `hDegree` is
provided by the random construction. No rigidity or probability claim is hidden. -/
theorem rank_drop_of_witness (M : Matroid (Sym2 V)) (E F : Finset (Sym2 V))
    (W : Finset V) (N C r : ℕ) (hC : 0 < C)
    (hFE : F ⊆ E) (hInd : M.Indep (F : Set (Sym2 V)))
    (hRank : M.eRk (E : Set (Sym2 V)) + (C : ℕ∞) ≤ (N : ℕ∞))
    (hWitness : 2*N ≤ 2*F.card + W.card)
    (hDegree : ∀ w ∈ W, F.card ≤ (withoutVertex F w).card + r)
    (hExtend : ∀ w ∈ W, M.eRk (withoutVertex E w : Set (Sym2 V)) + (r : ℕ∞) ≤ M.eRk (E : Set (Sym2 V))) :
    ∃ w ∈ W, M.eRk (E : Set (Sym2 V)) = M.eRk (withoutVertex E w : Set (Sym2 V)) + (r : ℕ∞) := by
  classical
  obtain ⟨B,hB,hFB⟩ := exists_finset_basis M F E hInd hFE
  have hbc : M.eRk (E : Set (Sym2 V)) = (B.card : ℕ∞) := by
    rw [← hB.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard]
  have hBcard : B.card + C ≤ N := by
    rw [hbc, ← ENat.natCast_add, ENat.natCast_le_natCast] at hRank
    exact hRank
  obtain ⟨w,hw,huntouched⟩ := exists_untouched_vertex F B W hFB N C hC hBcard hWitness
  refine ⟨w,hw,le_antisymm ?_ (hExtend w hw)⟩
  have hSub : withoutVertex B w ⊆ withoutVertex E w := by
    intro e he
    have he' : e ∈ B ∧ w ∉ e := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hB.subset he'.1,he'.2⟩
  have hI : M.Indep (withoutVertex B w : Set (Sym2 V)) := hB.indep.subset (Finset.filter_subset _ _)
  have hlow := hI.encard_le_eRk_of_subset (show (withoutVertex B w : Set (Sym2 V)) ⊆ withoutVertex E w from hSub)
  rw [Set.encard_coe_eq_coe_finsetCard] at hlow
  have hDiff : B \ withoutVertex B w = F \ withoutVertex F w := by
    ext e
    simp only [withoutVertex, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨he,hn⟩
      have hw' : w ∈ e := by by_contra h; exact hn ⟨he,h⟩
      have hef : e ∈ F := by
        by_contra hh
        exact huntouched e (Finset.mem_sdiff.mpr ⟨he,hh⟩) hw'
      exact ⟨hef,fun h => h.2 hw'⟩
    · rintro ⟨he,hn⟩
      refine ⟨hFB he,?_⟩
      intro hh
      exact hn ⟨he,hh.2⟩
  have h1 := Finset.card_sdiff_add_card_eq_card (show withoutVertex B w ⊆ B from Finset.filter_subset _ _)
  have h2 := Finset.card_sdiff_add_card_eq_card (show withoutVertex F w ⊆ F from Finset.filter_subset _ _)
  rw [hDiff] at h1
  have hd := hDegree w hw
  have hh : B.card ≤ (withoutVertex B w).card + r := by omega
  rw [hbc]
  calc
    _ ≤ (((withoutVertex B w).card + r : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr hh
    _ ≤ _ := by rw [ENat.natCast_add]; exact add_le_add_left hlow _

/-- Once all fill edges are individually in the closure, adding all of them preserves rank. -/
theorem rank_fill_eq (M : Matroid (Sym2 V)) (X Y : Set (Sym2 V))
    (hXY : X ⊆ Y) (hY : Y ⊆ M.closure X) : M.eRk X = M.eRk Y := by
  apply le_antisymm (M.eRk_mono hXY)
  exact (M.eRk_mono hY).trans_eq (M.eRk_closure_eq X)

/-- Abstract edge-split step of Lemma 2.2. The only non-matroid premise is the
ability to replace a new neighbor edge by an independent split adding r edges. -/
theorem mem_closure_of_rank_drop_and_split (M : Matroid (Sym2 V))
    (E X : Finset (Sym2 V)) (e : Sym2 V) (r : ℕ)
    (he : e ∈ M.E)
    (hdrop : M.eRk (E : Set (Sym2 V)) = M.eRk (X : Set (Sym2 V)) + (r : ℕ∞))
    (hSplit : ∀ I : Finset (Sym2 V), I ⊆ insert e X → e ∈ I → M.Indep (I : Set (Sym2 V)) →
      ∃ J : Finset (Sym2 V), J ⊆ E ∧ M.Indep (J : Set (Sym2 V)) ∧ I.card + r ≤ J.card) :
    e ∈ M.closure (X : Set (Sym2 V)) := by
  classical
  by_contra hn
  obtain ⟨B,hB,_⟩ := exists_finset_basis M ∅ X (by simpa using M.empty_indep) (Finset.empty_subset _)
  have hBcard : M.eRk (X : Set (Sym2 V)) = (B.card : ℕ∞) := by
    rw [← hB.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard]
  have hnB : e ∉ M.closure (B : Set (Sym2 V)) := by rwa [hB.closure_eq_closure]
  have heB : e ∉ B := fun hm => hnB (M.subset_closure _ hB.indep.subset_ground hm)
  have hInd : M.Indep ((insert e B : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rw [Finset.coe_insert]
    exact hB.indep.insert_indep_iff.mpr (Or.inl ⟨he,hnB⟩)
  have hSub : insert e B ⊆ insert e X := Finset.insert_subset_insert e hB.subset
  obtain ⟨J,hJE,hJ,hJcard⟩ := hSplit (insert e B) hSub (Finset.mem_insert_self _ _) hInd
  have hJbound := hJ.encard_le_eRk_of_subset (show (J : Set (Sym2 V)) ⊆ E from hJE)
  rw [Set.encard_coe_eq_coe_finsetCard,hdrop,hBcard,← ENat.natCast_add,ENat.natCast_le_natCast] at hJbound
  rw [Finset.card_insert_of_notMem heB] at hJcard
  omega

#print axioms exists_finset_basis
#print axioms rank_drop_of_witness
#print axioms rank_fill_eq
#print axioms mem_closure_of_rank_drop_and_split
end Thomassen

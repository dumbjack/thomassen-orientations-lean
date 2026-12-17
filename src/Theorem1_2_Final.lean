import BalancedOrientation
import CompletePacking
import RigidityMatrixSparsity
import HennebergZeroExtension
import HennebergOneExtension
import GenericRigidityMatroid
import FiniteMatroidUnion
import RobbinsTheorem
import RandomLayerConstruction
import Claim33AndPackingAssembly

/-!
# Unconditional Assembly of Theorems 1.6 (for `d ≥ 3, t ≥ 2`) and 1.2 (for all `k > 0`)

Wires the pure-Mathlib generic rigidity matroid (`GenericRigidityMatroid`),
`t`-fold matroid union (`FiniteMatroidUnion`), sparsity (`RigidityMatrixSparsity`),
Henneberg 0- and 1-extensions (`HennebergZeroExtension`, `HennebergOneExtension`),
complete-graph packing (`CompletePacking`), balanced orientations (`BalancedOrientation`),
random layer construction (`RandomLayerConstruction`), and Claim 3.3 / elimination
assembly (`Claim33AndPackingAssembly`) together with Robbins' theorem (`RobbinsTheorem`)
to obtain:
- `rigidityPackingSystem`: concrete instantiation of `MatroidUnionPackingSystem d t`
  for all `d ≥ 3, t ≥ 2`.
- `theorem16_rigidity_packing`: for all `d ≥ 3, t ≥ 2`, every `10 t d (d + 1)`-vertex-connected
  finite simple graph contains `t` pairwise edge-disjoint spanning subgraphs, each generically
  `d`-independent of tight size `d |V| - (d + 1).choose 2` (hence satisfying `HasSparseRankSize`).
- `sparsePacking_of_connected`: specialization `t = 2` giving `SparsePacking G d` for all `d ≥ 3`.
- `theorem1_2_unconditional`: `Theorem1_2 G k` for all `k : ℕ` with no packing hypothesis.
-/

namespace Thomassen

open Finset

universe u

section Helpers

private lemma rigidity_eRk_add_deficit_le {W : Type*} [Fintype W] [DecidableEq W]
    (d : ℕ) (E : Finset (Sym2 W)) (hcard : d ≤ Fintype.card W) :
    (genericRigidityMatroid W d).eRk (E : Set (Sym2 W)) + (rigidityDeficit d : ℕ∞) ≤
      ((d * Fintype.card W : ℕ) : ℕ∞) := by
  obtain ⟨p, hp, hrk⟩ := genericRigidityMatroid_eRk_le_of_generic W d
  rw [hrk]
  have hle := edgeSetRigidityRank_add_deficit_le_of_generalPosition p E hp hcard
  exact_mod_cast hle

private lemma rank_upper_union {W : Type*} [Fintype W] [DecidableEq W]
    (d t : ℕ) (E : Finset (Sym2 W)) (hcard : d ≤ Fintype.card W) :
    (matroidCopyUnion (genericRigidityMatroid W d) t).eRk (E : Set (Sym2 W)) +
        ((t * rigidityDeficit d : ℕ) : ℕ∞) ≤
      ((t * d * Fintype.card W : ℕ) : ℕ∞) := by
  obtain ⟨p, hp, hrk⟩ := genericRigidityMatroid_eRk_le_of_generic W d
  have hle : edgeSetRigidityRank p E + rigidityDeficit d ≤ d * Fintype.card W :=
    edgeSetRigidityRank_add_deficit_le_of_generalPosition p E hp hcard
  have hmul : t * edgeSetRigidityRank p E + t * rigidityDeficit d ≤ t * d * Fintype.card W := by
    calc t * edgeSetRigidityRank p E + t * rigidityDeficit d
        = t * (edgeSetRigidityRank p E + rigidityDeficit d) := by ring
      _ ≤ t * (d * Fintype.card W) := Nat.mul_le_mul_left t hle
      _ = t * d * Fintype.card W := by ring
  have hu := matroidCopyUnion_eRk_le (genericRigidityMatroid W d) t E
  rw [hrk] at hu
  calc (matroidCopyUnion (genericRigidityMatroid W d) t).eRk (E : Set (Sym2 W)) +
          ((t * rigidityDeficit d : ℕ) : ℕ∞)
      ≤ (t : ℕ∞) * (edgeSetRigidityRank p E : ℕ∞) + ((t * rigidityDeficit d : ℕ) : ℕ∞) :=
        add_le_add hu le_rfl
    _ = ((t * edgeSetRigidityRank p E + t * rigidityDeficit d : ℕ) : ℕ∞) := by
        simp only [Nat.cast_add, Nat.cast_mul]
    _ ≤ ((t * d * Fintype.card W : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr hmul

private lemma complete_full_rank_union {W : Type*} [Fintype W] [DecidableEq W]
    (d t : ℕ) (ht : 1 ≤ t) (hcard : 2 * t * d ≤ Fintype.card W) :
    (matroidCopyUnion (genericRigidityMatroid W d) t).eRk
        ((⊤ : SimpleGraph W).edgeFinset : Set (Sym2 W)) +
        ((t * rigidityDeficit d : ℕ) : ℕ∞) =
      ((t * d * Fintype.card W : ℕ) : ℕ∞) := by
  classical
  have hd_le : d ≤ Fintype.card W := by
    calc d = 1 * d := (one_mul d).symm
      _ ≤ (2 * t) * d := Nat.mul_le_mul_right d (by omega)
      _ = 2 * t * d := rfl
      _ ≤ Fintype.card W := hcard
  apply le_antisymm (rank_upper_union d t (⊤ : SimpleGraph W).edgeFinset hd_le)
  obtain ⟨H, ord, hord, hdisj, hbwd, hsize, _⟩ := exists_complete_pack_t (V := W) t d hcard
  let f : Fin t → Finset (Sym2 W) := fun i => (H i).edgeFinset
  have hf_disj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    change Disjoint (f i) (f j)
    rw [Finset.disjoint_left]
    intro e hei hej
    refine Sym2.ind (fun u v => ?_) e hei hej
    intro hi hj
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hi hj
    exact hdisj i j hij u v hi hj
  have hf_ind : ∀ i : Fin t, (genericRigidityMatroid W d).Indep (f i : Set (Sym2 W)) := by
    intro i
    rw [genericRigidityMatroid_indep_iff]
    refine backwardBounded_genericIndep d (hord i) ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      exact (H i).not_isDiag_of_mem_edgeSet he
    · intro z
      have hdeg := hbwd i z
      convert hdeg using 2
      ext u
      simp [f, SimpleGraph.mem_edgeFinset]
  let I : Finset (Sym2 W) := Finset.univ.biUnion f
  have hI_ind : (matroidCopyUnion (genericRigidityMatroid W d) t).Indep (I : Set (Sym2 W)) := by
    rw [matroidCopyUnion_indep_iff]
    exact ⟨f, hf_disj, rfl, hf_ind⟩
  have hI_sub : I ⊆ (⊤ : SimpleGraph W).edgeFinset := by
    intro e he
    simp only [I, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    obtain ⟨i, hei⟩ := he
    rw [SimpleGraph.mem_edgeFinset] at hei ⊢
    refine Sym2.ind (fun u v => ?_) e hei
    intro huv
    exact (H i).ne_of_adj huv
  have hI_card : I.card = ∑ i : Fin t, (f i).card :=
    Finset.card_biUnion (fun i _ j _ hij => hf_disj hij)
  have hI_sum : I.card + t * rigidityDeficit d = t * d * Fintype.card W := by
    rw [hI_card]
    have h1 : ∀ i : Fin t, (f i).card + rigidityDeficit d = d * Fintype.card W := by
      intro i
      simpa [f, SimpleGraph.edgeFinset, Set.toFinset_card] using hsize i
    have h2 : ∑ i : Fin t, ((f i).card + rigidityDeficit d) =
        ∑ _i : Fin t, (d * Fintype.card W) := Finset.sum_congr rfl fun i _ => h1 i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    linarith
  have hlow := hI_ind.encard_le_eRk_of_subset
    (show (I : Set (Sym2 W)) ⊆ ((⊤ : SimpleGraph W).edgeFinset : Set (Sym2 W)) from hI_sub)
  rw [Set.encard_coe_eq_coe_finsetCard] at hlow
  calc ((t * d * Fintype.card W : ℕ) : ℕ∞)
      = ((I.card + t * rigidityDeficit d : ℕ) : ℕ∞) := by rw [hI_sum]
    _ = (I.card : ℕ∞) + ((t * rigidityDeficit d : ℕ) : ℕ∞) := Nat.cast_add _ _
    _ ≤ (matroidCopyUnion (genericRigidityMatroid W d) t).eRk
          ((⊤ : SimpleGraph W).edgeFinset : Set (Sym2 W)) +
          ((t * rigidityDeficit d : ℕ) : ℕ∞) := add_le_add hlow le_rfl

private lemma card_image_pair_left {W : Type*} [DecidableEq W] (z : W) (N : Finset W) :
    (N.image (fun u => s(z, u))).card = N.card := by
  refine Finset.card_image_of_injective N fun u v huv => ?_
  have := Sym2.eq_iff.mp huv
  rcases this with ⟨_, rfl⟩ | ⟨h1, h2⟩
  · rfl
  · exact h2.trans h1

private lemma disjoint_pair_images {W : Type*} [DecidableEq W] (z : W)
    {A B : Finset W} (hzA : z ∉ A) (hAB : Disjoint A B) :
    Disjoint (A.image (fun u => s(z, u))) (B.image (fun u => s(z, u))) := by
  rw [Finset.disjoint_left]
  intro e heA heB
  rcases Finset.mem_image.mp heA with ⟨u, huA, rfl⟩
  rcases Finset.mem_image.mp heB with ⟨v, hvB, huv⟩
  rcases Sym2.eq_iff.mp huv with ⟨_, hvu⟩ | ⟨h1, h2⟩
  · exact Finset.disjoint_left.mp hAB huA (hvu ▸ hvB)
  · exact hzA (h1 ▸ huA)

private lemma disjoint_avoid_pair_image {W : Type*} [DecidableEq W] (z : W)
    {F : Finset (Sym2 W)} {N : Finset W} (hzF : ∀ e ∈ F, z ∉ e) :
    Disjoint F (N.image (fun u => s(z, u))) := by
  rw [Finset.disjoint_left]
  intro e heF heN
  rcases Finset.mem_image.mp heN with ⟨u, _, rfl⟩
  exact hzF _ heF (Sym2.mem_mk_left z u)

private lemma zero_ext_rank_union {W : Type*} [Fintype W] [DecidableEq W]
    (d t : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj] (z : W)
    (hdeg : t * d ≤ G.degree z) :
    (matroidCopyUnion (genericRigidityMatroid W d) t).eRk
        (withoutVertex G.edgeFinset z : Set (Sym2 W)) + ((t * d : ℕ) : ℕ∞) ≤
      (matroidCopyUnion (genericRigidityMatroid W d) t).eRk (G.edgeFinset : Set (Sym2 W)) := by
  classical
  let M := matroidCopyUnion (genericRigidityMatroid W d) t
  obtain ⟨I, hI_bas, _⟩ := exists_finset_basis M ∅ (withoutVertex G.edgeFinset z)
    (by simpa using M.empty_indep) (Finset.empty_subset _)
  have hI_sub : I ⊆ withoutVertex G.edgeFinset z := Finset.coe_subset.mp hI_bas.subset
  have hI_card : M.eRk (withoutVertex G.edgeFinset z : Set (Sym2 W)) = (I.card : ℕ∞) := by
    rw [← hI_bas.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard]
  obtain ⟨f, hf_disj, hf_eq, hf_ind⟩ :=
    (matroidCopyUnion_indep_iff (genericRigidityMatroid W d) t I).mp hI_bas.indep
  let N : Fin t → Finset W := splitIntoLayers t d (G.neighborFinset z)
  have hN_sub : ∀ j, N j ⊆ G.neighborFinset z := fun j => splitIntoLayers_subset _ _ _ j
  have hN_le : ∀ j, (N j).card ≤ d := fun j => card_splitIntoLayers_le _ _ _ j
  have hN_disj : Pairwise (Function.onFun Disjoint N) :=
    fun _ _ hij => splitIntoLayers_disjoint _ _ _ hij
  have hN_sum : ∑ j : Fin t, (N j).card = t * d := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hN_disj hij), card_biUnion_splitIntoLayers,
      SimpleGraph.card_neighborFinset_eq_degree, min_eq_left hdeg]
  have hN_card : ∀ j : Fin t, (N j).card = d := by
    intro j
    by_contra hne
    have hlt : (N j).card < d := Nat.lt_of_le_of_ne (hN_le j) hne
    have hsum_lt : ∑ i : Fin t, (N i).card < ∑ _i : Fin t, d :=
      Finset.sum_lt_sum (fun i _ => hN_le i) ⟨j, Finset.mem_univ j, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    omega
  have hz_not_N : ∀ j, z ∉ N j := fun j hz =>
    G.loopless.irrefl z ((SimpleGraph.mem_neighborFinset G z z).mp (hN_sub j hz))
  have hz_not_f : ∀ j, ∀ e ∈ f j, z ∉ e := by
    intro j e he
    have heI : e ∈ I := hf_eq ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩
    exact (Finset.mem_filter.mp (hI_sub heI)).2
  let g : Fin t → Finset (Sym2 W) := fun j => f j ∪ (N j).image (fun u => s(z, u))
  have hg_disj : Pairwise (Function.onFun Disjoint g) := by
    intro i j hij
    change Disjoint (f i ∪ (N i).image (fun u => s(z, u))) (f j ∪ (N j).image (fun u => s(z, u)))
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · refine Finset.disjoint_union_right.mpr ⟨hf_disj hij, disjoint_avoid_pair_image z (hz_not_f i)⟩
    · refine Finset.disjoint_union_right.mpr
        ⟨(disjoint_avoid_pair_image z (hz_not_f j)).symm,
          disjoint_pair_images z (hz_not_N i) (hN_disj hij)⟩
  have hg_ind : ∀ j, (genericRigidityMatroid W d).Indep (g j : Set (Sym2 W)) := by
    intro j
    rw [genericRigidityMatroid_indep_iff]
    exact zeroExtension_preserves_genericIndep (hz_not_f j) (hz_not_N j) (hN_le j)
      ((genericRigidityMatroid_indep_iff (f j)).mp (hf_ind j))
  let J : Finset (Sym2 W) := Finset.univ.biUnion g
  have hJ_sub : J ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he
    rcases Finset.mem_union.mp hej with hef | hen
    · have heI : e ∈ I := hf_eq ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hef⟩
      exact (Finset.mem_filter.mp (hI_sub heI)).1
    · rcases Finset.mem_image.mp hen with ⟨u, hu, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G z u).mp (hN_sub j hu))
  have hJ_ind : M.Indep (J : Set (Sym2 W)) :=
    (matroidCopyUnion_indep_iff (genericRigidityMatroid W d) t J).mpr ⟨g, hg_disj, rfl, hg_ind⟩
  have hJ_card : J.card = I.card + t * d := by
    have hIc : I.card = ∑ j : Fin t, (f j).card := by
      rw [← hf_eq]; exact Finset.card_biUnion (fun i _ j _ hij => hf_disj hij)
    rw [Finset.card_biUnion (fun i _ j _ hij => hg_disj hij), hIc]
    have hgc : ∀ j : Fin t, (g j).card = (f j).card + d := by
      intro j
      dsimp only [g]
      rw [Finset.card_union_of_disjoint (disjoint_avoid_pair_image z (hz_not_f j)),
        card_image_pair_left, hN_card j]
    simp_rw [hgc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hlow := hJ_ind.encard_le_eRk_of_subset
    (show (J : Set (Sym2 W)) ⊆ (G.edgeFinset : Set (Sym2 W)) from hJ_sub)
  rw [Set.encard_coe_eq_coe_finsetCard, hJ_card, Nat.cast_add] at hlow
  rw [hI_card]
  exact hlow

private lemma edge_split_union {W : Type*} [Fintype W] [DecidableEq W]
    (d t : ℕ) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (G : SimpleGraph W) [DecidableRel G.Adj] (z a b : W)
    (haz : G.Adj a z) (hzb : G.Adj z b) (hab : a ≠ b) (hdeg : t * d + 1 ≤ G.degree z)
    (I : Finset (Sym2 W))
    (hI_sub : I ⊆ insert s(a, b) (withoutVertex G.edgeFinset z))
    (hsab : s(a, b) ∈ I)
    (hI_ind : (matroidCopyUnion (genericRigidityMatroid W d) t).Indep (I : Set (Sym2 W))) :
    ∃ J : Finset (Sym2 W), J ⊆ G.edgeFinset ∧
      (matroidCopyUnion (genericRigidityMatroid W d) t).Indep (J : Set (Sym2 W)) ∧
      I.card + t * d ≤ J.card := by
  classical
  have hza : z ≠ a := haz.ne.symm
  have hzb_ne : z ≠ b := hzb.ne
  have hza_adj : G.Adj z a := (G.adj_comm _ _).mp haz
  obtain ⟨f, hf_disj, hf_eq, hf_ind⟩ :=
    (matroidCopyUnion_indep_iff (genericRigidityMatroid W d) t I).mp hI_ind
  obtain ⟨j₀, _, hj₀_mem⟩ := Finset.mem_biUnion.mp (hf_eq.symm ▸ hsab)
  have hdeg' : t * d + 1 ≤ (G.neighborFinset z).card := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨parts, hp_sub, hp_disj, hp_a, hp_b, hp_j₀, hp_ne⟩ :=
    partition_neighbors_with_edge ht hd hdeg'
      ((SimpleGraph.mem_neighborFinset G z a).mpr hza_adj)
      ((SimpleGraph.mem_neighborFinset G z b).mpr hzb) hab j₀
  have hz_not_parts : ∀ j, z ∉ parts j := fun j hz =>
    G.loopless.irrefl z ((SimpleGraph.mem_neighborFinset G z z).mp (hp_sub j hz))
  have hz_not_f : ∀ j, ∀ e ∈ f j, z ∉ e := by
    intro j e he
    have heI : e ∈ I := hf_eq ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩
    rcases Finset.mem_insert.mp (hI_sub heI) with rfl | hew
    · intro hz
      rcases Sym2.mem_iff.mp hz with h | h
      · exact hza h
      · exact hzb_ne h
    · exact (Finset.mem_filter.mp hew).2
  have hf_sub_G : ∀ j, j ≠ j₀ → f j ⊆ G.edgeFinset := by
    intro j hj e he
    have heI : e ∈ I := hf_eq ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩
    rcases Finset.mem_insert.mp (hI_sub heI) with rfl | hew
    · exact absurd hj₀_mem (Finset.disjoint_left.mp (hf_disj hj) he)
    · exact (Finset.mem_filter.mp hew).1
  let oldSet : Fin t → Finset (Sym2 W) :=
    fun j => if j = j₀ then (f j₀).erase s(a, b) else f j
  let nbrSet : Fin t → Finset W :=
    fun j => if j = j₀ then insert a (insert b (parts j₀)) else parts j
  let g : Fin t → Finset (Sym2 W) := fun j => oldSet j ∪ (nbrSet j).image (fun u => s(z, u))
  have hold_sub_f : ∀ j, oldSet j ⊆ f j := by
    intro j; dsimp only [oldSet]; split_ifs with h
    · subst h; exact Finset.erase_subset _ _
    · exact Finset.Subset.rfl
  have hz_not_old : ∀ j, ∀ e ∈ oldSet j, z ∉ e :=
    fun j e he => hz_not_f j e (hold_sub_f j he)
  have hz_not_nbr : ∀ j, z ∉ nbrSet j := by
    intro j; dsimp only [nbrSet]; split_ifs with h
    · intro hz
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hza rfl
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact hzb_ne rfl
        · exact hz_not_parts j₀ hz2
    · exact hz_not_parts j
  have hnbr_disj : Pairwise (Function.onFun Disjoint nbrSet) := by
    intro i j hij
    change Disjoint (nbrSet i) (nbrSet j)
    dsimp only [nbrSet]
    by_cases hi : i = j₀
    · subst hi
      rw [if_pos rfl, if_neg hij.symm]
      refine Finset.disjoint_insert_left.mpr ⟨hp_a j, Finset.disjoint_insert_left.mpr
        ⟨hp_b j, hp_disj hij⟩⟩
    · rw [if_neg hi]
      by_cases hj : j = j₀
      · subst hj
        rw [if_pos rfl]
        refine Finset.disjoint_insert_right.mpr ⟨hp_a i, Finset.disjoint_insert_right.mpr
          ⟨hp_b i, hp_disj hij⟩⟩
      · rw [if_neg hj]; exact hp_disj hij
  have hg_disj : Pairwise (Function.onFun Disjoint g) := by
    intro i j hij
    change Disjoint (oldSet i ∪ (nbrSet i).image (fun u => s(z, u)))
      (oldSet j ∪ (nbrSet j).image (fun u => s(z, u)))
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · refine Finset.disjoint_union_right.mpr
        ⟨(hf_disj hij).mono (hold_sub_f i) (hold_sub_f j),
          disjoint_avoid_pair_image z (hz_not_old i)⟩
    · refine Finset.disjoint_union_right.mpr
        ⟨(disjoint_avoid_pair_image z (hz_not_old j)).symm,
          disjoint_pair_images z (hz_not_nbr i) (hnbr_disj hij)⟩
  have hg_ind : ∀ j, (genericRigidityMatroid W d).Indep (g j : Set (Sym2 W)) := by
    intro j
    rw [genericRigidityMatroid_indep_iff]
    dsimp only [g, oldSet, nbrSet]
    by_cases hj : j = j₀
    · subst j
      simp only [↓reduceIte]
      obtain ⟨p, hgp, hpF⟩ := exists_generalPosition_of_isGenericRigidityIndep
        ((genericRigidityMatroid_indep_iff (f j₀)).mp (hf_ind j₀))
      exact oneExtension_preserves_genericIndep_of_generalPosition hab hza hzb_ne
        (hp_a j₀) (hp_b j₀) (hz_not_parts j₀) (hz_not_f j₀) hj₀_mem hpF hgp (by omega)
    · rw [if_neg hj, if_neg hj]
      exact zeroExtension_preserves_genericIndep (hz_not_f j) (hz_not_parts j) (by rw [hp_ne j hj])
        ((genericRigidityMatroid_indep_iff (f j)).mp (hf_ind j))
  have hg_card : ∀ j, (g j).card = (f j).card + d := by
    intro j
    dsimp only [g, oldSet, nbrSet]
    by_cases hj : j = j₀
    · subst j
      simp only [↓reduceIte]
      exact card_oneExtension_of_card_eq hd hp_j₀ hab (hp_a j₀) (hp_b j₀) (hz_not_f j₀) hj₀_mem
    · rw [if_neg hj, if_neg hj]
      rw [Finset.card_union_of_disjoint (disjoint_avoid_pair_image z (hz_not_f j)),
        card_image_pair_left, hp_ne j hj]
  refine ⟨Finset.univ.biUnion g, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he
    rcases Finset.mem_union.mp hej with heo | hen
    · dsimp only [oldSet] at heo
      split_ifs at heo with hj
      · obtain ⟨hne, hef⟩ := Finset.mem_erase.mp heo
        have heI : e ∈ I := hf_eq ▸ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hef⟩
        rcases Finset.mem_insert.mp (hI_sub heI) with rfl | hew
        · exact absurd rfl hne
        · exact (Finset.mem_filter.mp hew).1
      · exact hf_sub_G j hj heo
    · rcases Finset.mem_image.mp hen with ⟨u, hu, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      dsimp only [nbrSet] at hu
      split_ifs at hu with hj
      · rcases Finset.mem_insert.mp hu with rfl | hu1
        · exact hza_adj
        · rcases Finset.mem_insert.mp hu1 with rfl | hu2
          · exact hzb
          · exact (SimpleGraph.mem_neighborFinset G z u).mp (hp_sub j₀ hu2)
      · exact (SimpleGraph.mem_neighborFinset G z u).mp (hp_sub j hu)
  · exact (matroidCopyUnion_indep_iff (genericRigidityMatroid W d) t _).mpr ⟨g, hg_disj, rfl, hg_ind⟩
  · have hIc : I.card = ∑ j : Fin t, (f j).card := by
      rw [← hf_eq]; exact Finset.card_biUnion (fun i _ j _ hij => hf_disj hij)
    rw [Finset.card_biUnion (fun i _ j _ hij => hg_disj hij), hIc]
    simp_rw [hg_card, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact le_rfl

private lemma rigidityRow_map_val_eq {W : Type*} [DecidableEq W] {d : ℕ} (z : W)
    (p' : W → Fin d → ℝ) (e : Sym2 {x : W // x ≠ z}) (x : W) (i : Fin d) :
    rigidityRow p' (Sym2.map Subtype.val e) (x, i) =
      if hx : x ≠ z then rigidityRow (fun y : {x : W // x ≠ z} => p' y.1) e (⟨x, hx⟩, i)
      else 0 := by
  refine Sym2.ind (fun u v => ?_) e
  change rigidityRow p' s(u.1, v.1) (x, i) = _
  by_cases hx : x ≠ z
  · rw [dif_pos hx]
    simp only [rigidityRow, Sym2.lift_mk]
    have h1 : (x = u.1) ↔ (⟨x, hx⟩ = u) := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have h2 : (x = v.1) ↔ (⟨x, hx⟩ = v) := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [h1, h2]
  · rw [dif_neg hx]
    have hxz : x = z := not_not.mp hx
    subst hxz
    simp only [rigidityRow, Sym2.lift_mk, if_neg u.2.symm, if_neg v.2.symm, add_zero]

private lemma sym2_map_val_injective {W : Type*} (z : W) :
    Function.Injective (Sym2.map (Subtype.val : {x : W // x ≠ z} → W)) := by
  intro e₁ e₂
  refine Sym2.ind (fun u₁ v₁ => ?_) e₁
  refine Sym2.ind (fun u₂ v₂ => ?_) e₂
  intro h
  change s(u₁.1, v₁.1) = s(u₂.1, v₂.1) at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Subtype.ext h1, Subtype.ext h2]
  · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

private lemma isGenericRigidityIndep_map_val_iff {W : Type*} [DecidableEq W] {d : ℕ}
    (z : W) (S : Finset (Sym2 {x : W // x ≠ z})) :
    IsGenericRigidityIndep d (S.image (Sym2.map Subtype.val)) ↔ IsGenericRigidityIndep d S := by
  classical
  have hinj := sym2_map_val_injective z
  let eEquiv : S ≃ S.image (Sym2.map Subtype.val) :=
    Equiv.ofBijective
      (fun e => ⟨Sym2.map Subtype.val e.1, Finset.mem_image_of_mem _ e.2⟩)
      ⟨fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)),
       fun y => by
         obtain ⟨e, heS, heq⟩ := Finset.mem_image.mp y.2
         exact ⟨⟨e, heS⟩, Subtype.ext heq⟩⟩
  constructor
  · rintro ⟨p', hp'⟩
    refine ⟨fun y => p' y.1, ?_⟩
    rw [IsRigidityIndepAt, Fintype.linearIndependent_iff] at hp' ⊢
    intro c hc i
    have hc' : ∑ y : S.image (Sym2.map Subtype.val), c (eEquiv.symm y) • rigidityRow p' y.1 = 0 := by
      funext ⟨x, k⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← Equiv.sum_comp eEquiv]
      have hterm : ∀ e : S,
          c (eEquiv.symm (eEquiv e)) * rigidityRow p' (eEquiv e).1 (x, k) =
            if hx : x ≠ z then
              c e * rigidityRow (fun y : {x : W // x ≠ z} => p' y.1) e.1 (⟨x, hx⟩, k)
            else 0 := by
        intro e
        rw [Equiv.symm_apply_apply]
        change c e * rigidityRow p' (Sym2.map Subtype.val e.1) (x, k) = _
        rw [rigidityRow_map_val_eq z p' e.1 x k]
        split_ifs <;> ring
      simp_rw [hterm]
      split_ifs with hx
      · have := congrFun hc (⟨x, hx⟩, k)
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      · simp
    have h0 := hp' (fun y => c (eEquiv.symm y)) hc' (eEquiv i)
    rwa [Equiv.symm_apply_apply] at h0
  · rintro ⟨p, hp⟩
    let p' : W → Fin d → ℝ := fun x => if hx : x ≠ z then p ⟨x, hx⟩ else 0
    have hp'_res : (fun y : {x : W // x ≠ z} => p' y.1) = p := by
      funext y; simp [p', y.2]
    refine ⟨p', ?_⟩
    rw [IsRigidityIndepAt, Fintype.linearIndependent_iff] at hp ⊢
    intro c hc y
    have hc' : ∑ e : S, c (eEquiv e) • rigidityRow p e.1 = 0 := by
      funext ⟨x, k⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h0 := congrFun hc (x.1, k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [← Equiv.sum_comp eEquiv] at h0
      convert h0 using 2 with e _
      change c (eEquiv e) * rigidityRow p e.1 (x, k) =
        c (eEquiv e) * rigidityRow p' (Sym2.map Subtype.val e.1) (x.1, k)
      rw [rigidityRow_map_val_eq z p' e.1 x.1 k, dif_pos x.2, hp'_res]
    have h0 := hp (fun e => c (eEquiv e)) hc' (eEquiv.symm y)
    rwa [Equiv.apply_symm_apply] at h0

private lemma fillDelete_rank_transfer_union {W : Type*} [Fintype W] [DecidableEq W]
    (d t : ℕ) (z : W) (F : Finset (Sym2 {x : W // x ≠ z})) :
    (matroidCopyUnion (genericRigidityMatroid {x : W // x ≠ z} d) t).eRk
        (F : Set (Sym2 {x : W // x ≠ z})) =
      (matroidCopyUnion (genericRigidityMatroid W d) t).eRk
        ((F.image (Sym2.map Subtype.val)) : Set (Sym2 W)) := by
  classical
  let φ : Sym2 {x : W // x ≠ z} → Sym2 W := Sym2.map Subtype.val
  have hinj : Function.Injective φ := sym2_map_val_injective z
  let M₁ := matroidCopyUnion (genericRigidityMatroid {x : W // x ≠ z} d) t
  let M₂ := matroidCopyUnion (genericRigidityMatroid W d) t
  have hind_iff : ∀ S : Finset (Sym2 {x : W // x ≠ z}),
      M₁.Indep (S : Set _) ↔ M₂.Indep ((S.image φ) : Set _) := by
    intro S
    rw [matroidCopyUnion_indep_iff, matroidCopyUnion_indep_iff]
    constructor
    · rintro ⟨f, hdisj, hunion, hind⟩
      refine ⟨fun i => (f i).image φ, ?_, ?_, ?_⟩
      · intro i j hij
        change Disjoint ((f i).image φ) ((f j).image φ)
        rw [Finset.disjoint_left]
        intro e hei hej
        rcases Finset.mem_image.mp hei with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hej with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.mp (hdisj hij) ha (hinj hab ▸ hb)
      · ext e
        simp only [← hunion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨i, a, ha, h⟩ => ⟨a, ⟨i, ha⟩, h⟩, fun ⟨a, ⟨i, ha⟩, h⟩ => ⟨i, a, ha, h⟩⟩
      · intro i
        rw [genericRigidityMatroid_indep_iff, isGenericRigidityIndep_map_val_iff]
        exact (genericRigidityMatroid_indep_iff _).mp (hind i)
    · rintro ⟨g, hdisj, hunion, hind⟩
      let f : Fin t → Finset (Sym2 {x : W // x ≠ z}) := fun i => S.filter (fun e => φ e ∈ g i)
      have hfg : ∀ i, (f i).image φ = g i := by
        intro i; ext e; simp only [f, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨a, ⟨_, hga⟩, rfl⟩; exact hga
        · intro hge
          have heS : e ∈ S.image φ := hunion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hge⟩
          obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp heS
          exact ⟨a, ⟨haS, hge⟩, rfl⟩
      refine ⟨f, ?_, ?_, ?_⟩
      · intro i j hij
        rw [show Function.onFun Disjoint f i j ↔ Disjoint (f i) (f j) from Iff.rfl,
          Finset.disjoint_left]
        intro a hai haj
        exact Finset.disjoint_left.mp (hdisj hij)
          (Finset.mem_filter.mp hai).2 (Finset.mem_filter.mp haj).2
      · ext a; simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, haS, _⟩; exact haS
        · intro haS
          have hφ : φ a ∈ Finset.univ.biUnion g := hunion.symm ▸ Finset.mem_image_of_mem φ haS
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hφ
          exact ⟨i, haS, hi⟩
      · intro i
        rw [genericRigidityMatroid_indep_iff, ← isGenericRigidityIndep_map_val_iff z (f i)]
        have hi := (genericRigidityMatroid_indep_iff (g i)).mp (hind i)
        rwa [hfg i]
  apply le_antisymm
  · obtain ⟨B, hB, _⟩ := exists_finset_basis M₁ ∅ F (by simpa using M₁.empty_indep) (Finset.empty_subset _)
    have hB_ind : M₂.Indep ((B.image φ) : Set _) := (hind_iff B).mp hB.indep
    have hB_sub : B.image φ ⊆ F.image φ := Finset.image_subset_image (Finset.coe_subset.mp hB.subset)
    have hlow := hB_ind.encard_le_eRk_of_subset (Finset.coe_subset.mpr hB_sub)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective B hinj] at hlow
    rw [← hB.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard]
    exact hlow
  · obtain ⟨B, hB, _⟩ := exists_finset_basis M₂ ∅ (F.image φ)
      (by simp) (Finset.empty_subset _)
    have hB_sub : B ⊆ F.image φ := Finset.coe_subset.mp hB.subset
    let S : Finset (Sym2 {x : W // x ≠ z}) := F.filter (fun e => φ e ∈ B)
    have hSB : S.image φ = B := by
      ext e; simp only [S, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, haB⟩, rfl⟩; exact haB
      · intro heB
        obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp (hB_sub heB)
        exact ⟨a, ⟨haF, heB⟩, rfl⟩
    have hS_ind : M₁.Indep (S : Set _) := (hind_iff S).mpr (hSB.symm ▸ hB.indep)
    have hlow := hS_ind.encard_le_eRk_of_subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [Set.encard_coe_eq_coe_finsetCard] at hlow
    rw [← hB.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard, ← hSB,
      Finset.card_image_of_injective S hinj]
    exact hlow

private lemma exists_witness_with_linearOrder {W : Type*} [Fintype W] [LinearOrder W]
    (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t)
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hmin : ∀ x : W, 10 * t * d * (d + 1) ≤ G.degree x) :
    ∃ F : Finset (Sym2 W), ∃ U : Finset W,
      F ⊆ G.edgeFinset ∧
      (matroidCopyUnion (genericRigidityMatroid W d) t).Indep (F : Set (Sym2 W)) ∧
      2 * t * d * Fintype.card W ≤ 2 * F.card + Uᶜ.card ∧
      ∀ w ∈ Uᶜ, F.card ≤ (withoutVertex F w).card + t * d := by
  obtain ⟨A, hA, hdegA⟩ := exists_balanced_outdegree_thomassen G t d hmin
  let outN : W → Finset W := outNeighbors A
  have hout_irrefl : ∀ v : W, v ∉ outN v := fun v => not_mem_outNeighbors hA v
  have houtN : ∀ v u : W, u ∈ outN v → A v u := fun _ _ h => mem_outNeighbors.mp h
  let removed : (W → Bool) → ∀ j : Fin t, (Fin j.1 → Equiv.Perm W) → W → Finset W :=
    fun ω j hist v => prevOutNat outN d ω (extendPerms hist) j.1 v
  have hrem_sub : ∀ ω j hist v, removed ω j hist v ⊆ outN v ∩ randomSubset ω := by
    intro ω j hist v u hu
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
    have hb := layerOutNat_subset_base outN d ω (extendPerms hist) i v hui
    dsimp only [baseInU] at hb
    split_ifs at hb
    · exact hb
    · simp at hb
  have hrem_card : ∀ ω j hist v, (removed ω j hist v).card ≤ t * d := by
    intro ω j hist v
    calc (removed ω j hist v).card
        ≤ ∑ i ∈ Finset.range j.1, (layerOutNat outN d ω (extendPerms hist) i v).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range j.1, d :=
          Finset.sum_le_sum fun i _ => card_layerOutNat_le outN d ω (extendPerms hist) i v
      _ = j.1 * d := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ t * d := Nat.mul_le_mul_right d j.2.le
  obtain ⟨⟨ω, π⟩, hscore⟩ :=
    claim33_exists_witness d t hd ht outN hout_irrefl hdegA removed hrem_sub hrem_card
  let F : Finset (Sym2 W) := allRandomEdges outN t d ω π
  let U : Finset W := randomSubset ω
  have hcard_eq : F.card =
      (∑ j : Fin t, ∑ v : W,
        if ω v = true then
          min d (((outN v ∩ randomSubset ω) \
            removed ω j (fun i => π ⟨i.1, Nat.lt_trans i.2 j.2⟩) v).filter
              (fun u => (π j).symm u < (π j).symm v)).card
        else 0) +
      ∑ w : W, if ω w = false then min (t * d) (outN w ∩ randomSubset ω).card else 0 := by
    rw [show F.card = (allRandomEdges outN t d ω π).card from rfl,
      card_allRandomEdges hA houtN t d ω π]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ∑ v ∈ randomSubset ω, (layerOut outN d ω π j v).card =
          ∑ v : W, if ω v = true then (layerOut outN d ω π j v).card else 0 by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v; simp [mem_randomSubset_iff]]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hv
      · dsimp only [layerOut, removed]
        rw [card_layerOutNat_eq]
        have hprev : prevOutNat outN d ω (extendPerms π) j.1 v =
            prevOutNat outN d ω (extendPerms (fun i : Fin j.1 => π ⟨i.1, Nat.lt_trans i.2 j.2⟩)) j.1 v := by
          refine prevOutNat_congr_lt outN d ω j.1 v fun i hi => ?_
          rw [extendPerms_apply_of_lt π (Nat.lt_trans hi j.2), extendPerms_apply_of_lt _ hi]
        rw [hprev, extendPerms_apply_of_lt π j.2, Fin.eta]
        simp only [baseInU, if_pos hv]
      · rfl
    · refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans
        (Finset.sum_filter (fun w : W => ω w = false)
          (fun w : W => min (t * d) (outN w ∩ randomSubset ω).card))
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, randomSubset, Finset.mem_compl, Bool.not_eq_true]
  refine ⟨F, U, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (fullLayerEdges_subset_G hA houtN t d ω π j e hej).1
  · rw [matroidCopyUnion_indep_iff]
    refine ⟨fullLayerEdges outN t d ω π,
      fullLayerEdges_pairwise_disjoint hA houtN t d ω π, rfl, fun j => ?_⟩
    rw [genericRigidityMatroid_indep_iff]
    exact backwardBounded_genericIndep d (layerOrd_injective ω π j)
      (fun e he => (fullLayerEdges_subset_G hA houtN t d ω π j e he).2)
      (fun v => fullLayerEdges_backward_card_le_d outN t d ω π j v)
  · rwa [hcard_eq]
  · intro w hw
    have hle := card_allRandomEdges_le_without_outside outN t d ω π hw
    simpa only [F, withoutVertex] using hle

private lemma indep_copyUnion_dec_congr {W : Type*} (f : Fintype W)
    (ed₁ ed₂ : DecidableEq W) (d t : ℕ) (F : Finset (Sym2 W))
    (h : (@matroidCopyUnion (Sym2 W) (fun a b => @Sym2.instDecidableEq W ed₁ a b)
      (@genericRigidityMatroid W f ed₁ d) t).Indep (F : Set (Sym2 W))) :
    (@matroidCopyUnion (Sym2 W) (fun a b => @Sym2.instDecidableEq W ed₂ a b)
      (@genericRigidityMatroid W f ed₂ d) t).Indep (F : Set (Sym2 W)) := by
  obtain rfl := Subsingleton.elim ed₁ ed₂
  exact h

private lemma compl_dec_congr {W : Type*} (f : Fintype W)
    (ed₁ ed₂ : DecidableEq W) (U : Finset W) :
    @compl (Finset W) (@BooleanAlgebra.toCompl (Finset W) (@Finset.booleanAlgebra W f ed₁)) U =
    @compl (Finset W) (@BooleanAlgebra.toCompl (Finset W) (@Finset.booleanAlgebra W f ed₂)) U := by
  obtain rfl := Subsingleton.elim ed₁ ed₂
  rfl

private lemma withoutVertex_card_dec_congr {W : Type*}
    (ed₁ ed₂ : DecidableEq W) (F : Finset (Sym2 W)) (w : W) :
    (@withoutVertex W ed₁ F w).card = (@withoutVertex W ed₂ F w).card := by
  obtain rfl := Subsingleton.elim ed₁ ed₂
  rfl

private lemma exists_witness_of_min_deg_union {W : Type*} [fW : Fintype W] [edW : DecidableEq W]
    (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t)
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hmin : ∀ x : W, 10 * t * d * (d + 1) ≤ G.degree x) :
    ∃ F : Finset (Sym2 W), ∃ U : Finset W,
      F ⊆ G.edgeFinset ∧
      (matroidCopyUnion (genericRigidityMatroid W d) t).Indep (F : Set (Sym2 W)) ∧
      2 * t * d * Fintype.card W ≤ 2 * F.card + Uᶜ.card ∧
      ∀ w ∈ Uᶜ, F.card ≤ (withoutVertex F w).card + t * d := by
  obtain ⟨eFin⟩ := Fintype.truncEquivFin W
  let lo : LinearOrder W := LinearOrder.lift' eFin eFin.injective
  obtain ⟨F, U, h1, h2, h3, h4⟩ := @exists_witness_with_linearOrder W fW lo d t hd ht G _ hmin
  have hU := compl_dec_congr fW (fun a b => lo.toDecidableEq a b) edW U
  refine ⟨F, U, h1, indep_copyUnion_dec_congr fW (fun a b => lo.toDecidableEq a b) edW d t F h2,
    hU ▸ h3, fun w hw => ?_⟩
  rw [← withoutVertex_card_dec_congr (fun a b => lo.toDecidableEq a b) edW F w]
  exact h4 w (hU.symm ▸ hw)

end Helpers

/-- Concrete instantiation of `MatroidUnionPackingSystem d t` by the `t`-fold union
of the generic `d`-dimensional rigidity matroid, for all `d ≥ 3` and `t ≥ 2`. -/
noncomputable def rigidityPackingSystem (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t) :
    MatroidUnionPackingSystem.{u} d t where
  M := fun W _ _ => matroidCopyUnion (genericRigidityMatroid W d) t
  ground_univ := fun W _ _ => by
    rw [matroidCopyUnion_E, if_neg (by omega), genericRigidityMatroid_E]
  rank_upper := fun _ _ _ E hcard => rank_upper_union d t E hcard
  complete_full_rank := fun _ _ _ hcard => complete_full_rank_union d t (by omega) hcard
  zero_ext_rank := fun _ _ _ G _ z hdeg => zero_ext_rank_union d t G z hdeg
  edge_split := fun _ _ _ G _ z a b haz hzb hab hdeg I hI_sub hsab hI_ind =>
    edge_split_union d t (by omega) (by omega) G z a b haz hzb hab hdeg I hI_sub hsab hI_ind
  fillDelete_rank_transfer := fun _ _ _ G z _ =>
    fillDelete_rank_transfer_union d t z (fillDelete G z).edgeFinset
  exists_witness_of_min_deg := fun _ _ _ G _ hmin =>
    exists_witness_of_min_deg_union d t hd ht G hmin

/-- Theorem 1.6 (for all `d ≥ 3, t ≥ 2`): every `10 t d (d + 1)`-vertex-connected finite
simple graph contains `t` pairwise edge-disjoint spanning subgraphs, each generically
`d`-independent of tight edge count `d |V| - (d + 1).choose 2` (and hence `d`-sparse). -/
theorem theorem16_rigidity_packing {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d t : ℕ) (hd : 3 ≤ d) (ht : 2 ≤ t)
    (hG : IsVertexKConnected G (10 * t * d * (d + 1))) :
    ∃ H : Fin t → SimpleGraph V,
      (∀ i, H i ≤ G) ∧
      (∀ i j, i ≠ j → ∀ u v, (H i).Adj u v → ¬ (H j).Adj u v) ∧
      (∀ i [Fintype (H i).edgeSet],
        IsGenericRigidityIndep d (H i).edgeFinset ∧ HasSparseRankSize (H i) d) := by
  classical
  let S := rigidityPackingSystem.{u} d t hd ht
  have hfull := theorem16_full_rank hd ht S V G hG
  have hk_lt : 10 * t * d * (d + 1) < Fintype.card V := hG.1
  have hd_le : d ≤ Fintype.card V := by
    have h1 : 1 * d ≤ (10 * t) * d := Nat.mul_le_mul_right d (by omega)
    have h2 : (10 * t * d) * 1 ≤ (10 * t * d) * (d + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hdef_le : rigidityDeficit d ≤ d * Fintype.card V := by
    have h2 := twice_rigidityDeficit d
    nlinarith
  let b : ℕ := d * Fintype.card V - rigidityDeficit d
  have hb_add : b + rigidityDeficit d = d * Fintype.card V := Nat.sub_add_cancel hdef_le
  have htb_add : t * b + t * rigidityDeficit d = t * d * Fintype.card V := by
    calc t * b + t * rigidityDeficit d
        = t * (b + rigidityDeficit d) := by ring
      _ = t * (d * Fintype.card V) := by rw [hb_add]
      _ = t * d * Fintype.card V := by ring
  have hM_le : (genericRigidityMatroid V d).eRk (G.edgeFinset : Set (Sym2 V)) ≤ (b : ℕ∞) := by
    have hr := rigidity_eRk_add_deficit_le d G.edgeFinset hd_le
    rw [← hb_add, Nat.cast_add] at hr
    exact (ENat.add_le_add_iff_right (ENat.coe_ne_top _)).mp hr
  have hU_ge : ((t : ℕ∞) * (b : ℕ∞)) ≤
      (matroidCopyUnion (genericRigidityMatroid V d) t).eRk (G.edgeFinset : Set (Sym2 V)) := by
    change (matroidCopyUnion (genericRigidityMatroid V d) t).eRk (G.edgeFinset : Set (Sym2 V)) +
        ((t * rigidityDeficit d : ℕ) : ℕ∞) = ((t * d * Fintype.card V : ℕ) : ℕ∞) at hfull
    rw [← htb_add, Nat.cast_add, Nat.cast_mul] at hfull
    exact le_of_eq (WithTop.add_right_cancel (ENat.coe_ne_top _) hfull).symm
  obtain ⟨f, hf_sub, hf_disj, hf_prop⟩ := matroidCopyUnion_full_rank_each_eq hM_le hU_ge
  let H : Fin t → SimpleGraph V := fun i => SimpleGraph.fromEdgeSet (f i : Set (Sym2 V))
  have hf_loopless : ∀ i, ∀ e ∈ f i, ¬ e.IsDiag :=
    fun i e he => G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hf_sub i he))
  have hH_edges : ∀ i, (H i).edgeSet = (f i : Set (Sym2 V)) := by
    intro i; ext e
    simp only [H, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff, Finset.mem_coe,
      SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, hf_loopless i e h⟩⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i u v huv
    have he : s(u, v) ∈ f i := by
      have : s(u, v) ∈ (H i).edgeSet := huv
      rwa [hH_edges i] at this
    exact SimpleGraph.mem_edgeFinset.mp (hf_sub i he)
  · intro i j hij u v hi hj
    have hei : s(u, v) ∈ f i := by rwa [← Finset.mem_coe, ← hH_edges i]
    have hej : s(u, v) ∈ f j := by rwa [← Finset.mem_coe, ← hH_edges j]
    exact Finset.disjoint_left.mp (hf_disj hij) hei hej
  · intro i inst
    have hfin_eq : (H i).edgeFinset = f i := by
      ext e; simp [SimpleGraph.mem_edgeFinset, hH_edges i]
    have hind_i : IsGenericRigidityIndep d (f i) :=
      (genericRigidityMatroid_indep_iff (f i)).mp (hf_prop i).1
    refine ⟨hfin_eq.symm ▸ hind_i, ?_, ?_⟩
    · rw [show Fintype.card (H i).edgeSet = (H i).edgeFinset.card from
          (Set.toFinset_card (H i).edgeSet).symm, hfin_eq, (hf_prop i).2, hb_add]
    · intro X hX
      obtain ⟨p, hp, hpi⟩ := exists_generalPosition_of_isGenericRigidityIndep hind_i
      have hsp := card_le_of_isRigidityIndepAt_of_subset p (f i) X hp hpi hX
      rw [edgeCount_eq_internalEdgeCard (H i) X, internalEdgeCard_eq_card_filter (H i) X, hfin_eq]
      exact hsp

/-- Unconditional 2-subgraph sparse packing for all `d ≥ 3`. -/
theorem sparsePacking_of_connected {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (hd : 3 ≤ d)
    (hG : IsVertexKConnected G (20 * d * (d + 1))) : SparsePacking G d := by
  classical
  have hG' : IsVertexKConnected G (10 * 2 * d * (d + 1)) := by simpa using hG
  obtain ⟨H, hle, hdisj, hprop⟩ := theorem16_rigidity_packing G d 2 hd (by decide) hG'
  exact ⟨H 0, H 1, hle 0, hle 1, hdisj 0 1 (by decide), (hprop 0).2, (hprop 1).2⟩

/-- Unconditional proof of Theorem 1.2 (Garamvölgyi–Jordán–Király–Villányi 2025):
for every positive integer `k`, every `320 k²`-vertex-connected finite simple graph
admits a `k`-vertex-strongly-connected orientation. -/
theorem theorem1_2_unconditional {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : Theorem1_2 G k := by
  classical
  exact thomassen_of_packing_ge_four G
    (fun d hd hG => sparsePacking_of_connected G d (by omega) hG) k

#print axioms rigidityPackingSystem
#print axioms theorem16_rigidity_packing
#print axioms sparsePacking_of_connected
#print axioms theorem1_2_unconditional

end Thomassen

import MainReduction

namespace Thomassen
open Finset Relation
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Delete a vertex after completing its neighborhood to a clique. -/
def fillDelete (G : SimpleGraph V) (z : V) : SimpleGraph {v : V // v ≠ z} where
  Adj u v := u ≠ v ∧ (G.Adj u.val v.val ∨ (G.Adj u.val z ∧ G.Adj z v.val))
  symm := by
    constructor; intro u v h
    refine ⟨Ne.symm h.1, ?_⟩
    rcases h.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2.symm,h.1.symm⟩
  loopless := by constructor; intro u h; exact h.1 rfl

/-- Path compression through a single eliminated vertex, with arbitrary forbidden vertices. -/
theorem fillDelete_reach (G : SimpleGraph V) (z : V)
    (S : Finset {v : V // v ≠ z}) (a b : {v : {v : V // v ≠ z} // v ∉ S})
    (hr : ReflTransGen (fun x y : {v : V // v ∉ S.image Subtype.val} => G.Adj x y)
      ⟨a.val.val, by intro hm; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm; exact a.property (Subtype.ext he ▸ hx)⟩ ⟨b.val.val, by intro hm; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm; exact b.property (Subtype.ext he ▸ hx)⟩) :
    ReflTransGen (fun x y : {v : {v : V // v ≠ z} // v ∉ S} => (fillDelete G z).Adj x y) a b := by
  classical
  let T := S.image Subtype.val
  let R := fun x y : {v : {v : V // v ≠ z} // v ∉ S} => (fillDelete G z).Adj x y
  let lift (x : {v : V // v ∉ T}) (hx : x.val ≠ z) : {v : {v : V // v ≠ z} // v ∉ S} :=
    ⟨⟨x.val,hx⟩, by intro hm; exact x.property (Finset.mem_image.mpr ⟨_,hm,rfl⟩)⟩
  let P (x : {v : V // v ∉ T}) :=
    (∀ hx : x.val ≠ z, ReflTransGen R a (lift x hx)) ∧
    (x.val = z → ∃ c, ReflTransGen R a c ∧ G.Adj c.val.val z)
  have ha : P ⟨a.val.val, by intro hm; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm; exact a.property (Subtype.ext he ▸ hx)⟩ := by
    constructor
    · intro hx; exact ReflTransGen.refl
    · intro h; exact (a.val.property h).elim
  have step : ∀ x y : {v : V // v ∉ T}, P x → G.Adj x.val y.val → P y := by
    intro x y hx hxy
    constructor
    · intro hy
      by_cases h : x.val = z
      · obtain ⟨c,hc,hcz⟩ := hx.2 h
        by_cases heq : c = lift y hy
        · simpa [← heq] using hc
        · apply ReflTransGen.tail hc
          change c.val ≠ (lift y hy).val ∧ _
          refine ⟨fun he => heq (Subtype.ext he), Or.inr ⟨hcz,?_⟩⟩
          simpa [h,lift] using hxy
      · apply ReflTransGen.tail (hx.1 h)
        change (lift x h).val ≠ (lift y hy).val ∧ _
        exact ⟨fun he => hxy.ne (congrArg (fun p : {v : V // v ≠ z} => p.val) he), Or.inl hxy⟩
    · intro hy
      have h : x.val ≠ z := by intro he; exact hxy.ne (he.trans hy.symm)
      refine ⟨lift x h, hx.1 h, ?_⟩
      simpa [lift,hy] using hxy
  have allP : ∀ y : {v : V // v ∉ T},
      ReflTransGen (fun x y : {v : V // v ∉ T} => G.Adj x y)
        ⟨a.val.val, by intro hm; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm; exact a.property (Subtype.ext he ▸ hx)⟩ y → P y := by
    intro y hy
    induction hy with
    | refl => exact ha
    | tail _ h ih => exact step _ _ ih h
  have hb := allP _ hr
  exact hb.1 b.val.property

theorem fillDelete_connected (G : SimpleGraph V) (z : V) (k : ℕ)
    (hG : IsVertexKConnected G k) (hn : k+1 < Fintype.card V) :
    IsVertexKConnected (fillDelete G z) k := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_subtype_compl (fun x : V => x = z)]
    simp; omega
  · intro S hS a b
    apply fillDelete_reach G z S a b
    apply hG.2
    rwa [Finset.card_image_of_injective S Subtype.val_injective]

/-- A highly vertex-connected graph has the corresponding minimum degree. -/
theorem min_degree_of_connected (G : SimpleGraph V) (k : ℕ) (hG : IsVertexKConnected G k)
    (z : V) [Fintype (G.neighborSet z)] : k ≤ G.degree z := by
  classical
  by_contra h
  let S := G.neighborFinset z
  have hz : z ∉ S := fun hm => G.loopless.irrefl z ((G.mem_neighborFinset z z).mp hm)
  have hS : S.card < k := Nat.lt_of_not_ge h
  have hcard : (insert z S).card < Fintype.card V := by
    rw [Finset.card_insert_of_notMem hz]
    have hn := hG.1
    omega
  obtain ⟨w,hw⟩ : ∃ w : V, w ∉ insert z S := by
    by_contra! hn
    have heq : insert z S = univ := Finset.eq_univ_of_forall hn
    rw [heq, Finset.card_univ] at hcard
    omega
  have hwS : w ∉ S := fun hm => hw (Finset.mem_insert_of_mem hm)
  have hwz : w ≠ z := fun he => hw (he ▸ Finset.mem_insert_self z S)
  let a : {x : V // x ∉ S} := ⟨z,hz⟩
  let b : {x : V // x ∉ S} := ⟨w,hwS⟩
  have hr := hG.2 S hS a b
  have hp : ∀ x : {x : V // x ∉ S}, ReflTransGen (fun u v : {x : V // x ∉ S} => G.Adj u v) a x → x.val = z := by
    intro x hx
    induction hx with
    | refl => rfl
    | @tail u v hpath huv ih =>
      have hv : G.Adj z v.val := by simpa [ih] using huv
      exact (v.property ((G.mem_neighborFinset z v.val).mpr hv)).elim
  exact hwz (hp b hr)

/-- The base case of the packing induction: n-1 vertex connectivity forces a complete graph. -/
theorem complete_of_connected_card (G : SimpleGraph V) (k : ℕ)
    (hG : IsVertexKConnected G k) (hn : Fintype.card V = k+1) : G = ⊤ := by
  classical
  ext u v
  change G.Adj u v ↔ u ≠ v
  refine ⟨fun h => h.ne, ?_⟩
  intro huv
  by_contra hnot
  have hdeg := min_degree_of_connected G k hG u
  let S := G.neighborFinset u
  have hu : u ∉ S := fun hm => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hm)
  have hv : v ∉ S := fun hm => hnot ((G.mem_neighborFinset u v).mp hm)
  have hsub : insert u (insert v S) ⊆ (univ : Finset V) := Finset.subset_univ _
  have hh := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,not_or]; exact ⟨huv,hu⟩),
    Finset.card_insert_of_notMem hv,Finset.card_univ,hn] at hh
  change k ≤ S.card at hdeg
  omega

#print axioms fillDelete_reach
#print axioms fillDelete_connected
#print axioms min_degree_of_connected
#print axioms complete_of_connected_card
end Thomassen

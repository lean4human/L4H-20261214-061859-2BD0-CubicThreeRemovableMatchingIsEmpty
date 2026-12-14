import Target
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

open SimpleGraph

private theorem empty_deletion_preserving_three_connectivity {n : ℕ} (G : SimpleGraph (Fin n))
    (hsize : 3 < n) (hdegree : ∀ v, (G.neighborSet v).ncard = 3)
    (M : Finset (Sym2 (Fin n))) (hM : (M : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    (hconn : ∀ S : Finset (Fin n), S.card < 3 →
      ((G.deleteEdges (M : Set (Sym2 (Fin n)))).induce ((S : Set (Fin n))ᶜ)).Connected) :
    M = ∅ := by
  classical
  by_contra hm
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hm
  revert he
  refine Sym2.inductionOn e ?_
  intro u v he
  have huv : G.Adj u v := hM he
  let H := G.deleteEdges (M : Set (Sym2 (Fin n)))
  let S := H.neighborFinset u
  have hv : v ∉ S := by
    intro hv
    have hv' : H.Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    exact (SimpleGraph.deleteEdges_adj.mp hv').2 he
  have hu : u ∉ S := by simp [S]
  have hsubset : insert v S ⊆ G.neighborFinset u := by
    refine Finset.insert_subset_iff.mpr ⟨by simpa using huv, ?_⟩
    intro w hw
    have hw' : H.Adj u w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    simpa using (SimpleGraph.deleteEdges_adj.mp hw').1
  have hcubic : (G.neighborFinset u).card = 3 := by
    rw [SimpleGraph.neighborFinset_def, ← Set.ncard_eq_toFinset_card']
    exact hdegree u
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_insert_of_notMem hv, hcubic] at hcard
  have hsmall : S.card < 3 := by omega
  have hlt : (insert u S).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_insert_of_notMem hu]
    simpa using (show S.card + 1 < n by omega)
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwS : w ∉ S := fun hh => hw (Finset.mem_insert_of_mem hh)
  have hwu : w ≠ u := fun h => hw (h ▸ Finset.mem_insert_self u S)
  let u' : ↑((S : Set (Fin n))ᶜ) := ⟨u, hu⟩
  let w' : ↑((S : Set (Fin n))ᶜ) := ⟨w, hwS⟩
  let : Nontrivial ↑((S : Set (Fin n))ᶜ) :=
    ⟨⟨w', u', fun heq => hwu (congrArg Subtype.val heq)⟩⟩
  obtain ⟨z, hz⟩ := (hconn S hsmall).preconnected.exists_adj_of_nontrivial u'
  apply z.property
  exact SimpleGraph.mem_neighborFinset _ _ _ |>.mpr hz


theorem wishpool_solution : wishpool_target_prop := by
  intro n G hdegree hG M hM
  exact empty_deletion_preserving_three_connectivity G hG.1 hdegree M hM.1.1 hM.2.2

import AdS5CFT4.Moduli.LLMMultiFluxCycles
import AdS5CFT4.Moduli.LLMFermionDroplet
/-! Relate the actual RR periods to contiguous occupied or missed
oscillator levels of a true finite Young diagram. Reuse the original
4/3 increasing-level mathematical dictionary only, not its physics.
The multi-ring classical color is still a sharp cell representation;
it is not identified with the finite-N smooth quantum one-body symbol. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux.Multi
open Real Set Filter Finset MeasureTheory
open AdS4CFT3.D4FluxHalfBPSFermiSea
open scoped Topology BigOperators
variable {ι:Type*}[DecidableEq ι]

theorem edge_strict {δ:ℝ}(hd:0<δ):StrictMono (edge δ):=by
  intro n m nm
  unfold edge
  apply Real.sqrt_lt_sqrt (by positivity)
  gcongr

structure Lattice (ι:Type*) where
  I:Finset ι
  first:ι→ℕ
  count:ι→ℕ
  positive:∀i∈I,0<count i
  separate:∀i∈I,∀j∈I,i≠j→first i+count i<first j ∨ first j+count j<first i
  nonempty:I.Nonempty

def levels (B:Lattice ι):Finset ℕ:=B.I.biUnion (fun i=>Finset.Ico (B.first i) (B.first i+B.count i))

def latticeBands (B:Lattice ι){δ:ℝ}(hd:0<δ):Bands ι where
  I:=B.I
  a:=fun i=>edge δ (B.first i)
  b:=fun i=>edge δ (B.first i+B.count i)
  positive:=fun i hi=>⟨sqrt_nonneg _,edge_strict hd (Nat.lt_add_of_pos_right (B.positive i hi))⟩
  separate:=by
    intro i hi j hj ne
    rcases B.separate i hi j hj ne with l|r
    · exact .inl (edge_strict hd l)
    · exact .inr (edge_strict hd r)
  nonempty:=B.nonempty

theorem level_member (B:Lattice ι)(k:ℕ):
    k∈levels B ↔ ∃i∈B.I,B.first i≤k ∧ k<B.first i+B.count i:=by
  simp [levels]

theorem level_disjoint (B:Lattice ι):
    (B.I:Set ι).PairwiseDisjoint (fun i=>Finset.Ico (B.first i) (B.first i+B.count i)):=by
  intro i hi j hj ne
  apply Finset.disjoint_left.mpr
  intro k x y
  obtain ⟨l'u,u'u⟩:=Finset.mem_Ico.mp x
  obtain ⟨l'v,u'v⟩:=Finset.mem_Ico.mp y
  rcases B.separate i hi j hj ne with l|r <;>omega

theorem level_count (B:Lattice ι):(levels B).card=∑i∈B.I,B.count i:=by
  rw [levels,Finset.card_biUnion (level_disjoint B)]
  simp

theorem cell_tiling {δ:ℝ}(hd:0<δ)(K N:ℕ)(r:ℝ):
    (∃k:ℕ,K≤k ∧ k<K+N ∧ edge δ k≤r ∧ r<edge δ (k+1)) ↔
      edge δ K≤r ∧ r<edge δ (K+N):=by
  induction N with
  | zero=>
    simp only [Nat.add_zero]
    constructor
    · rintro ⟨k,l,u,_,_⟩;omega
    · rintro ⟨lo,hi⟩;exact (not_lt_of_ge lo hi).elim
  | succ n ih=>
    constructor
    · rintro ⟨k,l,u,lo,hi⟩
      exact ⟨(edge_le hd l).trans lo,hi.trans_le (edge_le hd (by omega))⟩
    · rintro ⟨lo,hi⟩
      by_cases c:r<edge δ (K+n)
      · obtain ⟨k,l,u,a,b⟩:=ih.mpr ⟨lo,c⟩
        exact ⟨k,l,by omega,a,b⟩
      · exact ⟨K+n,by omega,by omega,le_of_not_gt c,by simpa [Nat.add_assoc] using hi⟩

theorem actual_color (B:Lattice ι){δ:ℝ}(hd:0<δ){N:ℕ}(m:GNO N)
    (occ:Finset.univ.image (fill m).val=levels B):
    occupied δ (fill m)=(latticeBands B hd).black:=by
  ext w
  simp only [occupied,Set.mem_iUnion,Bands.black,annulus,cell,Set.mem_setOf_eq]
  constructor
  · rintro ⟨i,lo,hi⟩
    have mem:(fill m).val i∈levels B:=by rw [←occ];exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j,hj,l,u⟩:=(level_member B _).mp mem
    have c:edge δ (B.first j)≤‖w‖ ∧ ‖w‖<edge δ (B.first j+B.count j):=
      (cell_tiling hd _ _ ‖w‖).mp ⟨(fill m).val i,l,u,lo,hi⟩
    exact ⟨j,hj,c⟩
  · rintro ⟨j,hj,c⟩
    obtain ⟨k,l,u,lo,hi⟩:=(cell_tiling hd (B.first j) (B.count j) ‖w‖).mpr c
    have mem:= (level_member B k).mpr ⟨j,hj,l,u⟩
    rw [←occ] at mem
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp mem
    exact ⟨i,by rwa [eq],by rwa [eq]⟩

theorem physical_black_count (B:Lattice ι){gs α:ℝ}(gsp:0<gs)(ap:0<α)
    (i:ι)(hi:i∈B.I):
    let P:=latticeBands B (show 0<2*π*gs*α^2 by positivity)
    Tendsto (measuredPeriod P (blackCycle P i hi) gs) (𝓝[>]0)
      (𝓝 ((2*π)^4*α^2*(B.count i))):=by
  dsimp only
  apply quantized_levels _ _ gsp ap (B.first i) (B.count i) <;>rfl

/-- A bounded white gap at lattice levels K,...,K+M−1 is truly
empty in the selected finite occupation set. This includes K=0. -/
theorem gap_levels_empty (B:Lattice ι){δ:ℝ}(hd:0<δ)(G:Gap (latticeBands B hd))
    (K M:ℕ)(lo:G.lo=edge δ K)(hi:G.hi=edge δ (K+M)):
    Disjoint (levels B) (Finset.Ico K (K+M)):=by
  apply Finset.disjoint_left.mpr
  intro k mem gap
  obtain ⟨i,hi',l,u⟩:=(level_member B _).mp mem
  obtain ⟨a,b⟩:=Finset.mem_Ico.mp gap
  let r:ℝ:=(edge δ k+edge δ (k+1))/2
  have q:edge δ k<r ∧ r<edge δ (k+1):=by
    have d:=edge_strict hd (Nat.lt_succ_self k)
    dsimp [r]
    constructor <;>linarith
  have inside:r∈Ioo G.lo G.hi:=by
    rw [lo,hi]
    exact ⟨(edge_le hd a).trans_lt q.1,q.2.trans_le (edge_le hd (by omega))⟩
  rcases G.empty r inside i hi' with L|R
  · exact (not_lt_of_ge ((edge_le hd l).trans q.1.le)) L
  · exact (not_lt_of_ge (q.2.trans_le (edge_le hd (by omega))).le) R

theorem physical_white_count (B:Lattice ι){gs α:ℝ}(gsp:0<gs)(ap:0<α)
    (K M:ℕ)
    (G:Gap (latticeBands B (show 0<2*π*gs*α^2 by positivity)))
    (lo:G.lo=edge (2*π*gs*α^2) K)(hi:G.hi=edge (2*π*gs*α^2) (K+M)):
    Disjoint (levels B) (Finset.Ico K (K+M)) ∧
    (Finset.Ico K (K+M)).card=M ∧
    Tendsto (measuredPeriod _ (whiteCycle _ G) gs) (𝓝[>]0)
      (𝓝 ((2*π)^4*α^2*M)):=by
  refine ⟨gap_levels_empty B (by positivity) G K M lo hi,by simp,?_⟩
  exact quantized_levels _ _ gsp ap K M lo hi

#print axioms actual_color
#print axioms level_count
#print axioms physical_black_count
#print axioms physical_white_count
end AdS5CFT4.Moduli.LLM.Flux.Multi

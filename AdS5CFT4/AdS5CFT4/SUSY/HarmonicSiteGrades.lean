import AdS5CFT4.SUSY.HarmonicSiteOccupations
/-! Site and pair grading identities in the actual normalized
Bargmann and exterior occupation spaces; derive the per-site
physical central condition from the literal pair projector. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical BigOperators
local instance gradesOrder : LinearOrder (Bool×Fin 4) := LinearOrder.lift' (Fintype.equivFin (Bool×Fin 4)) (Fintype.equivFin _).injective

lemma sum_readFer {A:Type*} [AddCommMonoid A] (s:Finset (Bool×Fin 4)) (f:Bool×Fin 4→A):
    (∑k:Fin s.card,f (readFer s k))=∑q∈s,f q := by
  let F:=readFer s
  apply sum_bij (fun k _=>F k)
  · intro k _
    change readFer s k∈s
    unfold readFer
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨k,rfl⟩
  · intro k _ l _ H
    unfold F readFer at H
    exact (Set.powersetCard.ofFinEmbEquiv.symm _).injective H
  · intro q H
    obtain ⟨k,E⟩:q∈Set.range (readFer s):=by
      unfold readFer
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr H
    exact ⟨k,mem_univ _,E⟩
  · intros; rfl

lemma weight_bos_site (s:Bool) (o:Occ):
    (∑q∈o.1.support,bSign s q*(o.1 q:ℤ))=
      (∑q:Fin 2,((siteRead s o).1 (.inl q):ℤ))-
      (∑q:Fin 2,((siteRead s o).1 (.inr q):ℤ)) := by
  rw [show (∑q∈o.1.support,bSign s q*(o.1 q:ℤ))=∑q:Bool×BI,bSign s q*(o.1 q:ℤ) from by
    apply sum_subset (subset_univ _)
    intro q _ H
    simp [Finsupp.notMem_support_iff.mp H]]
  rw [Fintype.sum_prod_type]
  cases s <;> simp [bSign,siteRead,Fintype.sum_bool,Fintype.sum_sum_type,sub_eq_add_neg,sum_neg_distrib]

lemma siteFermions_read (s:Bool) (o:Occ):
    siteFermions (siteRead s o)=∑q:Fin 4,if (s,q)∈o.2 then 1 else 0 := by
  rw [←sum_filter]
  simp [siteFermions,siteRead]

lemma weight_fer_site (s:Bool) (o:Occ):
    (∑k:Fin o.2.card,fSign s (readFer o.2 k))=(siteFermions (siteRead s o):ℤ) := by
  rw [sum_readFer]
  have E:(∑q∈o.2,fSign s q)=∑q:Bool×Fin 4,if q∈o.2 then fSign s q else 0 := by
    rw [←sum_filter]
    simp
  rw [E,Fintype.sum_prod_type]
  rw [siteFermions_read,Nat.cast_sum]
  cases s <;> simp [fSign,Fintype.sum_bool]

theorem site_weight_read (s:Bool) (o:Occ):weightExp s o=siteWeight (siteRead s o) := by
  rw [weightExp,weight_bos_site,weight_fer_site,siteWeight]

lemma pair_fermion_count (o:Occ):o.2.card=siteFermions (siteRead false o)+siteFermions (siteRead true o):=by
  have E:o.2.card=∑q:Bool×Fin 4,if q∈o.2 then 1 else 0:=by
    rw [←sum_filter]
    simp
  rw [E,Fintype.sum_prod_type]
  simp [siteFermions_read,Fintype.sum_bool,add_comm]

theorem pair_degree_read (o:Occ):degree o=siteDegree (siteRead false o)+siteDegree (siteRead true o):=by
  rw [actual_degree,pair_fermion_count,show (∑q∈o.1.support,o.1 q)=∑q:Bool×BI,o.1 q from by
    apply sum_subset (subset_univ _)
    intro q _ H
    exact Finsupp.notMem_support_iff.mp H,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [siteDegree,siteRead,siteFermions]
  omega

#print axioms site_weight_read
#print axioms pair_degree_read
#print axioms pair_fermion_count
end AdS5CFT4.SUSY.HarmonicPair

import AdS5CFT4.SUSY.HarmonicSiteProductPhase
/-! Exterior occupation vector under the actual full mixed
Gram relabeling: positive one-mode normalizations multiply,
with exactly a real ± ordering phase. This derives the free
fermionic unit occupation norm rather than assigning it. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical BigOperators
local instance normTransportOrder : LinearOrder (Bool×Fin 4):=LinearOrder.lift'
    (Fintype.equivFin (Bool×Fin 4)) (Fintype.equivFin _).injective

def mappedIndex:(Bool×Fin 4)≃DerivativeFermion.Ix 8 1:=
  fIndex.trans (DerivativeFermion.ixEquiv 8 1)

lemma pair_exterior_single (q:Bool×Fin 4):
    exteriorBasis {q}=ExteriorAlgebra.ι ℂ (basisV q.1 q.2) := by
  rw [fer_basis_read]
  have Q:readFer {q} = fun _=>q:=by
    funext i
    have H:readFer {q} i∈({q}:Finset (Bool×Fin 4)):=(readFer_range _ _).mpr ⟨i,rfl⟩
    exact mem_singleton.mp H
  rw [Q]
  change ExteriorAlgebra.ιMulti ℂ 1 (fun _=>basisV q.1 q.2)=_
  rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one]

lemma pair_exterior_empty:exteriorBasis ∅=1 := by
  rw [fer_basis_read]
  exact ExteriorAlgebra.ιMulti_zero_apply _

lemma pair_exterior_insert (q:Bool×Fin 4) (s:Finset (Bool×Fin 4)) (H:q∉s):
    ∃e:ℂ,(e=1∨e= -1)∧
    ExteriorAlgebra.ι ℂ (basisV q.1 q.2)*exteriorBasis s=e • exteriorBasis (Insert.insert q s) := by
  let p:Set.powersetCard (Bool×Fin 4) 1:=⟨{q},by simp⟩
  let t:Set.powersetCard (Bool×Fin 4) s.card:=⟨s,rfl⟩
  have J:Disjoint p.val t.val:=by simp [p,t,H]
  have E:=ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℂ (Bool×Fin 4)) p t J
  let e:ℤˣ:=(Set.powersetCard.permOfDisjoint J).sign
  have U:(Set.powersetCard.disjUnion J).val=Insert.insert q s := by
    change p.val.disjUnion t.val J=_
    simp [p,t,disjUnion_eq_union]
  change exteriorBasis {q}*exteriorBasis s=e • exteriorBasis (Set.powersetCard.disjUnion J).val at E
  rw [U,pair_exterior_single] at E
  obtain h|h:=Int.units_eq_one_or e
  · exact ⟨1,Or.inl rfl,by simpa [h] using E⟩
  · exact ⟨-1,Or.inr rfl,by simpa [h] using E⟩

lemma fEq_empty:fEq (exteriorBasis ∅)=DerivativeFermion.ebasis 8 1 ∅ := by
  rw [pair_exterior_empty,fEq_one]
  symm
  unfold DerivativeFermion.ebasis
  rw [ExteriorAlgebra.basis_apply]
  exact ExteriorAlgebra.ιMulti_zero_apply _

theorem mapped_exterior_basis (s:Finset (Bool×Fin 4)):
    ∃e:ℂ,(e=1∨e= -1)∧fEq (exteriorBasis s)=
      (e * (∏q∈s,fs (fIndex q))) • (DerivativeFermion.ebasis 8 1 (s.map mappedIndex.toEmbedding)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Or.inl rfl,by simpa using fEq_empty⟩
  | @insert q s H IH =>
    obtain ⟨e,he,E⟩:=IH
    obtain ⟨d,hd,D⟩:=pair_exterior_insert q s H
    have A:mappedIndex q∉s.map mappedIndex.toEmbedding:=by simp [H]
    obtain ⟨c,hc,C⟩:=DerivativeFermion.C_basis_absent (mappedIndex q) (s.map mappedIndex.toEmbedding) A
    have J:(DerivativeFermion.ixEquiv 8 1).symm (mappedIndex q)=fIndex q:=by simp [mappedIndex]
    rw [J] at C
    have U:=congrArg fEq D
    rw [fEq_mul,fEq_letter,E,map_smul,smul_mul_assoc,mul_smul_comm,C,
      smul_smul,smul_smul] at U
    have T:(d*e*c:ℂ)=1∨d*e*c= -1:=by
      rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> rcases hc with rfl|rfl <;> norm_num
    refine ⟨d*e*c,T,?_⟩
    have DD:d*d=1:=by rcases hd with rfl|rfl <;> norm_num
    rw [prod_insert H,Finset.map_insert]
    calc
      _=d • (d • fEq (exteriorBasis (Insert.insert q s))) := by rw [smul_smul,DD,one_smul]
      _=_ := by
        rw [←U,smul_smul]
        congr 1
        ring

#print axioms mapped_exterior_basis
end AdS5CFT4.SUSY.HarmonicPair

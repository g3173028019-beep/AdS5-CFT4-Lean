import AdS5CFT4.SUSY.SingletonFermionAdjoints
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn
/-! Exact integer signs of the already existing four-label
ordered exterior basis. Use the actual sorted basis product and
anticommutation, not an arbitrary orientation for Fock states. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset Set Set.powersetCard
def signInt(a:Fin 4)(s:Finset (Fin 4)):ℤ:=if a∈s then 0 else (-1)^((s.filter (·<a)).card)
def mkF(a:Fin 4):Multiplet:=ExteriorAlgebra.ι ℂ (rBasis a)
def wp(l:List (Fin 4)):Multiplet:=(l.map mkF).prod
lemma wp_nil:wp []=1:=rfl
lemma wp_cons(a:Fin 4)(l:List (Fin 4)):wp (a::l)=mkF a*wp l:=rfl
lemma actual_sorted_basis(s:Finset (Fin 4)):oneParticleBasis s=wp s.sort:=by
 let p:Set.powersetCard (Fin 4) s.card:=⟨s,rfl⟩
 change oneParticleBasis p=_
 unfold oneParticleBasis
 rw [ExteriorAlgebra.basis_apply_powersetCard]
 change ExteriorAlgebra.ιMulti ℂ s.card ((Pi.basisFun ℂ (Fin 4)) ∘ ofFinEmbEquiv.symm p)=_
 rw [ExteriorAlgebra.ιMulti_apply]
 unfold wp
 congr 1
 apply List.ext_getElem
 · simp
 · intro i hi hj
   simp [ofFinEmbEquiv_symm_apply,p,mkF,rBasis]
   let j:Fin s.card:=⟨i,by simpa using hi⟩
   change (Pi.single (s.orderEmbOfFin rfl j) (1:ℂ):RVector)=(Pi.single (s.sort[i]'(by simpa using hj)) (1:ℂ):RVector)
   exact congrArg (fun a:Fin 4=>(Pi.single a (1:ℂ):RVector)) (Finset.orderEmbOfFin_apply s rfl j)
def beforeCount(a:Fin 4):List (Fin 4)→ℕ
 | []=>0
 | b::l=>if a≤b then 0 else beforeCount a l+1
lemma actual_anticomm(a b:Fin 4):mkF a*mkF b= -(mkF b*mkF a):=
 eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
theorem insertion_product(a:Fin 4)(l:List (Fin 4)):
 mkF a*wp l=((-1:ℂ)^beforeCount a l) • wp (List.orderedInsert (·≤·) a l):=by
 induction l with
 | nil=>simp [wp,wp_nil,beforeCount]
 | cons b l ih=>
   by_cases h:a≤b
   · simp [beforeCount,h,wp_cons]
   · rw [beforeCount,if_neg h,List.orderedInsert_cons,if_neg h,wp_cons,wp_cons,←mul_assoc,actual_anticomm a b,neg_mul,mul_assoc,ih,mul_smul_comm,←neg_smul,pow_succ]
     congr 1
     ring
lemma beforeCount_filter(a:Fin 4)(l:List (Fin 4))(hs:l.Pairwise (·≤·)):
 beforeCount a l=(l.filter (fun b=>b<a)).length:=by
 induction l with
 | nil=>rfl
 | cons b l ih=>
   by_cases h:a≤b
   · have H:(l.filter (fun c=>c<a))=[]:=by
       apply List.filter_eq_nil_iff.mpr
       intro c hc
       have B:b≤c:=(List.pairwise_cons.mp hs).1 c hc
       simp [not_lt_of_ge (h.trans B)]
     simp [beforeCount,h,not_lt_of_ge h,H]
   · have H:b<a:=lt_of_not_ge h
     simp [beforeCount,h,H,ih (List.pairwise_cons.mp hs).2]
lemma insertion_read(a:Fin 4)(s:Finset (Fin 4))(h:a∉s):
 (Insert.insert a s).sort=List.orderedInsert (·≤·) a s.sort∧
 beforeCount a s.sort=(s.filter (·<a)).card:=by
 have HS:(s.sort).Pairwise (·≤·):=Finset.pairwise_sort _ _
 let l:=List.orderedInsert (·≤·) a s.sort
 have HP:l.Perm (a::s.sort):=List.perm_orderedInsert _ _ _
 have HN:l.Nodup:=HP.nodup_iff.mpr (by simp [Finset.sort_nodup,Finset.mem_sort,h])
 have HF:l.toFinset=Insert.insert a s:=by
   ext b
   simp [l,List.mem_orderedInsert,Finset.mem_sort]
 constructor
 · rw [←HF]
   exact (List.toFinset_sort (·≤·) HN).mpr (HS.orderedInsert a _)
 · rw [beforeCount_filter _ _ HS]
   rw [←List.toFinset_card_of_nodup ((Finset.sort_nodup s (·≤·)).filter _),←List.filter_toFinset,Finset.sort_toFinset]
theorem actual_sign_int(a:Fin 4)(s:Finset (Fin 4)):fermSign a s=(signInt a s:ℂ):=by
 by_cases h:a∈s
 · rw [fermSign_present a s h];simp [signInt,h]
 · have E: wedge (rBasis a) (oneParticleBasis s)=(signInt a s:ℂ) • oneParticleBasis (Insert.insert a s):=by
    rw [actual_sorted_basis,actual_sorted_basis]
    change mkF a*wp s.sort=_
    rw [insertion_product,←(insertion_read a s h).1,(insertion_read a s h).2]
    simp [signInt,h]
   exact (smul_left_injective ℂ (oneParticleBasis.ne_zero (Insert.insert a s))) ((fermSign_absent a s h).2.symm.trans E)
#print axioms actual_sorted_basis
#print axioms insertion_product
#print axioms actual_sign_int
end AdS5CFT4.SUSY.Singleton.Stress

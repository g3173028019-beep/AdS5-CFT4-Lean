import AdS5CFT4.SUSY.SingletonBilinear
import AdS5CFT4.SUSY.SingletonNumberBasis

/-! The actual central gl(4|4) trace is −2C. All its bilinears
preserve the honest C=0 submodule. The identity matrix generator
is therefore killed on this submodule before any physical
projective identification. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def centerTrace:Op:=∑ i:SI,E i i

lemma xor_self(p:Bool):xor p p=false:=by cases p <;>rfl

private theorem trace_aux{A:Type*}[Ring A](F:SI→SI→A)(k l:SI)
 (H:∀i:SI,F i i*F k l-F k l*F i i=
      (if i=k then F i l else 0)-(if l=i then F k i else 0)):
 (∑i:SI,F i i)*F k l=F k l*(∑i:SI,F i i):=by
 apply sub_eq_zero.mp
 rw [sum_mul,mul_sum,←sum_sub_distrib]
 simp_rw [H,sum_sub_distrib]
 simp [eq_comm]

theorem trace_comm(k l:SI):centerTrace*E k l=E k l*centerTrace:=by
 apply trace_aux E k l
 intro i
 simpa [xor_self,signed,Canonical.signed] using gl_bracket i i k l

private lemma end_mul_neg(f g:Op):f*(-g)= -(f*g):=by
 apply LinearMap.ext
 intro x
 change f (-(g x))= -(f (g x))
 exact map_neg f _

theorem E_a(i j:Fin 2):E (aIdx i) (aIdx j)=bCreate (.inl i)*bAnnih (.inl j):=rfl
theorem E_b(i j:Fin 2):E (bIdx i) (bIdx j)= -(bAnnih (.inr i)*bCreate (.inr j)):=by
 change bAnnih (.inr i)* -bCreate (.inr j)=_
 exact end_mul_neg (bAnnih (.inr i)) (bCreate (.inr j))
theorem E_c(i j:Fin 4):E (cIdx i) (cIdx j)=fCreate i*fAnnih j:=rfl

theorem E_b_diag(i:Fin 2):E (bIdx i) (bIdx i)= -(bosNum (.inr i))-1:=by
 rw [E_b,bosNum]
 have H:bAnnih (.inr i)*bCreate (.inr i)-bCreate (.inr i)*bAnnih (.inr i)=(1:Op):=by
  simpa using bos_CCR (.inr i) (.inr i)
 rw [←H]
 abel

theorem trace_read:centerTrace=aTotal-bTotal+cTotal-2:=by
 unfold centerTrace
 rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
 change (∑i:Fin 2,E (aIdx i) (aIdx i))+(∑i:Fin 2,E (bIdx i) (bIdx i))+
  (∑i:Fin 4,E (cIdx i) (cIdx i))=_
 simp only [Fin.sum_univ_two,Fin.sum_univ_four,E_a,E_b_diag,E_c]
 unfold aTotal bTotal cTotal bosNum
 simp only [Fin.sum_univ_two,Fin.sum_univ_four]
 rw [←(one_add_one_eq_two : (1:Op)+1=2)]
 abel

theorem central_trace:centerTrace=(-2:ℂ) • central:=by
 rw [trace_read,central]
 apply LinearMap.ext
 intro v
 simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
   Module.End.ofNat_apply,Module.End.one_apply,two_nsmul,smul_add,smul_sub,smul_smul]
 norm_num [neg_smul,two_smul]

 abel

theorem central_comm(k l:SI):central*E k l=E k l*central:=by
 have H:=trace_comm k l
 rw [central_trace,smul_mul_assoc,mul_smul_comm] at H
 exact (smul_right_injective Op (by norm_num :(-2:ℂ)≠0)) H

def physicalSpace:Submodule ℂ Fock:=LinearMap.ker central

theorem E_preserves(i j:SI)(v:physicalSpace):
 E i j (v:Fock)∈physicalSpace:=by
 change central (E i j v)=0
 change (central*E i j) (v:Fock)=0
 rw [central_comm,Module.End.mul_apply]
 have H:central (v:Fock)=0:=v.property
 rw [H,map_zero]

def Ephys(i j:SI):Module.End ℂ physicalSpace:=
 (E i j).restrict (fun v hv=>E_preserves i j ⟨v,hv⟩)

theorem physical_trace_zero: (∑ i:SI,Ephys i i)=0:=by
 apply LinearMap.ext
 intro v
 apply Subtype.ext
 change (↑((∑ i:SI,Ephys i i) v):Fock)=0
 simp only [LinearMap.sum_apply,Submodule.coe_sum,Ephys,LinearMap.restrict_apply]
 change (∑i:SI,E i i (v:Fock))=0
 rw [←LinearMap.sum_apply,←centerTrace,central_trace,LinearMap.smul_apply]
 have H:central (v:Fock)=0:=v.property
 rw [H,smul_zero]

/-- The translation/supercharge dictionary in the same matrix
convention (the b-related negative matrix entries are explicit). -/
theorem physical_generators(i j:Fin 2)(a:Fin 4):
 -E (aIdx i) (bIdx j)=bCreate (.inl i)*bCreate (.inr j) ∧
 E (bIdx j) (aIdx i)=bAnnih (.inr j)*bAnnih (.inl i) ∧
 E (aIdx i) (cIdx a)=bCreate (.inl i)*fAnnih a ∧
 E (cIdx a) (aIdx i)=fCreate a*bAnnih (.inl i) ∧
 -E (cIdx a) (bIdx j)=fCreate a*bCreate (.inr j) ∧
 E (bIdx j) (cIdx a)=bAnnih (.inr j)*fAnnih a:=by
 refine ⟨?_,rfl,rfl,rfl,?_,rfl⟩
 · change -(bCreate (.inl i)* -bCreate (.inr j))=_
   rw [end_mul_neg (bCreate (.inl i)) (bCreate (.inr j))]
   apply LinearMap.ext;intro x
   simp only [LinearMap.neg_apply,neg_neg]
 · change -(fCreate a* -bCreate (.inr j))=_
   rw [end_mul_neg (fCreate a) (bCreate (.inr j))]
   apply LinearMap.ext;intro x
   simp only [LinearMap.neg_apply,neg_neg]

#print axioms trace_comm
#print axioms central_trace
#print axioms E_preserves
#print axioms physical_trace_zero
#print axioms physical_generators
end AdS5CFT4.SUSY.Singleton

import AdS5CFT4.SUSY.StressDoubletonCurrentRead
/-! All eight active odd generators above the selected half-BPS
highest scalar, measured by actual Fock occupations. The killed
half was established on the true primary; the surviving half
is proved independent by dual tensor coordinates, not counted
from a presumed shortened multiplet. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
abbrev Active:=(Fin 2×Fin 2)⊕(Fin 2×Fin 2)
def firstFlavor(a:Fin 2):Fin 4:=Fin.castAdd 2 a
def lastFlavor(a:Fin 2):Fin 4:=Fin.natAdd 2 a
lemma first_mem(a:Fin 2):firstFlavor a∈labels:=by fin_cases a <;>decide
lemma last_absent(a:Fin 2):lastFlavor a∉labels:=by fin_cases a <;>decide
def activeOcc:Active→Occupation
 | .inl (i,a)=>(aStep i,labels.erase (firstFlavor a))
 | .inr (i,a)=>(bStep i,Insert.insert (lastFlavor a) labels)
def activeSign:Active→ℂ
 | .inl (_,a)=>fermSign (firstFlavor a) (labels.erase (firstFlavor a))
 | .inr (_,a)=>fermSign (lastFlavor a) labels
def activeOp:Active→Op
 | .inl (i,a)=>Q i (firstFlavor a)
 | .inr (i,a)=>Qbar i (lastFlavor a)
def activeState(e:Active):DoubleFock:=oddTwo (activeOp e) primary
lemma active_sign_ne(e:Active):activeSign e≠0:=by
 rcases e with ⟨i,a⟩|⟨i,a⟩
 · exact fermSign_ne _ _ (notMem_erase _ _)
 · exact fermSign_ne _ _ (last_absent a)
lemma active_site(e:Active):activeOp e Z=activeSign e • basis (activeOcc e):=by
 rcases e with ⟨i,a⟩|⟨i,a⟩
 · change Q i (firstFlavor a) Z=_
   unfold Q Z
   rw [Module.End.mul_apply,fAnnih_basis_present _ _ _ (first_mem a),map_smul,create_basis,zero_add]
   rfl
 · change Qbar i (lastFlavor a) Z=_
   unfold Z
   rw [Qbar_basis _ _ _ _ (last_absent a),zero_add]
   rfl
theorem actual_active_state(e:Active):
 activeState e=activeSign e • (doubleBasis (activeOcc e,scalarOcc)+doubleBasis (scalarOcc,activeOcc e)):=by
 rw [activeState,primary,oddTwo_read,Z_even,active_site,z_occ,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,pair_basis,pair_basis,smul_add]
lemma occ_ne_scalar(e:Active):activeOcc e≠scalarOcc:=by
 rcases e with ⟨i,a⟩|⟨i,a⟩
 · intro H
   have E:=congrArg (fun s:Occupation=>s.1 (.inl i)) H
   simp [activeOcc,scalarOcc,aStep,Finsupp.single_apply] at E
 · intro H
   have E:=congrArg (fun s:Occupation=>s.1 (.inr i)) H
   simp [activeOcc,scalarOcc,bStep,Finsupp.single_apply] at E
lemma erase_flavor_inj:Function.Injective (fun a:Fin 2=>labels.erase (firstFlavor a)):=by
 intro a b h
 fin_cases a <;>fin_cases b <;>simp [labels,firstFlavor] at h ⊢
 all_goals exact (by decide : ¬ _) h
lemma insert_flavor_inj:Function.Injective (fun a:Fin 2=>Insert.insert (lastFlavor a) labels):=by
 intro a b h
 fin_cases a <;>fin_cases b <;>simp [labels,lastFlavor] at h ⊢
 all_goals exact (by decide : ¬ _) h
lemma active_occ_inj:Function.Injective activeOcc:=by
 rintro (⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩) h
 · have E:=congrArg (fun t:Occupation=>t.1 (.inl i)) h
   have I:i=j:=by
    by_contra H
    simp [activeOcc,aStep,Finsupp.single_apply,H,Ne.symm H] at E
   have A:a=b:=erase_flavor_inj (congrArg Prod.snd h)
   subst j;subst b;rfl
 · have E:=congrArg (fun t:Occupation=>t.1 (.inl i)) h
   simp [activeOcc,aStep,bStep,Finsupp.single_apply] at E
 · have E:=congrArg (fun t:Occupation=>t.1 (.inr i)) h
   simp [activeOcc,aStep,bStep,Finsupp.single_apply] at E
 · have E:=congrArg (fun t:Occupation=>t.1 (.inr i)) h
   have I:i=j:=by
    by_contra H
    simp [activeOcc,bStep,Finsupp.single_apply,H,Ne.symm H] at E
   have A:a=b:=insert_flavor_inj (congrArg Prod.snd h)
   subst j;subst b;rfl
lemma active_coord(e f:Active):
 doubleCoord (activeOcc e,scalarOcc) (activeState f)=if f=e then activeSign e else 0:=by
 rw [actual_active_state,map_smul,map_add,doubleCoord_basis,doubleCoord_basis]
 by_cases H:f=e
 · subst f;simp [Prod.mk.injEq,occ_ne_scalar e,Ne.symm (occ_ne_scalar e)]
 · have E:activeOcc f≠activeOcc e:=fun K=>H (active_occ_inj K)
   simp [Prod.mk.injEq,H,E,occ_ne_scalar f,occ_ne_scalar e,Ne.symm (occ_ne_scalar e)]
def activeExpansion:(Active→ℂ)→ₗ[ℂ] DoubleFock where
 toFun c:=∑e,c e • activeState e
 map_add' c d:=by simp [add_smul,sum_add_distrib]
 map_smul' k c:=by simp [Pi.smul_apply,smul_eq_mul,smul_smul,smul_sum]
theorem active_expansion_coord(c:Active→ℂ)(e:Active):
 doubleCoord (activeOcc e,scalarOcc) (activeExpansion c)=c e*activeSign e:=by
 unfold activeExpansion
 simp only [LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,active_coord,smul_eq_mul]
 rw [sum_eq_single e]
 · simp
 · intro j hj H;simp [H]
 · simp
theorem active_expansion_inj:Function.Injective activeExpansion:=by
 intro c d H
 funext e
 have E:=congrArg (doubleCoord (activeOcc e,scalarOcc)) H
 rw [active_expansion_coord,active_expansion_coord] at E
 exact mul_right_cancel₀ (active_sign_ne e) E
theorem active_rank:Module.finrank ℂ (LinearMap.range activeExpansion)=8:=by
 rw [←(LinearEquiv.ofInjective activeExpansion active_expansion_inj).finrank_eq]
 simp
#print axioms actual_active_state
#print axioms active_expansion_inj
#print axioms active_rank
end AdS5CFT4.SUSY.Singleton.Stress

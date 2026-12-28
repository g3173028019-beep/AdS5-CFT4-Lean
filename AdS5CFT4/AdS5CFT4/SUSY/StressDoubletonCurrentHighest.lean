import AdS5CFT4.SUSY.StressDoubletonCurrentRead
/-! True compact highest R-root equations for the mixed two-charge
conformal primary. The scalar antisymmetric derivative and the
gaugino pair are both produced by the actual graded Q action;
the remaining positive SU4 root acts by cancelling two terms. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
lemma Rneutral(a b:Fin 4)(m:BI→₀ℕ)(s:Finset (Fin 4))(h:a<b)(hs:b∉s∨a∈s):
 R a b (basis (m,s))=0:=by
 unfold R
 rw [if_neg h.ne,LinearMap.sub_apply,LinearMap.zero_apply,sub_zero]
 change fCreate a (fAnnih b (basis (m,s)))=0
 by_cases H:b∈s
 · have A:a∈s:=hs.resolve_left (fun H'=>H' H)
   have H':a∈s.erase b:=Finset.mem_erase.mpr ⟨h.ne,A⟩
   rw [fAnnih_basis_present b _ _ H,map_smul,fCreate_basis,fermSign_present a _ H',zero_smul,smul_zero]
 · rw [fAnnih_basis_absent b _ _ H,map_zero]
lemma neutral_Z(a b:Fin 4)(h:a<b):b∉labels∨a∈labels:=by
 fin_cases a <;>fin_cases b <;>simp [labels] at h ⊢
lemma neutral_left(a b:Fin 4)(h:a<b):b∉leftLabels∨a∈leftLabels:=by
 fin_cases a <;>fin_cases b <;>simp [leftLabels] at h ⊢
lemma neutral_right(a b:Fin 4)(h:a<b):b∉rightLabels∨a∈rightLabels:=by
 fin_cases a <;>fin_cases b <;>simp [rightLabels] at h ⊢
lemma neutral_shifted(a b:Fin 4)(h:a<b)(hs:¬(a=1∧b=2)):b∉shiftedLabels∨a∈shiftedLabels:=by
 fin_cases a <;>fin_cases b <;>simp [shiftedLabels] at h hs ⊢
lemma shifted_raise(a b:Fin 4)(h:a<b)(m:BI→₀ℕ):
 R a b (basis (m,shiftedLabels))=if a=1∧b=2 then (ε3*ε1) • basis (m,labels) else 0:=by
 by_cases E:a=1∧b=2
 · obtain ⟨rfl,rfl⟩:=E
   rw [if_pos (by simp),R_swap _ _ _ _ (by decide) (by decide),
     show shiftedLabels.erase 2=leftLabels by decide,show Insert.insert (1:Fin 4) leftLabels=labels by decide]
   rfl
 · rw [if_neg E,Rneutral _ _ _ _ h (neutral_shifted _ _ h E)]
lemma eps_cancel:(ε1*ε3)*(ε3*ε1)=1:=by
 rcases eps1_sign with h1|h1 <;>rcases eps3_sign with h3|h3 <;>norm_num [h1,h3]
theorem Y_raise(a b:Fin 4)(h:a<b):R a b Y=if a=1∧b=2 then Z else 0:=by
 rw [shifted_read,map_smul,shifted_raise _ _ h]
 split
 · rw [smul_smul,eps_cancel,one_smul,Z]
 · simp
theorem DY_raise(a b:Fin 4)(h:a<b):R a b DY=if a=1∧b=2 then DZ else 0:=by
 rw [dy_read,map_smul,shifted_raise _ _ h]
 split
 · rw [smul_smul,eps_cancel,one_smul,dz_read]
 · simp
lemma DZ_raise(a b:Fin 4)(h:a<b):R a b DZ=0:=by
 rw [dz_read,Rneutral _ _ _ _ h (neutral_Z _ _ h)]
lemma left_raise(a b:Fin 4)(h:a<b):R a b leftF=0:=by
 rw [left_read,map_smul,Rneutral _ _ _ _ h (neutral_left _ _ h),smul_zero]
lemma right_raise(a b:Fin 4)(h:a<b):R a b rightF=0:=by
 rw [right_read,map_smul,Rneutral _ _ _ _ h (neutral_right _ _ h),smul_zero]
theorem actual_current_highest_R(a b:Fin 4)(h:a<b):
 doubleOp (R a b) currentPrimary=0:=by
 rw [actual_primary_combination]
 simp only [map_add,map_sub,map_smul,evenTwo_read,Z_Rraise a b h,DZ_raise a b h,
   left_raise a b h,right_raise a b h,Y_raise a b h,DY_raise a b h,
   TensorProduct.zero_tmul,TensorProduct.tmul_zero,add_zero,zero_add,sub_zero]
 split <;>simp <;>abel <;>simp
#print axioms Y_raise
#print axioms actual_current_highest_R
end AdS5CFT4.SUSY.Singleton.Stress

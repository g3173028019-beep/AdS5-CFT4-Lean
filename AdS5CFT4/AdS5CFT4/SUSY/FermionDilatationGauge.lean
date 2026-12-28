import AdS5CFT4.SUSY.FermionDilatationCAR
/-! Gauge and degree derivations in the actual selected fermion
Fock module. These are exact finite-N matrix generators, without
a free spin-chain tensor-space approximation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace Protected.Gaugino
lemma A_vac {N:ℕ}(p:Color N):A p 1=0:=by
 exact vacuum (colorMode p)
lemma C_apply {N:ℕ}(p:Color N)(w:Fock N):C p w=gen p*w:=rfl
lemma E_vac {N:ℕ}(p q:Color N):E p q 1=0:=by simp [E,Module.End.mul_apply,A_vac]
lemma gauge_vac {N:ℕ}(i j:Fin N):gauge i j 1=0:=by simp [gauge,LinearMap.sum_apply,LinearMap.sub_apply,E_vac]
lemma count_vac(N:ℕ):count N 1=0:=by simp [count,LinearMap.sum_apply,E_vac]
lemma center_vac(N:ℕ):centerRemove N 1=0:=by simp [centerRemove,LinearMap.sum_apply,A_vac]
theorem gauge_letter {N:ℕ}(i j a b:Fin N):
 gauge i j*C (a,b)-C (a,b)*gauge i j=
 (if j=a then C (i,b) else 0)-(if i=b then C (a,j) else 0):=by
 unfold gauge
 simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
 have E1(k:Fin N):
  (E (i,k) (j,k)-E (k,j) (k,i))*C (a,b)-C (a,b)*(E (i,k) (j,k)-E (k,j) (k,i))=
   δ (j,k) (a,b) • C (i,k)-δ (k,i) (a,b) • C (k,j):=by
  calc
   _=(E (i,k) (j,k)*C (a,b)-C (a,b)*E (i,k) (j,k))-
      (E (k,j) (k,i)*C (a,b)-C (a,b)*E (k,j) (k,i)):=by rw [sub_mul,mul_sub];abel
   _=_:=by rw [bilinear_action,bilinear_action]
 simp_rw [E1]
 rw [Finset.sum_sub_distrib]
 by_cases h:j=a <;>by_cases k:i=b <;>simp [δ,Prod.mk.injEq,ite_smul,h,k,Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem count_letter{N:ℕ}(a b:Fin N):
 count N*C (a,b)-C (a,b)*count N=C (a,b):=by
 unfold count
 simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,bilinear_action]
 simp [δ,Prod.mk.injEq,ite_and,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem center_letter{N:ℕ}(a b:Fin N):
 centerRemove N*C (a,b)+C (a,b)*centerRemove N=(if a=b then 1 else 0):=by
 unfold centerRemove
 simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib,actual_car]
 by_cases h:a=b
 · subst b;simp [δ,Prod.mk.injEq,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
 · have E(i:Fin N):¬(i=a∧i=b):=by intro ⟨p,q⟩;exact h (p.symm.trans q)
   simp [δ,Prod.mk.injEq,E,h]
lemma gauge_product{N:ℕ}(i j a b:Fin N)(v:Fock N):
 gauge i j (mat N a b*v)=mat N a b*gauge i j v+
 (if j=a then mat N i b*v else 0)-(if i=b then mat N a j*v else 0):=by
 have H:=congrArg (fun D:Op N=>D v) (gauge_letter i j a b)
 simp only [LinearMap.sub_apply,Module.End.mul_apply] at H
 have H':gauge i j (mat N a b*v)-mat N a b*gauge i j v=
  (if j=a then mat N i b*v else 0)-(if i=b then mat N a j*v else 0):=by
  by_cases h:j=a <;>by_cases k:i=b <;>
   simpa [h,k,C_apply,mat] using H
 calc
  _=(gauge i j (mat N a b*v)-mat N a b*gauge i j v)+mat N a b*gauge i j v:=by abel
  _=_:=by rw [H'];abel
lemma count_product{N:ℕ}(a b:Fin N)(v:Fock N):
 count N (mat N a b*v)=mat N a b*count N v+mat N a b*v:=by
 have H:=congrArg (fun D:Op N=>D v) (count_letter a b)
 simp only [LinearMap.sub_apply,Module.End.mul_apply,C_apply] at H
 simpa [mat,add_comm] using eq_add_of_sub_eq H
lemma center_product{N:ℕ}(a b:Fin N)(v:Fock N):
 centerRemove N (mat N a b*v)=(if a=b then v else 0)-mat N a b*centerRemove N v:=by
 have H:=congrArg (fun D:Op N=>D v) (center_letter a b)
 simp only [LinearMap.add_apply,Module.End.mul_apply,C_apply] at H
 by_cases h:a=b
 · simp [h] at H ⊢
   exact eq_sub_of_add_eq H
 · simp [h] at H ⊢
   exact eq_neg_of_add_eq_zero_left H
#print axioms gauge_letter
#print axioms count_letter
#print axioms center_letter
#print axioms gauge_product
end AdS5CFT4.SUSY.FermionD2

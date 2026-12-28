import AdS5CFT4.Localization.RectangleMidpointPartial
import Mathlib.Algebra.Star.BigOperators
/-! Exact simple-pole weights for the arbitrary-width Lorentz product.
Only the independent original finite color product is used. -/
noncomputable section
open Complex Polynomial Finset
namespace AdS5CFT4.Localization.RectangleMidpoint
def termEdge(A B:ℝ)(d:ℝ):ℂ:=
  1-(B:ℂ)/((d:ℂ)*((d:ℂ)+2*I*(A:ℂ)))
def upperProduct{N:ℕ}(A B:ℝ)(a:Fin N→ℝ)(i:Fin N):ℂ:=
  ∏j∈univ.erase i,termEdge A B (a i-a j)
theorem nodalWeight_upper{N:ℕ}(A:ℝ)(a:Fin N→ℝ)(i:Fin N):
    Lagrange.nodalWeight univ (pole A a) (Sum.inl i)=
       (2*I*(A:ℂ))⁻¹*(∏j∈univ.erase i,((a i-a j:ℝ):ℂ)⁻¹)*
         (∏j∈univ.erase i,(((a i-a j:ℝ):ℂ)+2*I*(A:ℂ))⁻¹):=by
  unfold Lagrange.nodalWeight
  rw [←Fintype.prod_ite_mem,Fintype.prod_sum_type]
  simp only [mem_erase,mem_univ,and_true,ne_eq,Sum.inl.injEq,Sum.inr_ne_inl,not_false_eq_true,ite_true]
  rw [show (fun j:Fin N↦ if j≠i then (pole A a (Sum.inl i)-pole A a (Sum.inl j))⁻¹ else 1)=
      (fun j:Fin N↦ if j∈univ.erase i then (pole A a (Sum.inl i)-pole A a (Sum.inl j))⁻¹ else 1) by funext;simp]
  rw [Fintype.prod_ite_mem,←prod_erase_mul _ _ (mem_univ i)]
  have E:∀j:Fin N,pole A a (Sum.inl i)-pole A a (Sum.inl j)=((a i-a j:ℝ):ℂ):=by
    intro j;simp [pole] <;>push_cast <;>ring
  have F:∀j:Fin N,pole A a (Sum.inl i)-pole A a (Sum.inr j)=((a i-a j:ℝ):ℂ)+2*I*(A:ℂ):=by
    intro j;simp [pole] <;>push_cast <;>ring
  simp_rw [E,F]
  simp only [sub_self,ofReal_zero,zero_add]
  ring
theorem nodalWeight_lower{N:ℕ}(A:ℝ)(a:Fin N→ℝ)(i:Fin N):
    Lagrange.nodalWeight univ (pole A a) (Sum.inr i)=
       (-(2*I*(A:ℂ)))⁻¹*(∏j∈univ.erase i,((a i-a j:ℝ):ℂ)⁻¹)*
         (∏j∈univ.erase i,(((a i-a j:ℝ):ℂ)-2*I*(A:ℂ))⁻¹):=by
  unfold Lagrange.nodalWeight
  rw [←Fintype.prod_ite_mem,Fintype.prod_sum_type]
  simp only [mem_erase,mem_univ,and_true,ne_eq,Sum.inr.injEq,Sum.inl_ne_inr,not_false_eq_true,ite_true]
  rw [show (fun j:Fin N↦ if j≠i then (pole A a (Sum.inr i)-pole A a (Sum.inr j))⁻¹ else 1)=
      (fun j:Fin N↦ if j∈univ.erase i then (pole A a (Sum.inr i)-pole A a (Sum.inr j))⁻¹ else 1) by funext;simp]
  rw [Fintype.prod_ite_mem,←prod_erase_mul _ _ (mem_univ i)]
  have E:∀j:Fin N,pole A a (Sum.inr i)-pole A a (Sum.inr j)=((a i-a j:ℝ):ℂ):=by
    intro j;simp [pole] <;>push_cast <;>ring
  have F:∀j:Fin N,pole A a (Sum.inr i)-pole A a (Sum.inl j)=((a i-a j:ℝ):ℂ)-2*I*(A:ℂ):=by
    intro j;simp [pole] <;>push_cast <;>ring
  simp_rw [E,F]
  simp only [sub_self,ofReal_zero,zero_sub]
  ring
theorem eval_upper{N:ℕ}(A B:ℝ)(a:Fin N→ℝ)(i:Fin N):
    (numerator A B a).eval (pole A a (Sum.inl i))=
      -(B:ℂ)*(∏j∈univ.erase i,(quad A B (a j)).eval (pole A a (Sum.inl i))) :=by
  simp only [numerator,eval_sub,eval_prod,Lagrange.eval_nodal_at_node (mem_univ (Sum.inl i)),sub_zero]
  rw [←prod_erase_mul _ _ (mem_univ i)]
  have J:(quad A B (a i)).eval (pole A a (Sum.inl i))=-(B:ℂ):=by
    simp [quad,pole];push_cast;ring_nf;norm_num [I_sq]
  rw [J]
  ring
theorem eval_lower{N:ℕ}(A B:ℝ)(a:Fin N→ℝ)(i:Fin N):
    (numerator A B a).eval (pole A a (Sum.inr i))=
      -(B:ℂ)*(∏j∈univ.erase i,(quad A B (a j)).eval (pole A a (Sum.inr i))) :=by
  simp only [numerator,eval_sub,eval_prod,Lagrange.eval_nodal_at_node (mem_univ (Sum.inr i)),sub_zero]
  rw [←prod_erase_mul _ _ (mem_univ i)]
  have J:(quad A B (a i)).eval (pole A a (Sum.inr i))=-(B:ℂ):=by
    simp [quad,pole];push_cast;ring_nf;norm_num [I_sq]
  rw [J]
  ring
theorem residue_upper{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(U:Function.Injective a)(i:Fin N):
    residue A B a (Sum.inl i)=-(B:ℂ)/(2*I*(A:ℂ))*upperProduct A B a i:=by
  rw [residue,eval_upper,nodalWeight_upper]
  unfold upperProduct
  calc _=(-(B:ℂ)/(2*I*(A:ℂ)))*(∏j∈univ.erase i,
      ((quad A B (a j)).eval (pole A a (Sum.inl i))*((a i-a j:ℝ):ℂ)⁻¹*
        (((a i-a j:ℝ):ℂ)+2*I*(A:ℂ))⁻¹)):=by simp [prod_mul_distrib,div_eq_mul_inv];ring
       _=_:=by
        congr 1
        apply prod_congr rfl;intro j J
        have H:((a i-a j:ℝ):ℂ)≠0:=by exact_mod_cast sub_ne_zero.mpr (U.ne (Ne.symm (mem_erase.mp J).1))
        have K:((a i-a j:ℝ):ℂ)+2*I*(A:ℂ)≠0:=by
          intro K;have E:=congrArg Complex.im K;simp [mul_im] at E;linarith
        unfold termEdge
        field_simp [H,K]
        simp [quad,pole]
        push_cast
        ring_nf
        norm_num [I_sq]
theorem residue_lower_conj{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(U:Function.Injective a)(i:Fin N):
    residue A B a (Sum.inr i)=star (residue A B a (Sum.inl i)):=by
  rw [residue,residue,eval_lower,eval_upper,nodalWeight_lower,nodalWeight_upper]
  simp only [star_mul',star_neg,star_inv,star_prod,Complex.star_def,Complex.conj_I,
    map_mul,map_ofNat,map_neg,conj_ofReal,map_inv₀,map_add]
  have J:(∏j∈univ.erase i,eval (pole A a (Sum.inr i)) (quad A B (a j)))=
      ∏j∈univ.erase i, (starRingEnd ℂ) (eval (pole A a (Sum.inl i)) (quad A B (a j))) :=by
    apply prod_congr rfl;intro j _
    simp [quad,pole,Complex.conj_I,map_sub,map_add,map_mul,map_pow] <;>ring
  rw [J]
  ring_nf
#print axioms residue_upper
#print axioms residue_lower_conj
end AdS5CFT4.Localization.RectangleMidpoint

import AdS5CFT4.SUSY.AbelianDualityFrame
/-! Actual original Maxwell Lagrangian coordinate derivatives
at arbitrary real electric and magnetic components, with
constant couplings x=Reτ, y=Imτ>0 and overall common 1/(4π)
suppressed. Canonical D=yE−xB, H=yB+xE; dual two-form has
electric H and magnetic −D. The theta term is retained
in the Legendre map, not in the stress/energy. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.AbelianDual
open BoundaryFree (actual_coord_deriv norm3_derivative)
def electricD(x y:ℝ)(E B:V)(i:Fin 3):ℝ:=y*E i-x*B i
def magneticH(x y:ℝ)(E B:V)(i:Fin 3):ℝ:=y*B i+x*E i
lemma dot_update_norm(E:V)(i:Fin 3):
 HasDerivAt (fun t=>dot (Function.update E i t) (Function.update E i t)) (2*E i) (E i):=by
 convert norm3_derivative E i using 1
 funext t
 unfold dot BoundaryFree.norm3
 simp only [pow_two]
lemma dot_update(E B:V)(i:Fin 3):
 HasDerivAt (fun t=>dot (Function.update E i t) B) (B i) (E i):=by
 have H:HasDerivAt (fun t=>∑j:Fin 3,Function.update E i t j*B j)
   (∑j:Fin 3,(if j=i then 1 else 0:ℝ)*B j) (E i):=by
    apply HasDerivAt.fun_sum;intro j _;exact (actual_coord_deriv E j i).mul_const _
 convert H using 1
 · rfl
 · simp [ite_mul,Finset.sum_ite_eq']
lemma dot_update_right(E B:V)(i:Fin 3):
 HasDerivAt (fun t=>dot E (Function.update B i t)) (E i) (B i):=by
 have F:(fun t=>dot E (Function.update B i t))=fun t=>dot (Function.update B i t) E:=by
  funext t;unfold dot;apply Finset.sum_congr rfl;intro j _;ring
 rw [F];exact dot_update B E i
theorem actual_canonical_D(x y:ℝ)(E B:V)(i:Fin 3):
 HasDerivAt (fun t=>maxwellL x y (Function.update E i t) B) (electricD x y E B i) (E i):=by
 simp_rw [actual_L]
 have H:=(((dot_update_norm E i).sub (hasDerivAt_const (E i) (dot B B))).const_mul (y/2)).sub
  ((dot_update E B i).const_mul x)
 convert H using 1
 unfold electricD;ring
theorem actual_canonical_H(x y:ℝ)(E B:V)(i:Fin 3):
 HasDerivAt (fun t=>maxwellL x y E (Function.update B i t)) (-magneticH x y E B i) (B i):=by
 simp_rw [actual_L]
 have H:=(((hasDerivAt_const (B i) (dot E E)).sub (dot_update_norm B i)).const_mul (y/2)).sub
  ((dot_update_right E B i).const_mul x)
 convert H using 1
 unfold magneticH;ring
theorem actual_canonical_dual_form(x y:ℝ)(E B:V):dualForm x y E B=form (magneticH x y E B) (-electricD x y E B):=by
 rw [actual_dual_form]
 have A:(fun i=>x*E i+y*B i)=magneticH x y E B:=by funext i;unfold magneticH;ring
 have C:(fun i=>x*B i-y*E i)= -electricD x y E B:=by funext i;unfold electricD;simp only [Pi.neg_apply];ring
 rw [A,C]
def canonicalE(x y:ℝ)(D B:V)(i:Fin 3):ℝ:=(D i+x*B i)/y
theorem actual_E_inverse(x y:ℝ)(hy:0<y)(E B:V):canonicalE x y (electricD x y E B) B=E:=by
 funext i;unfold canonicalE electricD;field_simp [hy.ne'];ring
theorem actual_D_inverse(x y:ℝ)(hy:0<y)(D B:V):electricD x y (canonicalE x y D B) B=D:=by
 funext i;unfold canonicalE electricD;field_simp [hy.ne'];ring
def legendreH(x y:ℝ)(E B:V):ℝ:=dot (electricD x y E B) E-maxwellL x y E B
theorem actual_Hamiltonian(x y:ℝ)(E B:V):
 legendreH x y E B=y/2*(dot E E+dot B B):=by
 rw [legendreH,actual_L]
 simp [dot,electricD,Fin.sum_univ_three]
 ring
theorem actual_Hpositivity(x y:ℝ)(hy:0<y)(E B:V):0≤legendreH x y E B:=by
 rw [actual_Hamiltonian]
 unfold dot
 exact mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg (fun i _=>mul_self_nonneg _))
  (Finset.sum_nonneg (fun i _=>mul_self_nonneg _)))
#print axioms actual_canonical_D
#print axioms actual_canonical_H
#print axioms actual_canonical_dual_form
#print axioms actual_Hamiltonian
end AdS5CFT4.SUSY.AbelianDual

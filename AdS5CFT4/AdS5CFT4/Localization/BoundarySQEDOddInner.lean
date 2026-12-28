import AdS5CFT4.Localization.BoundarySQEDOddRational
import AdS5CFT4.Localization.BoundarySQEDThreePhysical
/-! General odd number N=2m+1 of actual N=4 SQED hypermultiplets
on the 3d boundary gauge node. The exact entire-node kernel at
real unequal masses is reconstructed from its literal real
integral, with the same change of variables as the U(3) case.
The outer Cartan factor can then use these genuine partial
fractions instead of a presumed determinant limit. -/
noncomputable section
open Real MeasureTheory Finset Set
namespace AdS5CFT4.Localization.BoundarySQED
open DefectQuarticCauchy
def nodeOdd(m:ℕ)(a:Fin (2*m+1)→ℝ):ℝ:=∫y:ℝ,∏i,f (a i) y
def bmass{n:ℕ}(a:Fin n→ℝ):Fin n→ℝ:=fun i↦changeVar (a i)
theorem bmass_pos{n:ℕ}(a:Fin n→ℝ)(i:Fin n):0<bmass a i:=changePos _
theorem bmass_inj{n:ℕ}{a:Fin n→ℝ}(A:Function.Injective a):Function.Injective (bmass a):=
  changeInj.comp A
theorem originalProd (m:ℕ)(a:Fin (2*m+1)→ℝ)(y:ℝ):
    (∏i,f (a i) y)=(∏i,bmass a i)*changeVar y^(2*m+1)*
      (∏i,den (bmass a i) (changeVar y))⁻¹:=by
  simp_rw [f_exp,k1,bmass,one_div,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←prod_inv_distrib]
theorem oddNodeTransform(m:ℕ)(a:Fin (2*m+1)→ℝ):
    nodeOdd m a=(∏i,bmass a i)/π*∫t in Ioi (0:ℝ),oddFrac m (bmass a) t:=by
  have H:=integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun y _↦(changeDeriv y).hasDerivWithinAt) (changeInj.injOn (s:=univ))
    (fun t:ℝ↦(∏i,bmass a i)/π*oddFrac m (bmass a) t)
  rw [changeImage,setIntegral_univ,integral_const_mul] at H
  simp_rw [abs_of_pos (mul_pos pi_pos (changePos _)),smul_eq_mul] at H
  unfold nodeOdd
  rw [H]
  apply integral_congr_ae
  apply ae_of_all;intro y
  change (∏i,f (a i) y)=_
  rw [originalProd]
  unfold oddFrac
  rw [pow_succ]
  field_simp [pi_ne_zero]
  <;>ring
theorem exactOddNode(m:ℕ)(a:Fin (2*m+1)→ℝ)(A:Function.Injective a):
    nodeOdd m a=(∏i,bmass a i)/2*∑i,coeff m (bmass a) i/bmass a i:=by
  rw [oddNodeTransform,oddHalfExact (by omega:m<2*m+1) (bmass_pos a) (bmass_inj A)]
  field_simp [pi_ne_zero]
  <;>ring
theorem product_nn {n:ℕ}(a:Fin n→ℝ)(y:ℝ):0≤∏i,f (a i) y:=
  prod_nonneg (fun i _↦(f_pos _ _).le)
theorem nodeOddI(m:ℕ)(a:Fin (2*m+1)→ℝ):Integrable (fun y:ℝ↦∏i,f (a i) y):=by
  apply (fI (a 0)).mono'
  · exact (continuous_finsetProd _ (fun i _↦f_cont (a i))).aestronglyMeasurable
  · apply ae_of_all;intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (product_nn a y),←mul_prod_erase _ _ (mem_univ (0:Fin (2*m+1)))]
    apply mul_le_of_le_one_right (f_pos _ _).le
    calc
      _≤∏i∈(univ.erase (0:Fin (2*m+1))),(1:ℝ):=prod_le_prod₀ (fun i _↦(f_pos _ _).le) (fun i _↦f_bound _ _)
      _=1:=by simp
#print axioms exactOddNode
#print axioms nodeOddI
end AdS5CFT4.Localization.BoundarySQED

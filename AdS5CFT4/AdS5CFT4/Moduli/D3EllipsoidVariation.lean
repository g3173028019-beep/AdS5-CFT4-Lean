import AdS5CFT4.Moduli.D3EllipsoidScalarEOM
/-! The original trace potential varies along arbitrary finite
diagonal directions. Project its actual differential onto the
tracefree hyperplane and match the actual six coupled EL rows. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Finset Matrix
open scoped BigOperators
theorem potential_literal (L:ℝ)(v:R6):
    actionPotential L v=((∑i:Fin 6,(exp (v i))^2)-(vExp v)^2/2)/L^2:=by
  unfold actionPotential T vExp
  simp [diagonal_mul_diagonal,trace,pow_two]
theorem potential_variation (L:ℝ)(v d:R6):
    HasDerivAt (fun t:ℝ=>actionPotential L (fun i=>v i+t*d i))
      (∑i:Fin 6,vGrad L v i*d i) 0:=by
  simp_rw [potential_literal]
  have ex(i:Fin 6):HasDerivAt (fun t:ℝ=>exp (v i+t*d i)) (exp (v i)*d i) 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (d i)).const_add (v i)).exp
  have E:HasDerivAt (fun t:ℝ=>∑i:Fin 6,(exp (v i+t*d i))^2)
      (∑i:Fin 6,2*(exp (v i))^2*d i) 0:=by
    apply HasDerivAt.fun_sum
    intro i _
    apply (ex i).pow 2 |>.congr_deriv
    simp;ring
  have F:HasDerivAt (fun t:ℝ=>vExp (fun i=>v i+t*d i))
      (∑i:Fin 6,exp (v i)*d i) 0:=by
    unfold vExp
    exact HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun i _=>ex i)
  apply ((E.fun_sub ((F.pow 2).div_const 2)).div_const (L^2)).congr_deriv
  simp only [zero_mul,add_zero,pow_one,Nat.cast_ofNat,vExp]
  unfold vGrad vExp
  have h:(∑i:Fin 6,((2*exp (v i)^2-(∑j:Fin 6,exp (v j))*exp (v i))/L^2)*d i)=
      ((∑i:Fin 6,2*exp (v i)^2*d i)-(∑j:Fin 6,exp (v j))*(∑i:Fin 6,exp (v i)*d i))/L^2:=by
    calc _=(∑i:Fin 6,((2*exp (v i)^2-(∑j:Fin 6,exp (v j))*exp (v i))*d i)/L^2):=by
          apply sum_congr rfl;intro i _;ring
      _=_:=by rw [←sum_div];congr 1
              simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
  rw [h];ring
def projectedGrad (L:ℝ)(v:R6)(i:Fin 6):ℝ:=
    vGrad L v i-(∑j:Fin 6,vGrad L v j)/6
theorem projected_trace (L:ℝ)(v:R6):(∑i:Fin 6,projectedGrad L v i)=0:=by
  simp [projectedGrad,sum_sub_distrib];ring
theorem tracefree_variation (L:ℝ)(v d:R6)(tr:∑i:Fin 6,d i=0):
    HasDerivAt (fun t:ℝ=>actionPotential L (fun i=>v i+t*d i))
      (∑i:Fin 6,projectedGrad L v i*d i) 0:=by
  apply (potential_variation L v d).congr_deriv
  simp only [projectedGrad,sub_mul,sum_sub_distrib,←mul_sum,tr,mul_zero,sub_zero]
theorem actual_projected_EL {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(i:Fin 6):
    properD L a (properD L a (fun x=>b a x i)) r+
      4*properD L a (A L a) r*properD L a (fun x=>b a x i) r=
      2*projectedGrad L (b a r) i:=by
  rw [actual_scalar_equations lp an rp,projectedGrad];ring
#print axioms potential_variation
#print axioms projected_trace
#print axioms tracefree_variation
#print axioms actual_projected_EL
end AdS5CFT4.Moduli.Ellipsoid

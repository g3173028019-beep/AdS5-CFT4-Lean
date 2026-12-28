import AdS5CFT4.Gauge.MarginalFGWeylEnergy
/-! The finite local change of the physical Paneitz quadratic
density is an actual divergence. In the chosen normal
orthonormal chart, covariant divergence of the vector
4(∇σ·∇f)∇f−2|∇f|²∇σ is its ordinary coordinate divergence
at the point, since the first metric derivatives vanish.
The actual source and Weyl factor both have genuine Hessian
jets. Standard normal-coordinate/tensor-covariance geometry
is the only geometric identification used in this step. -/
noncomputable section
namespace AdS5CFT4.Gauge.MarginalFG.Weyl
open Real Matrix Finset
open AdS5CFT4.Protected.PBH
open scoped BigOperators
def sigmaJet(D:LocalFG)(S:HessRegular D):ScalarJet where
  f:=D.sigma
  grad:=Dx D.sigma
  hess:=S.hess
  first:=fun x i=>(D.sigma_diff x i).hasDerivAt
  second:=S.actual
def current(w f:ScalarJet)(x:X)(i:B):ℝ:=
    4*dot (w.grad x) (f.grad x)*f.grad x i-2*dot (f.grad x) (f.grad x)*w.grad x i
def divergence(w f:ScalarJet)(x:X):ℝ:=∑i:B,Dx (fun y=>current w f y i) x i
theorem actual_dot_jet(w f:ScalarJet)(x:X)(i:B):
    HasDerivAt (fun t=>dot (w.grad (shift x i t)) (f.grad (shift x i t)))
      (∑j:B,(w.hess x i j*f.grad x j+w.grad x j*f.hess x i j)) 0:=by
  unfold dot
  simpa only [shift_zero,Pi.mul_apply] using
    HasDerivAt.fun_sum (u:=univ) (fun (j:B) _=>(w.second x i j).mul (f.second x i j))
theorem actual_current_jet(w f:ScalarJet)(x:X)(i:B):
    HasDerivAt (fun t=>current w f (shift x i t) i)
      (4*(∑j:B,(w.hess x i j*f.grad x j+w.grad x j*f.hess x i j))*f.grad x i+
       4*dot (w.grad x) (f.grad x)*f.hess x i i-
       (2*(∑j:B,(f.hess x i j*f.grad x j+f.grad x j*f.hess x i j))*w.grad x i+
       2*dot (f.grad x) (f.grad x)*w.hess x i i)) 0:=by
  unfold current
  convert ((((actual_dot_jet w f x i).const_mul 4).mul (f.second x i i)).sub
    (((actual_dot_jet f f x i).const_mul 2).mul (w.second x i i))) using 1
  <;>simp only [shift_zero,Pi.mul_apply]
theorem mixed_cancel(Hf:M)(p u:Vec)(S:∀i j,Hf i j=Hf j i):
    contract Hf p u=contract Hf u p:=by
  unfold contract
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [S j i]
  ring
theorem actual_divergence_formula(w f:ScalarJet)(x:X)(S:∀i j,f.hess x i j=f.hess x j i):
    divergence w f x=
      4*tr (f.hess x)*dot (w.grad x) (f.grad x)+
      4*contract (w.hess x) (f.grad x) (f.grad x)-2*tr (w.hess x)*dot (f.grad x) (f.grad x):=by
  calc
    divergence w f x=∑i:B,
      (4*(∑j:B,(w.hess x i j*f.grad x j+w.grad x j*f.hess x i j))*f.grad x i+
       4*dot (w.grad x) (f.grad x)*f.hess x i i-
       (2*(∑j:B,(f.hess x i j*f.grad x j+f.grad x j*f.hess x i j))*w.grad x i+
       2*dot (f.grad x) (f.grad x)*w.hess x i i)):=by
      unfold divergence Dx
      apply sum_congr rfl;intro i _;exact (actual_current_jet w f x i).deriv
    _=_:=by
      have E:=mixed_cancel (f.hess x) (f.grad x) (w.grad x) S
      change (∑i:B,∑j:B,f.hess x i j*f.grad x i*w.grad x j)=
        (∑i:B,∑j:B,f.hess x i j*w.grad x i*f.grad x j) at E
      change _=4*(∑i:B,f.hess x i i)*dot (w.grad x) (f.grad x)+
        4*(∑i:B,∑j:B,w.hess x i j*f.grad x i*f.grad x j)-2*(∑i:B,w.hess x i i)*dot (f.grad x) (f.grad x)
      unfold dot
      simp only [Fin.sum_univ_four] at *
      linear_combination 4*E
theorem actual_finite_Paneitz_change(D:LocalFG)(A:GradRegular D)(S:HessRegular D)(K:GammaRegular D)
    (f:ScalarJet)(x:X)(hn:Normal D x)(N:g₀ D x=1)(sym:∀i j,f.hess x i j=f.hess x j i):
    physicalEnergy D f x-baseEnergy (ricci (gamma D) x) (f.hess x) (f.grad x)=
      divergence (sigmaJet D S) f x:=by
  calc
    _=transformedEnergy (ricci (gamma D) x) (f.hess x) (S.hess x) (Dx D.sigma x) (f.grad x)-
       baseEnergy (ricci (gamma D) x) (f.hess x) (f.grad x):=
      congrArg (fun a=>a-baseEnergy (ricci (gamma D) x) (f.hess x) (f.grad x))
         (actual_physical_transformed_energy D A S K f x hn N)
    _=_:=(transformed_difference (ricci (gamma D) x) (f.hess x) (S.hess x)
      (Dx D.sigma x) (f.grad x)).trans (actual_divergence_formula (sigmaJet D S) f x sym).symm
#print axioms actual_dot_jet
#print axioms actual_divergence_formula
#print axioms actual_finite_Paneitz_change
end AdS5CFT4.Gauge.MarginalFG.Weyl

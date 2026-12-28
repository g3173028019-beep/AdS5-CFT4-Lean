import AdS5CFT4.SUSY.MarginalDescendantChart
/-! Actual positive real-power separated conformal kernel,
differentiated twice in each genuine coordinate. The final
d=4 Laplacian identity uses the original gradient relation,
not a postulated radial descendant factor. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real Finset Filter
open scoped Topology BigOperators

def kernel(A s:ℝ)(b:Point)(a:ℝ)(x:Point):ℝ:=quad A s b x^(-a)

theorem actual_kernel_first{A s a:ℝ}{b x:Point}(i:Fin 4)(H:0<quad A s b x):
 partDeriv i (kernel A s b a) x=-2*a*lin s b x i*quad A s b x^(-a-1):=by
 have Q:=actual_quad_deriv A s b x i
 have P:0<quad A s b (Function.update x i (x i)):=by rwa [quad_update_self]
 have D:=Q.rpow_const (p:= -a) (Or.inl P.ne')
 rw [quad_update_self] at D
 unfold partDeriv kernel
 rw [D.deriv]
 ring
theorem actual_kernel_second{A s a:ℝ}{b x:Point}(i:Fin 4)(H:0<quad A s b x):
 partDeriv i (partDeriv i (kernel A s b a)) x=
 (-2*a*s)*quad A s b x^(-a-1)+4*a*(a+1)*lin s b x i^2*quad A s b x^(-a-2):=by
 have Q:=actual_quad_deriv A s b x i
 have P:0<quad A s b (Function.update x i (x i)):=by rwa [quad_update_self]
 have D:=Q.rpow_const (p:= -a-1) (Or.inl P.ne')
 rw [quad_update_self] at D
 have L:=((hasDerivAt_id' (x i)).const_mul s).sub_const (b i)
 have F:∀ᶠt in 𝓝 (x i),partDeriv i (kernel A s b a) (Function.update x i t)=
      (-2*a*(s*t-b i))*quad A s b (Function.update x i t)^(-a-1):=by
   filter_upwards [actual_quad_update_pos i H] with t ht
   rw [actual_kernel_first i ht,lin,Function.update_self]
 have T:=((L.const_mul (-2*a)).mul D).congr_of_eventuallyEq F
 change deriv (fun t=>partDeriv i (kernel A s b a) (Function.update x i t)) (x i)=_
 rw [T.deriv,quad_update_self,show -a-1-1= -a-2 by ring]
 unfold lin
 ring
theorem actual_laplace_kernel{A s a:ℝ}{b x:Point}(H:0<quad A s b x)(rel:dotSq b=s*A):
 laplace (kernel A s b a) x=4*s*a*(a-1)*kernel A s b (a+1) x:=by
 unfold laplace
 rw [show (∑i:Fin 4,partDeriv i (partDeriv i (kernel A s b a)) x)=
   ∑i:Fin 4,((-2*a*s)*quad A s b x^(-a-1)+4*a*(a+1)*lin s b x i^2*quad A s b x^(-a-2)) from
   sum_congr rfl (fun i _=>actual_kernel_second i H)]
 rw [sum_add_distrib,sum_const,mul_comm _ (quad A s b x^(-a-1)),nsmul_eq_mul,
   ←Finset.sum_mul,←Finset.mul_sum,actual_quad_gradient_square A s b x rel]
 norm_num
 have T:quad A s b x*quad A s b x^(-a-2)=quad A s b x^(-a-1):=by
   rw [mul_comm,←rpow_add_one H.ne']
   congr 1
   ring
 unfold kernel
 rw [show -(a+1)= -a-1 by ring]
 calc
  _=((-8*a*s)*quad A s b x^(-a-1))+
      (4*a*(a+1)*s)*(quad A s b x*quad A s b x^(-a-2)):=by ring
  _=_:=by rw [T];ring
#print axioms actual_kernel_first
#print axioms actual_kernel_second
#print axioms actual_laplace_kernel
end AdS5CFT4.SUSY.MarginalDescendant

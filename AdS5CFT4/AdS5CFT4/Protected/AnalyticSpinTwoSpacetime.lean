import AdS5CFT4.Protected.AnalyticSpinTwoExpansion
import AdS5CFT4.Protected.AnalyticVectorPrimary
/-! Actual null spacetime derivatives of the scalar and internal-vector
body factors in mixed analytic three-point functions. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open Filter
open scoped Topology
lemma Xprod_deriv(m n:ℕ)(a b:ℂ){t:ℂ}(ha:1+a*t≠0)(hb:1+b*t≠0):
 HasDerivAt (fun x=>Xpart m a x*Xpart n b x)
 (-(m:ℂ)*a*Xpart (m+1) a t*Xpart n b t+Xpart m a t*(-(n:ℂ)*b*Xpart (n+1) b t)) t:=by
 convert (Xderiv m a ha).mul (Xderiv n b hb) using 1
lemma Xprod_first(m n:ℕ)(a b:ℂ):
 deriv (fun t=>Xpart m a t*Xpart n b t) 0= -((m:ℂ)*a+n*b):=by
 rw [(Xprod_deriv m n a b (t:=0) (by simp) (by simp)).deriv]
 simp only [Xzero,mul_one,one_mul];ring
lemma Xprod_second(m n:ℕ)(a b:ℂ):
 deriv (deriv (fun t=>Xpart m a t*Xpart n b t)) 0=
 ((m:ℂ)*a+n*b)^2+(m:ℂ)*a^2+(n:ℂ)*b^2:=by
 have ea:∀ᶠ t:ℂ in 𝓝 0,1+a*t≠0:=(by fun_prop:ContinuousAt (fun t:ℂ=>1+a*t) 0).eventually_ne (by simp)
 have eb:∀ᶠ t:ℂ in 𝓝 0,1+b*t≠0:=(by fun_prop:ContinuousAt (fun t:ℂ=>1+b*t) 0).eventually_ne (by simp)
 have E:deriv (fun t=>Xpart m a t*Xpart n b t)=ᶠ[𝓝 0]
  (fun t=>-(m:ℂ)*a*(Xpart (m+1) a t*Xpart n b t)+ (-(n:ℂ)*b)*(Xpart m a t*Xpart (n+1) b t)):=by
   filter_upwards [ea,eb] with t ha hb
   rw [(Xprod_deriv m n a b ha hb).deriv];ring
 rw [E.deriv_eq]
 have D:=(((Xprod_deriv (m+1) n a b (t:=0) (by simp) (by simp)).const_mul (-(m:ℂ)*a)).add
    ((Xprod_deriv m (n+1) a b (t:=0) (by simp) (by simp)).const_mul (-(n:ℂ)*b))).deriv
 convert D using 1 <;> simp only [Xzero,mul_one,one_mul,Nat.cast_add,Nat.cast_one,Pi.add_apply] <;>ring
def L1(m n:ℕ)(c d e:ℂ):ℂ:=2*(m:ℂ)*((m:ℂ)+1)*c+(m:ℂ)*n*e
def L2(m n:ℕ)(c d e:ℂ):ℂ:=2*(n:ℂ)*((n:ℂ)+1)*d+(m:ℂ)*n*e
def intU(m n:ℕ)(c d e:ℂ):ℂ:=(m:ℂ)*((m:ℂ)+1)*c+(n:ℂ)*((n:ℂ)+1)*d+(m:ℂ)*n*e
def intB(m n:ℕ)(a b c d e t:ℂ):ℂ:=
 a*L1 m n c d e*(Xpart (m+1) a t*Xpart n b t)+
 b*L2 m n c d e*(Xpart m a t*Xpart (n+1) b t)
def intC(m n:ℕ)(a b c d e t:ℂ):ℂ:=intU m n c d e*(Xpart m a t*Xpart n b t)
theorem original_B_derivative(m n:ℕ)(a b c d e:ℂ):
 deriv (intB m n a b c d e) 0=
 -(a^2*L1 m n c d e+b^2*L2 m n c d e)-((m:ℂ)*a+n*b)*(a*L1 m n c d e+b*L2 m n c d e):=by
 unfold intB
 have D:=(((Xprod_deriv (m+1) n a b (t:=0) (by simp) (by simp)).const_mul (a*L1 m n c d e)).add
    ((Xprod_deriv m (n+1) a b (t:=0) (by simp) (by simp)).const_mul (b*L2 m n c d e))).deriv
 convert D using 1 <;> simp only [Xzero,mul_one,one_mul,Nat.cast_add,Nat.cast_one,Pi.add_apply] <;>ring
theorem original_C_derivative(m n:ℕ)(a b c d e:ℂ):
 deriv (deriv (intC m n a b c d e)) 0=
 (((m:ℂ)*a+n*b)^2+(m:ℂ)*a^2+(n:ℂ)*b^2)*intU m n c d e:=by
 unfold intC
 have F:deriv (fun t=>intU m n c d e*(Xpart m a t*Xpart n b t))=
    fun t=>intU m n c d e*deriv (fun t=>Xpart m a t*Xpart n b t) t:=funext fun t=>deriv_const_mul_field _
 rw [F,deriv_const_mul_field,Xprod_second];ring
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.original_B_derivative
#print axioms AdS5CFT4.Protected.Analytic.original_C_derivative

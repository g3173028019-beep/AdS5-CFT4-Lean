import AdS5CFT4.Protected.HermitianWickDictionary
import AdS5CFT4.Moduli.LLMMatrixTraceGenerator
/-! # Independent normalized U(1) oscillator inside the actual adjoint measure
The linear center coordinate is Tr Z / √N. Its arbitrary levels over any
two traceless projected polynomial observables have the exact measured
Kronecker factorial Gram. This separates the center, not merely its mean. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal.MatrixCenter
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P tr mat centerDeriv)
open AdS5CFT4.Moduli.LLM.Edge (one_comm center_adjoint)
open AdS5CFT4.Moduli.LLM.Radial (direction dir_constant dir_add dir_mul center_dir)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped ComplexConjugate Classical
variable {N:ℕ}
def scale(N:ℕ):ℂ:=((Real.sqrt N:ℝ):ℂ)⁻¹
def center(N:ℕ):P N:=C (scale N)*tr N 1
def lower(f:P N):P N:=C (scale N)*centerDeriv f
def tower (p:P N) (a:ℕ):P N:=center N^a*p
lemma real_scale(N:ℕ):conj (scale N)=scale N:=by simp [scale]
lemma unit_scale(hN:0<N):scale N*scale N*(N:ℂ)=1:=by
 have pos:0<(N:ℝ):=by exact_mod_cast hN
 have h:((Real.sqrt N:ℝ):ℂ)^2=(N:ℂ):=by exact_mod_cast Real.sq_sqrt pos.le
 have n:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 unfold scale;rw [←mul_inv,←sq,h,inv_mul_cancel₀ n]
lemma deriv_scale(c:ℂ)(f:P N):centerDeriv (C c*f)=C c*centerDeriv f:=by
 simp [centerDeriv,pderiv_C_mul,mul_sum]
lemma lower_scale(c:ℂ)(f:P N):lower (C c*f)=C c*lower f:=by rw [lower,deriv_scale,lower];ring
lemma adj(f g:P N):Gaussian.inner (center N*f) g=Gaussian.inner f (lower g):=by
 rw [center,mul_assoc,Frame.inner_scalarL,real_scale,center_adjoint,lower,Frame.inner_scalarR]
lemma reverse(f g:P N):Gaussian.inner f (center N*g)=Gaussian.inner (lower f) g:=by
 rw [←inner_conj,adj,inner_conj]
lemma heisenberg(hN:0<N)(f:P N):lower (center N*f)=f+center N*lower f:=by
 have t:=one_comm f
 have u:C (scale N)*C (scale N)*(N:P N)=1:=by
   rw [←show C (N:ℂ)=(N:P N) by simp,←map_mul,←map_mul,unit_scale hN,map_one]
 rw [sub_eq_iff_eq_add] at t
 rw [center,mul_assoc,lower,deriv_scale,t,lower]
 rw [nsmul_eq_mul];linear_combination f*u
lemma ground_project(hN:0<N)(f:P N):lower (Traceless.project N f)=0:=by
 have hn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 suffices Z:centerDeriv (Traceless.project N f)=0 by simp [lower,Z]
 have total:centerDeriv (Traceless.traceCoord N)=(N:P N):=by
   simp [centerDeriv,Traceless.traceCoord,map_sum,pderiv_X,Pi.single_apply]
 have x(e:Herm.Edge N):centerDeriv (X e:P N)=(if e.1=e.2 then 1 else 0):=by
   rcases e with ⟨i,j⟩
   by_cases h:i=j
   · subst j;simp [centerDeriv,pderiv_X,Pi.single_apply]
   · simp [centerDeriv,pderiv_X,Pi.single_apply,h,Ne.symm h,ite_and]
 have dx(e:Herm.Edge N):centerDeriv (Traceless.project N (X e))=0:=by
   rw [Traceless.project,aeval_X]
   have sub(a b:P N):centerDeriv (a-b)=centerDeriv a-centerDeriv b:=by simp [centerDeriv,sum_sub_distrib]
   rw [sub,x];split_ifs
   · rw [deriv_scale,total,←show C (N:ℂ)=(N:P N) by simp,←map_mul,inv_mul_cancel₀ hn,map_one,sub_self]
   · simp [centerDeriv]
 induction f using MvPolynomial.induction_on with
 | C c=>simp [Traceless.project,centerDeriv,pderiv_C]
 | add a b ha hb=>rw [map_add,←center_dir,dir_add,center_dir,center_dir,ha,hb,add_zero]
 | mul_X a e ha=>rw [map_mul,←center_dir,dir_mul,center_dir,center_dir,ha,dx,zero_mul,mul_zero,add_zero]
lemma tower_zero(p:P N):tower p 0=p:=by simp [tower]
lemma tower_succ(p:P N)(n:ℕ):tower p (n+1)=center N*tower p n:=by simp [tower,pow_succ'];ring
lemma descend(hN:0<N)(p:P N)(h:lower p=0)(n:ℕ):lower (tower p (n+1))=C ((n+1:ℕ):ℂ)*tower p n:=by
 induction n with
 | zero=>rw [tower_succ,tower_zero,heisenberg hN,h];simp
 | succ n ih=>rw [tower_succ,heisenberg hN,ih,tower_succ];push_cast;simp only [map_add,map_one,map_natCast];ring
theorem independent_levels(hN:0<N)(p q:P N)(hp:lower p=0)(hq:lower q=0)(a b:ℕ):
 Gaussian.inner (tower p a) (tower q b)=(if a=b then (a.factorial:ℂ)*Gaussian.inner p q else 0):=by
 induction a generalizing b with
 | zero=>
   cases b with
   | zero=>simp [tower_zero]
   | succ b=>rw [tower_zero,tower_succ,reverse,hp];simp [Gaussian.inner_coeff]
 | succ a ih=>
   cases b with
   | zero=>rw [tower_succ,tower_zero,adj,hq];simp [Gaussian.inner_coeff]
   | succ b=>
     rw [tower_succ,adj,descend hN q hq b,Frame.inner_scalarR,ih]
     by_cases d:a=b
     · subst b;simp [Nat.factorial_succ];ring
     · simp [d]
theorem separated(hN:0<N)(p q:P N)(a b:ℕ):
 Gaussian.inner (tower (Traceless.project N p) a) (tower (Traceless.project N q) b)=
 (if a=b then (a.factorial:ℂ)*Gaussian.inner (Traceless.project N p) (Traceless.project N q) else 0):=
 independent_levels hN _ _ (ground_project hN _) (ground_project hN _) _ _
end AdS5CFT4.Protected.WickReal.MatrixCenter
#print axioms AdS5CFT4.Protected.WickReal.MatrixCenter.separated

import AdS5CFT4.Protected.GlobalExcitedModeNorm
/-! Actual scalar action of the complexified AdS5 ambient raising
isometry, evaluated on the positive chart U=X_{-1}+i X_0,
V=X_{-1}−i X_0 at the real t=0 section. The real vector fields
used here are the analytically continued null-coordinate Lie
generators, tangent to UV−|Y|². The conventional raising sign
makes the first vector harmonic positive; the second radial
polynomial then has its actual negative coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real Finset Filter
open scoped Topology

abbrev Ambient:=ℝ×ℝ×(Fin 4→ℝ)
def plus(z:Ambient):ℝ:=z.1
def minus(z:Ambient):ℝ:=z.2.1
def transverse(z:Ambient):Fin 4→ℝ:=z.2.2
def hyper(z:Ambient):ℝ:=plus z*minus z-∑a:Fin 4,(transverse z a)^2
def raiseStep(z:Ambient)(a:Fin 4)(t:ℝ):Ambient:=
 (plus z-2*t*transverse z a+t^2*minus z,minus z,fun b=>transverse z b-(if b=a then t*minus z else 0))
def raiseDir(F:Ambient→ℝ)(a:Fin 4)(z:Ambient):ℝ:=deriv (fun t=>F (raiseStep z a t)) 0
def groundAmbient(Δ:ℝ)(z:Ambient):ℝ:=(plus z)^(-Δ)

theorem actual_tangent(z:Ambient)(a:Fin 4)(t:ℝ):
 hyper (raiseStep z a t)=hyper z:=by
 unfold hyper raiseStep plus minus transverse
 have E(b:Fin 4):((z.2.2 b)-(if b=a then t*z.2.1 else 0))^2=
  (z.2.2 b)^2+(if b=a then t^2*z.2.1^2-2*t*z.2.1*z.2.2 b else 0):=by
   by_cases h:b=a <;>simp [h] <;>ring
 simp_rw [E,sum_add_distrib]
 rw [Finset.sum_ite_eq' univ a]
 simp
 ring

lemma positive_plus_near(z:Ambient)(hz:0<plus z)(a:Fin 4):
 ∀ᶠ t:ℝ in 𝓝 0,0<plus (raiseStep z a t):=by
 have C:ContinuousAt (fun t:ℝ=>plus (raiseStep z a t)) 0:=by unfold plus raiseStep;fun_prop
 apply continuousAt_const.eventually_lt C
 simpa [plus,raiseStep] using hz

lemma plus_jet(z:Ambient)(a:Fin 4):HasDerivAt (fun t=>plus (raiseStep z a t)) (-2*transverse z a) 0:=by
 unfold plus raiseStep transverse
 have E:=((hasDerivAt_id' (0:ℝ)).const_mul (-2*z.2.2 a)).const_add z.1
 have D:=((hasDerivAt_id' (0:ℝ)).pow 2).mul_const z.2.1
 have T:=E.add D
 convert T using 1
 · funext t
   change z.1-2*t*z.2.2 a+t^2*z.2.1=(z.1+ -2*z.2.2 a*t)+t^2*z.2.1
   ring
 · norm_num

lemma transverse_jet(z:Ambient)(a:Fin 4):
 HasDerivAt (fun t=>transverse (raiseStep z a t) a) (-minus z) 0:=by
 unfold transverse raiseStep minus
 simp only [if_pos rfl]
 have E:=((hasDerivAt_id' (0:ℝ)).const_mul (-z.2.1)).const_add (z.2.2 a)
 convert E using 1
 · funext t
   change z.2.2 a-t*z.2.1=z.2.2 a+-z.2.1*t
   ring
 · ring

theorem actual_raise_first(Δ:ℝ)(z:Ambient)(hz:0<plus z)(a:Fin 4):
 raiseDir (groundAmbient Δ) a z=2*Δ*transverse z a*(plus z)^(-Δ-1):=by
 have F:=plus_jet z a
 have Z:plus (raiseStep z a 0)=plus z:=by simp [raiseStep,plus]
 have nz:plus (raiseStep z a 0)≠0:=by rw [Z];exact hz.ne'
 have T:=F.rpow_const (p:= -Δ) (Or.inl nz)
 change deriv (fun t:ℝ=>(plus (raiseStep z a t))^(-Δ)) 0=_
 rw [T.deriv,Z]
 ring

theorem actual_raise_second(Δ:ℝ)(z:Ambient)(hz:0<plus z)(a:Fin 4):
 raiseDir (raiseDir (groundAmbient Δ) a) a z=
 -2*Δ*minus z*(plus z)^(-Δ-1)+4*Δ*(Δ+1)*(transverse z a)^2*(plus z)^(-Δ-2):=by
 have F:=plus_jet z a
 have J:=transverse_jet z a
 have Z:plus (raiseStep z a 0)=plus z:=by simp [raiseStep,plus]
 have Y:transverse (raiseStep z a 0) a=transverse z a:=by simp [raiseStep,transverse]
 have nz:plus (raiseStep z a 0)≠0:=by rw [Z];exact hz.ne'
 have T:=F.rpow_const (p:= -Δ-1) (Or.inl nz)
 have A:=((J.mul T).const_mul (2*Δ))
 have Q:=A.congr_of_eventuallyEq (f₁:=fun t=>raiseDir (groundAmbient Δ) a (raiseStep z a t)) (by
    filter_upwards [positive_plus_near z hz a] with t ht
    simpa [Pi.mul_apply,mul_assoc] using actual_raise_first Δ _ ht a)
 change deriv (fun t=>raiseDir (groundAmbient Δ) a (raiseStep z a t)) 0=_
 rw [Q.deriv,Y,Z]
 have S:-Δ-1-1= -Δ-2:=by ring
 rw [S]
 ring

theorem actual_raise_trace(Δ:ℝ)(z:Ambient)(hz:0<plus z):
 (∑a:Fin 4,raiseDir (raiseDir (groundAmbient Δ) a) a z)=
 -8*Δ*minus z*(plus z)^(-Δ-1)+4*Δ*(Δ+1)*(∑a:Fin 4,(transverse z a)^2)*(plus z)^(-Δ-2):=by
 simp_rw [actual_raise_second Δ z hz,sum_add_distrib]
 rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 simp_rw [←sum_mul,←mul_sum]
 ring

#print axioms actual_tangent
#print axioms actual_raise_first
#print axioms actual_raise_second
#print axioms actual_raise_trace
end AdS5CFT4.Protected.GlobalQuartic.Excited

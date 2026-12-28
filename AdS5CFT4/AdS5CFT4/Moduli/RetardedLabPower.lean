import AdS5CFT4.Moduli.RetardedRadiation
/-! Relativistic Liénard power in ordinary three-velocity variables;
the lab acceleration is derived using d/dt=(u^0)⁻¹d/dτ. Temporal
components therefore cannot accidentally acquire one extra gamma. -/
noncomputable section
namespace AdS5CFT4.Moduli.RetardedString
open Matrix Finset
open scoped BigOperators
abbrev Space:=Fin 3→ℝ
def dot(U W:Space):ℝ:=∑i,U i*W i
def gamma(X:Trajectory)(s:ℝ):ℝ:=X.u s 0
def speed(X:Trajectory)(s:ℝ)(i:Fin 3):ℝ:=X.u s i.succ/gamma X s
def dvdt(X:Trajectory)(s:ℝ)(i:Fin 3):ℝ:=(X.a s i.succ-X.a s 0*speed X s i)/(gamma X s)^2
theorem time_derivative(X:Trajectory)(s:ℝ)(i:Fin 3):
    HasDerivAt (fun t↦speed X t i) (gamma X s*dvdt X s i) s:=by
  apply ((X.du s i.succ).div (X.du s 0) (X.future s).ne').congr_deriv
  unfold gamma dvdt speed gamma;field_simp [(X.future s).ne'] <;> ring
theorem gamma_relation(X:Trajectory)(s:ℝ):
    (gamma X s)^2*(1-dot (speed X s) (speed X s))=1:=by
  have eig:=X.proper s;rw [split_mink] at eig
  have e:dot (speed X s) (speed X s)=sp (X.u s) (X.u s)/(gamma X s)^2:=by
    unfold dot speed sp;rw [Finset.sum_div];apply sum_congr rfl;intro i _;ring
  rw [e];have hn:gamma X s≠0:=(X.future s).ne';field_simp
  unfold gamma; nlinarith
theorem velocity_expand(X:Trajectory)(s:ℝ)(i:Fin 3):
    X.u s i.succ=gamma X s*speed X s i:=by unfold speed;field_simp [(X.future s).ne',gamma]
theorem accel_expand(X:Trajectory)(s:ℝ)(i:Fin 3):
    X.a s i.succ=(gamma X s)^2*dvdt X s i+X.a s 0*speed X s i:=by
  unfold dvdt;field_simp [show gamma X s≠0 from (X.future s).ne'];ring
theorem time_accel(X:Trajectory)(s:ℝ):X.a s 0=(gamma X s)^4*dot (speed X s) (dvdt X s):=by
  let v:=speed X s;let b:=dvdt X s;let g:=gamma X s;let a:=X.a s 0
  have z:=orthogonal X s;rw [split_mink] at z
  have spid:sp (X.u s) (X.a s)=g^3*dot v b+g*a*dot v v:=by
    unfold sp dot;rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _;rw [velocity_expand X s i,accel_expand X s i];change (g*v i)*(g^2*b i+a*v i)=_;ring
  rw [spid] at z
  change -(g*a)+(g^3*dot v b+g*a*dot v v)=0 at z
  have norm:g^2*(1-dot v v)=1:=gamma_relation X s
  change a=g^4*dot v b
  linear_combination -g*z-a*norm
theorem actual_lienard(X:Trajectory)(s:ℝ):
    acc2 X s=(gamma X s)^4*dot (dvdt X s) (dvdt X s)+
      (gamma X s)^6*(dot (speed X s) (dvdt X s))^2:=by
  let v:=speed X s;let b:=dvdt X s;let g:=gamma X s;let a:=X.a s 0
  have spid:sp (X.a s) (X.a s)=g^4*dot b b+2*g^2*a*dot v b+a^2*dot v v:=by
    unfold sp dot;rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro i _;rw [accel_expand X s i];change (g^2*b i+a*v i)*(g^2*b i+a*v i)=_;ring
  have d:a=g^4*dot v b:=time_accel X s
  have n:g^2*(1-dot v v)=1:=gamma_relation X s
  rw [acc2,split_mink,spid];change -(a*a)+_=g^4*dot b b+g^6*(dot v b)^2
  rw [d];linear_combination -(g^6*(dot v b)^2)*n
#print axioms actual_lienard
end AdS5CFT4.Moduli.RetardedString

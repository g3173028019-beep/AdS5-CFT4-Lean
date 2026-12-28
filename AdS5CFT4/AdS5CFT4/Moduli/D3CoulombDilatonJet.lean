import AdS5CFT4.Moduli.D3CoulombDilatonDBI
/-! Actual scalar coordinate two-jets of a nonconstant four-dimensional
Coulomb compensator, not a homogeneous velocity approximation. The
quadratic D3 kinetic term is the ordinary free radial scalar; its
actual flat wave equation becomes □τ=(∂τ)² under the nonlinear
field redefinition r=f exp(−τ). -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open Finset Matrix
open scoped BigOperators
abbrev Mat:=Matrix Ix Ix ℝ
structure Scalar4 where
  field:Vec→ℝ
  d:Vec→Vec
  h:Vec→Mat
  first:∀x i,HasDerivAt (fun t=>field (Function.update x i t)) (d x i) (x i)
  second:∀x i j,HasDerivAt (fun t=>d (Function.update x i t) j) (h x i j) (x i)
  sym:∀x i j,h x i j=h x j i

def box(H:Mat):ℝ:=∑i:Ix,sign i*H i i
def scaleField(f:ℝ)(T:Scalar4)(x:Vec):ℝ:=f*Real.exp (-(T.field x))
def scaleGrad(f:ℝ)(T:Scalar4)(x:Vec):Vec:=fun i=> -scaleField f T x*T.d x i
def scaleHess(f:ℝ)(T:Scalar4)(x:Vec):Mat:=fun i j=>scaleField f T x*(T.d x i*T.d x j-T.h x i j)

theorem scale_first(f:ℝ)(T:Scalar4)(x:Vec)(i:Ix):
    HasDerivAt (fun t=>scaleField f T (Function.update x i t)) (scaleGrad f T x i) (x i):=by
  have h:=(((T.first x i).fun_neg.exp).const_mul f)
  apply h.congr_deriv
  unfold scaleGrad scaleField
  rw [Function.update_eq_self]
  ring
theorem scale_second(f:ℝ)(T:Scalar4)(x:Vec)(i j:Ix):
    HasDerivAt (fun t=>scaleGrad f T (Function.update x i t) j) (scaleHess f T x i j) (x i):=by
  have a:HasDerivAt (fun t=> -scaleField f T (Function.update x i t)) (-(scaleGrad f T x i)) (x i):=
    (scale_first f T x i).fun_neg
  have b:=a.fun_mul (T.second x i j)
  apply b.congr_deriv
  rw [Function.update_eq_self]
  unfold scaleGrad scaleHess
  ring

def radialScalar(f:ℝ)(T:Scalar4):Scalar4 where
  field:=scaleField f T
  d:=scaleGrad f T
  h:=scaleHess f T
  first:=scale_first f T
  second:=scale_second f T
  sym x i j:=by unfold scaleHess;rw [T.sym x i j,mul_comm (T.d x i) (T.d x j)]

theorem compensator_wave(f:ℝ)(T:Scalar4)(x:Vec):
    box ((radialScalar f T).h x)=scaleField f T x*(minkNorm (T.d x)-box (T.h x)):=by
  change box (scaleHess f T x)=_
  unfold box scaleHess minkNorm
  simp_rw [mul_sub,sum_sub_distrib,mul_sum,pow_two]
  apply congrArg₂ (·-·) <;> apply sum_congr rfl <;> intro i _ <;>ring

theorem on_shell_compensator(f:ℝ)(fp:0<f)(T:Scalar4)(x:Vec):
    box ((radialScalar f T).h x)=0 ↔ box (T.h x)=minkNorm (T.d x):=by
  have rp:scaleField f T x≠0:=by unfold scaleField;positivity
  rw [compensator_wave,mul_eq_zero]
  simp only [rp,false_or,sub_eq_zero]
  exact eq_comm

/-- The genuine quadratic radial kinetic variation. Its local
divergence equation below is the usual free wave Euler equation. -/
def quadratic(T:ℝ)(p:Vec):ℝ:= -T*minkNorm p/2
theorem kinetic_variation(T:ℝ)(p q:Vec):
    HasDerivAt (fun s:ℝ=>quadratic T (fun i=>p i+s*q i))
      (-T*(∑i:Ix,sign i*p i*q i)) 0:=by
  have h(i:Ix):HasDerivAt (fun s:ℝ=>sign i*(p i+s*q i)^2) (sign i*(2*p i*q i)) 0:=by
    have j:=(((hasDerivAt_id (0:ℝ)).mul_const (q i)).const_add (p i)).pow 2
    simpa [pow_two,mul_assoc] using j.const_mul (sign i)
  unfold quadratic minkNorm
  apply (((HasDerivAt.fun_sum (u:=univ) (fun i _=>h i)).const_mul (-T)).div_const 2).congr_deriv
  simp_rw [show ∀i:Ix,sign i*(2*p i*q i)=2*(sign i*p i*q i) by intro i;ring,←mul_sum]
  ring

def kineticMomentum(T:ℝ)(p:Vec)(i:Ix):ℝ:=-T*sign i*p i
theorem kinetic_euler(T:ℝ)(U:Scalar4)(x:Vec):
    (∑i:Ix,deriv (fun t=>kineticMomentum T (U.d (Function.update x i t)) i) (x i))=
      -T*box (U.h x):=by
  unfold kineticMomentum box
  simp_rw [((U.second x _ _).const_mul (-T*sign _)).deriv]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

#print axioms compensator_wave
#print axioms on_shell_compensator
#print axioms kinetic_variation
#print axioms kinetic_euler
end AdS5CFT4.Moduli.CoulombDilaton

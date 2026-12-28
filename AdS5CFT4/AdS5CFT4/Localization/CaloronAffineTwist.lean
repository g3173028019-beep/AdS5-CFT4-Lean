import AdS5CFT4.Localization.CaloronHolonomy
/-! The affine constituent is obtained from a trace-free lift of
the Wilson angle. A diagonal complex phase has an adjoint-periodic
action even when its own monodromy is a nontrivial center element.
This is a transformation of the selected fields, not an assertion
that it is a strictly periodic SU(N) gauge redundancy for all
global-form observables. -/
noncomputable section
open Complex Matrix Finset
namespace AdS5CFT4.Localization.Caloron
variable {n:ℕ}

def meanLift(d:colors n→ℤ):ℝ:=(∑i:colors n,(d i:ℝ))/((n:ℝ)+1)
def liftVector(d:colors n→ℤ)(i:colors n):ℝ:=d i-meanLift d
def lifted(μ:colors n→ℝ)(d:colors n→ℤ)(i:colors n):ℝ:=μ i+liftVector d i
def affineLift(n:ℕ)(i:colors n):ℤ:=if i=0 then 1 else 0
theorem lift_trace(d:colors n→ℤ):∑i:colors n,liftVector d i=0:=by
  unfold liftVector meanLift
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp [show ((n:ℝ)+1)≠0 by positivity]
  <;>ring
theorem lifted_trace(μ:colors n→ℝ)(d:colors n→ℤ):
    (∑i:colors n,lifted μ d i)=∑i:colors n,μ i:=by
  unfold lifted;rw [sum_add_distrib,lift_trace,add_zero]
theorem affine_gap{n:ℕ}(P:0<n)(μ:colors n→ℝ):
    lifted μ (affineLift n) 0-lifted μ (affineLift n) (Fin.last n)=gap μ (Fin.last n):=by
  have H:Fin.last n≠(0:colors n):=by
    intro E;have K:=congrArg Fin.val E;simp at K;omega
  unfold lifted liftVector affineLift
  simp only [if_pos rfl,if_neg H,ite_true,Int.cast_one,Int.cast_zero]
  rw [gap,wrap,next_last,if_pos rfl]
  ring

def angular(L:ℝ)(d:colors n→ℤ)(i:colors n):ℝ:=2*Real.pi/L*liftVector d i
def Uphase(L:ℝ)(d:colors n→ℤ)(t:ℝ)(i:colors n):ℂ:=
  exp (-I*(angular L d i:ℂ)*(t:ℂ))
def U(L:ℝ)(d:colors n→ℤ)(t:ℝ):Matrix (colors n) (colors n) ℂ:=
  diagonal (Uphase L d t)

theorem angular_trace(L:ℝ)(d:colors n→ℤ):∑i:colors n,angular L d i=0:=by
  unfold angular;rw [←mul_sum,lift_trace,mul_zero]
theorem phase_norm(L:ℝ)(d:colors n→ℤ)(t:ℝ)(i:colors n):
    ‖Uphase L d t i‖=1:=by
  rw [Uphase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]
theorem actual_det(L:ℝ)(d:colors n→ℤ)(t:ℝ):(U L d t).det=1:=by
  rw [U,det_diagonal]
  unfold Uphase
  rw [←Complex.exp_sum]
  have E:(∑i:colors n,-I*(angular L d i:ℂ)*(t:ℂ))=
      -I*((∑i:colors n,angular L d i:ℝ):ℂ)*(t:ℂ):=by
    simp only [Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  rw [E,angular_trace]
  simp
theorem monodromy{L:ℝ}(H:L≠0)(d:colors n→ℤ)(t:ℝ)(i:colors n):
    Uphase L d (t+L) i=exp (2*Real.pi*I*(meanLift d:ℂ))*Uphase L d t i:=by
  unfold Uphase
  have E: -I*(angular L d i:ℂ)*((t+L:ℝ):ℂ)=
      (-(d i:ℤ):ℂ)*(2*Real.pi*I)+2*Real.pi*I*(meanLift d:ℂ)-I*(angular L d i:ℂ)*(t:ℂ):=by
    unfold angular liftVector
    push_cast
    field_simp [show (L:ℂ)≠0 by exact_mod_cast H] <;>ring
  rw [E,sub_eq_add_neg,Complex.exp_add,Complex.exp_add,←Int.cast_neg,Complex.exp_int_mul_two_pi_mul_I,one_mul]
  congr 1;ring

def colorPhase(L:ℝ)(d:colors n→ℤ)(t:ℝ)(i j:colors n):ℂ:=
  exp (-I*((angular L d i:ℂ)-(angular L d j:ℂ))*(t:ℂ))
def twist(L:ℝ)(d:colors n→ℤ)(t:ℝ)(A:Matrix (colors n) (colors n) ℂ):Matrix (colors n) (colors n) ℂ:=
  fun i j=>colorPhase L d t i j*A i j

theorem phase_ratio(L:ℝ)(d:colors n→ℤ)(t:ℝ)(i j:colors n):
    colorPhase L d t i j=Uphase L d t i/(Uphase L d t j):=by
  unfold colorPhase Uphase
  rw [←Complex.exp_sub]
  congr 1
  ring
theorem color_period{L:ℝ}(H:L≠0)(d:colors n→ℤ)(t:ℝ)(i j:colors n):
    colorPhase L d (t+L) i j=colorPhase L d t i j:=by
  rw [phase_ratio,monodromy H,monodromy H,phase_ratio,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
theorem twist_period{L:ℝ}(H:L≠0)(d:colors n→ℤ)(t:ℝ)(A:Matrix (colors n) (colors n) ℂ):
    twist L d (t+L) A=twist L d t A:=by
  ext i j;unfold twist;rw [color_period H]
theorem phase_chain(L:ℝ)(d:colors n→ℤ)(t:ℝ)(i j k:colors n):
    colorPhase L d t i j*colorPhase L d t j k=colorPhase L d t i k:=by
  unfold colorPhase
  rw [←Complex.exp_add]
  congr 1;ring
theorem phase_diag(L:ℝ)(d:colors n→ℤ)(t:ℝ)(i:colors n):
    colorPhase L d t i i=1:=by simp [colorPhase]
theorem twist_mul(L:ℝ)(d:colors n→ℤ)(t:ℝ)(A B:Matrix (colors n) (colors n) ℂ):
    twist L d t (A*B)=twist L d t A*twist L d t B:=by
  ext i j
  change colorPhase L d t i j*(A*B) i j=(twist L d t A*twist L d t B) i j
  rw [Matrix.mul_apply,Matrix.mul_apply,mul_sum]
  apply sum_congr rfl;intro k _
  change colorPhase L d t i j*(A i k*B k j)=colorPhase L d t i k*A i k*(colorPhase L d t k j*B k j)
  rw [show colorPhase L d t i k*A i k*(colorPhase L d t k j*B k j)=
    (colorPhase L d t i k*colorPhase L d t k j)*(A i k*B k j) by ring,phase_chain]

theorem twist_trace(L:ℝ)(d:colors n→ℤ)(t:ℝ)(A:Matrix (colors n) (colors n) ℂ):
    (twist L d t A).trace=A.trace:=by
  unfold Matrix.trace
  simp [twist,phase_diag]

#print axioms affine_gap
#print axioms actual_det
#print axioms twist_period
#print axioms twist_mul
end AdS5CFT4.Localization.Caloron

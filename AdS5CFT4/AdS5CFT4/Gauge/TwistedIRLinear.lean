import AdS5CFT4.Gauge.TwistedIRPotential
/-! Actual ordinary parameter jets of the fixed-flux trace reversed
internal Einstein row and constrained STU scalar forces at the
equal magnetic IR. The flux is fixed, NOT its orthonormal field
strength when the size changes. Kinetic Laplacian and metric
binding to the literal field equations are separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR
open Real Finset
open scoped BigOperators
def scalarForce(L U:ℝ)(x:LogX)(i:Fin 3):ℝ:=
    (4*exp (-x i)-exp (-4*U-2*x i))/L^2
def projectedForce(L U:ℝ)(x:LogX)(i:Fin 3):ℝ:=
    scalarForce L U x i-(∑j:Fin 3,scalarForce L U x j)/3
def innerForce(L U:ℝ)(x:LogX):ℝ:=
    (-4*(∑i:Fin 3,exp (-x i))+(∑i:Fin 3,exp (-4*U-2*x i)))/(3*L^2)
theorem actual_scalar_force_jet(L u:ℝ)(x:LogX)(i:Fin 3):
    HasDerivAt (fun t=>scalarForce L (t*u) (fun i=>t*x i) i)
      ((-2*x i+4*u)/L^2) 0:=by
  have E:(fun t:ℝ=>scalarForce L (t*u) (fun i=>t*x i) i)=
      fun t=>(4*exp (-x i*t)-exp ((-4*u-2*x i)*t))/L^2:=by
    funext t
    unfold scalarForce
    rw [show -(t*x i)=-x i*t by ring,show -4*(t*u)-2*(t*x i)=(-4*u-2*x i)*t by ring]
  rw [E]
  apply (((exp_jet (-x i) 0).const_mul 4).fun_sub (exp_jet (-4*u-2*x i) 0)).div_const (L^2) |>.congr_deriv
  simp <;>ring
theorem actual_projected_force_jet(L u:ℝ)(x:LogX)(hx:∑i:Fin 3,x i=0)(i:Fin 3):
    HasDerivAt (fun t=>projectedForce L (t*u) (fun i=>t*x i) i) (-2*x i/L^2) 0:=by
  have A:=actual_scalar_force_jet L u x i
  have B:=HasDerivAt.fun_sum (u:=univ) (fun j _=>actual_scalar_force_jet L u x j)
  unfold projectedForce
  apply (A.fun_sub (B.div_const 3)).congr_deriv
  simp only [←Finset.sum_div]
  have H: (∑j:Fin 3,(-2*x j+4*u))=12*u:=by
    simp [Fin.sum_univ_three] at hx ⊢;linarith
  rw [H]
  ring
theorem actual_inner_force_jet(L u:ℝ)(x:LogX)(hx:∑i:Fin 3,x i=0):
    HasDerivAt (fun t=>innerForce L (t*u) (fun i=>t*x i)) (-4*u/L^2) 0:=by
  have E:(fun t:ℝ=>innerForce L (t*u) (fun i=>t*x i))=
      fun t=>(-4*(∑i:Fin 3,exp (-x i*t))+(∑i:Fin 3,exp ((-4*u-2*x i)*t)))/(3*L^2):=by
    funext t
    unfold innerForce
    simp_rw [show ∀i:Fin 3,-(t*x i)=-x i*t by intro i;ring,
      show ∀i:Fin 3,-4*(t*u)-2*(t*x i)=(-4*u-2*x i)*t by intro i;ring]
  rw [E]
  have A:=HasDerivAt.fun_sum (u:=univ) (fun i _=>exp_jet (-x i) 0)
  have B:=HasDerivAt.fun_sum (u:=univ) (fun i _=>exp_jet (-4*u-2*x i) 0)
  apply (((A.const_mul (-4)).fun_add B).div_const (3*L^2)).congr_deriv
  norm_num [Fin.sum_univ_three] at hx ⊢
  rw [show x 2= -x 0-x 1 by linarith]
  ring
def breathingResidual(L u u1 u2 a1:ℝ)(x:LogX)(t:ℝ):ℝ:=
    -3/L^2*exp (-2*t*u)-t*u2-2*(1/ell L+t*a1)*(t*u1)-2*(t*u1)^2-
      innerForce L (t*u) (fun i=>t*x i)
def scalarResidual(L u1 a1:ℝ)(x x1 x2:LogX)(i:Fin 3)(u t:ℝ):ℝ:=
    t*x2 i+2*(1/ell L+t*a1+t*u1)*(t*x1 i)-projectedForce L (t*u) (fun i=>t*x i) i
theorem actual_breathing_residual_jet(L u u1 u2 a1:ℝ)(x:LogX)(hx:∑i:Fin 3,x i=0):
    HasDerivAt (breathingResidual L u u1 u2 a1 x)
      (10*u/L^2-u2-2*u1/ell L) 0:=by
  have E:(fun t:ℝ=>exp (-2*t*u))=(fun t=>exp ((-2*u)*t)):=by funext t;congr 1;ring
  have A:(breathingResidual L u u1 u2 a1 x)=fun t=>
    -3/L^2*exp ((-2*u)*t)-t*u2-2*((1/ell L+t*a1)*(t*u1))-2*(t*u1)^2-innerForce L (t*u) (fun i=>t*x i):=by
    funext t;unfold breathingResidual;rw [congrFun E t];ring
  rw [A]
  have P:HasDerivAt (fun t:ℝ=>t*u1) u1 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const u1
  have Q:HasDerivAt (fun t:ℝ=>1/ell L+t*a1) a1 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const a1).const_add (1/ell L)
  have R:HasDerivAt (fun t:ℝ=>t*u2) u2 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const u2
  apply ((((((exp_jet (-2*u) 0).const_mul (-3/L^2)).fun_sub R).fun_sub
      ((Q.fun_mul P).const_mul 2)).fun_sub ((P.pow 2).const_mul 2)).fun_sub
      (actual_inner_force_jet L u x hx)).congr_deriv
  simp <;>ring
theorem actual_scalar_residual_jet(L u u1 a1:ℝ)(x x1 x2:LogX)(hx:∑i:Fin 3,x i=0)(i:Fin 3):
    HasDerivAt (scalarResidual L u1 a1 x x1 x2 i u)
      (x2 i+2*x1 i/ell L+2*x i/L^2) 0:=by
  unfold scalarResidual
  have P:HasDerivAt (fun t:ℝ=>t*x1 i) (x1 i) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const (x1 i)
  have Q:HasDerivAt (fun t:ℝ=>1/ell L+t*a1+t*u1) (a1+u1) 0:=by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const a1).const_add (1/ell L)).fun_add ((hasDerivAt_id' (0:ℝ)).mul_const u1))
  have R:HasDerivAt (fun t:ℝ=>t*x2 i) (x2 i) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const (x2 i)
  have M:(fun t:ℝ=>t*x2 i+2*(1/ell L+t*a1+t*u1)*(t*x1 i)-projectedForce L (t*u) (fun i=>t*x i) i)=
        fun t=>t*x2 i+2*((1/ell L+t*a1+t*u1)*(t*x1 i))-projectedForce L (t*u) (fun i=>t*x i) i:=by funext t;ring
  rw [M]
  apply ((R.fun_add ((Q.fun_mul P).const_mul 2)).fun_sub (actual_projected_force_jet L u x hx i)).congr_deriv
  simp <;>ring
def breathingMass(L:ℝ):ℝ:=10/L^2
def scalarMass(L:ℝ):ℝ:= -2/L^2
theorem actual_IR_masses {L:ℝ}(hl:0<L):
    breathingMass L*(ell L)^2=40/9 ∧ scalarMass L*(ell L)^2= -8/9:=by
  unfold breathingMass scalarMass ell
  constructor <;>field_simp [hl.ne'] <;>ring
theorem actual_dimensions {L:ℝ}(hl:0<L):
    (∀Δ:ℝ,Δ*(Δ-2)=breathingMass L*(ell L)^2 ↔ Δ=10/3∨Δ= -(4/3))∧
    (∀Δ:ℝ,Δ*(Δ-2)=scalarMass L*(ell L)^2 ↔ Δ=4/3∨Δ=2/3)∧
    -1≤breathingMass L*(ell L)^2 ∧ -1≤scalarMass L*(ell L)^2:=by
  rw [(actual_IR_masses hl).1,(actual_IR_masses hl).2]
  refine ⟨?_,?_,by norm_num,by norm_num⟩
  · intro Δ
    constructor
    · intro E
      have H:(Δ-10/3)*(Δ+4/3)=0:=by linear_combination E
      rcases mul_eq_zero.mp H with H|H
      · left;linarith
      · right;linarith
    · rintro (rfl|rfl) <;>norm_num
  · intro Δ
    constructor
    · intro E
      have H:(Δ-4/3)*(Δ-2/3)=0:=by linear_combination E
      rcases mul_eq_zero.mp H with H|H
      · left;linarith
      · right;linarith
    · rintro (rfl|rfl) <;>norm_num
#print axioms actual_projected_force_jet
#print axioms actual_breathing_residual_jet
#print axioms actual_scalar_residual_jet
#print axioms actual_dimensions
end AdS5CFT4.Gauge.TwistedMagnetic.IR

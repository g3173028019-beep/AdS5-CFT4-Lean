import AdS5CFT4.Gauge.KKNonlinearTData
import AdS5CFT4.Gauge.KKNonAbelianScalarTrace
import AdS5CFT4.Gauge.KKNonAbelianCovariantForms
/-! Actual round-sphere tangent divergence of the T-dependent
vector TY/Δ−Y for an arbitrary real symmetric positive T.
Its exact ambient coordinate derivatives and tangent trace
give the original nonlinear magnetic flux density of
Cvetič et al. Eq.(4). No perturbative or diagonal restriction.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

def fluxVector(Ts:Mat)(y:Vec):Vec:=fun i=>action Ts y i/delta Ts y-y i
def outer(u v:Vec):Mat:=fun i j=>u i*v j
def fluxDerivative(Ts:Mat)(y:Vec):Mat:=
    (delta Ts y)⁻¹•Ts-(2/(delta Ts y)^2)•outer (action Ts y) (action Ts y)-1

theorem actual_fluxVector_tangent(Ts:Mat)(hp:positiveScalar Ts)(y:Vec)(hy:unit y):
    tangent y (fluxVector Ts y):=by
  have D:=delta_pos Ts hp y hy
  unfold tangent
  have H:dot y (fluxVector Ts y)=delta Ts y/delta Ts y-dot y y:=by
    unfold dot fluxVector delta
    simp only [mul_sub,Finset.sum_sub_distrib,←mul_div_assoc]
    rw [←Finset.sum_div]
    rfl
  rw [H,show dot y y=1 from hy,div_self D.ne',sub_self]

theorem axis_shift_jet(y:Vec)(a i:I):
    HasDerivAt (fun t=>yShift y a t i) (cartAxis a i) 0:=by
  unfold yShift cartAxis
  by_cases h:i=a
  · simp [h];exact (hasDerivAt_id' (0:ℝ)).const_add _
  · simp [h];exact hasDerivAt_const _ _

theorem actual_TY_jet(Ts:Mat)(y:Vec)(a i:I):
    HasDerivAt (fun t=>action Ts (yShift y a t) i) (Ts i a) 0:=by
  unfold action Matrix.mulVec dotProduct
  have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(axis_shift_jet y a j).const_mul (Ts i j))
  apply J.congr_deriv
  simp [cartAxis,mul_ite]

theorem symmetric_pair(Ts:Mat)(hs:Tsᵀ=Ts)(u v:Vec):matPair Ts u v=matPair Ts v u:=by
  change u ⬝ᵥ Ts*ᵥv=v ⬝ᵥ Ts*ᵥu
  nth_rw 1 [←hs]
  exact Matrix.dotProduct_transpose_mulVec _ _ _
theorem actual_delta_jet(Ts:Mat)(hs:Tsᵀ=Ts)(y:Vec)(a:I):
    HasDerivAt (fun t=>delta Ts (yShift y a t)) (2*action Ts y a) 0:=by
  have J:=actual_pair_jet (S:=fun _:ℝ=>Ts) (u:=yShift y a) (v:=yShift y a)
    (S0:=Ts) (u0:=y) (v0:=y) (dS:=0) (du:=cartAxis a) (dv:=cartAxis a) (t:=0)
    (fun i j=>hasDerivAt_const _ _) (fun i=>axis_shift_jet y a i) (fun i=>axis_shift_jet y a i)
    rfl (yShift_zero y a) (yShift_zero y a)
  apply J.congr_deriv
  rw [symmetric_pair Ts hs y (cartAxis a)]
  unfold matPair
  rw [dot_comm (cartAxis a),cart_axis_dot]
  have Z:dot y (action (0:Mat) y)=0:=by simp [action,dot]
  rw [Z]
  ring

theorem actual_fluxVector_jet(Ts:Mat)(hs:Tsᵀ=Ts)(hp:positiveScalar Ts)(y:Vec)(hy:unit y)(a i:I):
    HasDerivAt (fun t=>fluxVector Ts (yShift y a t) i) (fluxDerivative Ts y i a) 0:=by
  have J:=((actual_TY_jet Ts y a i).div (actual_delta_jet Ts hs y a)
    (by rw [yShift_zero];exact (delta_pos Ts hp y hy).ne')).fun_sub (axis_shift_jet y a i)
  apply J.congr_deriv
  rw [yShift_zero]
  change (Ts i a * delta Ts y-action Ts y i*(2*action Ts y a))/(delta Ts y)^2-cartAxis a i=
    (delta Ts y)⁻¹*Ts i a-(2/(delta Ts y)^2)*(action Ts y i*action Ts y a)-(1:Mat) i a
  unfold cartAxis
  rw [Matrix.one_apply]
  field_simp [(delta_pos Ts hp y hy).ne']
  <;>ring

theorem outer_trace(u v:Vec):(outer u v).trace=dot u v:=rfl
theorem outer_action(u v w:Vec):action (outer u v) w=(dot v w)•u:=by
  funext i
  unfold action Matrix.mulVec dotProduct dot outer
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem action_smul(t:ℝ)(A:Mat)(u:Vec):action (t•A) u=t•action A u:=by
  exact Matrix.smul_mulVec _ _ _

def sphereDiv(Ts:Mat)(y:Vec):ℝ:=(fluxDerivative Ts y).trace-dot y (action (fluxDerivative Ts y) y)

theorem trace_fluxDerivative(Ts:Mat)(y:Vec):
    (fluxDerivative Ts y).trace=Ts.trace/delta Ts y-
      2*dot (action Ts y) (action Ts y)/(delta Ts y)^2-6:=by
  unfold fluxDerivative
  rw [Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,outer_trace]
  simp [Matrix.trace_one,I,smul_eq_mul]
  ring
theorem normal_fluxDerivative(Ts:Mat)(hp:positiveScalar Ts)(y:Vec)(hy:unit y):
    dot y (action (fluxDerivative Ts y) y)= -2:=by
  unfold fluxDerivative
  rw [action_sub,action_sub,action_smul,action_smul,outer_action,show action (1:Mat) y=y by unfold action;simp]
  rw [dot_sub_right,dot_sub_right,dot_smul_right,dot_smul_right,dot_smul_right]
  have H:dot y (action Ts y)=delta Ts y:=rfl
  rw [dot_comm (action Ts y) y]
  simp only [H,show dot y y=1 from hy]
  field_simp [(delta_pos Ts hp y hy).ne']
  <;>ring

theorem actual_sphere_divergence(Ts:Mat)(hp:positiveScalar Ts)(y:Vec)(hy:unit y):
    sphereDiv Ts y=Ts.trace/delta Ts y-
      2*dot (action Ts y) (action Ts y)/(delta Ts y)^2-4:=by
  unfold sphereDiv
  rw [trace_fluxDerivative,normal_fluxDerivative Ts hp y hy]
  ring
def magneticU(Ts:Mat)(y:Vec):ℝ:=2*dot (action Ts y) (action Ts y)-delta Ts y*Ts.trace
theorem actual_original_U(Ts:Mat)(hs:Tsᵀ=Ts)(y:Vec):
    magneticU Ts y=2*dot y (action (Ts*Ts) y)-delta Ts y*Ts.trace:=by
  unfold magneticU
  have E:dot y (action (Ts*Ts) y)=dot (action Ts y) (action Ts y):=by
    change y ⬝ᵥ ((Ts*Ts)*ᵥy)=(Ts*ᵥy) ⬝ᵥ (Ts*ᵥy)
    rw [←Matrix.mulVec_mulVec]
    nth_rw 1 [←hs]
    exact Matrix.dotProduct_transpose_mulVec _ _ _
  rw [E]
def fluxDensity(Ts:Mat)(y:Vec):ℝ:= -(magneticU Ts y)/(delta Ts y)^2
theorem actual_magnetic_density_divergence(Ts:Mat)(hp:positiveScalar Ts)(y:Vec)(hy:unit y):
    fluxDensity Ts y=4+sphereDiv Ts y:=by
  rw [actual_sphere_divergence Ts hp y hy]
  unfold fluxDensity magneticU
  field_simp [(delta_pos Ts hp y hy).ne']
  <;>ring
#print axioms actual_fluxVector_tangent
#print axioms actual_fluxVector_jet
#print axioms actual_sphere_divergence
#print axioms actual_original_U
#print axioms actual_magnetic_density_divergence
end AdS5CFT4.Gauge.KKNonAbelian

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! Dimension-independent real spherical angle-length estimate.
The arccos endpoint derivative singularity is avoided with
a genuine regularization c<1, followed by a true limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.OpticalSphere
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Interval Topology
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
theorem inner_unit_abs {p q:E}(hp:‖p‖=1)(hq:‖q‖=1):|⟪p,q⟫_ℝ|≤1:=by
  simpa [hp,hq] using abs_real_inner_le_norm p q
theorem tangent_projection {p q v:E}(hp:‖p‖=1)(hq:‖q‖=1)(hv:⟪q,v⟫_ℝ=0):
    |⟪p,v⟫_ℝ|≤sqrt (1-⟪p,q⟫_ℝ^2)*‖v‖:=by
  let u:=⟪p,q⟫_ℝ
  let w:=p-u • q
  have A:⟪w,v⟫_ℝ=⟪p,v⟫_ℝ:=by unfold w;rw [inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero]
  have B:‖w‖^2=1-u^2:=by
    unfold w
    rw [norm_sub_sq_real,hp,norm_smul,hq,real_inner_smul_right]
    simp [u,Real.norm_eq_abs,sq_abs]
    ring
  have C:‖w‖=sqrt (1-u^2):=by rw [←B,sqrt_sq (norm_nonneg _)]
  have H:=abs_real_inner_le_norm w v
  rw [A,C] at H
  exact H
theorem actual_tangent {Y V:ℝ→E}{t:ℝ}
    (D:HasDerivAt Y (V t) t)(U:∀ᶠ s in 𝓝 t,‖Y s‖=1):
    ⟪Y t,V t⟫_ℝ=0:=by
  have H:=HasDerivAt.inner ℝ D D
  have B:(fun s=>⟪Y s,Y s⟫_ℝ)=ᶠ[𝓝 t] (fun _=>1):=by
    filter_upwards [U] with s hs
    simp [real_inner_self_eq_norm_sq,hs]
  have C:= (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq B
  have E:=H.unique C
  rw [real_inner_comm (V t) (Y t)] at E
  linarith [real_inner_comm (V t) (Y t)]
def angleReg(c:ℝ)(p q:E):ℝ:=arccos (c*⟪p,q⟫_ℝ)
def angleSlope(c:ℝ)(p q v:E):ℝ:=
    -(c*⟪p,v⟫_ℝ)/sqrt (1-(c*⟪p,q⟫_ℝ)^2)
theorem angle_reg_jet {c:ℝ}(hc:c∈Ioo (0:ℝ) 1)
    {p:E}(hp:‖p‖=1){Y:ℝ→E}{v:E}{t:ℝ}(hq:‖Y t‖=1)(D:HasDerivAt Y v t):
    HasDerivAt (fun s=>angleReg c p (Y s)) (angleSlope c p (Y t) v) t:=by
  have B:=inner_unit_abs hp hq
  have C:|c*⟪p,Y t⟫_ℝ|<1:=by
    rw [abs_mul,abs_of_pos hc.1]
    calc _≤c*1:=mul_le_mul_of_nonneg_left B hc.1.le
         _<1:=by simpa using hc.2
  have A:HasDerivAt (fun s=>c*⟪p,Y s⟫_ℝ) (c*⟪p,v⟫_ℝ) t:=by
    simpa using ((HasDerivAt.inner ℝ (hasDerivAt_const t p) D).const_mul c)
  have H:= (hasDerivAt_arccos (show c*⟪p,Y t⟫_ℝ≠ -1 by have Z:=abs_lt.mp C;linarith)
    (show c*⟪p,Y t⟫_ℝ≠1 by have Z:=abs_lt.mp C;linarith)).comp t A
  apply H.congr_deriv
  unfold angleSlope
  ring
theorem angle_bound {c:ℝ}(hc:c∈Ioo (0:ℝ) 1){p q v:E}
    (hp:‖p‖=1)(hq:‖q‖=1)(hv:⟪q,v⟫_ℝ=0):
    |angleSlope c p q v|≤‖v‖:=by
  have A:=tangent_projection hp hq hv
  have B:=inner_unit_abs hp hq
  have C:|c*⟪p,q⟫_ℝ|<1:=by
    rw [abs_mul,abs_of_pos hc.1]
    calc _≤c*1:=mul_le_mul_of_nonneg_left B hc.1.le
         _<1:=by simpa using hc.2
  have D:0<1-(c*⟪p,q⟫_ℝ)^2:=by
    have H:=abs_lt.mp C
    nlinarith [mul_pos (sub_pos.mpr H.2) (by linarith:0<1+c*⟪p,q⟫_ℝ)]
  have U:sqrt (1-⟪p,q⟫_ℝ^2)≤sqrt (1-(c*⟪p,q⟫_ℝ)^2):=by
    apply sqrt_le_sqrt
    have H:c^2≤1:=by nlinarith [hc.1,hc.2,mul_nonneg hc.1.le (sub_nonneg.mpr hc.2.le)]
    nlinarith [mul_le_mul_of_nonneg_right H (sq_nonneg ⟪p,q⟫_ℝ)]
  unfold angleSlope
  rw [abs_div,abs_neg,abs_mul,abs_of_pos hc.1,abs_of_nonneg (sqrt_nonneg _)]
  apply (div_le_iff₀ (sqrt_pos.mpr D)).2
  calc
    _≤c*(sqrt (1-⟪p,q⟫_ℝ^2)*‖v‖):=mul_le_mul_of_nonneg_left A hc.1.le
    _≤sqrt (1-⟪p,q⟫_ℝ^2)*‖v‖:=mul_le_of_le_one_left (by positivity) hc.2.le
    _≤√(1-(c*⟪p,q⟫_ℝ)^2)*‖v‖:=mul_le_mul_of_nonneg_right U (norm_nonneg _)
    _=_:=mul_comm ..
#print axioms tangent_projection
#print axioms actual_tangent
#print axioms angle_reg_jet
#print axioms angle_bound
end AdS5CFT4.Gauge.OpticalSphere

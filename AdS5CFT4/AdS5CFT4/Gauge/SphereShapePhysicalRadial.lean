import AdS5CFT4.Gauge.SphereShapeProfile
/-! Substituting actual ordinary profile derivatives back into the
original hemisphere variational operator, including the regular
normal (not singular radial-graph) leading power at the tip. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Real Set Filter
open scoped Topology

def h(a:ℝ):ℝ→ℝ:=graphProfile (gp a)
def d(a:ℝ):ℝ→ℝ:=graphDerivative (gpD a)
def dd(a z:ℝ):ℝ:=4*z^2*gpDD a (1-z^2)-2*gpD a (1-z^2)
theorem actual_h_jet {a z:ℝ}(ha:1/2≤a)(hz:0<z)(ht:z<1):
    HasDerivAt (h a) (d a z) z:=by
  exact graph_jet (gp_jet ha (by nlinarith) (by nlinarith))
theorem actual_d_jet {a z:ℝ}(ha:1/2≤a)(hz:0<z)(ht:z<1):
    HasDerivAt (d a) (dd a z) z:=by
  have G:=(gp_second ha (t:=1-z^2) (by nlinarith) (by nlinarith)).comp z
      ((hasDerivAt_pow 2 z).const_sub 1)
  have E:=(((hasDerivAt_id z).const_mul (-2)).mul G)
  apply E.congr_deriv
  unfold dd
  simp only [Function.comp_apply,id_eq]
  ring
theorem actual_radial_Jacobi {a z:ℝ}(ha:1/2≤a)(hz:0<z)(ht:z<1):
    residual (eigenvalue a) z (h a z) (d a z) (dd a z)=0:=by
  unfold h graphProfile d graphDerivative dd
  rw [actual_t_residual hz ht]
  have E:=actual_profile_equation ha (t:=1-z^2) (by nlinarith) (by nlinarith)
  rw [show 1-(1-z^2)=z^2 by ring] at E
  rw [E,mul_zero]
theorem actual_radial_work {a z:ℝ}(ha:1/2≤a)(hz:0<z)(ht:z<1):
    HasDerivAt (fun s=>p s*d a s*h a s) (energy (eigenvalue a) z (h a z) (d a z)) z:=
  actual_on_shell_work hz ht (actual_h_jet ha hz ht) (actual_d_jet ha hz ht)
     (actual_radial_Jacobi ha hz ht)

/-- The hemisphere radial graph variation h corresponds locally to
unit normal proper displacement L b h/z in the Poincare metric.
With t=b², the dimensionless normal amplitude has power t^(ℓ/2),
unlike the coordinate radial graph power t^((ℓ−1)/2). -/
def normalAmplitude(a t:ℝ):ℝ:=sqrt t*gp a t/sqrt (1-t)
theorem physical_tip_power {a:ℝ}(ha:1/2≤a):
    Tendsto (fun t=>normalAmplitude a t/t^(a+1/2)) (𝓝[>] (0:ℝ))
      (𝓝 (normalScale a*ef a 0 0)):=by
  have C:Continuous (fun t:ℝ=>sqrt (1-t)):=by fun_prop
  have E:Tendsto (fun t:ℝ=>sqrt (1-t)) (𝓝[>] 0) (𝓝 1):=by
    simpa using C.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
  have J:=(selected_tip_power ha).div E one_ne_zero
  rw [div_one] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  have T:0<t:=ht
  unfold normalAmplitude
  rw [rpow_add T,←sqrt_eq_rpow t]
  change gp a t/t^a/sqrt (1-t)=_
  rw [div_div,div_div]
  by_cases A:sqrt (1-t)=0
  · simp [A]
  · field_simp [A,(rpow_pos_of_pos T a).ne',(sqrt_pos.mpr T).ne']

theorem physical_UV {a:ℝ}(ha:1/2≤a):
    Tendsto (h a) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun z=>(h a z-1)/z^2) (𝓝[>] 0) (𝓝 (-(eigenvalue a-2)/4)) ∧
    Tendsto (fun z=>d a z/z) (𝓝[>] 0) (𝓝 (-(eigenvalue a-2)/2)):=
  UV_branch (unit_source ha) (true_source_derivative ha) (gpD_UV ha)

theorem selected_translation {z:ℝ}(hz:0<z)(ht:z<1):
    residual 2 z 1 0 0=0:=by simp [residual,q]
theorem selected_radius {z:ℝ}(hz:0<z)(ht:z<1):
    residual 0 z (1/b z) (z/(b z)^3) (1/(b z)^3+3*z^2/(b z)^5)=0:=by
  unfold residual p q
  field_simp [hz.ne',(b_pos hz ht).ne']
  linear_combination -2*(b_square hz ht)
#print axioms actual_radial_Jacobi
#print axioms actual_radial_work
#print axioms physical_tip_power
#print axioms physical_UV
end AdS5CFT4.Gauge.SphereShape

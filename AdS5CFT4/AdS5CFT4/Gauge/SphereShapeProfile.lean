import AdS5CFT4.Gauge.SphereShapeEulerEquation
import AdS5CFT4.Gauge.SphereShapeUV
import Mathlib.Analysis.Calculus.FDeriv.Extend
/-! Actual unit-source spherical shape mode for a=(ℓ−1)/2.
The genuine Euler integral is multiplied by t^a and independently
normalized from the UV moments. This is a selected regular-tip
branch, not a completeness claim about all radial solutions. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Real Set Filter
open scoped Topology
def normalScale(a:ℝ):ℝ:=(a+1/2)*(a+3/2)
def eigenvalue(a:ℝ):ℝ:=(2*a+1)*(2*a+2)
def gp(a t:ℝ):ℝ:=normalScale a*(t^a*ef a 0 t)
def gpD(a t:ℝ):ℝ:=normalScale a*(a*t^(a-1)*ef a 0 t+t^a*a*ef a 1 t)
def gpDD(a t:ℝ):ℝ:=normalScale a*
  (a*(a-1)*t^(a-2)*ef a 0 t+2*a^2*t^(a-1)*ef a 1 t+t^a*a*(a+1)*ef a 2 t)
lemma gp_jet {a t:ℝ}(ha:1/2≤a)(ht:0<t)(h1:t<1):HasDerivAt (gp a) (gpD a t) t:=by
  have E:=((Real.hasDerivAt_rpow_const (p:=a) (Or.inl ht.ne')).mul (ef_jet ha h1 0)).const_mul (normalScale a)
  apply E.congr_deriv
  unfold gpD
  norm_num
  left;ring
lemma gp_second {a t:ℝ}(ha:1/2≤a)(ht:0<t)(h1:t<1):HasDerivAt (gpD a) (gpDD a t) t:=by
  have T:=(Real.hasDerivAt_rpow_const (p:=a-1) (Or.inl ht.ne')).const_mul a
  have U:=((Real.hasDerivAt_rpow_const (p:=a) (Or.inl ht.ne')).mul_const a)
  have E:=((T.mul (ef_jet ha h1 0)).add (U.mul (ef_jet ha h1 1))).const_mul (normalScale a)
  apply E.congr_deriv
  unfold gpDD
  simp only [Nat.cast_zero,add_zero,Nat.zero_add,Nat.cast_one,show (1:ℕ)+1=2 by decide]
  rw [show a-1-1=a-2 by ring]
  ring
theorem actual_profile_equation {a t:ℝ}(ha:1/2≤a)(ht:0<t)(h1:t<1):
    4*t^2*(1-t)*gpDD a t+(10*t-6*t^2)*gpD a t-(eigenvalue a-2)*gp a t=0:=by
  unfold gpDD gpD gp eigenvalue
  have P:t^(a-1)=t^a/t:=by rw [rpow_sub ht,rpow_one]
  have Q:t^(a-2)=t^a/t^2:=by rw [rpow_sub ht,rpow_two]
  rw [P,Q]
  have E:=actual_euler_equation ha h1
  field_simp [ht.ne']
  linear_combination (4*a*normalScale a*t^a*t)*E
lemma unit_source {a:ℝ}(ha:1/2≤a):gp a 1=1:=by
  rw [gp,one_rpow,(ef_UV_moments ha).1]
  unfold normalScale
  field_simp [show a+1/2≠0 by linarith,show a+3/2≠0 by linarith]
lemma rpow_UV(a:ℝ):Tendsto (fun t:ℝ=>t^a) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have C:ContinuousAt (fun t:ℝ=>t^a) 1:=continuousAt_id.rpow_const (Or.inl one_ne_zero)
  simpa [one_rpow] using C.tendsto.mono_left nhdsWithin_le_nhds
lemma gp_UV {a:ℝ}(ha:1/2≤a):Tendsto (gp a) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have H:=((rpow_UV a).mul (ef_UV ha 0 (by decide))).const_mul (normalScale a)
  rw [(ef_UV_moments ha).1,mul_comm (normalScale a),one_mul] at H
  convert H using 1
  · funext t;unfold gp;ring
  · unfold normalScale
    field_simp [show a+1/2≠0 by linarith,show a+3/2≠0 by linarith]
lemma gpD_UV {a:ℝ}(ha:1/2≤a):
    Tendsto (gpD a) (𝓝[<] (1:ℝ)) (𝓝 ((eigenvalue a-2)/4)):=by
  have H:=((((rpow_UV (a-1)).const_mul a).mul (ef_UV ha 0 (by decide))).add
    (((rpow_UV a).mul_const a).mul (ef_UV ha 1 (by decide)))).const_mul (normalScale a)
  rw [(ef_UV_moments ha).1,(ef_UV_moments ha).2] at H
  convert H using 1
  · rfl
  · unfold normalScale eigenvalue
    field_simp [show a+1/2≠0 by linarith,show a+3/2≠0 by linarith]
    ring
theorem true_source_derivative {a:ℝ}(ha:1/2≤a):
    HasDerivWithinAt (gp a) ((eigenvalue a-2)/4) (Iio (1:ℝ)) 1:=by
  have E:Tendsto (fun t=>deriv (gp a) t) (𝓝[<] (1:ℝ)) (𝓝 ((eigenvalue a-2)/4)):=by
    apply (gpD_UV ha).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
    exact (gp_jet ha ht.1 ht.2).deriv.symm
  have N:Ioo (0:ℝ) 1∈𝓝[<] (1:ℝ):=Ioo_mem_nhdsLT zero_lt_one
  have C:ContinuousWithinAt (gp a) (Ioo (0:ℝ) 1) 1:=by
    unfold ContinuousWithinAt
    rw [unit_source ha]
    exact (gp_UV ha).mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)
  exact (hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo (0:ℝ) 1)
    (fun t ht=>(gp_jet ha ht.1 ht.2).differentiableAt.differentiableWithinAt) C N E).mono Iio_subset_Iic_self

theorem selected_tip_power {a:ℝ}(ha:1/2≤a):
    Tendsto (fun t=>gp a t/t^a) (𝓝[>] (0:ℝ)) (𝓝 (normalScale a*ef a 0 0)):=by
  have H:Tendsto (fun t:ℝ=>normalScale a*ef a 0 t) (𝓝[>] 0) (𝓝 (normalScale a*ef a 0 0)):=
    ((ef_jet ha (show (0:ℝ)<1 by norm_num) 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).const_mul (normalScale a)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  have T:0<t:=ht
  unfold gp
  field_simp [(rpow_pos_of_pos T a).ne']

#print axioms actual_profile_equation
#print axioms true_source_derivative
#print axioms selected_tip_power
end AdS5CFT4.Gauge.SphereShape

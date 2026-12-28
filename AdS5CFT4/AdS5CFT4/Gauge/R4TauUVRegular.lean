import AdS5CFT4.Gauge.R4TauHorizon
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-! Actual first, second, and third normalized radial derivatives
have finite UV limits in the selected horizon-regular jet.
This justifies dropping the positive-u powers of higher
derivative boundary terms, not an assumption that all
higher-derivative terms can be dropped in the bulk. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Tau
open Real Filter Set
open AdS5CFT4.Gauge.R4Current (f interior_f)
open AdS5CFT4.Gauge.R4Kappa (bD)
open scoped Topology
def UVL(γ z u:ℝ):ℝ:=
   γ*bD u+z*l1 u+γ*z*l11 u+z^2*(n2 u/f u)+γ*z^2*(n21 u/f u)
theorem actual_UVL {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ z:ℝ):UVL γ z u=L γ z u:=by
  unfold UVL L
  rw [actual_l2_value hu,actual_l21_value hu]
theorem actual_UVL_smooth {u:ℝ}(up:0≤u)(uh:u<1)(γ z:ℝ):ContDiffAt ℝ ⊤ (UVL γ z) u:=by
  have E:0<f u:=by unfold f;nlinarith [mul_pos (sub_pos.mpr uh) (show 0<1+u by linarith)]
  have A:ContDiffAt ℝ ⊤ bD u:=by unfold bD;fun_prop
  have B:ContDiffAt ℝ ⊤ l1 u:=by unfold l1 f;fun_prop (disch:=exact E.ne')
  have C:ContDiffAt ℝ ⊤ l11 u:=by unfold l11 dPoly f;fun_prop (disch:=exact E.ne')
  have D:ContDiffAt ℝ ⊤ n2 u:=by unfold n2;fun_prop (disch:=linarith)
  have W:ContDiffAt ℝ ⊤ f u:=by unfold f;fun_prop
  have P0:ContDiffAt ℝ ⊤ P u:=by unfold P;fun_prop
  have Q0:ContDiffAt ℝ ⊤ Q u:=by unfold Q;fun_prop
  have log0:ContDiffAt ℝ ⊤ (fun t:ℝ=>log (1+t)) u:=by fun_prop (disch:=linarith)
  have J:ContDiffAt ℝ ⊤ flux21 u:=((P0.add (Q0.mul contDiffAt_const)).add
    ((contDiffAt_const.sub Q0).mul log0)).sub contDiffAt_const
  have N:ContDiffAt ℝ ⊤ n21 u:=contDiffAt_id.mul J
  exact (((((contDiffAt_const.mul A).add (contDiffAt_const.mul B)).add (contDiffAt_const.mul C)).add
    (contDiffAt_const.mul (D.div W E.ne'))).add (contDiffAt_const.mul (N.div W E.ne')))
def ratio2(γ z u:ℝ):ℝ:=deriv (UVL γ z) u+(UVL γ z u)^2
def ratio3(γ z u:ℝ):ℝ:=deriv (ratio2 γ z) u+ratio2 γ z u*UVL γ z u
theorem ratio2_smooth {u:ℝ}(up:0≤u)(uh:u<1)(γ z:ℝ):
    ContDiffAt ℝ ⊤ (ratio2 γ z) u:=by
  have C:=actual_UVL_smooth up uh γ z
  exact (C.derivWithin (by simp)).add (C.pow 2)
theorem ratio3_smooth {u:ℝ}(up:0≤u)(uh:u<1)(γ z:ℝ):
    ContDiffAt ℝ ⊤ (ratio3 γ z) u:=by
  have C:=ratio2_smooth up uh γ z
  exact (C.derivWithin (by simp)).add (C.mul (actual_UVL_smooth up uh γ z))
theorem actual_near_field_jet {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ z:ℝ):
    (deriv (field γ z))=ᶠ[𝓝 u](fun t=>field γ z t*UVL γ z t):=by
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
  rw [(actual_field_jet ht γ z).deriv,actual_UVL ht γ z]
theorem actual_field_second {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ z:ℝ):
    deriv (deriv (field γ z)) u=field γ z u*ratio2 γ z u:=by
  have C:=((actual_UVL_smooth hu.1.le hu.2 γ z).differentiableAt (by simp)).hasDerivAt
  have D:=actual_field_jet hu γ z
  rw [←actual_UVL hu γ z] at D
  rw [(actual_near_field_jet hu γ z).deriv_eq,(D.fun_mul C).deriv]
  unfold ratio2;ring
theorem actual_field_third {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ z:ℝ):
    deriv (deriv (deriv (field γ z))) u=field γ z u*ratio3 γ z u:=by
  have E:(deriv (deriv (field γ z)))=ᶠ[𝓝 u](fun t=>field γ z t*ratio2 γ z t):=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact actual_field_second ht γ z
  have C:=((ratio2_smooth hu.1.le hu.2 γ z).differentiableAt (by simp)).hasDerivAt
  have D:=actual_field_jet hu γ z
  rw [←actual_UVL hu γ z] at D
  rw [E.deriv_eq,(D.fun_mul C).deriv]
  unfold ratio3;ring
theorem actual_finite_ratio_limits(γ z:ℝ):
    Tendsto (fun u=>deriv (field γ z) u/field γ z u) (𝓝[>] 0) (𝓝 (UVL γ z 0))∧
    Tendsto (fun u=>deriv (deriv (field γ z)) u/field γ z u) (𝓝[>] 0) (𝓝 (ratio2 γ z 0))∧
    Tendsto (fun u=>deriv (deriv (deriv (field γ z))) u/field γ z u) (𝓝[>] 0) (𝓝 (ratio3 γ z 0)):=by
  have C1:ContinuousAt (UVL γ z) 0:=(actual_UVL_smooth le_rfl (by norm_num) γ z).continuousAt
  have C2:ContinuousAt (ratio2 γ z) 0:=(ratio2_smooth le_rfl (by norm_num) γ z).continuousAt
  have C3:ContinuousAt (ratio3 γ z) 0:=(ratio3_smooth le_rfl (by norm_num) γ z).continuousAt
  refine ⟨?_,?_,?_⟩
  · apply (C1.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
    rw [(actual_field_jet ⟨up,uh⟩ γ z).deriv,actual_UVL ⟨up,uh⟩ γ z]
    unfold field;field_simp [Real.exp_ne_zero]
  · apply (C2.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
    rw [actual_field_second ⟨up,uh⟩ γ z]
    unfold field;field_simp [Real.exp_ne_zero]
  · apply (C3.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
    rw [actual_field_third ⟨up,uh⟩ γ z]
    unfold field;field_simp [Real.exp_ne_zero]
#print axioms actual_field_second
#print axioms actual_field_third
#print axioms actual_finite_ratio_limits
end AdS5CFT4.Gauge.R4Tau

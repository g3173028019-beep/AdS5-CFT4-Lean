import AdS5CFT4.Protected.ScalarLocalStateWardFlux
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.LocalStateDetector
open Real Filter
open scoped Topology
lemma numerator_bound{r t:ℝ}(hr:0≤r)(ht:0≤t):r^3*t*(t^2+r^2+1)≤((r+t)^2+1)^3/4:=by
 let D:ℝ:=(r+t)^2+1
 have X:r^2≤D:=by unfold D;nlinarith [mul_nonneg hr ht]
 have Y:r*t≤D/4:=by unfold D;nlinarith [sq_nonneg (r-t)]
 have Z:t^2+r^2+1≤D:=by unfold D;nlinarith [mul_nonneg hr ht]
 calc _=r^2*(r*t)*(t^2+r^2+1):=by ring
  _≤D*(D/4)*D:=mul_le_mul (mul_le_mul X Y (mul_nonneg hr ht) (by positivity [show 0<D by unfold D;positivity])) Z (by positivity) (by unfold D;positivity)
  _=_:=by unfold D;ring
theorem density_bound{r:ℝ}(hr:0≤r)(u:ℝ):0≤unitDensity r u ∧ unitDensity r u≤8*unitKernel u:=by
 unfold unitDensity unitKernel
 split_ifs with h
 · have H:=numerator_bound hr h
   have Q:0<(1+u^2)^3*((2*r+u)^2+1)^3:=by positivity
   refine ⟨div_nonneg (by positivity) Q.le,?_⟩
   have E:(r+(r+u))^2+1=(2*r+u)^2+1:=by ring
   rw [E] at H
   calc _≤(8*((2*r+u)^2+1)^3)/((1+u^2)^3*((2*r+u)^2+1)^3):=div_le_div_of_nonneg_right (by linarith) Q.le
    _=_:=by field_simp (disch:=positivity) <;>ring
 · exact ⟨le_rfl,by positivity⟩
def scaled(u h:ℝ):ℝ:=32*(1+u*h)*((1+u*h)^2+1+h^2)/((1+u^2)^3*((2+u*h)^2+h^2)^3)
lemma scaled0(u:ℝ):scaled u 0=unitKernel u:=by unfold scaled unitKernel;field_simp (disch:=positivity) <;>ring
theorem actual_point_limit(u:ℝ):Tendsto (fun r:ℝ=>unitDensity r u) atTop (𝓝 (unitKernel u)):=by
 have C:ContinuousAt (scaled u) 0:=by
  have N:Continuous (fun h:ℝ=>32*(1+u*h)*((1+u*h)^2+1+h^2)):=by fun_prop
  have D:Continuous (fun h:ℝ=>(1+u^2)^3*((2+u*h)^2+h^2)^3):=by fun_prop
  unfold scaled
  apply N.continuousAt.div D.continuousAt
  change (1+u^2)^3*((2+u*0)^2+0^2)^3≠0
  exact mul_ne_zero (pow_ne_zero _ (by positivity)) (by norm_num)
 have H:=C.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
 rw [scaled0] at H
 apply H.congr';filter_upwards [eventually_gt_atTop (max 0 (-u))] with r hr
 have R:0<r:=lt_of_le_of_lt (le_max_left _ _) hr
 have U:0≤r+u:=by linarith [lt_of_le_of_lt (le_max_right (0:ℝ) (-u)) hr]
 change scaled u r⁻¹=unitDensity r u
 rw [unitDensity,if_pos U];unfold scaled;field_simp [R.ne'] <;>ring
#print axioms density_bound
#print axioms actual_point_limit
end AdS5CFT4.Protected.LocalStateDetector

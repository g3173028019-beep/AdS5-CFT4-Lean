import AdS5CFT4.Moduli.LLMConnectionBounds
import AdS5CFT4.Localization.DefectQuarticCauchy
/-! Actual one-dimensional reductions of the original Cartesian
LLM Poisson and connection kernels over a half-plane. Reuse the
independent ordinary Cauchy second-power and odd integrals from
Localization only as common mathematics, not as a physical source. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.HalfPlane
open Real Filter Set MeasureTheory
open scoped Topology
open AdS5CFT4.Localization.DefectQuarticCauchy (k1 k2 o2 k1_integrable k2_integral o2_integral)

def distance(v y:ℝ):ℝ:=sqrt (v^2+y^2)
theorem distance_pos {y:ℝ}(yp:0<y)(v:ℝ):0<distance v y:=sqrt_pos.mpr (by positivity)
theorem distance_sq(v y:ℝ):(distance v y)^2=v^2+y^2:=sq_sqrt (by positivity)
theorem distance_ge_y {y:ℝ}(yp:0<y)(v:ℝ):y≤distance v y:=
  (sq_le_sq₀ yp.le (distance_pos yp v).le).1 (by rw [distance_sq];nlinarith [sq_nonneg v])
theorem distance_ge_abs {y:ℝ}(yp:0<y)(v:ℝ):|v|≤distance v y:=
  (sq_le_sq₀ (abs_nonneg _) (distance_pos yp v).le).1 (by rw [sq_abs,distance_sq];nlinarith [sq_nonneg y])

theorem slice_green {y:ℝ}(yp:0<y)(v:ℝ):
    (∫u:ℝ,green u v y)=y^2/(2*(distance v y)^3):=by
  have E(u:ℝ):green u v y=(y^2/π)*k2 (distance v y) u:=by
    unfold green den k2 AdS5CFT4.Localization.DefectQuarticCauchy.den
    rw [distance_sq]
    field_simp [pi_ne_zero,show u^2+v^2+y^2≠0 by positivity,show v^2+y^2+u^2≠0 by positivity] <;>ring
  simp_rw [E,integral_const_mul,k2_integral (distance_pos yp v)]
  field_simp [Real.pi_ne_zero,(distance_pos yp v).ne'] <;>ring

theorem slice_VX {y:ℝ}(yp:0<y)(v:ℝ):
    (∫u:ℝ,VX u v y)= -v/(2*(distance v y)^3):=by
  have E(u:ℝ):VX u v y=(-v/π)*k2 (distance v y) u:=by
    unfold VX den k2 AdS5CFT4.Localization.DefectQuarticCauchy.den
    rw [distance_sq]
    field_simp [pi_ne_zero,show u^2+v^2+y^2≠0 by positivity,show v^2+y^2+u^2≠0 by positivity] <;>ring
  simp_rw [E,integral_const_mul,k2_integral (distance_pos yp v)]
  field_simp [Real.pi_ne_zero,(distance_pos yp v).ne'] <;>ring

theorem slice_VY {y:ℝ}(yp:0<y)(v:ℝ):
    (∫u:ℝ,VY u v y)=0:=by
  have E(u:ℝ):VY u v y=(1/π)*o2 (distance v y) u:=by
    unfold VY den o2 AdS5CFT4.Localization.DefectQuarticCauchy.den
    rw [distance_sq]
    field_simp [pi_ne_zero,show u^2+v^2+y^2≠0 by positivity,show v^2+y^2+u^2≠0 by positivity] <;>ring
  simp_rw [E,integral_const_mul,o2_integral (distance_pos yp v),mul_zero]

def greenPrim(y v:ℝ):ℝ:=v/(2*distance v y)
def VXPrim(y v:ℝ):ℝ:=1/(2*distance v y)
def greenRow(y v:ℝ):ℝ:=y^2/(2*distance v y^3)
def vxRow(y v:ℝ):ℝ:=-v/(2*distance v y^3)

theorem distance_jet {y:ℝ}(yp:0<y)(v:ℝ):
    HasDerivAt (fun t=>distance t y) (v/distance v y) v:=by
  have D:HasDerivAt (fun t:ℝ=>t^2+y^2) (2*v) v:=by simpa using ((hasDerivAt_id' v).pow 2).add_const (y^2)
  unfold distance
  apply (D.sqrt (show v^2+y^2≠0 by positivity)).congr_deriv
  ring

theorem green_jet {y:ℝ}(yp:0<y)(v:ℝ):HasDerivAt (greenPrim y) (greenRow y v) v:=by
  have D:=distance_jet yp v
  have z:=distance_pos yp v
  have Q:= (hasDerivAt_id' v).fun_div (D.const_mul 2) (by positivity)
  unfold greenPrim greenRow
  apply Q.congr_deriv
  field_simp [z.ne']
  nlinarith [distance_sq v y]
theorem vx_jet {y:ℝ}(yp:0<y)(v:ℝ):HasDerivAt (VXPrim y) (vxRow y v) v:=by
  have z:=distance_pos yp v
  unfold VXPrim vxRow
  apply ((hasDerivAt_const v (1:ℝ)).fun_div ((distance_jet yp v).const_mul 2) (by positivity)).congr_deriv
  field_simp [z.ne'] <;>ring

theorem greenRow_integrable {y:ℝ}(yp:0<y):Integrable (greenRow y):=by
  apply ((k1_integrable yp).const_mul (y/2)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold greenRow distance;fun_prop
  · filter_upwards with v
    have z:=distance_pos yp v
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤greenRow y v by unfold greenRow;positivity)]
    unfold greenRow k1 AdS5CFT4.Localization.DefectQuarticCauchy.den
    rw [show y^2+v^2=v^2+y^2 by ring,←distance_sq]
    field_simp [z.ne']
    nlinarith [mul_nonneg yp.le (sub_nonneg.mpr (distance_ge_y yp v))]

theorem vxRow_integrable {y:ℝ}(yp:0<y):Integrable (vxRow y):=by
  apply ((k1_integrable yp).const_mul (1/2)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold vxRow distance;fun_prop
  · filter_upwards with v
    have z:=distance_pos yp v
    unfold vxRow k1 AdS5CFT4.Localization.DefectQuarticCauchy.den
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (show 0<2*distance v y^3 by positivity),
      show y^2+v^2=v^2+y^2 by ring,←distance_sq]
    field_simp [z.ne']
    exact distance_ge_abs yp v

theorem greenPrim_top(y:ℝ):Tendsto (greenPrim y) atTop (𝓝 (1/2)):=by
  have T:Tendsto (fun v:ℝ=>1+y^2*(v⁻¹)^2) atTop (𝓝 1):=by
    simpa using ((tendsto_inv_atTop_zero.pow 2).const_mul (y^2)).const_add 1
  have S:Tendsto (fun v:ℝ=>sqrt (1+y^2*(v⁻¹)^2)) atTop (𝓝 1):=by simpa using T.sqrt
  have D:Tendsto (fun v:ℝ=>2*sqrt (1+y^2*(v⁻¹)^2)) atTop (𝓝 (2:ℝ)):=by simpa using S.const_mul (2:ℝ)
  have A:=(tendsto_const_nhds : Tendsto (fun _:ℝ=>(1:ℝ)) atTop (𝓝 (1:ℝ))).div D (by norm_num: (2:ℝ)≠0)
  change Tendsto (fun v:ℝ=>1/(2*sqrt (1+y^2*(v⁻¹)^2))) atTop (𝓝 (1/2)) at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v vp
  have E:distance v y=v*sqrt (1+y^2*(v⁻¹)^2):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).1
    change (distance v y)^2=(v*sqrt (1+y^2*(v⁻¹)^2))^2
    rw [distance_sq,mul_pow,sq_sqrt (by positivity)]
    field_simp [vp.ne'] <;>ring
  unfold greenPrim
  rw [E]
  field_simp [vp.ne',show sqrt (1+y^2*v⁻¹^2)≠0 by positivity] <;>ring

theorem vxPrim_top(y:ℝ):Tendsto (VXPrim y) atTop (𝓝 0):=by
  have T:Tendsto (fun v:ℝ=>1+y^2*(v⁻¹)^2) atTop (𝓝 1):=by
    simpa using ((tendsto_inv_atTop_zero.pow 2).const_mul (y^2)).const_add 1
  have S:Tendsto (fun v:ℝ=>sqrt (1+y^2*(v⁻¹)^2)) atTop (𝓝 1):=by simpa using T.sqrt
  have D:Tendsto (fun v:ℝ=>2*sqrt (1+y^2*(v⁻¹)^2)) atTop (𝓝 (2:ℝ)):=by simpa using S.const_mul (2:ℝ)
  have A:=tendsto_inv_atTop_zero.div D (by norm_num: (2:ℝ)≠0)
  change Tendsto (fun v:ℝ=>v⁻¹/(2*sqrt (1+y^2*(v⁻¹)^2))) atTop (𝓝 (0/2:ℝ)) at A
  rw [zero_div] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v vp
  have E:distance v y=v*sqrt (1+y^2*(v⁻¹)^2):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).1
    change (distance v y)^2=(v*sqrt (1+y^2*(v⁻¹)^2))^2
    rw [distance_sq,mul_pow,sq_sqrt (by positivity)]
    field_simp [vp.ne'] <;>ring
  unfold VXPrim
  rw [E]
  field_simp [vp.ne',show sqrt (1+y^2*v⁻¹^2)≠0 by positivity] <;>ring

theorem green_tail {y:ℝ}(yp:0<y)(x:ℝ):
    (∫v in Ioi x,greenRow y v)=1/2-x/(2*distance x y):=by
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=x) (fun v _=>green_jet yp v)
    (greenRow_integrable yp).integrableOn (greenPrim_top y)
  exact H

theorem vx_tail {y:ℝ}(yp:0<y)(x:ℝ):
    (∫v in Ioi x,vxRow y v)= -1/(2*distance x y):=by
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=x) (fun v _=>vx_jet yp v)
    (vxRow_integrable yp).integrableOn (vxPrim_top y)
  rw [H]; unfold VXPrim; ring

#print axioms slice_green
#print axioms slice_VX
#print axioms slice_VY
#print axioms green_tail
#print axioms vx_tail
end AdS5CFT4.Moduli.LLM.HalfPlane

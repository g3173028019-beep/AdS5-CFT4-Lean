import AdS5CFT4.SUSY.ZaremboCircleChart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Actual circular worldsheet Gram area and finite part from true
cutoff integration, not an assumed zero regularized area.
Here u=z/ρ; the center u=1 is approached from the regular chart. -/
noncomputable section
open BigOperators Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.SUSY.ZaremboCalibration.CircleDisk
lemma metric_smul(A k:ℝ)(v w:W):metric A (k • v) w=k*metric A v w:=by
 simp [metric,dot_smul]
 ring
lemma metric_smul_right(A k:ℝ)(v w:W):metric A v (k • w)=k*metric A v w:=by
 rw [metric_comm A v,metric_smul,metric_comm A w v]
def density(R u:ℝ):ℝ:=R^2*(1/u^2+1)
lemma angular_gram{R ρ u:ℝ}(hR:0<R)(hρ:0<ρ)(hu:0<u)(h1:u<1)(t:ℝ):
 metric (coef R (circle R ρ) u t) (t2 (circle R ρ) u t) (t2 (circle R ρ) u t)=f u*density R u:=by
 rw [actual_warp hR hρ hu h1,t2_read]
 simp only [metric,dot_smul,dot_smul_right,er_norm,et_norm,A,r,q,density]
 have E:dot (0:U2) 0=0:=by simp [dot]
 rw [E,add_zero]
 rw [←root_sq hu h1]
 field_simp [hR.ne',hρ.ne',hu.ne']
 <;>ring
lemma mixed_gram{R ρ u:ℝ}(hR:0<R)(hρ:0<ρ)(hu:0<u)(h1:u<1)(t:ℝ):
 metric (coef R (circle R ρ) u t) (t1 (circle R ρ) u t) (t2 (circle R ρ) u t)=0:=by
 rw [t1_read R ρ hρ.ne' hu h1,t2_read]
 simp only [metric,dot_smul,dot_smul_right,er_et,dot_comm (et t) (er t)]
 have E:dot (0:U2) 0=0:=by simp [dot]
 rw [E]
 ring
lemma radial_gram{R ρ u:ℝ}(hR:0<R)(hρ:0<ρ)(hu:0<u)(h1:u<1)(t:ℝ):
 f u^2*metric (coef R (circle R ρ) u t) (t1 (circle R ρ) u t) (t1 (circle R ρ) u t)=
 metric (coef R (circle R ρ) u t) (t2 (circle R ρ) u t) (t2 (circle R ρ) u t):=by
 have hA:(coef R (circle R ρ) u t)≠0:=by rw [actual_warp hR hρ hu h1];exact (Apos hR hρ hu).ne'
 have E:=pseudo_circle hR hρ hu h1 t
 let a:=coef R (circle R ρ) u t
 let v:=t1 (circle R ρ) u t
 let w:=t2 (circle R ρ) u t
 change f u^2*metric a v v=metric a w w
 calc
  _=metric a (f u • v) (f u • v):=by rw [metric_smul,metric_smul_right];ring
  _=metric a (J a w) (J a w):=by rw [show f u • v=J a w from E]
  _=metric a w w:=by
   have ha:a≠0:=hA
   rw [J_metric ha]
   have H:w.2.2=0:=by simp [w,t2_read]
   simp [H,dot]
theorem exact_area{R ρ u:ℝ}(hR:0<R)(hρ:0<ρ)(hu:0<u)(h1:u<1)(t:ℝ):
 area R (circle R ρ) u t=density R u:=by
 rw [area_read]
 unfold ng gramDet
 rw [mixed_gram hR hρ hu h1,angular_gram hR hρ hu h1]
 have hF:=fpos hu h1
 have E:=radial_gram hR hρ hu h1 t
 rw [angular_gram hR hρ hu h1] at E
 have V:metric (coef R (circle R ρ) u t) (t1 (circle R ρ) u t) (t1 (circle R ρ) u t)=density R u/f u:=by
  apply (eq_div_iff hF.ne').mpr
  apply mul_left_cancel₀ hF.ne'
  calc
   _=f u^2*metric (coef R (circle R ρ) u t) (t1 (circle R ρ) u t) (t1 (circle R ρ) u t):=by ring
   _=f u*density R u:=E
 rw [V]
 have H:density R u/f u*(f u*density R u)-0^2=(density R u)^2:=by field_simp [hF.ne'];ring
 rw [H,Real.sqrt_sq]
 unfold density
 positivity
def prim(R u:ℝ):ℝ:=R^2*(u-1/u)
lemma prim_jet(R:ℝ){u:ℝ}(hu:0<u):HasDerivAt (prim R) (density R u) u:=by
 have E:=(hasDerivAt_id u).sub ((hasDerivAt_const u (1:ℝ)).div (hasDerivAt_id u) hu.ne')
 convert E.const_mul (R^2) using 1
 · rfl
 · simp [density,div_eq_mul_inv] <;> ring <;> simp
lemma density_cont(R:ℝ):ContinuousOn (density R) (Ioi 0):=by
 intro u hu
 unfold density
 have h:(u:ℝ)≠0:=ne_of_gt hu
 fun_prop (disch:=positivity)
def cutoffArea(R ρ a b:ℝ):ℝ:=2*π*(∫u in a..b,area R (circle R ρ) u 0)
theorem actual_cutoff{R ρ a b:ℝ}(hR:0<R)(hρ:0<ρ)(ha:0<a)(hab:a≤b)(hb:b<1):
 cutoffArea R ρ a b=2*π*(prim R b-prim R a):=by
 unfold cutoffArea
 congr 1
 have H:(∫u in a..b,area R (circle R ρ) u 0)=(∫u in a..b,density R u):=by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hab] at hu
  exact exact_area hR hρ (ha.trans_le hu.1) (hu.2.trans_lt hb) 0
 rw [H]
 have D:∀u∈uIcc a b,HasDerivAt (prim R) (density R u) u:=by
  intro u hu
  rw [uIcc_of_le hab] at hu
  exact prim_jet R (ha.trans_le hu.1)
 have C:ContinuousOn (density R) (uIcc a b):=(density_cont R).mono (by
  rw [uIcc_of_le hab]
  intro u hu
  exact ha.trans_le hu.1)
 exact intervalIntegral.integral_eq_sub_of_hasDerivAt D C.intervalIntegrable

def centerLimit(R a:ℝ):ℝ:=2*π*R^2*(1/a-a)
theorem actual_center_limit{R ρ a:ℝ}(hR:0<R)(hρ:0<ρ)(ha:0<a)(ha1:a<1):
 Tendsto (cutoffArea R ρ a) (𝓝[<] (1:ℝ)) (𝓝 (centerLimit R a)):=by
 have P:ContinuousAt (fun b:ℝ=>2*π*(prim R b-prim R a)) 1:=by
  unfold prim;fun_prop (disch:=norm_num)
 have L:=P.continuousWithinAt (s:=Iio 1)
 have V:2*π*(prim R 1-prim R a)=centerLimit R a:=by unfold prim centerLimit;ring
 change Tendsto (fun b:ℝ=>2*π*(prim R b-prim R a)) (𝓝[<] (1:ℝ)) (𝓝 (2*π*(prim R 1-prim R a))) at L
 rw [V] at L
 apply L.congr'
 filter_upwards [Ioo_mem_nhdsLT ha1] with b hb
 exact (actual_cutoff hR hρ ha hb.1.le hb.2).symm
theorem finite_part(R:ℝ){a:ℝ}(ha:0<a):centerLimit R a-2*π*R^2/a= -2*π*R^2*a:=by
 unfold centerLimit;field_simp [ha.ne'];ring
theorem actual_renormalized(R:ℝ):
 Tendsto (fun a:ℝ=>centerLimit R a-2*π*R^2/a) (𝓝[>] (0:ℝ)) (𝓝 0):=by
 have H:ContinuousAt (fun a:ℝ=> -2*π*R^2*a) 0:=by fun_prop
 have E:=H.continuousWithinAt (s:=Ioi 0)
 change Tendsto (fun a:ℝ=> -2*π*R^2*a) (𝓝[>] (0:ℝ)) (𝓝 (-2*π*R^2*0)) at E
 simp only [mul_zero] at E
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin] with a ha
 exact (finite_part R ha).symm
#print axioms exact_area
#print axioms actual_cutoff
#print axioms actual_center_limit
#print axioms actual_renormalized
end AdS5CFT4.SUSY.ZaremboCalibration.CircleDisk

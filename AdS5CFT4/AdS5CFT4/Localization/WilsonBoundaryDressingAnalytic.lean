import AdS5CFT4.Localization.WilsonBoundaryMirrorMomentum
/-! Actual holomorphic log of the sinh ratio on a uniform annulus
about the unit circle, including its removable zero-argument
points. This makes an independent contour-deformation proof of
the continuation in source Eq.(19) possible. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Metric
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z zinv w zinv_inv)

lemma sincH_dslope:sincH=dslope Complex.sinh 0:=by
  funext v
  by_cases V:v=0
  · subst v
    simp [sincH,Complex.deriv_sinh]
  · rw [dslope_of_ne _ V,slope]
    simp [sincH,V,div_eq_mul_inv,mul_comm,smul_eq_mul]

lemma sincH_analytic(v:ℂ):AnalyticAt ℂ sincH v:=by
  rw [sincH_dslope]
  exact Complex.analyticAt_sinh.dslope 0
lemma S_analytic(g:ℝ){v:ℂ}(V:v≠0):AnalyticAt ℂ (S g) v:=by
  have A:AnalyticAt ℂ (W) v:=analyticAt_id.add (analyticAt_id.inv V)
  unfold S
  exact (sincH_analytic _).comp (analyticAt_const.mul A)

lemma sphere_W_real{v:ℂ}(V:‖v‖=1):((W v).re:ℂ)=W v:=by
  rw [W,Complex.inv_eq_conj V]
  apply Complex.ext <;>simp <;>ring

lemma sphere_S_positive(g:ℝ){v:ℂ}(V:‖v‖=1):0<(S g v).re:=by
  unfold S
  rw [←sphere_W_real V,show 2*(π:ℂ)*(g:ℂ)*((W v).re:ℂ)=(↑(2*π*g*(W v).re):ℂ) by push_cast;ring,sincH_real,Complex.ofReal_re]
  exact BoundaryFlavor.sinhc_pos _

def good(g:ℝ):Set ℂ:={v|v≠0 ∧ 0<(S g v).re}
def logS(g:ℝ)(v:ℂ):ℂ:=Complex.log (S g v)

lemma good_open(g:ℝ):IsOpen (good g):=by
  apply isOpen_iff_mem_nhds.mpr
  intro v V
  have C:ContinuousAt (fun z=>(S g z).re) v:=Complex.continuous_re.continuousAt.comp (S_analytic g V.1).continuousAt
  filter_upwards [eventually_ne_nhds V.1,C.eventually (lt_mem_nhds V.2)] with x X Y
  exact ⟨X,Y⟩

lemma sphere_good(g:ℝ):sphere (0:ℂ) 1 ⊆ good g:=by
  intro v V
  have N:‖v‖=1:=by simpa [Metric.mem_sphere] using V
  refine ⟨?_,sphere_S_positive g N⟩
  intro E
  rw [E,norm_zero] at N
  norm_num at N

lemma good_analytic(g:ℝ){v:ℂ}(V:v∈good g):AnalyticAt ℂ (logS g) v:=
  (S_analytic g V.1).clog (Complex.mem_slitPlane_iff.mpr (Or.inl V.2))

lemma collar(g:ℝ):∃r:ℝ,0<r ∧ r<1 ∧ closedBall (0:ℂ) (2-r) \ ball 0 r ⊆ good g:=by
  obtain ⟨d,D,H⟩:=(isCompact_sphere (0:ℂ) 1).exists_cthickening_subset_open (good_open g) (sphere_good g)
  let r:=1-min (d/2) (1/4)
  have M:0 < min (d/2) (1/4):=lt_min (by positivity) (by norm_num)
  have R:0<r:=by unfold r;linarith [min_le_right (d/2) (1/4)]
  have R':r<1:=by unfold r;linarith
  refine ⟨r,R,R',?_⟩
  intro v V
  have A:‖v‖≤2-r:=by simpa [Metric.mem_closedBall] using V.1
  have B:r≤‖v‖:=by simpa [Metric.mem_ball,not_lt] using V.2
  have N:0<‖v‖:=R.trans_le B
  let v0:=((‖v‖:ℂ)⁻¹)*v
  have S0:v0∈sphere (0:ℂ) 1:=by
    rw [mem_sphere,dist_zero_right]
    unfold v0
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos N,inv_mul_cancel₀ N.ne']
  apply H
  apply mem_cthickening_of_dist_le v v0 d _ S0
  rw [dist_eq_norm,show v-v0=(1-(‖v‖:ℂ)⁻¹)*v by unfold v0;ring,norm_mul,←Complex.ofReal_inv,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [←abs_of_nonneg N.le,←abs_mul,abs_of_nonneg N.le]
  rw [show (1-‖v‖⁻¹)*‖v‖=‖v‖-1 by field_simp [N.ne']]
  apply abs_le.mpr
  unfold r at A B
  have J:=min_le_left (d/2) (1/4)
  constructor <;>linarith

lemma logS_bind(g t:ℝ):logS g (z t)=L g t:=by
  unfold logS S W
  rw [←zinv_inv]
  change Complex.log (sincH (2*π*(g:ℂ)*w t))=_
  exact original_log g t

#print axioms collar
#print axioms sincH_analytic
end AdS5CFT4.Localization.BoundaryDressing

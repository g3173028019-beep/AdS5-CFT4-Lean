import AdS5CFT4.Localization.SurfaceVertexBound
import AdS5CFT4.Localization.SurfacePlaneMeasure
import AdS5CFT4.Localization.SurfaceRadial
/-! # The whole displaced transverse plane, for arbitrary maximal charge J=n+2
The apparent pole in the angular reduction at r=a occurs on one null
shell. Neither half of the plane is discarded before the contour integral. -/
open Real Complex MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfacePrimaryIntegral
open SurfaceAngularResidue SurfaceVertexBound
theorem ang (n:ℕ) (a b:ℝ) {r:ℝ} (R:0≤r):
    circleAverage (amp n a b) 0 r=(↑((r^2+b)^(n+3)):ℂ)⁻¹ • circleAverage (source (n+1) a r) 0 1 := by
  rw [circleAverage_eq_circleAverage_zero_one,←circleAverage_fun_smul]
  apply circleAverage_congr_sphere;intro z Z
  have N:‖z‖=1:=by simpa [Metric.mem_sphere] using Z
  simp [amp,source,N,Complex.norm_real,Real.norm_of_nonneg R,div_eq_mul_inv,mul_comm]
theorem full (n:ℕ) {a b:ℝ} (A:0<a) (B:0<b):
    (∫w:ℂ,original n a b w)=(((π*a^(n+2)/(((n:ℝ)+2)*(a^2+b)*b^(n+2)):ℝ)):ℂ) := by
  rw [cartesian,SurfacePlaneMeasure.decompose _ (by unfold amp weight;fun_prop) (L1 n A.le B)]
  let c:=2*π/a^(n+2)
  let f:=fun r:ℝ ↦((c*SurfaceRadial.test n a b r:ℝ):ℂ)
  have eqn: (fun r ↦(r*(2*π)) • circleAverage (amp n a b) 0 r)=ᵐ[volume.restrict (Ioi (0:ℝ))] (Iio a).indicator f := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,ae_restrict_of_ae (volume.ae_ne a)] with r R ne
    change 0<r at R;rw [ang n a b R.le]
    rcases lt_or_gt_of_ne ne with h|h
    · rw [inside A R.le h,indicator_of_mem (mem_Iio.mpr h)]
      simp only [f,c,SurfaceRadial.test,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow,
        Complex.ofReal_add,Complex.ofReal_ofNat]
      have z:(a:ℂ)≠0:=by exact_mod_cast A.ne'
      rw [show (a:ℂ)-(r:ℂ)^2/(a:ℂ)=((a:ℂ)^2-(r:ℂ)^2)/(a:ℂ) by field_simp [z],div_pow,
        show n+2=(n+1)+1 by omega,pow_succ (a:ℂ)]
      field_simp [z] <;>ring
    · rw [outside A h,smul_zero,smul_zero,indicator_of_notMem (not_lt.mpr h.le)]
  rw [integral_congr_ae eqn,setIntegral_indicator measurableSet_Iio]
  rw [show Ioi (0:ℝ)∩Iio a=Ioo 0 a by rfl,setIntegral_congr_set Ioo_ae_eq_Ioc]
  simp only [f,integral_complex_ofReal,integral_const_mul]
  rw [←intervalIntegral.integral_of_le A.le,SurfaceRadial.integral n A B]
  unfold c;push_cast
  rw [div_pow,show ((a:ℂ)^2)^(n+2)=(a:ℂ)^(n+2)*(a:ℂ)^(n+2) by rw [←pow_mul,←pow_add];congr 1;omega]
  have A':(a:ℂ)≠0:=by exact_mod_cast A.ne'
  have B':(b:ℂ)≠0:=by exact_mod_cast B.ne'
  have C':(a:ℂ)^2+(b:ℂ)≠0:=by exact_mod_cast (show 0<a^2+b by positivity).ne'
  have N':(n:ℂ)+2≠0:=by exact_mod_cast (show 0<(n:ℝ)+2 by positivity).ne'
  field_simp [A',B',C',N'] <;>ring
#print axioms full
end AdS5CFT4.Localization.SurfacePrimaryIntegral

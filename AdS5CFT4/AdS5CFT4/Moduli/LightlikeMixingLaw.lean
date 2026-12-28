import AdS5CFT4.Moduli.LightlikeSubordination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! Ordinary positive probability mixture, not a formal inverse Fourier
symbol. Its full Laplace transform and inverse-square moment follow from the
same nontrivial Gaussian involution with shifted q. -/
noncomputable section
namespace AdS5CFT4.Moduli.Lightlike.Broadening
open Real MeasureTheory Set Filter
open scoped NNReal ENNReal
def density (q x:ℝ):ℝ≥0:=⟨mix q x,by unfold mix kernel;positivity⟩
def base (q:ℝ):Measure ℝ:=(volume.restrict (Ioi (0:ℝ))).withDensity fun x=>(density q x:ℝ≥0∞)
theorem dm (q:ℝ):Measurable (density q):=by rw [←measurable_coe_nnreal_real_iff];change Measurable (mix q);unfold mix kernel transform;fun_prop
theorem probability {q:ℝ}(h:0<q):IsProbabilityMeasure (base q):=by
  constructor;rw [base,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have integrable:Integrable (fun x=>(density q x:ℝ)) (volume.restrict (Ioi (0:ℝ))):=(kernel_halves h).1.const_mul (2/sqrt Real.pi)
  rw [lintegral_coe_eq_integral _ integrable];change ENNReal.ofReal (∫x in Ioi (0:ℝ),mix q x)=1
  rw [mix_total h,ENNReal.ofReal_one]
theorem mean {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](q:ℝ)(f:ℝ→E):
    (∫x,f x ∂base q)=∫x in Ioi (0:ℝ),mix q x • f x:=integral_withDensity_eq_integral_smul (dm q) f
def diffusion (a x:ℝ):ℝ:=a^2/(4*x^2)
theorem mixing_laplace {a b u:ℝ}(ha:0<a)(hb:0<b)(hu:0≤u):
    (∫x,exp (-diffusion a x*u) ∂base (a*b/2))=exp (a*b-a*sqrt (b^2+u)):=by
  let R:=sqrt (b^2+u);have rp:0<R:=by dsimp [R];positivity
  have r2:R^2=b^2+u:=sq_sqrt (by positivity)
  rw [mean]
  have eq:(∫x in Ioi (0:ℝ),mix (a*b/2) x • exp (-diffusion a x*u))=
      ∫x in Ioi (0:ℝ),exp (a*b-a*R)*mix (a*R/2) x:=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro x hx;unfold mix kernel transform diffusion
    simp only [smul_eq_mul];rw [mul_assoc,←exp_add]
    rw [show exp (a*b-a*R)*(2/sqrt Real.pi*exp (-(x-a*R/2/x)^2))=
      2/sqrt Real.pi*exp ((a*b-a*R)+(-(x-a*R/2/x)^2)) by rw [exp_add];ring]
    congr 2;field_simp [hx.out.ne'];ring_nf;rw [r2];ring
  rw [eq,integral_const_mul,mix_total (by positivity)];ring
theorem weighted_moment {a b:ℝ}(ha:0<a)(hb:0<b):
    (∫x,4*diffusion a x ∂base (a*b/2))=2*a/b:=by
  have q:0<a*b/2:=by positivity
  have w:=mix_reciprocal q
  rw [mean]
  have eq:(fun x=>mix (a*b/2) x • (4*diffusion a x))=
      fun x=>2*a/b*(mix (a*b/2) x*(a*b/2/x^2)):=by
    funext x;simp only [smul_eq_mul,diffusion];by_cases hx:x=0
    · simp [hx]
    · field_simp [hx,hb.ne'] <;>ring
  rw [eq,integral_const_mul,w,mul_one]
#print axioms mixing_laplace
#print axioms weighted_moment
end AdS5CFT4.Moduli.Lightlike.Broadening

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic
/-! A directly normalized positive mixing law for the full horizon-saddle
Wilson characteristic function. The change x↦x−q/x maps (0,∞) onto ℝ;
its two Jacobian terms contribute equally by the actual involution x↦q/x.
No named special-function transform or probability normalization is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Lightlike.Broadening
open Real MeasureTheory Set Filter
def transform(q x:ℝ):ℝ:=x-q/x
def kernel(q x:ℝ):ℝ:=exp (-(transform q x)^2)
theorem transform_deriv(q:ℝ){x:ℝ}(hx:0<x):HasDerivAt (transform q) (1+q/x^2) x:=by
  apply ((hasDerivAt_id x).sub ((hasDerivAt_const x q).fun_div (hasDerivAt_id x) hx.ne')).congr_deriv;simp;ring
theorem transform_injective {q:ℝ}(hq:0<q):InjOn (transform q) (Ioi 0):=by
  apply StrictMonoOn.injOn;intro x hx y hy lt
  unfold transform;have e:q/y<q/x:=by apply (div_lt_div_iff₀ hy hx).mpr;exact mul_lt_mul_of_pos_left lt hq
  linarith
theorem transform_image {q:ℝ}(hq:0<q):transform q '' Ioi 0=univ:=by
  apply eq_univ_of_forall;intro y
  let z:=sqrt (y^2+4*q);have z2:z^2=y^2+4*q:=sq_sqrt (by positivity)
  have bigger:|y|<z:=by apply (sq_lt_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp;rw [sq_abs,z2];linarith
  let x:=(y+z)/2;have xp:0<x:=by dsimp [x];linarith [neg_le_abs y]
  refine ⟨x,xp,?_⟩;unfold transform;field_simp [xp.ne'];dsimp [x];nlinarith only [z2]
theorem involute {q x:ℝ}(hq:0<q)(hx:0<x):q/(q/x)=x:=by field_simp [hq.ne',hx.ne']
theorem kernel_inversion {q x:ℝ}(hq:0<q)(hx:0<x):kernel q (q/x)=kernel q x:=by
  unfold kernel transform;rw [involute hq hx];congr 1;ring
theorem gaussian_total {q:ℝ}(hq:0<q):
    (∫x in Ioi (0:ℝ),(1+q/x^2)*kernel q x)=sqrt Real.pi:=by
  have E:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x hx=>(transform_deriv q hx).hasDerivWithinAt) (transform_injective hq) (fun z:ℝ=>exp (-z^2))
  rw [transform_image hq,setIntegral_univ] at E
  have e:(∫z:ℝ,exp (-z^2))=sqrt Real.pi:=by simpa using integral_gaussian (1:ℝ)
  rw [e] at E;rw [E];apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
  simp only [smul_eq_mul,kernel,abs_of_nonneg (show 0≤1+q/x^2 by positivity)]
theorem symmetric_terms {q:ℝ}(hq:0<q):
    (∫x in Ioi (0:ℝ),kernel q x)=∫x in Ioi (0:ℝ),q/x^2*kernel q x:=by
  let flip:=fun x:ℝ=>q/x
  have im:flip '' Ioi 0=Ioi 0:=by
    ext y;constructor
    · rintro ⟨x,hx,rfl⟩;exact div_pos hq hx
    · intro hy;exact ⟨q/y,div_pos hq hy,involute hq hy⟩
  have inj:InjOn flip (Ioi 0):=by intro x hx y hy e;simpa [flip,involute hq hx,involute hq hy] using congrArg flip e
  have df(x:ℝ)(hx:x∈Ioi (0:ℝ)):HasDerivWithinAt flip (-q/x^2) (Ioi 0) x:=by
    apply HasDerivAt.hasDerivWithinAt;apply ((hasDerivAt_const x q).fun_div (hasDerivAt_id x) hx.out.ne').congr_deriv;simp
  have E:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi df inj (kernel q)
  rw [im] at E;rw [E];apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
  dsimp [flip];rw [kernel_inversion hq hx];simp [abs_div,abs_of_pos hq,abs_of_nonneg (sq_nonneg x)]
theorem kernel_halves {q:ℝ}(hq:0<q):
    IntegrableOn (kernel q) (Ioi 0) ∧ IntegrableOn (fun x=>q/x^2*kernel q x) (Ioi 0) ∧
    (∫x in Ioi (0:ℝ),kernel q x)=sqrt Real.pi/2:=by
  have total:IntegrableOn (fun x=>(1+q/x^2)*kernel q x) (Ioi 0):=by
    by_contra hn;have eq:=gaussian_total hq;rw [integral_undef hn] at eq;linarith [sqrt_pos_of_pos Real.pi_pos]
  have meas:Measurable (kernel q):=by unfold kernel transform;fun_prop
  have part:IntegrableOn (kernel q) (Ioi 0):=by
    apply total.mono' meas.aestronglyMeasurable;filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have a:0<kernel q x:=exp_pos _;rw [Real.norm_eq_abs,abs_of_pos a];nlinarith [mul_nonneg (div_nonneg hq.le (sq_nonneg x)) a.le]
  have remain:IntegrableOn (fun x=>q/x^2*kernel q x) (Ioi 0):=by
    apply (total.sub part).congr;exact .of_forall fun x=>by change (1+q/x^2)*kernel q x-kernel q x=_;ring
  have E:=gaussian_total hq
  simp only [add_mul,one_mul,integral_add part remain] at E
  rw [←symmetric_terms hq] at E
  exact ⟨part,remain,by linarith⟩
def mix(q x:ℝ):ℝ:=2/sqrt Real.pi*kernel q x
theorem mix_total {q:ℝ}(hq:0<q):(∫x in Ioi (0:ℝ),mix q x)=1:=by
  unfold mix;rw [integral_const_mul,(kernel_halves hq).2.2];field_simp [(sqrt_pos_of_pos Real.pi_pos).ne']
theorem mix_reciprocal {q:ℝ}(hq:0<q):(∫x in Ioi (0:ℝ),mix q x*(q/x^2))=1:=by
  have eq:(fun x=>mix q x*(q/x^2))=fun x=>2/sqrt Real.pi*(q/x^2*kernel q x):=by funext x;unfold mix;ring
  rw [eq,integral_const_mul,←symmetric_terms hq,(kernel_halves hq).2.2];field_simp [(sqrt_pos_of_pos Real.pi_pos).ne']
#print axioms kernel_halves
#print axioms mix_reciprocal
end AdS5CFT4.Moduli.Lightlike.Broadening

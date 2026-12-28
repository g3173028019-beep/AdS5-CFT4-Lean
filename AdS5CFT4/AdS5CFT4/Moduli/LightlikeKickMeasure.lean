import AdS5CFT4.Moduli.LightlikeMixingLaw
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
/-! Two actual Cartesian transverse kicks, realized on an ordinary
positive probability space. Their joint characteristic function is the
full radial lightlike saddle exponent; no Gaussian small-width extrapolation. -/
noncomputable section
namespace AdS5CFT4.Moduli.Lightlike.Broadening
open Real MeasureTheory ProbabilityTheory Set
def plane : Measure (ℝ×ℝ):=(gaussianReal 0 1).prod (gaussianReal 0 1)
instance : IsProbabilityMeasure plane:=by unfold plane;infer_instance
def deviation(a x:ℝ):ℝ:=a/(sqrt 2*x)
def kick(a:ℝ)(w:ℝ×(ℝ×ℝ)):ℝ×ℝ:=(deviation a w.1*w.2.1,deviation a w.1*w.2.2)
def law(a b:ℝ):Measure (ℝ×ℝ):=Measure.map (kick a) ((base (a*b/2)).prod plane)
theorem kick_m(a:ℝ):Measurable (kick a):=by unfold kick deviation;fun_prop
theorem normalized {a b:ℝ}(ha:0<a)(hb:0<b):IsProbabilityMeasure (law a b):=by
  letI:=probability (by positivity:0<a*b/2);unfold law;exact (Measure.isProbabilityMeasure_map_iff (kick_m a).aemeasurable).mpr inferInstance
def phase (ξ η:ℝ)(p:ℝ×ℝ):ℂ:=Complex.exp (((ξ*p.1+η*p.2:ℝ):ℂ)*Complex.I)
theorem gauss1 (u:ℝ):
    (∫g:ℝ,Complex.exp (((u*g:ℝ):ℂ)*Complex.I) ∂gaussianReal 0 1)=((exp (-u^2/2):ℝ):ℂ):=by
  have e:=charFun_gaussianReal (μ:=0) (v:=1) u
  rw [charFun_apply_real] at e;simpa [Complex.ofReal_exp,neg_div] using e
theorem gauss2 (ξ η d:ℝ):
    (∫g:ℝ×ℝ,phase ξ η (d*g.1,d*g.2) ∂plane)=((exp (-(d^2/2)*(ξ^2+η^2)):ℝ):ℂ):=by
  have eq:(fun g:ℝ×ℝ=>phase ξ η (d*g.1,d*g.2))=
      fun g=>Complex.exp ((((ξ*d)*g.1:ℝ):ℂ)*Complex.I)*Complex.exp ((((η*d)*g.2:ℝ):ℂ)*Complex.I):=by
    funext g;unfold phase;rw [←Complex.exp_add];congr 1;push_cast;ring
  rw [eq,plane,integral_prod_mul (fun z:ℝ=>Complex.exp ((((ξ*d)*z:ℝ):ℂ)*Complex.I)) (fun z:ℝ=>Complex.exp ((((η*d)*z:ℝ):ℂ)*Complex.I)),gauss1,gauss1,←Complex.ofReal_mul,←exp_add];congr 2;ring
theorem fourier {a b:ℝ}(ha:0<a)(hb:0<b)(ξ η:ℝ):
    (∫p,phase ξ η p ∂law a b)=((exp (a*b-a*sqrt (b^2+(ξ^2+η^2))):ℝ):ℂ):=by
  let q:=a*b/2;letI:=probability (by dsimp [q];positivity:0<q)
  have meas:Measurable (phase ξ η):=by unfold phase;fun_prop
  have integr:Integrable (fun x=>phase ξ η (kick a x)) ((base q).prod plane):=by
    apply (integrable_const (1:ℝ)).mono' (meas.comp (kick_m a)).aestronglyMeasurable
    exact .of_forall fun w=>(Complex.norm_exp_ofReal_mul_I _).le
  rw [law,integral_map (kick_m a).aemeasurable meas.aestronglyMeasurable,integral_prod _ integr]
  simp only [kick,gauss2]
  have sc:(fun x=> -(deviation a x)^2/2*(ξ^2+η^2))=fun x=> -diffusion a x*(ξ^2+η^2):=by
    funext x;unfold deviation diffusion;by_cases hx:x=0
    · simp [hx]
    · field_simp [hx,(sqrt_pos_of_pos (by norm_num:0<(2:ℝ))).ne'];rw [sq_sqrt (by norm_num:0≤(2:ℝ))] <;> ring
  simp only [neg_div] at sc
  have e:∀x:ℝ,-((deviation a x)^2/2)*(ξ^2+η^2)= -diffusion a x*(ξ^2+η^2):=fun x=>congrFun sc x
  simp_rw [e]
  have o:(∫x,((exp (-diffusion a x*(ξ^2+η^2)):ℝ):ℂ) ∂base q)=((∫x,exp (-diffusion a x*(ξ^2+η^2)) ∂base q:ℝ):ℂ):=integral_ofReal
  rw [o,mixing_laplace ha hb (by positivity)]
theorem gauss_square:(∫g:ℝ,g^2 ∂gaussianReal 0 1)=1:=by
  have e:=variance_fun_id_gaussianReal (μ:=0) (v:=1);rw [variance_eq_integral measurable_id'.aemeasurable] at e;simpa using e
theorem plane_square:(∫g:ℝ×ℝ,g.1^2+g.2^2 ∂plane)=2:=by
  have ig:Integrable (fun z:ℝ=>z^2) (gaussianReal 0 1):=by by_contra hn;have h:=gauss_square;rw [integral_undef hn] at h;norm_num at h
  rw [plane,integral_add (ig.comp_fst (ν:=gaussianReal 0 1)) (ig.comp_snd (μ:=gaussianReal 0 1))]
  have f:=integral_prod_mul (μ:=gaussianReal 0 1) (ν:=gaussianReal 0 1) (fun z:ℝ=>z^2) (fun _=>1)
  have g:=integral_prod_mul (μ:=gaussianReal 0 1) (ν:=gaussianReal 0 1) (fun _=>1) (fun z:ℝ=>z^2)
  simp [gauss_square] at f g;linarith
theorem second_moment {a b:ℝ}(ha:0<a)(hb:0<b):
    (∫p:ℝ×ℝ,p.1^2+p.2^2 ∂law a b)=2*a/b:=by
  let q:=a*b/2;letI:=probability (by dsimp [q];positivity:0<q)
  have eq:(fun w=>(kick a w).1^2+(kick a w).2^2)=fun w=>(deviation a w.1)^2*(w.2.1^2+w.2.2^2):=by funext w;unfold kick;ring
  rw [law,integral_map (kick_m a).aemeasurable (by fun_prop),eq,integral_prod_mul (fun x:ℝ=>(deviation a x)^2) (fun g:ℝ×ℝ=>g.1^2+g.2^2),plane_square]
  rw [←integral_mul_const];convert weighted_moment ha hb using 1
  apply integral_congr_ae;exact .of_forall fun x=>by
    unfold deviation diffusion;simp [div_pow,sq_sqrt (by norm_num:0≤(2:ℝ)),mul_pow];ring
#print axioms fourier
#print axioms second_moment
end AdS5CFT4.Moduli.Lightlike.Broadening

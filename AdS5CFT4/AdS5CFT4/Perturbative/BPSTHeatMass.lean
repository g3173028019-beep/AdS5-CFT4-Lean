import AdS5CFT4.Perturbative.BPSTHeatSpectral

/-! # Hyperbolic area normalization and rapidity localization

Integrate with the true shell volume 4π sinh²ρ dρ. Translating ordinary
real Gaussians gives the total mass and first hyperbolic moment at each
positive time, hence an off-diagonal mass bound that vanishes at t↓0.
This distinguishes a normalized heat fundamental solution from a shape
matched to a spectral intercept. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.H3
open Real Filter MeasureTheory Set
open scoped Topology
set_option linter.unusedSimpArgs false

def euclidG (t x:ℝ):=exp (-x^2/(4*t))
def tilt (t k x:ℝ):=x*sinh (k*x)*euclidG t x

theorem gaussian_shift {t:ℝ} (T:0<t) (a:ℝ):
    Integrable (fun x=>x*euclidG t (x-a)) ∧
    (∫x:ℝ,x*euclidG t (x-a))=a*(2*sqrt (π*t)):=by
  have H:0<1/(4*t):=by positivity
  have E:euclidG t=fun x=>exp (-(1/(4*t))*x^2):=by funext x;unfold euclidG;congr 1;ring
  have G:Integrable (euclidG t):=by rw [E];exact integrable_exp_neg_mul_sq H
  have J:Integrable (fun x=>x*euclidG t x):=by rw [E];exact integrable_mul_exp_neg_mul_sq H
  have V:(∫x:ℝ,euclidG t x)=2*sqrt (π*t):=by
    rw [E,integral_gaussian,show π/(1/(4*t))=2^2*(π*t) by field_simp;ring,sqrt_mul (by norm_num),sqrt_sq (by norm_num)]
  have A:(∫x:ℝ,x*euclidG t x)=0:=by
    have D:=integral_neg_eq_self (fun x=>x*euclidG t x) volume
    have S (x:ℝ):(-x)*euclidG t (-x)= -(x*euclidG t x):=by simp [euclidG]
    simp_rw [S,integral_neg] at D;linarith
  let f:=fun x=>x*euclidG t x+a*euclidG t x
  have I:Integrable f:=J.add (G.const_mul a)
  have Q:(fun x=>x*euclidG t (x-a))=fun x=>f (x-a):=by funext x;unfold f;ring
  rw [Q];refine ⟨I.comp_sub_right a,?_⟩
  rw [integral_sub_right_eq_self];unfold f
  rw [integral_add J (G.const_mul a),integral_const_mul,A,V,zero_add]

theorem tilted_moment {t:ℝ} (T:0<t) (k:ℝ):
    Integrable (tilt t k) ∧ (∫r in Ioi (0:ℝ),tilt t k r)=2*t*k*sqrt (π*t)*exp (k^2*t):=by
  let a:=2*t*k
  let p:=fun x=>x*euclidG t (x-a)
  let q:=fun x=>x*euclidG t (x- -a)
  have M (x k:ℝ):exp (k*x)*euclidG t x=exp (k^2*t)*euclidG t (x-2*t*k):=by
    unfold euclidG;rw [←exp_add,←exp_add];congr 1;field_simp [T.ne'];ring
  have W:tilt t k=fun x=>(exp (k^2*t)/2)*(p x-q x):=by
    funext x;unfold tilt p q a;rw [sinh_eq,sub_div,mul_sub,sub_mul]
    have B:=M x (-k);rw [neg_mul,neg_sq, show 2*t* -k= -(2*t*k) by ring] at B
    calc _=x/2*(exp (k*x)*euclidG t x-exp (-(k*x))*euclidG t x):=by ring
         _=_:=by rw [M x k,B];ring
  obtain ⟨P,X⟩:=gaussian_shift T a;obtain ⟨Q,Y⟩:=gaussian_shift T (-a)
  have H:Integrable (tilt t k):=by rw [W];exact (P.sub Q).const_mul _
  have E:(fun x=>tilt t k |x|)=tilt t k:=by
    funext x;rcases le_total 0 x with h|h; · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h];simp [tilt,euclidG,mul_neg]
  have U:=integral_comp_abs (f:=tilt t k)
  change (∫x:ℝ,(fun x=>tilt t k |x|) x)=_ at U;rw [E] at U
  have G:(∫x:ℝ,tilt t k x)=(exp (k^2*t)/2)*(a*(2*sqrt (π*t))-(-a)*(2*sqrt (π*t))):=by
    rw [W,integral_const_mul,integral_sub P Q,X,Y]
  rw [G] at U;refine ⟨H,?_⟩;unfold a at U;linarith

def shell (t r:ℝ):=4*π*sinh r^2*heat t r
def areaCoeff (t:ℝ):=exp (-t)/(2*t*sqrt (π*t))
theorem shell_shape {t:ℝ} (T:0<t):shell t=fun r=>areaCoeff t*tilt t 1 r:=by
  funext r;unfold shell heat areaCoeff tilt euclidG;rw [sub_eq_add_neg,exp_add,one_mul]
  by_cases Z:r=0
  · simp [Z]
  · have S:sinh r≠0:=by simpa using Z
    field_simp [T.ne',(sqrt_pos.mpr (mul_pos pi_pos T)).ne',pi_ne_zero,S];norm_num

theorem true_mass {t:ℝ} (T:0<t):Integrable (shell t) ∧ (∫r in Ioi (0:ℝ),shell t r)=1:=by
  rw [shell_shape T];obtain ⟨I,E⟩:=tilted_moment T 1
  refine ⟨I.const_mul _,?_⟩;rw [integral_const_mul,E];unfold areaCoeff;simp only [one_pow,one_mul,mul_one,exp_neg]
  field_simp [T.ne',(sqrt_pos.mpr (mul_pos pi_pos T)).ne',(exp_pos t).ne']

theorem hyperbolic_moment {t:ℝ} (T:0<t):
    Integrable (fun r=>cosh r*shell t r) ∧ (∫r in Ioi (0:ℝ),cosh r*shell t r)=exp (3*t):=by
  have E:(fun r=>cosh r*shell t r)=fun r=>(areaCoeff t/2)*tilt t 2 r:=by
    funext r;rw [shell_shape T];simp only [tilt,one_mul,show 2*r=r+r by ring,sinh_add];ring
  rw [E];obtain ⟨I,M⟩:=tilted_moment T 2
  refine ⟨I.const_mul _,?_⟩;rw [integral_const_mul,M];unfold areaCoeff
  rw [show 3*t= -t+2^2*t by ring,exp_add];field_simp [T.ne',(sqrt_pos.mpr (mul_pos pi_pos T)).ne'] <;>ring

end AdS5CFT4.Perturbative.Regge.H3
#print axioms AdS5CFT4.Perturbative.Regge.H3.true_mass
#print axioms AdS5CFT4.Perturbative.Regge.H3.hyperbolic_moment

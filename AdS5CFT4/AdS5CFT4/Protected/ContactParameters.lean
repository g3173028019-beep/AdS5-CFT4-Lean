import AdS5CFT4.Protected.CommonKernelMass
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Shared position-space Witten contact integrals: real Feynman parameters
The only lower archive inputs are mathematical arguments from AdSContactThree,
JacobiNorm.beta_integral, StarConvolution.complete_square. The Gaussian change of
scale, the kernels and the completion of squares are proved for arbitrary n;
no 3-dimensional amplitude or historical build closure is imported. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact
open Real MeasureTheory Set Filter
open scoped Topology
variable {n : ℕ}
theorem beta_integral {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    (∫ x in (0:ℝ)..1,x^(u-1)*(1-x)^(v-1))=Real.Gamma u*Real.Gamma v/Real.Gamma (u+v) := by
  apply Complex.ofReal_injective
  have h : ((∫ x in (0:ℝ)..1,x^(u-1)*(1-x)^(v-1):ℝ):ℂ)=Complex.betaIntegral u v := by
    rw [←intervalIntegral.integral_ofReal,Complex.betaIntegral]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    dsimp only
    rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1,Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
    push_cast;rfl
  rw [h,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa)]
  simp only [←Complex.ofReal_add,Complex.Gamma_ofReal,Complex.ofReal_div,Complex.ofReal_mul]

abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)
def beta (a b : ℝ) := Gamma a*Gamma b/Gamma (a+b)
def ray (a b t : ℝ) := t^(a-1)*(1+t)^(-(a+b))
theorem beta_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<beta a b :=
  div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb)) (Gamma_pos_of_pos (add_pos ha hb))

def toRay (x : ℝ) := x/(1-x)
lemma toRay_image : toRay '' Ioo 0 1=Ioi 0 := by
  ext y;constructor
  · rintro ⟨x,h,rfl⟩;exact div_pos h.1 (sub_pos.mpr h.2)
  · intro h;have hy : 0<y := h
    refine ⟨y/(1+y),⟨div_pos hy (by positivity),(div_lt_one (by positivity)).2 (by linarith)⟩,?_⟩
    unfold toRay;field_simp;ring

lemma toRay_inj : InjOn toRay (Ioo 0 1) := by
  intro x hx y hy h;change x/(1-x)=y/(1-y) at h
  rw [div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne'] at h;nlinarith

lemma toRay_deriv {x : ℝ} (hx : x∈Ioo 0 1) : HasDerivAt toRay (1/(1-x)^2) x := by
  have h:=(hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)) (sub_pos.mpr hx.2).ne'
  convert h using 1
  · rfl
  · dsimp;ring

lemma euler_pull (a b : ℝ) {x : ℝ} (hx : x∈Ioo 0 1) :
    (1/(1-x)^2)*ray a b (toRay x)=x^(a-1)*(1-x)^(b-1) := by
  have hy : 0<1-x := sub_pos.mpr hx.2
  have hsum : 1+x/(1-x)=(1-x)⁻¹ := by field_simp <;> ring
  have hJ : 1/(1-x)^2=(1-x)^(-2:ℝ) := by rw [rpow_neg hy.le];norm_num
  have hb : (1-x)^(-2:ℝ)*(1-x)^(-(a-1))*(1-x)^(a+b)=(1-x)^(b-1) := by
    rw [←rpow_add hy,←rpow_add hy];congr 1;ring
  have hu : x^(a-1)/(1-x)^(a-1)=x^(a-1)*(1-x)^(-(a-1)) := by rw [div_eq_mul_inv,rpow_neg hy.le]
  have hv : ((1-x)⁻¹)^(-(a+b))=(1-x)^(a+b) := by rw [inv_rpow hy.le,←rpow_neg hy.le,neg_neg]
  rw [←hb,hJ,ray,toRay,hsum,div_rpow hx.1.le hy.le,hu,hv];ring

theorem beta_ray {a b : ℝ} (ha : 0<a) (hb : 0<b) : (∫ t,ray a b t ∂rayMeasure)=beta a b := by
  have h:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo 0 1) (f:=toRay) measurableSet_Ioo
    (fun x hx=>(toRay_deriv hx).hasDerivWithinAt) toRay_inj (ray a b)
  rw [toRay_image] at h
  change (∫ t in Ioi 0,ray a b t)=_
  rw [h];calc
    _=∫ x in Ioo (0:ℝ) 1,x^(a-1)*(1-x)^(b-1) := by
      apply setIntegral_congr_fun measurableSet_Ioo;intro x hx
      change abs (1/(1-x)^2) * ray a b (toRay x)=_
      rw [abs_of_nonneg (by positivity : 0≤1/(1-x)^2),euler_pull _ _ hx]
    _=beta a b := by
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
      exact beta_integral ha hb

def mixedDen (A B a b t : ℝ) := t^(b-1)*(A+t*B)^(-(a+b))

lemma feynman_scale {A B : ℝ} (hA : 0<A) (hB : 0<B) (a b : ℝ) {t : ℝ} (ht : 0<t) :
    (A/B)*mixedDen A B a b ((A/B)*t)=A^(-a)*B^(-b)*ray b a t := by
  have hr : 0<A/B := div_pos hA hB
  have hlink : A+A/B*t*B=A*(1+t) := by field_simp <;> ring
  have hpow : A/B*(A/B)^(b-1)=(A/B)^b := by
    rw [mul_comm,←rpow_add_one hr.ne'];congr 1;ring
  have hC : (A/B)^b*A^(-(a+b))=A^(-a)*B^(-b) := by
    rw [div_rpow hA.le hB.le,div_eq_mul_inv,←rpow_neg hB.le,mul_right_comm,←rpow_add hA]
    congr 2;ring
  unfold mixedDen ray
  rw [hlink,mul_rpow hr.le ht.le,mul_rpow hA.le (by positivity),show b+a=a+b by ring,←hC,←hpow];ring

/-- Positive real Feynman parameter formula, before any spacetime integration. -/
theorem feynman {A B a b : ℝ} (hA : 0<A) (hB : 0<B) (ha : 0<a) (hb : 0<b) :
    (∫ t,mixedDen A B a b t ∂rayMeasure)=A^(-a)*B^(-b)*beta b a := by
  change (∫ t in Ioi 0,mixedDen A B a b t)=_
  calc _=∫ t in Ioi 0,(A/B)*mixedDen A B a b ((A/B)*t) := by
          rw [integral_const_mul];simpa only [smul_eq_mul,mul_zero] using (integral_comp_mul_left_Ioi' (mixedDen A B a b) 0 (div_pos hA hB)).symm
       _=∫ t in Ioi 0,(A^(-a)*B^(-b))*ray b a t :=
          setIntegral_congr_fun measurableSet_Ioi (fun t ht=>feynman_scale hA hB a b ht)
       _=_ := by rw [integral_const_mul,beta_ray hb ha]


lemma radial_power {u v M : ℝ} (hu : 0<u) (hv : 0<v) (hM : 0<M) :
    (∫ z in Ioi (0:ℝ),z^(2*u-1)*(M+z^2)^(-(u+v)))= 1/2*M^(-v)*beta u v := by
  let g:=mixedDen M 1 v u
  have ht:=integral_comp_rpow_Ioi_of_pos (g:=g) (by norm_num : (0:ℝ)<2)
  have h (z : ℝ) (hz : z∈Ioi 0) : (2*z^((2:ℝ)-1)) • g (z^(2:ℝ))=
      2*(z^(2*u-1)*(M+z^2)^(-(u+v))) := by
    have hpow : z*(z^2)^(u-1)=z^(2*u-1) := by
      rw [←rpow_two,←rpow_mul (le_of_lt hz),mul_comm,←rpow_add_one (ne_of_gt hz)];congr 1;ring
    simp only [g,mixedDen,smul_eq_mul,rpow_two,mul_one,show (2:ℝ)-1=1 by norm_num,rpow_one,
      show v+u=u+v by ring,←hpow];ring
  rw [setIntegral_congr_fun measurableSet_Ioi h,integral_const_mul] at ht
  have hg:=feynman hM (by norm_num : (0:ℝ)<1) hv hu
  change (∫ t in Ioi 0,g t)=_ at hg
  rw [hg,one_rpow,mul_one] at ht;linarith

lemma centered {d M : ℝ} (hM : 0<M) (p : E n) :
    (∫ y:E n,(dist y p^2+M)^(-d))=M^((n:ℝ)/2-d)*kernelMass n d := by
  let r:=sqrt M
  have hr : 0<r:=sqrt_pos.mpr hM
  have hr2 : r^2=M:=sq_sqrt hM.le
  have he (y:E n) : (dist y p^2+M)^(-d)=M^(-d)*kernelShape n d (r⁻¹ • (p-y)) := by
    rw [dist_comm y p,dist_eq_norm,kernelShape,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    have a : ‖p-y‖^2+M=M*(1+(r⁻¹*‖p-y‖)^2) := by rw [←hr2];field_simp [hr.ne'] <;> ring
    rw [a,mul_rpow hM.le (by positivity)]
  have hN : r^n=M^((n:ℝ)/2) := by
    change (sqrt M)^n=_;rw [sqrt_eq_rpow,←rpow_natCast,←rpow_mul hM.le];congr 1;ring
  simp_rw [he];rw [integral_const_mul,
    integral_sub_left_eq_self (fun y:E n=>kernelShape n d (r⁻¹ • y)) volume p,
    Measure.integral_comp_inv_smul_of_nonneg volume (kernelShape n d) hr.le,
    show Module.finrank ℝ (E n)=n by simp [E],smul_eq_mul,hN]
  change M^(-d)*(M^((n:ℝ)/2)*kernelMass n d)=_;rw [←mul_assoc,←rpow_add hM];congr 2;ring

lemma complete_square (a b x : E n) (s : ℝ) :
    s*dist x a^2+(1-s)*dist x b^2=dist x (s • a+(1-s) • b)^2 +s*(1-s)*dist a b^2 := by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)
def center (t : ℝ) (x y : E n) := (1/(1+t)) • x + (1-1/(1+t)) • y
def shiftMass (t : ℝ) (r : ℝ) := t/(1+t)^2*r^2

lemma square {t : ℝ} (ht : 0<t) (z : ℝ) (v x y : E n) :
    (z^2+dist v x^2)+t*(z^2+dist v y^2)=
    (1+t)*(dist v (center t x y)^2+(z^2+shiftMass t (dist x y))) := by
  have h:=complete_square x y v (1/(1+t))
  change 1/(1+t)*dist v x^2+(1-1/(1+t))*dist v y^2=
    dist v (center t x y)^2+1/(1+t)*(1-1/(1+t))*dist x y^2 at h
  unfold shiftMass;field_simp [show 1+t≠0 by positivity] at h ⊢
  linear_combination h

lemma shift_pos {t r : ℝ} (ht : 0<t) (hr : 0<r) : 0<shiftMass t r := by unfold shiftMass;positivity

lemma shift_scale {t r : ℝ} (ht : 0<t) (hr : 0<r) (A b c s : ℝ) (hs : s-2*A=c) :
    t^(b-1)*(1+t)^(-s)*(shiftMass t r)^(-A)=
    (r^(-2*A))*(t^(b-A-1)*(1+t)^(-c)) := by
  have hp : 0<1+t:=by positivity
  have ht2 : ((1+t)^2)^(-A)=(1+t)^(-2*A) := by
    rw [←rpow_two,←rpow_mul hp.le];congr 1;ring
  have hr2 : (r^2)^(-A)=r^(-2*A) := by rw [←rpow_two,←rpow_mul hr.le];congr 1;ring
  rw [shiftMass,mul_rpow (by positivity) (sq_nonneg r),div_rpow ht.le (sq_nonneg _),ht2,hr2,
    div_eq_mul_inv,←rpow_neg hp.le]
  have h1 : t^(b-1)*t^(-A)=t^(b-A-1) := by rw [←rpow_add ht];congr 1;ring
  have h2 : (1+t)^(-s)*(1+t)^(-(-2*A))=(1+t)^(-c) := by rw [←rpow_add hp];congr 1;linarith
  rw [←h1,←h2];ring


structure Data (n : ℕ) where
  p : ℝ
  q : ℝ
  r : ℝ
  hp : 0<p
  hq : 0<q
  hr : 0<r
  total : (n:ℝ)/2<p+q+r

namespace Data
def a (d : Data n) := d.p+d.r
def b (d : Data n) := d.p+d.q
def c (d : Data n) := d.q+d.r
def s (d : Data n) := d.a+d.b
def u (d : Data n) := d.p+d.q+d.r-(n:ℝ)/2
lemma hu (d : Data n) : 0<d.u := sub_pos.mpr d.total
lemma hs (d : Data n) : (n:ℝ)/2<d.s := by unfold s a b;linarith [d.hp,d.total]
lemma ha (d : Data n) : 0<d.a := add_pos d.hp d.hr
lemma hb (d : Data n) : 0<d.b := add_pos d.hp d.hq
lemma bal (d : Data n) : d.s-2*d.p=d.c := by unfold s a b c;ring
lemma radial (d : Data n) : (n:ℝ)/2-d.s = -(d.u+d.p) := by unfold s a b u;ring
lemma volume (d : Data n) : 2*d.u-1=d.a+d.b+d.c-((n:ℝ)+1) := by unfold u a b c;ring
end Data


def Kraw (d z : ℝ) (x y : E n) := (z/(dist x y ^ 2+z^2))^d
theorem scalarBulkKernel_formula (d : ℝ) {z : ℝ} (_hz : 0<z) (x y : E n) :
    Kraw d z x y = (z/(dist x y ^ 2+z^2))^d := rfl

theorem mass_pos {d : ℝ} (hd : (n:ℝ)/2<d) : 0<kernelMass n d := by
  rw [kernelMass_gamma n hd]
  have hn : 0≤(n:ℝ)/2:=by positivity
  exact div_pos (mul_pos (Real.rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by linarith)))
    (Gamma_pos_of_pos (by linarith))

end AdS5CFT4.Protected.Witten.Contact
#print axioms AdS5CFT4.Protected.Witten.Contact.radial_power
#print axioms AdS5CFT4.Protected.Witten.Contact.centered

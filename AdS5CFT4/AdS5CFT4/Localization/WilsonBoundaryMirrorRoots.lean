import AdS5CFT4.Localization.WilsonBoundaryDressingCrossing
/-! Actual local Zhukovsky inverse on the two mirror sheets around
zero rapidity. A continuous explicit square root on the open right
half-plane avoids taking a complex square root across its cut. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

def rootRe(d:ℂ):ℝ:=Real.sqrt ((‖d‖+d.re)/2)
def sqrtRight(d:ℂ):ℂ:=(rootRe d:ℂ)+I*(d.im/(2*rootRe d):ℝ)

lemma rootRe_pos {d:ℂ}(D:0<d.re):0<rootRe d:=Real.sqrt_pos.mpr (by positivity)
lemma rootRe_sq {d:ℂ}(D:0<d.re):rootRe d^2=(‖d‖+d.re)/2:=Real.sq_sqrt (by positivity)

lemma sqrtRight_sq{d:ℂ}(D:0<d.re):sqrtRight d^2=d:=by
  have A:=rootRe_pos D
  have B:=rootRe_sq D
  have N:=Complex.sq_norm d
  rw [Complex.normSq_apply,←sq,←sq] at N
  have E:(d.im/(2*rootRe d))^2=(‖d‖-d.re)/2:=by
    rw [div_pow, mul_pow, B]
    apply (div_eq_iff (by positivity : (2:ℝ)^2*((‖d‖+d.re)/2)≠0)).mpr
    nlinarith
  unfold sqrtRight
  apply Complex.ext
  · simp only [pow_two,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,add_zero,zero_add,one_mul,sub_zero,zero_sub]
    rw [←sq,←sq,B]
    nlinarith [E]
  · simp only [pow_two,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,add_zero,zero_add,one_mul,sub_zero,zero_sub]
    field_simp [A.ne']
    ring

lemma sqrtRight_cont {d:ℂ}(D:0<d.re):ContinuousAt sqrtRight d:=by
  have C:Continuous rootRe:=by unfold rootRe;exact Real.continuous_sqrt.comp ((continuous_norm.add Complex.continuous_re).div_const 2)
  unfold sqrtRight
  exact (Complex.continuous_ofReal.comp C).continuousAt.add
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (Complex.continuous_im.continuousAt.div (continuousAt_const.mul C.continuousAt) (by positivity [rootRe_pos D]))))

lemma sqrtRight_real {v:ℝ}(V:0<v):sqrtRight (v:ℂ)=(Real.sqrt v:ℂ):=by
  unfold sqrtRight rootRe
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos V,show (v+v)/2=v by ring]

def mirrorW(g a u:ℝ):ℂ:=(u/g:ℝ)+I*(a/(2*g):ℝ)
def discr(g a u:ℝ):ℂ:=4-mirrorW g a u^2
def mirrorPlus(g a u:ℝ):ℂ:=(mirrorW g a u+I*sqrtRight (discr g a u))/2
def mirrorMinus(g a u:ℝ):ℂ:=(conj (mirrorPlus g a u))⁻¹
def Y(g a:ℝ):ℝ:=(a/(2*g)+Real.sqrt (4+(a/(2*g))^2))/2

lemma discr_zero(g a:ℝ):discr g a 0=((4+(a/(2*g))^2:ℝ):ℂ):=by
  unfold discr mirrorW
  simp only [zero_div,Complex.ofReal_zero,zero_add,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_ofNat,mul_pow,Complex.I_sq]
  ring
lemma mirrorPlus_zero(g a:ℝ):mirrorPlus g a 0=I*(Y g a:ℂ):=by
  unfold mirrorPlus
  rw [discr_zero,sqrtRight_real (by positivity)]
  unfold mirrorW Y
  push_cast
  simp only [zero_div,Complex.ofReal_zero,zero_add]
  ring
lemma Y_gt{g a:ℝ}(G:0<g)(A:0<a):1<Y g a:=by
  unfold Y
  have U:0<a/(2*g):=by positivity
  have H:2≤Real.sqrt (4+(a/(2*g))^2):=by
    rw [Real.le_sqrt (by norm_num)]
    · nlinarith
    · positivity
  linarith
lemma mirrorPlus_norm(g a:ℝ):‖mirrorPlus g a 0‖=|Y g a|:=by rw [mirrorPlus_zero,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
lemma mirrorPlus_cont(g a:ℝ):ContinuousAt (mirrorPlus g a) 0:=by
  have C:Continuous (mirrorW g a):=by unfold mirrorW;fun_prop
  have D:Continuous (discr g a):=continuous_const.sub (C.pow 2)
  have E:0<(discr g a 0).re:=by rw [discr_zero,Complex.ofReal_re];positivity
  unfold mirrorPlus
  exact (C.continuousAt.add (continuousAt_const.mul ((sqrtRight_cont E).comp D.continuousAt))).div_const 2

lemma mirror_shell {g a u:ℝ}(D:0<(discr g a u).re):
    W (mirrorPlus g a u)=mirrorW g a u:=by
  have Q:mirrorPlus g a u^2-mirrorW g a u*mirrorPlus g a u+1=0:=by
    unfold mirrorPlus
    have J:=sqrtRight_sq D
    have E:(Complex.I)^2=(-1:ℂ):=I_sq
    calc
      _=(4-mirrorW g a u^2+(Complex.I)^2*sqrtRight (discr g a u)^2)/4:=by ring
      _=0:=by rw [E,J,discr];ring
  have Z:mirrorPlus g a u≠0:=by intro X;rw [X] at Q;norm_num at Q
  unfold W
  apply (mul_right_cancel₀ Z)
  rw [add_mul,inv_mul_cancel₀ Z,←pow_two]
  linear_combination Q

#print axioms mirrorPlus_cont
#print axioms mirror_shell
end AdS5CFT4.Localization.BoundaryDressing

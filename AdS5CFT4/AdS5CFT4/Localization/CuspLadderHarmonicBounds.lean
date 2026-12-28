import AdS5CFT4.Perturbative.CuspLadderGaussianTrial
import AdS5CFT4.Localization.WilsonBoundaryWeakWeight
/-! True scalar-ladder harmonic well at any regular geometric
angle. The exact depression of the physical cosh potential has
global quadratic upper AND saturated rational lower bounds,
both with its actual curvature at the minimum. These are not
a local saddle approximation of an unbounded domain. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderHarmonic
open Perturbative.CuspLadder

def width(φ:ℝ):ℝ:=2*(1+Real.cos φ)
def curv(φ:ℝ):ℝ:=peak φ/width φ
def dip(φ x:ℝ):ℝ:=peak φ-shape φ x
def u(φ x:ℝ):ℝ:=x^2/width φ
def z(φ x:ℝ):ℝ:=u φ x/(1+u φ x)

lemma width_pos{φ:ℝ}(P:-1<Real.cos φ):0<width φ:=by unfold width;linarith
lemma curv_pos{φ:ℝ}(P:-1<Real.cos φ):0<curv φ:=div_pos (peak_pos P) (width_pos P)
lemma u_nonneg{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):0≤u φ x:=div_nonneg (sq_nonneg _) (width_pos P).le
lemma z_nonneg{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):0≤z φ x:=by unfold z;positivity [u_nonneg P x]
lemma z_lt_one{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):z φ x<1:=by
  unfold z
  rw [div_lt_one (by positivity [u_nonneg P x])]
  linarith
lemma dip_nonneg{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):0≤dip φ x:=sub_nonneg.mpr (shape_bound P x).2

lemma sinh_abs_eq(x:ℝ):Real.sinh |x|=|Real.sinh x|:=by
  by_cases X:0≤x
  · rw [abs_of_nonneg X,abs_of_nonneg (Real.sinh_nonneg_iff.mpr X)]
  · have N:x≤0:=le_of_not_ge X
    rw [abs_of_nonpos N,Real.sinh_neg,abs_of_nonpos (Real.sinh_nonpos_iff.mpr N)]

lemma cosh_half(x:ℝ):Real.cosh x=1+2*Real.sinh (x/2)^2:=by
  calc
    Real.cosh x=Real.cosh (2*(x/2)):=by congr 1;ring
    _=_:=by rw [Real.cosh_two_mul];nlinarith only [Real.cosh_sq_sub_sinh_sq (x/2)]

lemma cosh_half_lower(x:ℝ):x^2/2≤Real.cosh x-1:=by
  have H:|x/2|≤|Real.sinh (x/2)|:=by
    rw [←sinh_abs_eq]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have J:=pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [sq_abs,sq_abs] at J
  have E:=cosh_half x
  nlinarith only [E,J]

lemma sinh_ratio_sq(x:ℝ):Real.sinh x^2≤x^2*Real.cosh x^2:=by
  by_cases X:x=0
  · simp [X]
  · have H:=BoundaryDressing.sinhc_le_cosh |x|
    rw [BoundaryFlavor.sinhc,if_neg (abs_ne_zero.mpr X)] at H
    have J:Real.sinh |x|≤Real.cosh |x| * |x|:=(div_le_iff₀ (abs_pos.mpr X)).mp H
    rw [sinh_abs_eq,Real.cosh_abs] at J
    have K:=pow_le_pow_left₀ (abs_nonneg _) J 2
    rw [sq_abs,mul_pow,sq_abs] at K
    nlinarith

lemma dip_exact{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):
    dip φ x=peak φ*(Real.cosh x-1)/(Real.cosh x+Real.cos φ):=by
  have A:0<1+Real.cos φ:=by linarith
  have B:0<Real.cosh x+Real.cos φ:=by linarith [Real.one_le_cosh x]
  unfold dip peak shape kernel
  simp only [Prod.fst,Prod.snd,sub_zero]
  field_simp [A.ne',B.ne']
  ring

theorem dip_rational_lower{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):
    peak φ*z φ x≤dip φ x:=by
  have D:=width_pos P
  have A:0<1+Real.cos φ:=by linarith
  have B:0<Real.cosh x+Real.cos φ:=by linarith [Real.one_le_cosh x]
  have C:0<2*(1+Real.cos φ)+x^2:=by positivity
  rw [dip_exact P]
  unfold z u width
  rw [show (x^2/(2*(1+Real.cos φ)))/(1+x^2/(2*(1+Real.cos φ)))=
    x^2/(2*(1+Real.cos φ)+x^2) by field_simp [A.ne',C.ne']]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (peak_pos P).le
  apply (div_le_div_iff₀ C B).mpr
  have H:=mul_le_mul_of_nonneg_left (cosh_half_lower x) A.le
  nlinarith only [H]

theorem dip_quadratic_upper{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):dip φ x≤curv φ*x^2:=by
  have A:0<1+Real.cos φ:=by linarith
  have B:0<Real.cosh x+Real.cos φ:=by linarith [Real.one_le_cosh x]
  have C:0<Real.cosh (x/2):=Real.cosh_pos _
  have E:=cosh_half x
  have F:Real.cosh x+Real.cos φ≥(1+Real.cos φ)*Real.cosh (x/2)^2:=by
    have T:=mul_nonneg (sub_nonneg.mpr (Real.cos_le_one φ)) (sq_nonneg (Real.sinh (x/2)))
    have K:=congrArg (fun w:ℝ=>w*(1+Real.cos φ)) (Real.cosh_sq_sub_sinh_sq (x/2))
    nlinarith only [E,T,K]
  have J:=sinh_ratio_sq (x/2)
  rw [dip_exact P,curv,width]
  have T:peak φ*(Real.cosh x-1)/(Real.cosh x+Real.cos φ)=
      peak φ*((Real.cosh x-1)/(Real.cosh x+Real.cos φ)):=by ring
  rw [T,div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (peak_pos P).le
  have V:0<(1+Real.cos φ)*Real.cosh (x/2)^2:=by positivity
  calc
    (Real.cosh x-1)/(Real.cosh x+Real.cos φ)
        = (2*Real.sinh (x/2)^2)/(Real.cosh x+Real.cos φ):=by rw [E];ring
    _≤(2*Real.sinh (x/2)^2)/((1+Real.cos φ)*Real.cosh (x/2)^2):=
      div_le_div_of_nonneg_left (by positivity) V F
    _≤x^2/(2*(1+Real.cos φ)):=by
      rw [div_le_div_iff₀ V (by positivity)]
      have H:=mul_le_mul_of_nonneg_left J A.le
      nlinarith only [H]

#print axioms dip_rational_lower
#print axioms dip_quadratic_upper
end AdS5CFT4.Localization.LadderHarmonic

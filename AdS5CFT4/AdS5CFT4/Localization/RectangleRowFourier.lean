import AdS5CFT4.Localization.RectanglePoissonRow
import AdS5CFT4.Localization.DGWGapGaussian
/-! # Actual independent horizontal Fourier transform for arbitrary row
This supplies the exact Schwinger transform used in the preceding
matching, using the original B₂ heat cell, true signed Fubini, and
a Gaussian characteristic function. It does not identify the full
all-rank gauge path integral or prove all-Young enumeration.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace AdS5CFT4.Localization.RectangleBorel
open DGWLattice IIBR4Lattice

theorem gaussian_cos (v:ℝ≥0)(k:ℝ):∫x:ℝ,cos (k*x) ∂gaussianReal 0 v=exp (-(v:ℝ)*k^2/2):=by
  let f:=fun x:ℝ↦Complex.exp ((k*x:ℝ)*Complex.I)
  have I:Integrable f (gaussianReal 0 v):=by
    apply (integrable_const (μ:=gaussianReal 0 v) (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable;unfold f;fun_prop)
    exact Eventually.of_forall (fun x↦by unfold f;rw [Complex.norm_exp_mul_I];simp)
  have E:=charFun_gaussianReal (μ:=0) (v:=v) k
  rw [charFun_apply_real] at E
  have J:(∫x,f x ∂gaussianReal 0 v)=(exp (-(v:ℝ)*k^2/2):ℂ):=by simpa [f,neg_div,Complex.ofReal_exp] using E
  have Z:=integral_re I;rw [J] at Z
  have A(x:ℝ):(f x).re=cos (k*x):=by unfold f;rw [Complex.exp_re];simp
  simpa only [RCLike.re_to_complex,A,Complex.ofReal_re] using Z
theorem heat_transform {u:ℝ}(U:0 < u)(k:ℝ):
    (∫x:ℝ,cos (k*x)*exp (-u*x^2))=sqrt (π/u)*exp (-k^2/(4*u)):=by
  let v:ℝ≥0:=⟨1/(2*u),by positivity⟩
  have V:(v:ℝ)=1/(2*u):=rfl
  have n:v≠0:=NNReal.coe_ne_zero.mp (by rw [V];positivity)
  have H:=gaussian_cos v k
  rw [integral_gaussianReal_eq_integral_smul n] at H
  have P(x:ℝ):gaussianPDFReal 0 v x•cos (k*x)=(sqrt (π/u))⁻¹*(cos (k*x)*exp (-u*x^2)):=by
    unfold gaussianPDFReal;rw [smul_eq_mul,V,show 2*π*(1/(2*u))=π/u by ring,sub_zero,
      show -(x^2)/(2*(1/(2*u)))= -u*x^2 by field_simp [U.ne'] <;>ring];ring
  simp_rw [P] at H
  rw [integral_const_mul,V,show -(1/(2*u))*k^2/2= -k^2/(4*u) by ring] at H
  have s:=sqrt_pos.2 (div_pos pi_pos U)
  field_simp [s.ne'] at H
  simpa [mul_comm,neg_div] using H

def hcost(p y x:ℝ):ℝ:=π/y*(x^2+(p*y)^2)
def w(p y x:ℝ):ℝ:=DGWLattice.cell (hcost p y x)
def mix(p y x t:ℝ):ℝ:=B₂ t*exp (-hcost p y x*t)
def osc(q x:ℝ):ℝ:=cos (2*π*q*x)
theorem hpos(p y x:ℝ)(P:0 < p)(Y:0 < y):0 < hcost p y x:=by unfold hcost;positivity

theorem row_gauss_bound(p y x:ℝ)(P:0 < p)(Y:0 < y):
    (∫ t in Ioi (0:ℝ),‖mix p y x t‖)≤(48*y^2/(π^2*(p*y)))*weight (p*y) x:=by
  let U:=hcost p y x
  have UP:=hpos p y x P Y
  have A:0 < p*y:=mul_pos P Y
  have Q:0<x^2+(p*y)^2:=by positivity
  have S:p*y≤sqrt (x^2+(p*y)^2):=(le_sqrt A.le Q.le).2 (by nlinarith [sq_nonneg x])
  calc
    _≤∫t in Ioi (0:ℝ),48*(t*exp (-U*t)):=by
      apply integral_mono_ae (meas_i UP).norm ((gamma_i UP).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      skip
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (kernel_bound T.out.le) (exp_pos _).le).trans_eq (by ring)
    _=48/U^2:=by rw [integral_const_mul,igamma UP];ring
    _=(48*y^2/π^2)*((1/sqrt (x^2+(p*y)^2))*weight (p*y) x):=by
      unfold U hcost weight
      field_simp [pi_ne_zero,Y.ne',Q.ne',(sqrt_pos.2 Q).ne']
      exact sq_sqrt (by positivity)
    _≤_:=by
      have B:1/sqrt (x^2+(p*y)^2)≤1/(p*y):=div_le_div_of_nonneg_left (by norm_num) A S
      have W:0≤weight (p*y) x:=by unfold weight;positivity
      calc _≤(48*y^2/π^2)*((1/(p*y))*weight (p*y) x):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right B W) (by positivity)
           _=_:=by ring

theorem mix_int(p y:ℝ)(P:0 < p)(Y:0 < y):
    Integrable (Function.uncurry (mix p y)) (volume.prod (volume.restrict (Ioi 0))):=by
  have M:Measurable (Function.uncurry (mix p y)):=by unfold Function.uncurry mix B₂ hcost;fun_prop
  apply (integrable_prod_iff M.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (fun x↦meas_i (hpos p y x P Y)),?_⟩
  apply ((integrable_weight (mul_pos P Y)).const_mul (48*y^2/(π^2*(p*y)))).mono'
    M.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _↦norm_nonneg _))]
  exact row_gauss_bound p y x P Y

theorem actual_unfolded_fourier(p q y:ℝ)(P:0 < p)(Y:0 < y):
    (∫x:ℝ,osc q x*w p y x)=sqrt y*schwinger p q (π*y):=by
  let f:=fun x t:ℝ↦osc q x*mix p y x t
  have I:Integrable (Function.uncurry f) (volume.prod (volume.restrict (Ioi 0))):=
    (mix_int p y P Y).bdd_mul (c:=1) (f:=fun v:ℝ×ℝ↦osc q v.1)
      (by unfold osc;fun_prop) (Eventually.of_forall (fun v↦by rw [Real.norm_eq_abs];exact abs_cos_le_one _))
  have V(x:ℝ):w p y x=∫t in Ioi (0:ℝ),mix p y x t:=by
    unfold w DGWLattice.cell mix;rw [if_neg (hpos p y x P Y).ne']
  simp_rw [V,←integral_const_mul]
  rw [integral_integral_swap I,schwinger,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  let u:=π*t/y
  have U:0 < u:=by unfold u;positivity [T.out]
  have H(x:ℝ):osc q x*mix p y x t=(B₂ t*exp (-π*y*p^2*t))*(cos (2*π*q*x)*exp (-u*x^2)):=by
    unfold osc mix hcost
    rw [show -(π/y*(x^2+(p*y)^2))*t= -π*y*p^2*t+ -u*x^2 by unfold u;field_simp [Y.ne'] <;>ring,exp_add]
    ring
  change (∫x:ℝ,osc q x*mix p y x t)=_
  simp_rw [H]
  rw [integral_const_mul,heat_transform U,show π/u=y/t by unfold u;field_simp [pi_ne_zero,Y.ne',T.out.ne'],
    sqrt_div Y.le,show -(2*π*q)^2/(4*u)= -(π*y*q^2/t) by unfold u;field_simp [pi_ne_zero,T.out.ne',Y.ne'] <;>ring,
    show -(π*y)*(p^2*t+q^2/t)= -π*y*p^2*t-π*y*q^2/t by ring,sub_eq_add_neg,exp_add]
  ring
#print axioms actual_unfolded_fourier
end AdS5CFT4.Localization.RectangleBorel

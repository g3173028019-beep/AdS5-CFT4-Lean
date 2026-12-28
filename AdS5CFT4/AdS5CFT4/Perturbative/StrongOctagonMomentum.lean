import AdS5CFT4.Perturbative.StrongOctagonFermi
import Mathlib.Analysis.SpecialFunctions.Arsinh
/-! The R^(1,1) eight-gluon strong-coupling remainder of
Alday–Maldacena (0903.4707 Eq.4.7), chosen phi=pi/4.
The physical minimal-area/TBA reduction is the source input.
The original even rapidity integral is evaluated on the actual
positive-momentum chart p=l sinh v, l=2pi|m|>0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StrongOctagon
open Real Set Filter MeasureTheory
open scoped Topology

def E(l p:ℝ):ℝ:=sqrt (p^2+l^2)
def momKernel(l p:ℝ):ℝ:=2*p^2/(l^2+2*p^2)*F (E l p)
def momChart(l v:ℝ):ℝ:=l*sinh v
def rapidityDensity(l v:ℝ):ℝ:=l*sinh v*(sinh (2*v)/cosh (2*v))*F (l*cosh v)
def freeArea(l:ℝ):ℝ:=(1/π)*(∫p in Ioi 0,momKernel l p)

theorem E_ge(l p:ℝ)(P:0≤p):p≤E l p:=by
  unfold E
  have Q:=sq_sqrt (by positivity:0≤p^2+l^2)
  nlinarith [sqrt_nonneg (p^2+l^2),sq_nonneg l]

theorem momKernel_bound(l p:ℝ)(P:0<p):0 ≤ momKernel l p ∧ momKernel l p≤F p:=by
  have A:0<l^2+2*p^2:=by positivity
  have B:2*p^2/(l^2+2*p^2)≤1:=(div_le_one A).mpr (by nlinarith [sq_nonneg l])
  unfold momKernel
  constructor
  · exact mul_nonneg (div_nonneg (by positivity) A.le) (F_bound _).1
  · calc
      _≤1*F (E l p):=mul_le_mul_of_nonneg_right B (F_bound _).1
      _≤F p:=by rw [one_mul];exact F_anti (E_ge l p P.le)

theorem momKernel_meas(l:ℝ):Measurable (momKernel l):=by
  have A:Measurable (fun p:ℝ=>2*p^2/(l^2+2*p^2)):=by fun_prop
  have B:Continuous (fun p:ℝ=>sqrt (p^2+l^2)):=
    continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  exact A.mul (F_cont.measurable.comp B.measurable)

theorem momKernel_L1(l:ℝ):IntegrableOn (momKernel l) (Ioi 0):=by
  apply F_L1.mono' (momKernel_meas l).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
  rw [Real.norm_of_nonneg (momKernel_bound l p P).1]
  exact (momKernel_bound l p P).2

theorem momChart_image(l:ℝ)(L:0<l):momChart l '' Ioi 0=Ioi 0:=by
  ext p;constructor
  · rintro ⟨v,V,rfl⟩;exact mul_pos L (sinh_pos_iff.mpr V)
  · intro P
    refine ⟨arsinh (p/l),arsinh_pos_iff.mpr (div_pos P L),?_⟩
    unfold momChart
    rw [sinh_arsinh]
    field_simp

theorem momChart_jet(l v:ℝ):HasDerivAt (momChart l) (l*cosh v) v:=
  (hasDerivAt_sinh v).const_mul l

theorem momChart_inj(l:ℝ)(L:0<l):InjOn (momChart l) (Ioi 0):=by
  intro x X y Y H
  unfold momChart at H
  exact sinh_injective (mul_left_cancel₀ L.ne' H)

theorem E_chart(l v:ℝ)(L:0<l):E l (momChart l v)=l*cosh v:=by
  unfold E momChart
  have Q: (l*sinh v)^2+l^2=(l*cosh v)^2:=by
    rw [mul_pow,mul_pow,cosh_sq']
    ring
  rw [Q,sqrt_sq (mul_nonneg L.le (cosh_pos _).le)]

theorem momentum_Jac(l v:ℝ)(L:0<l):
    abs (l*cosh v) • momKernel l (momChart l v)=rapidityDensity l v:=by
  unfold momKernel rapidityDensity
  rw [E_chart l v L,abs_of_pos (mul_pos L (cosh_pos _)),smul_eq_mul]
  unfold momChart
  rw [show 2*v=v+v by ring,sinh_add,cosh_add]
  have C:cosh v*cosh v+sinh v*sinh v=1+2*sinh v^2:=by
    rw [←sq,cosh_sq']
    ring
  rw [C,show l^2+2*(l*sinh v)^2=l^2*(1+2*sinh v^2) by ring]
  have D:0<1+2*sinh v^2:=by positivity
  field_simp [L.ne',D.ne']
  ring

theorem rapidity_half_L1(l:ℝ)(L:0<l):IntegrableOn (rapidityDensity l) (Ioi 0):=by
  have A:=integrableOn_image_iff_integrableOn_abs_deriv_smul (s:=Ioi (0:ℝ)) (f:=momChart l) measurableSet_Ioi
    (fun v _=>(momChart_jet l v).hasDerivWithinAt) (momChart_inj l L) (momKernel l)
  rw [momChart_image l L] at A
  apply (A.mp (momKernel_L1 l)).congr
  filter_upwards with v
  exact momentum_Jac l v L

theorem rapidity_half_integral(l:ℝ)(L:0<l):
    (∫v in Ioi 0,rapidityDensity l v)=∫p in Ioi 0,momKernel l p:=by
  have A:=integral_image_eq_integral_abs_deriv_smul (s:=Ioi (0:ℝ)) (f:=momChart l) measurableSet_Ioi
    (fun v _=>(momChart_jet l v).hasDerivWithinAt) (momChart_inj l L) (momKernel l)
  rw [momChart_image l L] at A
  rw [A]
  exact setIntegral_congr_fun measurableSet_Ioi fun v _=>(momentum_Jac l v L).symm

theorem rapidity_even(l v:ℝ):rapidityDensity l (-v)=rapidityDensity l v:=by
  unfold rapidityDensity
  rw [show 2*(-v)= -(2*v) by ring,sinh_neg,sinh_neg,cosh_neg,cosh_neg]
  ring

theorem rapidity_L1(l:ℝ)(L:0<l):Integrable (rapidityDensity l):=by
  have A:=integrableOn_image_iff_integrableOn_abs_deriv_smul (s:=Ioi (0:ℝ)) (f:=fun v:ℝ=> -v)
    measurableSet_Ioi (fun v _=>((hasDerivAt_id v).neg).hasDerivWithinAt)
    neg_injective.injOn (rapidityDensity l)
  have E:(fun v:ℝ=> -v) '' Ioi (0:ℝ)=Iio 0:=by
    ext x;constructor
    · rintro ⟨y,Y,rfl⟩
      exact (show -y<0 from neg_neg_of_pos (show 0<y from Y))
    · intro X
      exact ⟨-x,show 0< -x from neg_pos.mpr (show x<0 from X),neg_neg x⟩
  rw [E] at A
  have B:IntegrableOn (rapidityDensity l) (Iio 0):=by
    apply A.mpr
    simpa only [abs_neg,abs_one,one_smul,rapidity_even] using rapidity_half_L1 l L
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ))]
  exact ((integrableOn_Iic_iff_integrableOn_Iio (f:=rapidityDensity l) (b:=0)).mpr B).union (rapidity_half_L1 l L)

theorem actual_area(l:ℝ)(L:0<l):(1/(2*π))*(∫v:ℝ,rapidityDensity l v)=freeArea l:=by
  have A:(∫v in Iic (0:ℝ),rapidityDensity l v)=∫v in Ioi 0,rapidityDensity l v:=by
    simpa only [rapidity_even,neg_zero] using (integral_comp_neg_Ioi 0 (rapidityDensity l)).symm
  rw [←intervalIntegral.integral_Iic_add_Ioi (b:=0) (rapidity_L1 l L).integrableOn
      (rapidity_half_L1 l L),A,rapidity_half_integral l L]
  unfold freeArea
  ring

def remainder(l:ℝ):ℝ:=7*π/6+freeArea l-F (l/sqrt 2)^2/2

#print axioms actual_area
end AdS5CFT4.Perturbative.StrongOctagon

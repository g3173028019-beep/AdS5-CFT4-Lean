import AdS5CFT4.Localization.InstantonRectangleGaussian
import AdS5CFT4.Localization.DGWGapGaussian
/-! # Real Gaussian representation of the conditional arbitrary rectangle
Start from the actual rank-two original Vandermonde measure and
the precise previously differentiated mass/coupling coefficient.
Changing the genuine eigenvalue difference to the scaled real
coordinate gives a Gaussian Borel density; no modular row input.
-/
noncomputable section
open Real ProbabilityTheory MeasureTheory Filter Set Matrix
open scoped NNReal Topology
namespace AdS5CFT4.Localization.RectangleBorel
open InstantonRectangle InstantonResolvent DGWGapGaussian

def gap (x:cartan 2):ℝ:=x 0-x 1
theorem background:(gaussianCartan 2).map gap=gaussianReal 0 2:=by
  let a:Fin 2→ℝ:=![1,-1]
  have E:(⟨∑ i:Fin 2,a i^2,by positivity⟩:ℝ≥0)=2:=by
    apply NNReal.eq;change (∑i:Fin 2,a i^2)=(2:ℝ);norm_num [a,Fin.sum_univ_two]
  have H:=lin_map a
  rw [E] at H
  have L:lin a=gap:=by funext x;simp [lin,a,gap,Fin.sum_univ_two,sub_eq_add_neg]
  rwa [L] at H
theorem gap_measurable:Measurable gap:=by unfold gap;fun_prop
theorem z2 : partition 2=2 := by norm_num [partition_exact,normProduct,Fin.prod_univ_two,Nat.factorial]
theorem det2 (x:cartan 2):weylWeight x=(gap x)^2:=by
  simp [weylWeight,Matrix.det_fin_two,Matrix.vandermonde,gap];ring
theorem radial(f:ℝ→ℝ)(M:Measurable f):
    (∫x:cartan 2,f (gap x) ∂weylMeasure 2)/partition 2=
      (∫z:ℝ,z^2*f z ∂gaussianReal 0 2)/2:=by
  rw [integral_weylMeasure,z2,←background]
  erw [integral_map (φ:=gap) (f:=fun z:ℝ↦z^2*f z) gap_measurable.aemeasurable
    (show AEStronglyMeasurable (fun z:ℝ↦z^2*f z) _ from ((measurable_id.pow_const 2).mul M).aestronglyMeasurable)]
  simp_rw [det2]

def profile(p q Y z:ℝ):ℝ:=
  Y^2/4*(F2 (C1 p q) (C2 p q) Y (z^2/(4*(p+q)^2))-
     4*K p q*F1 (C1 p q) (C2 p q) Y (z^2/(4*(p+q)^2)))
theorem profile_measurable(p q Y:ℝ):Measurable (profile p q Y):=by
  unfold profile F2 F1 r r1 r2;fun_prop

theorem amplitude_original(p q Y:ℝ)(Y0:0<Y):
    amplitude p q Y=(∫z:ℝ,z^2*profile p q Y z ∂gaussianReal 0 2)/2:=by
  rw [←radial (profile p q Y) (profile_measurable p q Y)]
  have A:=F2_int (weylMeasure 2) (beta p q) (beta_measurable p q) (beta_nonneg p q)
    (beta_integrable p q) (beta_sq_integrable p q) (C1 p q) (C2 p q) Y0
  have B:=F1_int (weylMeasure 2) (beta p q) (beta_measurable p q) (beta_nonneg p q)
    (beta_integrable p q) (C1 p q) (C2 p q) Y0
  unfold amplitude measured2 measured1 avg2 avg1 profile
  change _=(∫x:cartan 2,Y^2/4*(F2 (C1 p q) (C2 p q) Y (beta p q x)-
     4*K p q*F1 (C1 p q) (C2 p q) Y (beta p q x)) ∂weylMeasure 2)/partition 2
  rw [integral_const_mul,integral_sub A (B.const_mul _),integral_const_mul]
  ring

def X(p q Y:ℝ):ℝ:=(p+q)^2*Y
def a(p q:ℝ):ℝ:=p*q/(p+q)^2
def den(u:ℝ):ℝ:=1+u^2
def e(X u:ℝ):ℝ:=exp (-X*u^2)
def g1(a u:ℝ):ℝ:=2*u^4*((8*a-3)*u^2+3-16*a)/(den u)^4
def g2(a u:ℝ):ℝ:= -4*a*u^4*(16*a+u^2-3)/(den u)^3
def raw(p q Y u:ℝ):ℝ:=X p q Y*g1 (a p q) u+(X p q Y)^2*g2 (a p q) u
def pref(Y:ℝ):ℝ:=sqrt Y/sqrt π

theorem raw_formula(p q Y u:ℝ)(P:0<p)(Q:0<q)(Y0:0<Y):
    2*(p+q)^3*Y*u^2*profile p q Y (2*(p+q)*sqrt Y*u)=raw p q Y u:=by
  have H:0<p+q:=by positivity
  have D:0<den u:=by unfold den;positivity
  have E:(2*(p+q)*sqrt Y*u)^2/(4*(p+q)^2)=Y*u^2:=by
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt Y0.le]
    field_simp [H.ne'];ring
  unfold profile raw;rw [E]
  have A:Y+Y*u^2=Y*den u:=by unfold den;ring
  unfold F1 F2 r r1 r2 C1 C2 K X g1 g2 a
  rw [A]
  field_simp [H.ne',D.ne',Y0.ne'] <;>unfold den <;>ring

theorem amplitude_scaled(p q Y:ℝ)(P:0<p)(Q:0<q)(Y0:0<Y):
    amplitude p q Y=pref Y*∫u:ℝ,e (X p q Y) u*raw p q Y u:=by
  let b:=2*(p+q)*sqrt Y
  have B:0<b:=by unfold b;positivity
  have B2:b^2=4*(p+q)^2*Y:=by unfold b;rw [mul_pow,mul_pow,sq_sqrt Y0.le];ring
  let f:=fun z:ℝ↦gaussianPDFReal 0 2 z*(z^2*profile p q Y z)
  have E:amplitude p q Y=(∫z:ℝ,f z)/2:=by
    rw [amplitude_original p q Y Y0,integral_gaussianReal_eq_integral_smul (by norm_num:(2:ℝ≥0)≠0)]
    rfl
  have F:=Measure.integral_comp_mul_left f b
  have H:sqrt (2*π*2)=2*sqrt π:=by rw [show 2*π*2=4*π by ring,sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
  have D(u:ℝ):f (b*u)= (2*pref Y/b)*(e (X p q Y) u*raw p q Y u):=by
    unfold f
    rw [gaussianPDFReal]
    simp only [NNReal.coe_ofNat,sub_zero,H,mul_pow,B2]
    rw [show -(4*(p+q)^2*Y*u^2)/(2*2)= -X p q Y*u^2 by unfold X;ring]
    change _=(2*pref Y/b)*(exp (-X p q Y*u^2)*raw p q Y u)
    rw [←raw_formula p q Y u P Q Y0]
    unfold b pref
    field_simp [show (p+q)≠0 by positivity,(sqrt_pos.2 Y0).ne',(sqrt_pos.2 pi_pos).ne'] <;>ring
  simp_rw [D] at F
  rw [integral_const_mul,abs_of_pos (inv_pos.mpr B),smul_eq_mul] at F
  rw [E]
  field_simp [B.ne'] at F
  linarith only [F]
#print axioms amplitude_original
#print axioms raw_formula
#print axioms amplitude_scaled
end AdS5CFT4.Localization.RectangleBorel

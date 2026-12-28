import AdS5CFT4.Protected.ScalarKLDensity
import AdS5CFT4.SUSY.Lorentz
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
namespace AdS5CFT4.Protected.SpinorKL
open Real MeasureTheory Set Filter Matrix Complex
open AdS5CFT4.Protected.ScalarKL
open scoped Topology ComplexConjugate
local instance : SFinite posMeasure:=by unfold posMeasure;infer_instance
/-- d=Δspin−1/2. True spectral coefficient multiplying the
massive spinor heat derivative and slash x. -/
def spinDensity(d μ:ℝ):ℝ:=density d μ/(2*d)
def massiveSpin(Q μ:ℝ):ℝ:=1/(32*π^2)*(∫u:ℝ in Ioi 0,u*inverseHeat Q μ u)
def weighted(Q d u μ:ℝ):ℝ:=u*raw Q d u μ
lemma linexp(a u:ℝ)(ha:0<a):u*Real.exp (-a*u)≤1/a:=by
 have H:a*u≤Real.exp (a*u):=by linarith [Real.add_one_le_exp (a*u)]
 calc _=(1/a)*(a*u)*Real.exp (-(a*u)):=by field_simp [ha.ne'] <;>ring
      _≤(1/a)*Real.exp (a*u)*Real.exp (-(a*u)):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity)) (Real.exp_pos _).le
      _=1/a:=by rw [mul_assoc,←Real.exp_add];simp
lemma pos_product:∀ᵐ z:ℝ×ℝ ∂posMeasure.prod posMeasure,0<z.1∧0<z.2:=by
 apply (Measure.ae_prod_iff_ae_ae (by change MeasurableSet ((Ioi 0) ×ˢ (Ioi 0));exact measurableSet_Ioi.prod measurableSet_Ioi)).2
 have ar:∀ᵐ u:ℝ ∂posMeasure,0<u:=ae_restrict_mem measurableSet_Ioi
 filter_upwards [ar] with u hu;filter_upwards [ar] with μ hμ using ⟨hu,hμ⟩
lemma weighted_bound(Q d u μ:ℝ)(hQ:0<Q)(hu:0<u)(hμ:0<μ):‖weighted Q d u μ‖≤8/Q*raw (Q/2) d u μ:=by
 have E:weighted Q d u μ=(u*Real.exp (-(Q/8)*u))*raw (Q/2) d u μ:=by
   unfold weighted raw inverseHeat
   rw [show -μ/u-Q*u/4=(-(Q/8)*u)+(-μ/u-(Q/2)*u/4) by ring,Real.exp_add];ring
 have P:0≤weighted Q d u μ:=mul_nonneg hu.le (raw_nonneg Q d u μ hμ.le)
 rw [Real.norm_of_nonneg P,E]
 exact mul_le_mul_of_nonneg_right (by convert linexp (Q/8) u (by positivity) using 1 <;>ring) (raw_nonneg _ _ _ _ hμ.le)
theorem actual_weighted_integrability(Q d:ℝ)(hQ:0<Q)(hd:1<d):Integrable (Function.uncurry (weighted Q d)) (posMeasure.prod posMeasure):=by
 apply ((true_double_integrable (Q/2) d (by positivity) hd).const_mul (8/Q)).mono' (by apply Measurable.aestronglyMeasurable;unfold Function.uncurry weighted raw inverseHeat;fun_prop)
 filter_upwards [pos_product] with z hz
 exact weighted_bound Q d z.1 z.2 hQ hz.1 hz.2
lemma outer_weighted(Q d:ℝ)(hQ:0<Q)(hd:1<d):
 (∫u:ℝ in Ioi 0,u*(Real.exp (-(Q/4)*u)*u^(d-1)*Real.Gamma (d-1)))=(4/Q)^(d+1)*Real.Gamma (d+1)*Real.Gamma (d-1):=by
 have E:(∫u:ℝ in Ioi 0,u*(Real.exp (-(Q/4)*u)*u^(d-1)*Real.Gamma (d-1)))=Real.Gamma (d-1)*(∫u:ℝ in Ioi 0,u^((d+1)-1)*Real.exp (-(Q/4)*u)):=by
   rw [←integral_const_mul]
   apply integral_congr_ae
   filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
   have H:0<u:=hu
   rw [show d+1-1=d-1+1 by ring,Real.rpow_add_one H.ne']
   ring
 rw [E]
 simp_rw [neg_mul]
 rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith:0<d+1) (by positivity:0<Q/4),show 1/(Q/4)=4/Q by ring];ring
theorem actual_weighted_double(Q d:ℝ)(hQ:0<Q)(hd:1<d):
 (∫μ:ℝ in Ioi 0,∫u:ℝ in Ioi 0,weighted Q d u μ)=(4/Q)^(d+1)*Real.Gamma (d+1)*Real.Gamma (d-1):=by
 calc _=∫u:ℝ in Ioi 0,∫μ:ℝ in Ioi 0,weighted Q d u μ:=(integral_integral_swap (actual_weighted_integrability Q d hQ hd)).symm
      _=_:=by
       rw [←outer_weighted Q d hQ hd]
       apply integral_congr_ae
       filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
       unfold weighted
       rw [integral_const_mul,inner_mass Q d u hd hu]
/-- Exact positive separated spinor spectral integral; multiply by actual slash x. -/
theorem separated_spin_KL(Q d:ℝ)(hQ:0<Q)(hd:1<d):
 (∫μ:ℝ in Ioi 0,spinDensity d μ*massiveSpin Q μ)=Q^(-(d+1)):=by
 have E(μ:ℝ):spinDensity d μ*massiveSpin Q μ=rhoFactor d/(64*π^2*d)*(∫u:ℝ in Ioi 0,weighted Q d u μ):=by
   unfold spinDensity density massiveSpin
   have F(u:ℝ):weighted Q d u μ=μ^(d-2)*(u*inverseHeat Q μ u):=by unfold weighted raw;ring
   simp_rw [F,integral_const_mul];ring
 simp_rw [E]
 rw [integral_const_mul,actual_weighted_double Q d hQ hd]
 unfold rhoFactor
 rw [Real.Gamma_add_one (show d≠0 by linarith),Real.div_rpow (by norm_num:0≤(4:ℝ)) hQ.le,Real.rpow_add_one (by norm_num:(4:ℝ)≠0),Real.rpow_neg hQ.le]
 field_simp [(Gamma_pos_of_pos (by linarith:0<d)).ne',(Gamma_pos_of_pos (by linarith:0<d-1)).ne',pi_ne_zero,show d≠0 by linarith,(rpow_pos_of_pos (by norm_num:0<(4:ℝ)) d).ne',(rpow_pos_of_pos hQ (d+1)).ne'] <;>ring
lemma actual_heat_jet(Q μ u:ℝ):HasDerivAt (fun x=>inverseHeat x μ u) (-(u/4)*inverseHeat Q μ u) Q:=by
 unfold inverseHeat
 convert (((hasDerivAt_id Q).const_mul (-(u/4))).const_add (-μ/u)).exp using 1 <;> (try funext x) <;>simp only [id_eq] <;>ring_nf
def bulkDensity(n N:ℕ)(κ μ:ℝ):ℝ:=κ*(N:ℝ)^2*((n:ℝ)-1)*((n:ℝ)-2)/(8*π^4)*spinDensity ((n:ℝ)-1) μ
/-- Historical independently measured DilatinoBoundaryAction coefficient
κN²(n−1)(n−2)/(8π⁴) is the physical normalization input. -/
theorem physical_density(n N:ℕ)(hn:4≤n)(κ μ:ℝ):bulkDensity n N κ μ=κ*(N:ℝ)^2/(π^2*4^((n:ℝ)-1)*Real.Gamma ((n:ℝ)-2)^2)*μ^((n:ℝ)-3):=by
 have H:0<(n:ℝ)-2:=by
   have h:(4:ℝ)≤n:=by exact_mod_cast hn
   linarith
 have E:Real.Gamma ((n:ℝ)-1)=((n:ℝ)-2)*Real.Gamma ((n:ℝ)-2):=by
   rw [show (n:ℝ)-1=(n:ℝ)-2+1 by ring,Real.Gamma_add_one H.ne']
 unfold bulkDensity spinDensity density rhoFactor
 rw [E,show (n:ℝ)-1-1=(n:ℝ)-2 by ring,show (n:ℝ)-1-2=(n:ℝ)-3 by ring]
 field_simp [pi_ne_zero,(Gamma_pos_of_pos H).ne',(rpow_pos_of_pos (by norm_num:0<(4:ℝ)) ((n:ℝ)-1)).ne',show (n:ℝ)-1≠0 by linarith,H.ne'] <;>ring
open AdS5CFT4.SUSY
/-- The actual positive-energy Lorentzian chiral spinor numerator. -/
def pauliRead(p:FourMomentum)(v:Fin 2→ℂ):ℝ:=(∑i:Fin 2,conj (v i)*(pauli p *ᵥv) i).re
theorem actual_pauli_squares(p:FourMomentum)(v:Fin 2→ℂ)(h:p.E+p.z≠0):
 pauliRead p v=(p.E+p.z)*(((v 0).re+(p.x*(v 1).re+p.y*(v 1).im)/(p.E+p.z))^2+((v 0).im+(p.x*(v 1).im-p.y*(v 1).re)/(p.E+p.z))^2)+(-p.square)/(p.E+p.z)*((v 1).re^2+(v 1).im^2):=by
 simp [pauliRead,pauli,FourMomentum.square,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
 field_simp [h] <;>ring
theorem physical_positive(p:FourMomentum)(v:Fin 2→ℂ)(hE:0<p.E)(hs:p.square<0)(d μ:ℝ)(hd:1<d)(hμ:0<μ):0≤spinDensity d μ*pauliRead p v:=by
 have C:0<p.E+p.z:=by
   by_contra! H
   have W:(p.E+p.z)*(p.E-p.z)≤0:=mul_nonpos_of_nonpos_of_nonneg H (by linarith)
   unfold FourMomentum.square at hs
   nlinarith [sq_nonneg p.x,sq_nonneg p.y]
 rw [actual_pauli_squares p v C.ne']
 unfold spinDensity
 exact mul_nonneg (div_nonneg (density_pos d μ hd hμ).le (by positivity [show 0<d by linarith])) (by positivity [C,show 0< -p.square by linarith])
#print axioms actual_weighted_integrability
#print axioms separated_spin_KL
#print axioms physical_density
#print axioms actual_pauli_squares
#print axioms physical_positive
end AdS5CFT4.Protected.SpinorKL

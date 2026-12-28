import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.D6R4Pair
open Real MeasureTheory Set Filter Function
open scoped Topology
abbrev mu:Measure ℝ:=volume.restrict (Ioi 0)
abbrev nu:Measure (ℝ×ℝ):=mu.prod mu
lemma posAE:∀ᵐu ∂mu,0<u:=ae_restrict_mem measurableSet_Ioi
lemma pairAE:∀ᵐp ∂nu,0<p.1 ∧ 0<p.2:=by
 apply (Measure.ae_prod_iff_ae_ae (by change MeasurableSet ((Ioi (0:ℝ)) ×ˢ (Ioi (0:ℝ))); exact measurableSet_Ioi.prod measurableSet_Ioi)).2
 filter_upwards [posAE] with u hu
 filter_upwards [posAE] with v hv
 exact ⟨hu,hv⟩
def lap(a u:ℝ):ℝ:=exp (-(a*u))
def mom(a u:ℝ):ℝ:=u*lap a u
lemma lap_mass{a:ℝ}(ha:0<a):(∫u,lap a u ∂mu)=1/a:=by
 simpa [lap,Real.Gamma_one] using (Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1) (r:=a) (by norm_num) ha)
lemma mom_mass{a:ℝ}(ha:0<a):(∫u,mom a u ∂mu)=1/a^2:=by
 have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=a) (by norm_num) ha
 have G:Gamma (2:ℝ)=1:=by rw [show (2:ℝ)=1+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one];norm_num
 simpa [mom,lap,G,div_pow,show (2:ℝ)-1=1 by norm_num] using H
lemma lap_i{a:ℝ}(ha:0<a):Integrable (lap a) mu:=Integrable.of_integral_ne_zero (by rw [lap_mass ha];positivity)
lemma mom_i{a:ℝ}(ha:0<a):Integrable (mom a) mu:=Integrable.of_integral_ne_zero (by rw [mom_mass ha];positivity)
def tail(s:ℝ):ℝ:=2/(1+s)^4
def primitive(s:ℝ):ℝ:=(-2/3:ℝ)*((1+s)^3)⁻¹
lemma tail_jet{s:ℝ}(hs:0≤s):HasDerivAt primitive (tail s) s:=by
 have N:(1+s:ℝ)≠0:=by positivity
 have D:=(((hasDerivAt_id s).const_add 1).pow 3).inv (pow_ne_zero 3 N)
 convert D.const_mul (-2/3:ℝ) using 1
 · funext t; simp only [primitive,Pi.inv_apply,Pi.pow_apply,id_eq]
 · unfold tail; norm_num [id_eq];field_simp [N] <;>ring
lemma primitive_top:Tendsto primitive atTop (𝓝 0):=by
 have H:Tendsto (fun s:ℝ=>(1+s)^3) atTop atTop:=(tendsto_pow_atTop (by decide:(3:ℕ)≠0)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
 unfold primitive;convert (tendsto_inv_atTop_zero.comp H).const_mul (-2/3:ℝ) using 1 <;> simp
lemma tail_mass:(∫s,tail s ∂mu)=2/3:=by
 have H:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ)) (fun s hs=>tail_jet hs) (fun s hs=>by unfold tail;positivity) primitive_top
 norm_num [primitive] at H
 exact H
lemma tail_i:Integrable tail mu:=Integrable.of_integral_ne_zero (by rw [tail_mass];norm_num)
def rat(p:ℝ×ℝ):ℝ:=2*p.1*p.2/(p.1+p.2)*exp (-p.1-p.2)
def aux(p:ℝ×ℝ)(s:ℝ):ℝ:=2*(mom (1+s) p.1*mom (1+s) p.2)
lemma aux_s{s:ℝ}(hs:0<s):Integrable (fun p=>aux p s) nu ∧ (∫p,aux p s ∂nu)=tail s:=by
 have H:0<1+s:=by positivity
 constructor
 · exact ((mom_i H).mul_prod (mom_i H)).const_mul 2
 · unfold aux tail;rw [integral_const_mul,integral_prod_mul,mom_mass H];field_simp [H.ne'] <;>ring
lemma aux_p{p:ℝ×ℝ}(hp:0<p.1 ∧ 0<p.2):(∫s,aux p s ∂mu)=rat p:=by
 have H:0<p.1+p.2:=by positivity [hp.1,hp.2]
 have E:aux p=fun s=>(2*p.1*p.2*exp (-p.1-p.2))*lap (p.1+p.2) s:=by
  funext s;unfold aux mom lap
  have T:exp (-(1+s)*p.1)*exp (-(1+s)*p.2)=exp (-p.1-p.2)*exp (-(p.1+p.2)*s):=by rw [←exp_add,←exp_add];congr 1;ring
  calc _=2*p.1*p.2*(exp (-(1+s)*p.1)*exp (-(1+s)*p.2)):=by ring
   _=_:=by rw [T];ring
 rw [E,integral_const_mul,lap_mass H];unfold rat;ring
lemma aux_i:Integrable (uncurry aux) (nu.prod mu):=by
 apply (integrable_prod_iff' (by unfold uncurry aux mom lap;fun_prop)).2
 constructor
 · filter_upwards [posAE] with s hs using (aux_s hs).1
 · apply tail_i.congr
   filter_upwards [posAE] with s hs
   rw [←(aux_s hs).2];apply integral_congr_ae
   filter_upwards [pairAE] with p hp
   change aux p s=‖aux p s‖
   exact (Real.norm_of_nonneg (by unfold aux mom lap;positivity [hp.1,hp.2])).symm
lemma rat_i:Integrable rat nu:=by
 apply aux_i.integral_prod_left.congr
 filter_upwards [pairAE] with p hp
 exact aux_p hp
/-- True measured neutral pair auxiliary Schwinger moment. -/
theorem rational_mass:(∫p,rat p ∂nu)=2/3:=by
 calc
  _=(∫p,∫s,aux p s ∂mu ∂nu):=by apply integral_congr_ae;filter_upwards [pairAE] with p hp using (aux_p hp).symm
  _=(∫s,∫p,aux p s ∂nu ∂mu):=integral_integral_swap aux_i
  _=∫s,tail s ∂mu:=by apply integral_congr_ae;filter_upwards [posAE] with s hs using (aux_s hs).2
  _=_:=tail_mass
#print axioms rat_i
#print axioms rational_mass
end AdS5CFT4.Protected.D6R4Pair

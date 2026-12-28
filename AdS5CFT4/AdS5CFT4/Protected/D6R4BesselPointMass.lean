import AdS5CFT4.Protected.D6R4PairSchwinger
import AdS5CFT4.Localization.IIBR4Heat
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.D6R4Pair
open MeasureTheory Set Real Function Filter
open scoped Topology
open AdS5CFT4.Localization.IIBR4Heat (K₁)
def hrow(z u:ℝ):ℝ:=exp (-u-z^2/(4*u))
lemma schwinger{z:ℝ}(hz:0<z):(∫u,hrow z u ∂mu)=z*K₁ z:=by
 let f:ℝ→ℝ:=fun v=>exp (-(z/2)*(v+1/v))
 have D:=integral_comp_mul_left_Ioi f 0 (b:=2/z) (by positivity)
 simp only [mul_zero,smul_eq_mul] at D
 have E:(∫u,hrow z u ∂mu)=∫u,f (2/z*u) ∂mu:=by
  apply integral_congr_ae;filter_upwards [posAE] with u hu
  unfold hrow f;congr 1;field_simp [hz.ne',hu.ne'] <;>ring
 rw [E,D,K₁];change (2/z)⁻¹*(∫v,f v ∂mu)=z*(1/2*(∫v,f v ∂mu))
 field_simp [hz.ne'] <;>ring
def zmom(a z:ℝ):ℝ:=z*lap a (z^2)
lemma zmom_mass{a:ℝ}(ha:0<a):(∫z,zmom a z ∂mu)=1/(2*a):=by
 have D:=integral_comp_rpow_Ioi (lap a) (p:=(2:ℝ)) (by norm_num)
 norm_num [smul_eq_mul,Real.rpow_two] at D
 change (∫ z,2*z*lap a (z^2) ∂mu)=(∫z,lap a z ∂mu) at D
 rw [show (fun z=>2*z*lap a (z^2))=fun z=>2*zmom a z by funext;unfold zmom;ring,integral_const_mul,lap_mass ha] at D
 field_simp [ha.ne'] at D ⊢;linarith
def rate(p:ℝ×ℝ):ℝ:=(1/p.1+1/p.2)/4
def bkernel(p:ℝ×ℝ)(z:ℝ):ℝ:=z*(hrow z p.1*hrow z p.2)
lemma bkernel_p{p:ℝ×ℝ}(hp:0<p.1 ∧ 0<p.2):(∫z,bkernel p z ∂mu)=rat p:=by
 rcases hp with ⟨hu,hv⟩
 have E:bkernel p=fun z=>exp (-p.1-p.2)*zmom (rate p) z:=by
  funext z;unfold bkernel hrow zmom lap rate
  rw [←exp_add]
  have HH:(-p.1-z^2/(4*p.1))+(-p.2-z^2/(4*p.2))= -p.1-p.2 + -((1/p.1+1/p.2)/4*(z^2)):=by field_simp [hu.ne',hv.ne'] <;>ring
  rw [HH,exp_add];ring
 have H:0<rate p:=by unfold rate;positivity
 rw [E,integral_const_mul,zmom_mass H];unfold rat rate
 field_simp [hu.ne',hv.ne',show p.1+p.2≠0 by positivity] <;>ring
lemma bkernel_i:Integrable (uncurry bkernel) (nu.prod mu):=by
 apply (integrable_prod_iff (by unfold uncurry bkernel hrow;fun_prop)).2
 constructor
 · filter_upwards [pairAE] with p hp
   apply Integrable.of_integral_ne_zero
   change (∫ z,bkernel p z ∂mu)≠0
   rw [bkernel_p hp];unfold rat;rcases hp with ⟨h1,h2⟩;positivity
 · apply rat_i.congr
   filter_upwards [pairAE] with p hp
   rw [←bkernel_p hp];apply integral_congr_ae
   filter_upwards [posAE] with z hz
   change bkernel p z=‖bkernel p z‖
   exact (Real.norm_of_nonneg (by unfold bkernel hrow;positivity)).symm
def kmom(z:ℝ):ℝ:=z^3*(K₁ z)^2
lemma bkernel_z{z:ℝ}(hz:0<z):(∫p,bkernel p z ∂nu)=kmom z:=by
 unfold bkernel kmom
 rw [integral_const_mul,integral_prod_mul,schwinger hz];ring
lemma kmom_i:Integrable kmom mu:=by
 apply bkernel_i.integral_prod_right.congr
 filter_upwards [posAE] with z hz using bkernel_z hz
theorem actual_K1_square:(∫z,kmom z ∂mu)=2/3:=by
 calc
  _=(∫z,∫p,bkernel p z ∂nu ∂mu):=by apply integral_congr_ae;filter_upwards [posAE] with z hz using (bkernel_z hz).symm
  _=(∫p,∫z,bkernel p z ∂mu ∂nu):=(integral_integral_swap bkernel_i).symm
  _=∫p,rat p ∂nu:=by apply integral_congr_ae;filter_upwards [pairAE] with p hp using bkernel_p hp
  _=_:=rational_mass
def charge(y:ℝ):ℝ:=8*π*sqrt y*K₁ (2*π*y)
def neutralSource(y:ℝ):ℝ:=2*(charge y)^2
/-- Literal both ordered n=1,-1 source pairs, using actual Fourier coefficient. -/
theorem unit_pair_moment:(∫y,y^2*neutralSource y ∂mu)=16/(3*π^2):=by
 have E:(∫y,y^2*neutralSource y ∂mu)=∫y,(16/π)*kmom (2*π*y) ∂mu:=by
  apply integral_congr_ae;filter_upwards [posAE] with y hy
  unfold neutralSource charge kmom
  rw [mul_pow,mul_pow,Real.sq_sqrt hy.le];field_simp [pi_ne_zero] <;>ring
 have D:=integral_comp_mul_left_Ioi kmom 0 (b:=2*π) (by positivity)
 simp only [mul_zero,smul_eq_mul] at D
 rw [E,integral_const_mul,D,actual_K1_square];field_simp [pi_ne_zero] <;>ring
theorem unit_pair_green_coefficient:(1/7:ℝ)*(∫y,y^2*neutralSource y ∂mu)=16/(21*π^2):=by rw [unit_pair_moment];ring
#print axioms actual_K1_square
#print axioms unit_pair_green_coefficient
end AdS5CFT4.Protected.D6R4Pair

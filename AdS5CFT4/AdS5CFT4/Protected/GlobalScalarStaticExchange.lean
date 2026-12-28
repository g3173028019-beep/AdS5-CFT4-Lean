import AdS5CFT4.Protected.GlobalCoulombMetric
noncomputable section
namespace AdS5CFT4.Protected.GlobalScalarStatic
open Real MeasureTheory Filter
open AdS5CFT4.Protected.GlobalCoulomb
open scoped Interval Topology
/-- ΔA=k+3; virtual standard scalar ΔB=2k+4. -/
def prof(k:ℕ)(x:ℝ):ℝ:=(1-x)^(k+2)
def massSq(L:ℝ)(k:ℕ):ℝ:=4*((k:ℝ)+2)*k/L^2
def bareFlux(L:ℝ)(k:ℕ)(x:ℝ):ℝ:= -2*L^3*((k:ℝ)+2)*x^2*(1-x)^k
def bareFluxD(L:ℝ)(k:ℕ)(x:ℝ):ℝ:= -2*L^3*((k:ℝ)+2)*(2*x*(1-x)^k-(k:ℝ)*x^2*(1-x)^(k-1))
lemma prof_jet(k:ℕ)(x:ℝ):HasDerivAt (prof k) (-((k:ℝ)+2)*(1-x)^(k+1)) x:=by
 have D:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
 convert D.pow (k+2) using 1
 · funext t; rfl
 · simp only [Nat.cast_add,Nat.cast_ofNat,show k+2-1=k+1 by omega];ring
lemma flux_jet(L:ℝ)(k:ℕ)(x:ℝ):HasDerivAt (bareFlux L k) (bareFluxD L k x) x:=by
 have D:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
 convert (((hasDerivAt_id x).pow 2).mul (D.pow k)).const_mul (-2*L^3*((k:ℝ)+2)) using 1
 · funext t;unfold bareFlux;simp only [Pi.mul_apply,Pi.pow_apply,id_eq] <;>ring
 · simp [bareFluxD,Pi.pow_apply] <;> ring <;> simp
lemma real_flux_weight{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1):dens L x*inv L x 1 1=2*L^3*x^2/(1-x):=by
 simp [dens,inv,diagonal]
 field_simp [hL.ne',hx.ne',show 1-x≠0 by linarith] <;>ring
lemma bare_flux_read{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(k:ℕ):dens L x*inv L x 1 1*deriv (prof k) x=bareFlux L k x:=by
 rw [real_flux_weight hL hx h1,(prof_jet k x).deriv]
 unfold bareFlux
 rw [pow_succ (1-x) k]
 field_simp [show 1-x≠0 by linarith] <;>ring
lemma bare_equation_read{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(k:ℕ):bareFluxD L k x/dens L x-massSq L k*prof k x= -4*((k:ℝ)+2)^2/L^2*(1-x)^(k+3):=by
 unfold bareFluxD dens massSq prof
 cases k with
 | zero=>norm_num;field_simp [hL.ne',hx.ne',show 1-x≠0 by linarith] <;>ring
 | succ k=>
   simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ (1-x),pow_zero,one_mul]
   field_simp [hL.ne',hx.ne',show 1-x≠0 by linarith] <;>ring
def gain(L g:ℝ)(k:ℕ):ℝ:= -g*L^2*groundNorm L (k+1)/(4*((k:ℝ)+2)^2)
def response(L g:ℝ)(k:ℕ)(x:ℝ):ℝ:=gain L g k*prof k x
lemma real_response_flux{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(g:ℝ)(k:ℕ):dens L x*inv L x 1 1*deriv (response L g k) x=gain L g k*bareFlux L k x:=by
 have D:deriv (response L g k) x=gain L g k*deriv (prof k) x:=by
   rw [(prof_jet k x).deriv]
   exact ((prof_jet k x).const_mul (gain L g k)).deriv
 rw [D,show dens L x*inv L x 1 1*(gain L g k*deriv (prof k) x)=gain L g k*(dens L x*inv L x 1 1*deriv (prof k) x) by ring,bare_flux_read hL hx h1]
/-- Actual original static 5d KG equation, with source the true canonical
one-particle ground profile. -/
theorem original_scalar_response{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(g:ℝ)(k:ℕ):
 deriv (fun y=>dens L y*inv L y 1 1*deriv (response L g k) y) x/dens L x-massSq L k*response L g k x=g*(ground L (k+1) x)^2:=by
 have E:(fun y=>dens L y*inv L y 1 1*deriv (response L g k) y)=ᶠ[𝓝 x](fun y=>gain L g k*bareFlux L k y):=by
   filter_upwards [Ioo_mem_nhds hx h1] with y hy
   exact real_response_flux hL hy.1 hy.2 g k
 rw [E.deriv_eq,((flux_jet L k x).const_mul (gain L g k)).deriv]
 calc _=gain L g k*(bareFluxD L k x/dens L x-massSq L k*prof k x):=by unfold response;ring
      _=_:=by
        rw [bare_equation_read hL hx h1,ground_sq hL h1]
        unfold gain
        simp only [show k+1+2=k+3 by omega]
        field_simp [hL.ne',show (k:ℝ)+2≠0 by positivity] <;>ring
lemma beta_from_unit(j:ℕ):(∫x in (0:ℝ)..1,x*(1-x)^j)=1/(((j:ℝ)+1)*(j+2)):=by
 have H:=unit_charge j
 unfold rho at H
 have H':(∫x in (0:ℝ)..1,((j:ℝ)+1)*(j+2)*(x*(1-x)^j))=1:=by
   calc
    _ = (∫t in (0:ℝ)..1,((j:ℝ)+1)*(j+2)*t*(1-t)^j) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one;intro x _;ring
    _ = 1 := H
 rw [intervalIntegral.integral_const_mul] at H'
 apply (eq_div_iff (by positivity:((j:ℝ)+1)*(j+2)≠0)).2
 linear_combination H'
def density(L g h:ℝ)(k m:ℕ)(x:ℝ):ℝ:=angularArea*dens L x*h*(ground L (m+1) x)^2*response L g k x
lemma true_density{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(g h:ℝ)(k m:ℕ):
 density L g h k m x= -g*h*L*((m:ℝ)+2)/(8*angularArea*((k:ℝ)+2))*(x*(1-x)^(k+m+2)):=by
 unfold density response gain prof dens
 rw [ground_sq hL h1]
 unfold groundNorm
 have E:(1-x)^(m+1+2)*(1-x)^(k+2)=(1-x)^(k+m+2)*(1-x)^3:=by rw [←pow_add,←pow_add];congr 1;omega
 push_cast
 field_simp [hL.ne',show angularArea≠0 by unfold angularArea; positivity,show (k:ℝ)+2≠0 by positivity,show 1-x≠0 by linarith]
 (try rw [E]);ring
/-- Selected static density exchange between two canonical one-quantum
sources. The cubic coupling of the second species is independent input. -/
theorem actual_direct_energy{L:ℝ}(hL:0<L)(g h:ℝ)(k m:ℕ):
 (∫x in (0:ℝ)..1,density L g h k m x)= -g*h*L*((m:ℝ)+2)/(8*angularArea*((k:ℝ)+2)*((k:ℝ)+m+3)*(k+m+4)):=by
 have H:(∫x in (0:ℝ)..1,density L g h k m x)= -g*h*L*((m:ℝ)+2)/(8*angularArea*((k:ℝ)+2))*(∫x in (0:ℝ)..1,x*(1-x)^(k+m+2)):=by
   rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
   intro x hx;exact true_density hL hx.1 hx.2 g h k m
 rw [H,beta_from_unit]
 push_cast
 field_simp [show angularArea≠0 by unfold angularArea; positivity,show (k:ℝ)+2≠0 by positivity,show (k:ℝ)+m+2+1≠0 by positivity,show (k:ℝ)+m+2+2≠0 by positivity,show (k:ℝ)+m+3≠0 by positivity,show (k:ℝ)+m+4≠0 by positivity] <;>ring
/-- The source normalization hC is the historical genuine independently
measured Witten three-point coefficient (GlobalScalarCubicExchangeContact).
Not inferred from this energy. -/
theorem same_field_OPE_square{L g C:ℝ}(hL:0<L)(k:ℕ)
 (hC:g^2*L=32*π^2*(2*(k:ℝ)+3)*((k:ℝ)+2)^2*C^2):
 (∫x in (0:ℝ)..1,density L g g k k x)= -((k:ℝ)+2)*C^2:=by
 rw [actual_direct_energy hL,show -g*g*L= -(g^2*L) by ring,hC]
 unfold angularArea
 field_simp [pi_ne_zero,show (k:ℝ)+2≠0 by positivity,show (k:ℝ)+k+3≠0 by positivity,show (k:ℝ)+k+4≠0 by positivity] <;>ring
#print axioms original_scalar_response
#print axioms actual_direct_energy
#print axioms same_field_OPE_square
end AdS5CFT4.Protected.GlobalScalarStatic

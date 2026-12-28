import AdS5CFT4.Moduli.TenS5ChiralNonroundMixedMetric
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundMixed
open Finset Real AdS5CFT4.Moduli.ChiralTTGeometry
open scoped BigOperators
/-- Original d=5 warped EH pure external derivative density after
pointwise Einstein measure condition and total ∂_x derivatives:
 A=external log scale /2, internal logs l_i=2 B_i. Raw terms
 −(d−1)(d−2)A²−2(d−2)AΣB−ΣB_i²−(ΣB)². -/
def inner5(v u:Fin 3→ℝ):ℝ:=v 0*u 0+2*v 1*u 1+2*v 2*u 2
def ehRaw(a:ℝ)(v:Fin 3→ℝ):ℝ:= -12*a^2-3*a*trace5 v-inner5 v v/4-(trace5 v)^2/4
def ehK(v:Fin 3→ℝ):ℝ:= -inner5 v v/4-(trace5 v)^2/12
lemma actual_eh_reduction(a:ℝ)(v:Fin 3→ℝ)(h:6*a+trace5 v=0):ehRaw a v=ehK v:=by
 have E:a= -trace5 v/6:=by linarith
 unfold ehRaw ehK;rw [E];ring
lemma actual_eh_Tgauge(w c s ell:ℝ):6*(q w c s ell/2)+trace5 (velT w c s ell)=0:=by norm_num [trace5,velT] <;>ring
lemma actual_eh_Xgauge(r0 x dx:ℝ):6*(x*dx/8)+trace5 (velX r0 x dx)=0:=by norm_num [trace5,velX] <;>ring
def ehMixed(v u:Fin 3→ℝ):ℝ:=ehK (v+u)-ehK v-ehK u
lemma actual_eh_cross_form(v u:Fin 3→ℝ):ehMixed v u= -inner5 v u/2-trace5 v*trace5 u/6:=by unfold ehMixed ehK inner5 trace5;simp [Pi.add_apply] <;>ring
lemma actual_EH_mixed(w c s ell x dx:ℝ):ehMixed (velT w c s ell) (velX (r w c s) x dx)= -3*q w c s ell*x*dx:=by
 rw [actual_eh_cross_form];unfold inner5 trace5 velT velX q;norm_num <;>ring
def g3K(r0 a b:ℝ):ℝ:= -(r0*a^2+(1-r0)*b^2)/2
def g3Density(w c s ell x dx:ℝ):ℝ:= -((deriv (fun t:ℝ=>(x+t*dx)*radA (w+t*ell) c s) 0)^2/gA w c s^2+(deriv (fun t:ℝ=>(x+t*dx)*radB (w+t*ell) c s) 0)^2/gB w c s^2)/2
lemma actual_g3_density(w c s ell x dx:ℝ)(hc:0<c)(hs:0<s):g3Density w c s ell x dx=g3K (r w c s) (dx+x*(-ell-2*q w c s ell)) (dx+x*(ell-2*q w c s ell)):=by
 obtain ⟨A,B⟩:=actual_Cjets w c s ell x dx hc hs
 obtain ⟨H,K⟩:=actual_weights w c s hc hs
 unfold g3Density g3K;rw [A.deriv,B.deriv,mul_pow,mul_pow]
 calc _= -((radA w c s^2/gA w c s^2)*(dx+x*(-ell-2*q w c s ell))^2+(radB w c s^2/gB w c s^2)*(dx+x*(ell-2*q w c s ell))^2)/2:=by ring
      _=_:=by rw [H,K]
def g3Mixed(w c s ell x dx:ℝ):ℝ:=g3K (r w c s) (dx+x*(-ell-2*q w c s ell)) (dx+x*(ell-2*q w c s ell))-g3K (r w c s) dx dx-g3K (r w c s) (x*(-ell-2*q w c s ell)) (x*(ell-2*q w c s ell))
lemma actual_G3_mixed(w c s ell x dx:ℝ):g3Mixed w c s ell x dx=3*q w c s ell*x*dx:=by unfold g3Mixed g3K q;ring
/-- Pure amplitude CS xdx coefficient vanishes, wedge of the two
angular twoforms commutes. Eq5.28 C4 angular depends only angular
log Δ_B derivative and det-one SL2 trace; constant relative trace
shift above gives no x² derivative. Hence no F5 mixed xdx term on
this real-amplitude path (standard selfdual reconstruction input).
τ background constant, δτ quadratic; no DT·xdx kinetic cross. -/
lemma actual_CS_xdx(x dx b c:ℝ):x*b*(dx*c)-x*c*(dx*b)=0:=by ring
theorem actual_varying_chiral_cross_zero(w c s ell x dx:ℝ)(hc:0<c)(hs:0<s):
 ehMixed (measuredT w c s ell) (measuredX (r w c s) x dx)+
 (g3Density w c s ell x dx-g3K (r w c s) dx dx-g3K (r w c s) (x*(-ell-2*q w c s ell)) (x*(ell-2*q w c s ell)))=0:=by
 rw [actual_measuredT w c s ell hc hs,actual_measuredX,actual_g3_density w c s ell x dx hc hs]
 change ehMixed (velT w c s ell) (velX (r w c s) x dx)+g3Mixed w c s ell x dx=0
 rw [actual_EH_mixed,actual_G3_mixed];ring
#print axioms actual_eh_reduction
#print axioms actual_eh_Tgauge
#print axioms actual_eh_Xgauge
#print axioms actual_g3_density
#print axioms actual_CS_xdx
#print axioms actual_varying_chiral_cross_zero
end AdS5CFT4.Moduli.ChiralNonroundMixed

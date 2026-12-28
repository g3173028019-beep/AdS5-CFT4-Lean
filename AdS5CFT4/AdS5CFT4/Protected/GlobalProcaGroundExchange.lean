import AdS5CFT4.Protected.GlobalCoulombGauss
noncomputable section
namespace AdS5CFT4.Protected.GlobalProcaGround
open Real MeasureTheory Filter
open AdS5CFT4.Protected.GlobalCoulomb
open scoped Interval Topology
def massWeight(L c:ℝ)(n:ℕ)(x:ℝ):ℝ:=angularArea*(-(dens L x*inv L x 0 0))*(4*(n:ℝ)*(n+1)/L^2)/c
def potential(L c Q:ℝ)(n:ℕ)(x:ℝ):ℝ:=c*Q/(2*angularArea*L)*(1-x)^(n+1)
def electric(L c Q:ℝ)(n:ℕ)(x:ℝ):ℝ:=c*Q/(2*angularArea*L)*((n:ℝ)+1)*(1-x)^n
lemma mass_read{L c x:ℝ}(hL:0<L)(hc:0<c)(hx:0<x)(h1:x<1)(n:ℕ):massWeight L c n x=2*angularArea*L*(n:ℝ)*(n+1)*x/(c*(1-x)^2):=by
 unfold massWeight;rw [(inverse_weights hL hx h1).1]
 field_simp [hL.ne',hc.ne',show 1-x≠0 by linarith] <;>ring
lemma actual_potential_jet(L c Q:ℝ)(n:ℕ)(x:ℝ):HasDerivAt (potential L c Q n) (-(electric L c Q n x)) x:=by
 have D:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
 convert ((D.pow (n+1)).const_mul (c*Q/(2*angularArea*L))) using 1
 · funext t;rfl
 · simp only [electric,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_neg,mul_one];ring
lemma displacement_read{L c x:ℝ}(hL:0<L)(hc:0<c)(hx:0<x)(h1:x<1)(Q:ℝ)(n:ℕ):maxwellWeight L c x*electric L c Q n x=Q*((n:ℝ)+1)*x^2*(1-x)^n:=by
 rw [actual_weight hL hx h1];unfold electric
 field_simp [hL.ne',hc.ne',area_pos.ne'] <;>ring
lemma flux_jet(Q:ℝ)(n:ℕ)(x:ℝ):HasDerivAt (fun t=>Q*((n:ℝ)+1)*t^2*(1-t)^n) (Q*((n:ℝ)+1)*(2*x*(1-x)^n-(n:ℝ)*x^2*(1-x)^(n-1))) x:=by
 have D:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
 convert (((hasDerivAt_id x).pow 2).mul (D.pow n)).const_mul (Q*((n:ℝ)+1)) using 1
 · funext t;simp only [Pi.mul_apply,Pi.pow_apply,id_eq] <;> ring
 · simp only [Pi.pow_apply,Nat.cast_ofNat,pow_one,id_eq,mul_neg,mul_one];ring
theorem actual_proca_constraint{L c x:ℝ}(hL:0<L)(hc:0<c)(hx:0<x)(h1:x<1)(Q:ℝ)(n:ℕ):
 deriv (fun y=>maxwellWeight L c y*electric L c Q n y) x+massWeight L c n x*potential L c Q n x=Q*source L n x:=by
 have E:(fun y=>maxwellWeight L c y*electric L c Q n y)=ᶠ[𝓝 x](fun y=>Q*((n:ℝ)+1)*y^2*(1-y)^n):=by
   filter_upwards [Ioo_mem_nhds hx h1] with y hy
   exact displacement_read hL hc hy.1 hy.2 Q n
 rw [E.deriv_eq,(flux_jet Q n x).deriv,mass_read hL hc hx h1,actual_KG_charge hL hx h1]
 unfold potential rho
 cases n with
 | zero=>norm_num <;>ring
 | succ n=>simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ (1-x)]
           field_simp [hL.ne',hc.ne',area_pos.ne',show 1-x≠0 by linarith] <;>ring
def crossDensity(L c Q R:ℝ)(n:ℕ)(x:ℝ):ℝ:=maxwellWeight L c x*electric L c Q n x*electric L c R n x+massWeight L c n x*potential L c Q n x*potential L c R n x
lemma cross_read{L c x:ℝ}(hL:0<L)(hc:0<c)(hx:0<x)(h1:x<1)(Q R:ℝ)(n:ℕ):
 crossDensity L c Q R n x=(c*Q*R/(2*angularArea*L))*(((n:ℝ)+1)*(2*n+1)*(x*(1-x)^(2*n))-((n:ℝ)+1)^2*(x*(1-x)^(2*n+1))):=by
 unfold crossDensity electric potential
 rw [actual_weight hL hx h1,mass_read hL hc hx h1]
 rw [show 2*n=n+n by omega,pow_succ (1-x) (n+n),pow_add (1-x) n n]
 simp only [pow_succ (1-x) n]
 field_simp [hL.ne',hc.ne',area_pos.ne',show 1-x≠0 by linarith] <;>ring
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
theorem actual_cross_energy{L c:ℝ}(hL:0<L)(hc:0<c)(Q R:ℝ)(n:ℕ):
 (∫x in (0:ℝ)..1,crossDensity L c Q R n x)=c*Q*R/(2*angularArea*L)*((n:ℝ)+2)/(2*(2*(n:ℝ)+3)):=by
 have F:(∫x in (0:ℝ)..1,crossDensity L c Q R n x)=c*Q*R/(2*angularArea*L)*(∫x in (0:ℝ)..1,((n:ℝ)+1)*(2*n+1)*(x*(1-x)^(2*n))-((n:ℝ)+1)^2*(x*(1-x)^(2*n+1))) :=by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx;exact cross_read hL hc hx.1 hx.2 Q R n
 rw [F,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,beta_from_unit,beta_from_unit]
 push_cast
 field_simp [hL.ne',area_pos.ne',show 2*(n:ℝ)+1≠0 by positivity,show 2*(n:ℝ)+2≠0 by positivity,show 2*(n:ℝ)+3≠0 by positivity] <;>ring
theorem physical_335{L:ℝ}(hL:0<L){N:ℕ}(hN:0<N)(Q R sign:ℝ)(h:Q*R=sign*48*π^2/(N:ℝ)^2):
 (∫x in (0:ℝ)..1,crossDensity L L Q R 1 x)=sign*18/(5*(N:ℝ)^2):=by
 rw [actual_cross_energy hL hL,show L*Q*R=L*(Q*R) by ring,h]
 unfold angularArea
 have H:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 field_simp [hL.ne',pi_ne_zero,H] <;>ring
#print axioms actual_proca_constraint
#print axioms actual_cross_energy
#print axioms physical_335
end AdS5CFT4.Protected.GlobalProcaGround

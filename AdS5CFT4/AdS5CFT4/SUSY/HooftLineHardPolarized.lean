import AdS5CFT4.SUSY.HooftLineHardAngular
import AdS5CFT4.SUSY.HooftLineHardColor
/-! Explicit lowest p=1 monopole mode f=√(1−u) and vector
seeds n f and covariant tangent gradient of f. The helicity
basis is merely a literal two-component linear readout of
the existing Cartesian frame; no Wigner coefficients assumed. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.HooftLine
open AdS4CFT3.GlobalSpectrum (prefactor)
def lowest(u:ℝ):ℝ:=sqrt (1-u)
def radVector(u φ:ℝ)(i:Fin 3):ℂ:=(n u φ i:ℂ)*lowest u
def gradVector(u φ:ℝ)(i:Fin 3):ℂ:=
 ((w u*nu u φ i*deriv lowest u:ℝ):ℂ)+
 ((np u φ i/(4*w u):ℝ):ℂ)*covφ (north 1 u) (fun _=> (lowest u:ℂ)) φ
def helicity(v:Fin 3→ℂ):Fin 3→ℂ:=
 ![v 0+Complex.I*v 1,v 0-Complex.I*v 1,v 2]
lemma phase_plus(φ:ℝ):phase 1 φ=(cos φ:ℂ)+Complex.I*(sin φ:ℂ):=by
 rw [phase_read]
 simp only [Int.cast_one,mul_one]
 rw [mul_comm,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
 ring
lemma phase_minus(φ:ℝ):phase (-1) φ=(cos φ:ℂ)-Complex.I*(sin φ:ℂ):=by
 rw [phase_read]
 push_cast
 rw [show Complex.I*(-1)*(φ:ℂ)=(-(φ:ℂ))*Complex.I by ring,Complex.exp_mul_I]
 simp only [Complex.cos_neg,Complex.sin_neg]
 ring
lemma phase_zero(φ:ℝ):phase 0 φ=1:=by simp [phase_read]
lemma lowest_deriv {u:ℝ}(hu:u<1):HasDerivAt lowest (-1/(2*lowest u)) u:=by
 unfold lowest
 have D:HasDerivAt (fun x:ℝ=>1-x) (-1) u:=by
  convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;>norm_num <;>rfl
 convert D.sqrt (sub_pos.mpr hu).ne' using 1
lemma lowest_envelope(u:ℝ):envelope 1 0 u=lowest u:=by
 simp [envelope,a,b,prefactor,lowest,Real.sqrt_eq_rpow]
lemma top_envelope(u:ℝ):envelope 1 1 u=sqrt u:=by
 simp [envelope,a,b,prefactor,Real.sqrt_eq_rpow]
lemma minus_envelope(u:ℝ):envelope 1 (-1) u=sqrt u*(1-u):=by
 simp [envelope,a,b,prefactor,Real.sqrt_eq_rpow]
theorem actual_radial_helicity {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ):
 helicity (radVector u φ)=
 ![fullLin 1 1 2 (-2) u φ,fullLin 1 (-1) 2 0 u φ,fullLin 1 0 1 (-2) u φ]:=by
 have S:(sqrt (1-u))^2=1-u:=sq_sqrt (sub_pos.mpr k).le
 have R:sqrt (w u)=sqrt u*sqrt (1-u):=by rw [w,Real.sqrt_mul h.le]
 funext i;fin_cases i <;>simp [helicity,radVector,n,ρ,fullLin,linEnv,lowest,lowest_envelope,top_envelope,minus_envelope,phase_plus,phase_minus,phase_zero,R]
 all_goals push_cast
 all_goals ring_nf
 all_goals have S':(sqrt (1-u):ℂ)^2=1-u:=by exact_mod_cast S
 all_goals try rw [S']
 all_goals ring
def gradExplicit(u φ:ℝ):Fin 3→ℂ:=
 ![(sqrt u:ℂ)*((2*(u:ℂ)-1)*(cos φ:ℂ)+Complex.I*(sin φ:ℂ))/2,
   (sqrt u:ℂ)*((2*(u:ℂ)-1)*(sin φ:ℂ)-Complex.I*(cos φ:ℂ))/2,
   (u*lowest u:ℝ)]
theorem actual_grad_explicit {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ):
 gradVector u φ=gradExplicit u φ:=by
 have W:(w u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (wpos h k).ne'
 have X:(sqrt u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sqrt_pos.2 h).ne'
 have Y:(lowest u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sqrt_pos.2 (sub_pos.mpr k)).ne'
 have R:sqrt (w u)=sqrt u*lowest u:=by rw [w,Real.sqrt_mul h.le];rfl
 have S:(sqrt u:ℂ)^2=u:=by exact_mod_cast sq_sqrt h.le
 have T:(lowest u:ℂ)^2=1-u:=by exact_mod_cast sq_sqrt (sub_pos.mpr k).le
 funext i;fin_cases i <;>simp [gradVector,gradExplicit,(lowest_deriv k).deriv,covφ,north,nu,np,ρ,ρd,R]
 all_goals push_cast
 all_goals unfold w at *
 all_goals ring_nf
 all_goals field_simp [X,Y,show (u:ℂ)≠0 from Complex.ofReal_ne_zero.mpr h.ne',show 1-(u:ℂ)≠0 from by exact_mod_cast (sub_pos.mpr k).ne']
 all_goals push_cast
 all_goals ring_nf
 all_goals try rw [show (lowest u:ℂ)^4=((lowest u:ℂ)^2)^2 by ring]
 all_goals rw [T]
 all_goals try rw [S]
 all_goals ring
theorem actual_grad_helicity {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ):
 helicity (gradVector u φ)=
 ![fullLin 1 1 0 1 u φ,fullLin 1 (-1) (-1) 0 u φ,fullLin 1 0 0 1 u φ]:=by
 rw [actual_grad_explicit h k]
 funext i;fin_cases i <;>simp [helicity,gradExplicit,fullLin,linEnv,lowest_envelope,top_envelope,minus_envelope,phase_plus,phase_minus,phase_zero]
 all_goals push_cast
 all_goals ring_nf
 all_goals try rw [Complex.I_sq]
 all_goals ring
#print axioms actual_radial_helicity
#print axioms actual_grad_explicit
#print axioms actual_grad_helicity
end AdS5CFT4.SUSY.HooftLine

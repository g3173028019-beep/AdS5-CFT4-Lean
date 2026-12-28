import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Complex.Log
noncomputable section
namespace AdS5CFT4.Moduli.CoulombSommerfeld
open Real Complex
open scoped Topology ComplexConjugate
def eta(μ κ p:ℝ):ℝ:=μ*κ/p
def C0(e:ℝ):ℝ:=Real.exp (Real.pi*e/2)*‖Complex.Gamma (1-Complex.I*(e:ℂ))‖
def enhancement(e:ℝ):ℝ:=(C0 e)^2
/-- Actual complex Euler reflection and Gamma recurrence. -/
theorem gamma_norm {e:ℝ}(ep:0<e):
 Complex.normSq (Complex.Gamma (1-Complex.I*(e:ℂ)))=Real.pi*e/Real.sinh (Real.pi*e):=by
 let z:ℂ:=Complex.I*(e:ℂ)
 have zn:z≠0:=mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ep.ne')
 have J:conj (1-z)=1+z:=by unfold z;simp [map_sub,map_mul,Complex.conj_I] <;>ring
 have S:Complex.sin ((Real.pi:ℂ)*z)=((Real.sinh (Real.pi*e):ℝ):ℂ)*Complex.I:=by
   rw [show (Real.pi:ℂ)*z=((Real.pi*e:ℝ):ℂ)*Complex.I by unfold z;push_cast;ring,
       Complex.sin_mul_I,←Complex.ofReal_sinh]
 have B:0<Real.sinh (Real.pi*e):=Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ep)
 have E:(Complex.Gamma (1-z))*conj (Complex.Gamma (1-z))=((Real.pi*e/Real.sinh (Real.pi*e):ℝ):ℂ):=by
   rw [←Complex.Gamma_conj,J,add_comm (1:ℂ) z,Complex.Gamma_add_one _ zn]
   calc
    _=z*(Complex.Gamma z*Complex.Gamma (1-z)):=by ring
    _=z*((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*z)):=by rw [Complex.Gamma_mul_Gamma_one_sub]
    _=_:=by rw [S];unfold z;push_cast;field_simp [Complex.I_ne_zero,show ((Real.sinh (Real.pi*e):ℝ):ℂ)≠0 by exact_mod_cast B.ne'] <;>ring
 rw [mul_comm (Complex.Gamma (1-z)),←Complex.normSq_eq_conj_mul_self] at E
 have R:=congrArg Complex.re E
 simp only [Complex.ofReal_re] at R
 exact R
theorem exact_Sommerfeld {e:ℝ}(ep:0<e):enhancement e=2*Real.pi*e/(1-Real.exp (-2*Real.pi*e)):=by
 unfold enhancement C0
 rw [mul_pow,←Complex.normSq_eq_norm_sq,gamma_norm ep]
 have A:(Real.exp (Real.pi*e/2))^2=Real.exp (Real.pi*e):=by rw [pow_two,←Real.exp_add];congr 1;ring
 rw [A]
 let x:=Real.pi*e
 have xp:0<x:=mul_pos Real.pi_pos ep
 have P:0<Real.exp x:=Real.exp_pos _
 have Sd:Real.sinh x≠0:=(Real.sinh_pos_iff.mpr xp).ne'
 have D:1-Real.exp (-2*x)≠0:=(sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
 have H:Real.exp (-2*x)=(Real.exp x)⁻¹^2:=by
   rw [show -2*x=(-x)+(-x) by ring,Real.exp_add,Real.exp_neg,pow_two]
 rw [show -2*Real.pi*e= -2*x by unfold x;ring,show 2*Real.pi*e=2*x by unfold x;ring]
 change Real.exp x*(x/Real.sinh x)=2*x/(1-Real.exp (-2*x))
 rw [Real.sinh_eq,H,Real.exp_neg]
 have K:Real.exp x-(Real.exp x)⁻¹≠0:=by
   intro h
   apply Sd
   rw [Real.sinh_eq,Real.exp_neg,h,zero_div]
 have Q:1-(Real.exp x)⁻¹^2≠0:=by rw [←H];exact D
 field_simp [P.ne',K,Q] <;>ring
/-- Actual Kummer holomorphic source M(1+iη,2,z), jets and equation
DLMF 13.2.1; value at origin and unit scattering convention explicit. -/
structure Kummer(a:ℂ) where
 F:ℂ→ℂ
 D:ℂ→ℂ
 DD:ℂ→ℂ
 first:∀z,HasDerivAt F (D z) z
 second:∀z,HasDerivAt D (DD z) z
 ode:∀z,z*DD z+(2-z)*D z=a*F z
 atZero:F 0=1
def k(p:ℝ):ℂ:=Complex.I*(p:ℂ)
def par(μ κ p:ℝ):ℂ:=1+Complex.I*(eta μ κ p:ℂ)
def z(p r:ℝ):ℂ:=2*k p*(r:ℂ)
def phase(p r:ℝ):ℂ:=Complex.exp (-k p*(r:ℂ))
def h {μ κ p:ℝ}(F:Kummer (par μ κ p))(r:ℝ):ℂ:=phase p r*F.F (z p r)
def hD {μ κ p:ℝ}(F:Kummer (par μ κ p))(r:ℝ):ℂ:=phase p r*k p*(-F.F (z p r)+2*F.D (z p r))
def hDD {μ κ p:ℝ}(F:Kummer (par μ κ p))(r:ℝ):ℂ:=phase p r*(k p)^2*(F.F (z p r)-4*F.D (z p r)+4*F.DD (z p r))
lemma phase_jet(p r:ℝ):HasDerivAt (phase p) (-k p*phase p r) r:=by
 have E:=((Complex.ofRealCLM.hasDerivAt (x:=r)).const_mul (-k p)).cexp
 change HasDerivAt (fun t:ℝ=>Complex.exp (-k p*(t:ℂ))) (-k p*Complex.exp (-k p*(r:ℂ))) r
 simpa [mul_comm] using E
lemma source_jet {a:ℂ}(F:Kummer a)(p r:ℝ):HasDerivAt (fun s:ℝ=>F.F (z p s)) (F.D (z p r)*(2*k p)) r:=by
 have J:HasDerivAt (fun w:ℂ=>(2*k p)*w) (2*k p) (r:ℂ):=by simpa using ((hasDerivAt_id' (r:ℂ)).const_mul (2*k p))
 exact ((F.first (z p r)).comp (r:ℂ) J).comp_ofReal
lemma source_second {a:ℂ}(F:Kummer a)(p r:ℝ):HasDerivAt (fun s:ℝ=>F.D (z p s)) (F.DD (z p r)*(2*k p)) r:=by
 have J:HasDerivAt (fun w:ℂ=>(2*k p)*w) (2*k p) (r:ℂ):=by simpa using ((hasDerivAt_id' (r:ℂ)).const_mul (2*k p))
 exact ((F.second (z p r)).comp (r:ℂ) J).comp_ofReal
lemma h_jet {μ κ p:ℝ}(F:Kummer (par μ κ p))(r:ℝ):HasDerivAt (h F) (hD F r) r:=by
 unfold h hD
 apply ((phase_jet p r).mul (source_jet F p r)).congr_deriv
 ring
lemma h_second {μ κ p:ℝ}(F:Kummer (par μ κ p))(r:ℝ):HasDerivAt (hD F) (hDD F r) r:=by
 unfold hD hDD
 apply (((phase_jet p r).mul_const (k p)).mul ((source_jet F p r).neg.add ((source_second F p r).const_mul 2))).congr_deriv
 simp only [Pi.add_apply,Pi.neg_apply]
 ring
def u {μ κ p:ℝ}(F:Kummer (par μ κ p))(r:ℝ):ℂ:=(C0 (eta μ κ p):ℂ)*(r:ℂ)*h F r
def uD {μ κ p:ℝ}(F:Kummer (par μ κ p))(r:ℝ):ℂ:=(C0 (eta μ κ p):ℂ)*(h F r+(r:ℂ)*hD F r)
def uDD {μ κ p:ℝ}(F:Kummer (par μ κ p))(r:ℝ):ℂ:=(C0 (eta μ κ p):ℂ)*(2*hD F r+(r:ℂ)*hDD F r)
theorem actual_radial_jet {μ κ p:ℝ}(F:Kummer (par μ κ p))(r:ℝ):HasDerivAt (u F) (uD F r) r:=by
 unfold u uD
 apply (((Complex.ofRealCLM.hasDerivAt (x:=r)).const_mul (C0 (eta μ κ p):ℂ)).mul (h_jet F r)).congr_deriv
 simp <;>ring
theorem actual_radial_second {μ κ p:ℝ}(F:Kummer (par μ κ p))(r:ℝ):HasDerivAt (uD F) (uDD F r) r:=by
 unfold uD uDD
 apply (((h_jet F r).add ((Complex.ofRealCLM.hasDerivAt (x:=r)).mul (h_second F r))).const_mul (C0 (eta μ κ p):ℂ)).congr_deriv
 simp <;>ring <;>tauto
private lemma radial_algebra(k p2 c a r U D DD:ℂ)(K:k^2= -p2)(A:k*a=k-c)(R:r≠0)
 (O:2*k*r*DD+(2-2*k*r)*D=a*U):
 2*k*(-U+2*D)+r*k^2*(U-4*D+4*DD)+(p2+2*c/r)*r*U=0:=by
 have Q:(p2+2*c/r)*r=p2*r+2*c:=by field_simp [R] <;>ring
 rw [Q]
 calc
  _=2*k*(2*k*r*DD+(2-2*k*r)*D-a*U):=by
    linear_combination (r*U)*K+(2*U)*A
  _=0:=by rw [O,sub_self,mul_zero]
theorem actual_Coulomb_wave {μ κ p r:ℝ}(pp:0<p)(rp:0<r)(F:Kummer (par μ κ p)):
 uDD F r+((p^2:ℂ)+2*((μ*κ:ℝ):ℂ)/(r:ℂ))*u F r=0:=by
 have K:(k p)^2= -(p^2:ℂ):=by unfold k;rw [mul_pow,Complex.I_sq,neg_one_mul]
 have A:k p*par μ κ p=k p-((μ*κ:ℝ):ℂ):=by
   unfold k par eta;push_cast
   have P:(p:ℂ)≠0:=by exact_mod_cast pp.ne'
   field_simp [P]
   ring_nf;rw [Complex.I_sq];ring
 have R:(r:ℂ)≠0:=by exact_mod_cast rp.ne'
 have O:=F.ode (z p r)
 change 2*k p*(r:ℂ)*F.DD (z p r)+(2-2*k p*(r:ℂ))*F.D (z p r)=par μ κ p*F.F (z p r) at O
 have B:=radial_algebra (k p) (p^2:ℂ) ((μ*κ:ℝ):ℂ) (par μ κ p) (r:ℂ)
   (F.F (z p r)) (F.D (z p r)) (F.DD (z p r)) K A R O
 calc
  _=(C0 (eta μ κ p):ℂ)*phase p r*(2*k p*(-F.F (z p r)+2*F.D (z p r))+(r:ℂ)*(k p)^2*(F.F (z p r)-4*F.D (z p r)+4*F.DD (z p r))+((p^2:ℂ)+2*((μ*κ:ℝ):ℂ)/(r:ℂ))*(r:ℂ)*F.F (z p r)):=by unfold uDD u h hD hDD;ring
  _=0:=by rw [B,mul_zero]
theorem actual_origin_Sommerfeld {μ κ p:ℝ}(F:Kummer (par μ κ p)):
 Complex.normSq (deriv (u F) 0)=enhancement (eta μ κ p):=by
 rw [(actual_radial_jet F 0).deriv]
 unfold uD h phase z enhancement
 simp [F.atZero,Complex.normSq_ofReal] <;>ring
#print axioms gamma_norm
#print axioms exact_Sommerfeld
#print axioms actual_radial_jet
#print axioms actual_Coulomb_wave
#print axioms actual_origin_Sommerfeld
end AdS5CFT4.Moduli.CoulombSommerfeld

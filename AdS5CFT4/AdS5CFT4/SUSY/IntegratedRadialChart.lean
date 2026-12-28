import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Actual EU radial conformal coordinate of the physical
integrated bootstrap, Chester–Dempsey–Pufu 2111.07989 (3.1-5).
The z=4ρ/(1+ρ)^2 map, true complex derivative and polar
Jacobian yield the literal original I₂ long-block density. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real Complex

lemma local_normSq_pow(p:ℂ)(k:ℕ):Complex.normSq (p^k)=Complex.normSq p^k:=by
 induction k with
 | zero=>simp
 | succ k ih=>simp [pow_succ,Complex.normSq_mul,ih]

def rootEta(η:ℝ):ℝ:=sqrt (1-η^2)
def rhoC(r η:ℝ):ℂ:=⟨r*η,r*rootEta η⟩
def denPlus(r η:ℝ):ℝ:=1+r^2+2*r*η
def denMinus(r η:ℝ):ℝ:=1+r^2-2*r*η
def zOf(p:ℂ):ℂ:=4*p/(1+p)^2
def zPrime(p:ℂ):ℂ:=4*(1-p)/(1+p)^3
lemma etaSq{η:ℝ}(h:|η|≤1):rootEta η^2=1-η^2:=by
 unfold rootEta
 rw [sq_sqrt]
 have h2:=abs_le.mp h
 nlinarith [mul_nonneg (show 0≤1-η by linarith) (show 0≤1+η by linarith)]
theorem rho_normSq(r η:ℝ)(h:|η|≤1):Complex.normSq (rhoC r η)=r^2:=by
 rw [Complex.normSq_apply]
 change (r*η)*(r*η)+(r*rootEta η)*(r*rootEta η)=_
 linear_combination r^2*etaSq h
theorem plus_normSq(r η:ℝ)(h:|η|≤1):Complex.normSq (1+rhoC r η)=denPlus r η:=by
 rw [Complex.normSq_apply]
 change (1+r*η)*(1+r*η)+(0+r*rootEta η)*(0+r*rootEta η)=_
 unfold denPlus
 linear_combination r^2*etaSq h
theorem minus_normSq(r η:ℝ)(h:|η|≤1):Complex.normSq (1-rhoC r η)=denMinus r η:=by
 rw [Complex.normSq_apply]
 change (1-r*η)*(1-r*η)+(0-r*rootEta η)*(0-r*rootEta η)=_
 unfold denMinus
 linear_combination r^2*etaSq h
lemma denPlus_pos{r η:ℝ}(hr:0<r)(hr':r<1)(hη:|η|≤1):0<denPlus r η:=by
 have H:=abs_le.mp hη
 unfold denPlus
 nlinarith [sq_pos_of_pos (show 0<1-r by linarith),mul_nonneg hr.le (show 0≤1+η by linarith)]
lemma denMinus_pos{r η:ℝ}(hr:0<r)(hr':r<1)(hη:|η|≤1):0<denMinus r η:=by
 have H:=abs_le.mp hη
 unfold denMinus
 nlinarith [sq_pos_of_pos (show 0<1-r by linarith),mul_nonneg hr.le (show 0≤1-η by linarith)]
lemma plus_ne{r η:ℝ}(hr:0<r)(hr':r<1)(hη:|η|≤1):1+rhoC r η≠0:=by
 intro H
 have E:=plus_normSq r η hη
 rw [H,Complex.normSq_zero] at E
 exact (denPlus_pos hr hr' hη).ne' E.symm

def radialU(r η:ℝ):ℝ:=16*r^2/denPlus r η^2
def radialV(r η:ℝ):ℝ:=denMinus r η^2/denPlus r η^2
theorem actual_radial_U(r η:ℝ)(hη:|η|≤1):Complex.normSq (zOf (rhoC r η))=radialU r η:=by
 rw [zOf,Complex.normSq_div,Complex.normSq_mul,local_normSq_pow,rho_normSq r η hη,plus_normSq r η hη]
 norm_num [radialU]
theorem actual_one_sub_z(p:ℂ)(h:1+p≠0):1-zOf p=(1-p)^2/(1+p)^2:=by
 unfold zOf
 field_simp [h] <;>ring
theorem actual_radial_V{r η:ℝ}(hr:0<r)(hr':r<1)(hη:|η|≤1):
 Complex.normSq (1-zOf (rhoC r η))=radialV r η:=by
 rw [actual_one_sub_z _ (plus_ne hr hr' hη),Complex.normSq_div,local_normSq_pow,local_normSq_pow,
  minus_normSq r η hη,plus_normSq r η hη,radialV]
theorem actual_z_derivative(p:ℂ)(h:1+p≠0):HasDerivAt zOf (zPrime p) p:=by
 have A:=((hasDerivAt_id' p).const_mul (4:ℂ))
 have B:=(((hasDerivAt_id' p).const_add (1:ℂ)).pow 2)
 have H:=A.fun_div B (pow_ne_zero _ h)
 change HasDerivAt zOf _ p at H
 convert H using 1
 change 4*(1-p)/(1+p)^3=
     (4*1*(1+p)^2-4*p*((2:ℂ)*(1+p)^(2-1:ℕ)*1))/((1+p)^2)^2
 norm_num
 field_simp [h] <;>ring
theorem actual_z_jacobian(r η:ℝ)(hη:|η|≤1):Complex.normSq (zPrime (rhoC r η))=
 16*denMinus r η/denPlus r η^3:=by
 rw [zPrime,Complex.normSq_div,Complex.normSq_mul,local_normSq_pow,minus_normSq r η hη,plus_normSq r η hη]
 norm_num
theorem actual_z_im{r η:ℝ}(hr:0<r)(hr':r<1)(hη:|η|≤1):
 (zOf (rhoC r η)).im=4*r*(1-r^2)*rootEta η/denPlus r η^2:=by
 rw [zOf,Complex.div_im,local_normSq_pow,plus_normSq r η hη,←sub_div]
 apply congrArg (fun v:ℝ=>v/denPlus r η^2)
 simp [rhoC,pow_two,Complex.mul_re,Complex.mul_im]
 linear_combination -4*r^3*rootEta η*etaSq hη

def radialK2(r η:ℝ):ℝ:=
 3/(128*π)*rootEta η*(1-r^2)^2*(denPlus r η*denMinus r η)/r^5
/-- Absolute source density (fold factor 3; original sign −).
The original polar R³sin²θ dR dθ is y² dx dy; the Möbius
derivative gives the square norm and the polar η chart gives
r/√(1−η²). The U^-4 includes both actual U^-2 factors. -/
theorem actual_radial_K2{r η:ℝ}(hr:0<r)(hr':r<1)(hη:|η|<1):
 (6/π)*(zOf (rhoC r η)).im^2*Complex.normSq (zPrime (rhoC r η))*
   (r/rootEta η)/(Complex.normSq (zOf (rhoC r η)))^4=radialK2 r η:=by
 have H:rootEta η>0:=by
   unfold rootEta
   apply sqrt_pos.mpr
   have E:=abs_lt.mp hη
   nlinarith [mul_pos (show 0<1-η by linarith) (show 0<1+η by linarith)]
 rw [actual_z_im hr hr' hη.le,actual_z_jacobian r η hη.le,actual_radial_U r η hη.le]
 unfold radialU radialK2
 field_simp [Real.pi_ne_zero,hr.ne',H.ne',(denPlus_pos hr hr' hη.le).ne'] <;>ring
theorem actual_D1_radius{r η:ℝ}(hr:0<r)(hr':r<1)(hη:|η|≤1)
    (U:radialU r η≤1)(V:radialU r η≤radialV r η):r≤2-sqrt 3:=by
 have A:0<denPlus r η:=denPlus_pos hr hr' hη
 have B:0<denMinus r η:=denMinus_pos hr hr' hη
 have U':16*r^2≤denPlus r η^2:=(div_le_iff₀ (sq_pos_of_pos A)).mp U |>.trans (by ring_nf;exact le_refl _)
 have V':16*r^2≤denMinus r η^2:=by
   unfold radialU radialV at V
   exact (div_le_div_iff_of_pos_right (sq_pos_of_pos A)).mp V
 have C:4*r≤denPlus r η:=by
   by_contra! H
   nlinarith [mul_pos (show 0<4*r-denPlus r η by linarith) (show 0<4*r+denPlus r η by linarith)]
 have D:4*r≤denMinus r η:=by
   by_contra! H
   nlinarith [mul_pos (show 0<4*r-denMinus r η by linarith) (show 0<4*r+denMinus r η by linarith)]
 have E:3≤(2-r)^2:=by unfold denPlus at C;unfold denMinus at D;linarith
 have F:=sq_sqrt (by norm_num:0≤(3:ℝ))
 have G:=sqrt_nonneg (3:ℝ)
 by_contra! H
 nlinarith [mul_pos (show 0<sqrt 3-(2-r) by linarith) (show 0<sqrt 3+(2-r) by linarith)]

#print axioms actual_radial_U
#print axioms actual_z_derivative
#print axioms actual_radial_K2
#print axioms actual_D1_radius
end AdS5CFT4.SUSY.IntegratedRadial

import AdS5CFT4.SUSY.SchurHaarMoments
/-! Finite SU(2) graded Schur index through dimension two, including
flavor characters. Actual all-winding formal PE coefficients and exact
compact Haar moments are combined; no large color assumption. This
independent calculation reproduces the beginning of Beem et al.
arXiv:1312.5344 (5.70) for q=t². It is a graded supertrace, not all
ungraded multiplicities nor proof of higher-weight strong generation. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset IndexHaar
def flavorS(a:ℂ):ℂ:=a+a⁻¹
def chi2(a:ℂ):ℂ:=flavorS a
def chi3(a:ℂ):ℂ:=flavorS a^2-1
def chi5(a:ℂ):ℂ:=flavorS a^4-3*flavorS a^2+1
theorem powers_read (a:ℂ)(H:a≠0):
 Lf a 1=flavorS a ∧ Lf a 2=flavorS a^2-2 ∧ Lf a 3=flavorS a^3-3*flavorS a ∧ Lf a 4=flavorS a^4-4*flavorS a^2+2:=by
 unfold Lf flavorS
 constructor;· simp
 constructor;· field_simp [H];ring
 constructor;· field_simp [H];ring
 field_simp [H];ring
theorem actual_flavor(a:ℂ)(H:a≠0):
 chi3 a=a^2+1+(a^2)⁻¹ ∧ chi5 a=a^4+a^2+1+(a^2)⁻¹+(a^4)⁻¹:=by
 unfold chi3 chi5 flavorS;constructor <;>field_simp [H] <;>ring
def coeffs2(u:ℂ):Fin 11→ℂ:=![-2,(u^2-2)/2,0,0,u^2/2,0,0,0,0,0,0]
def coeffs3(u:ℂ):Fin 11→ℂ:=![u,0,(u^3-3*u)/3,0,-2*u,u*(u^2-2)/2,u^3/6,0,0,0,0]
def coeffs4(u:ℂ):Fin 11→ℂ:=
 ![-2,-1,0,(u^4-4*u^2+2)/4,u^2+2,-(u^2-2),-u^2,
   u*(u^3-3*u)/3,(u^2-2)^2/8,u^2*(u^2-2)/4,u^4/24]
theorem actual_coeff2(a:ℂ)(H:a≠0)(x:Tor 2):
 PEcoeff a x 2=∑i:Fin 11,coeffs2 (flavorS a) i*MB i x:=by
 have ⟨h1,h2,h3,h4⟩:=powers_read a H
 rw [(actual_PE a x).2.2.1,exp1,exp2,h1,h2]
 simp [coeffs2,MB,Fin.sum_univ_succ];ring
theorem actual_coeff3(a:ℂ)(H:a≠0)(x:Tor 2):
 PEcoeff a x 3=∑i:Fin 11,coeffs3 (flavorS a) i*MB i x:=by
 have ⟨h1,h2,h3,h4⟩:=powers_read a H
 rw [(actual_PE a x).2.2.2.1,exp1,exp2,exp3,h1,h2,h3]
 simp [coeffs3,MB,Fin.sum_univ_succ];ring
theorem actual_coeff4(a:ℂ)(H:a≠0)(x:Tor 2):
 PEcoeff a x 4=∑i:Fin 11,coeffs4 (flavorS a) i*MB i x:=by
 have ⟨h1,h2,h3,h4⟩:=powers_read a H
 rw [(actual_PE a x).2.2.2.2,exp1,exp2,exp3,exp4,h1,h2,h3,h4]
 simp [coeffs4,MB,Fin.sum_univ_succ];ring
def schurCoeff(a:ℂ)(n:ℕ):ℂ:=project (fun x:Tor 2=>PEcoeff a x n)
theorem actual_index_low(a:ℂ)(H:a≠0):
 schurCoeff a 0=1 ∧ schurCoeff a 1=0 ∧ schurCoeff a 2=chi3 a ∧
 schurCoeff a 3= -2*chi2 a ∧ schurCoeff a 4=1+chi3 a+chi5 a:=by
 unfold schurCoeff
 constructor
 · have E:(fun x:Tor 2=>PEcoeff a x 0)=fun _=>1:=funext fun x=>(actual_PE a x).1
   rw [E,IndexSmall.normalized]
 constructor
 · have E:(fun x:Tor 2=>PEcoeff a x 1)=fun x=>flavorS a*A x:=by
     funext x;rw [(actual_PE a x).2.1,exp1,(powers_read a H).1]
   have Q:project (fun x:Tor 2=>flavorS a*A x)=flavorS a*project A:=by
     unfold project;rw [←MeasureTheory.integral_const_mul];congr 1;funext x;ring
   rw [E,Q,singles.1,mul_zero]
 constructor
 · have E:(fun x:Tor 2=>PEcoeff a x 2)=fun x=>∑i:Fin 11,coeffs2 (flavorS a) i*MB i x:=funext (actual_coeff2 a H)
   rw [E,proj_linear MB _ MB_cont]
   simp_rw [MB_moment]
   simp [coeffs2,Fin.sum_univ_succ,chi3];ring
 constructor
 · have E:(fun x:Tor 2=>PEcoeff a x 3)=fun x=>∑i:Fin 11,coeffs3 (flavorS a) i*MB i x:=funext (actual_coeff3 a H)
   rw [E,proj_linear MB _ MB_cont]
   simp_rw [MB_moment]
   simp [coeffs3,Fin.sum_univ_succ,chi2];ring
 · have E:(fun x:Tor 2=>PEcoeff a x 4)=fun x=>∑i:Fin 11,coeffs4 (flavorS a) i*MB i x:=funext (actual_coeff4 a H)
   rw [E,proj_linear MB _ MB_cont]
   simp_rw [MB_moment]
   simp [coeffs4,Fin.sum_univ_succ,chi3,chi5];ring
#print axioms actual_flavor
#print axioms actual_index_low
end AdS5CFT4.SUSY.Schur

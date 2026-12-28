import AdS5CFT4.Protected.HiddenTenChargeJet

/-! Hidden ten-dimensional Mellin generating density, with the
six actual analytic Gamma-Taylor factors and the four external
homogeneity selectors, following Caron-Huot–Trinh §5.4. These
are precise coefficient identities before any moving Mellin
contours; low-weight position contour justification is separate. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Complex MvPolynomial Finset
open scoped Classical

def gl(s t:ℂ):Edge→ℂ:=![2-s/2,2-s/2,2-t/2,2-t/2,(s+t)/2,(s+t)/2]
def cl(U V S T:ℂ):Edge→ℂ:=![S/U,1,T/V,1,1,1]
def gamma22(q:ℕ)(s t:ℂ):ℂ:=Gamma (2-s/2)*Gamma (2-s/2+q)*Gamma (2-t/2)^2*Gamma ((s+t)/2)^2
def gammaA(s t:ℂ):ℂ:=Gamma (3-s/2)^2*Gamma (2-t/2)^2*Gamma ((s+t)/2)^2
def gammaB(s t:ℂ):ℂ:=Gamma (2-s/2)^2*Gamma (3-t/2)^2*Gamma ((s+t)/2)^2
def gammaC(s t:ℂ):ℂ:=Gamma (2-s/2)^2*Gamma (2-t/2)^2*Gamma (1+(s+t)/2)^2

theorem actual_22pp_Gamma(q:ℕ)(s t U V S T:ℂ):
 (fullJet q (gl s t) (cl U V S T)).coeff (q22pp q)=gamma22 q s t/(q.factorial:ℂ):=by
 rw [arbitrary_22pp_charge]
 simp [gl,cl,pairedConfig,gamma22,edgeCoeff,Fin.prod_univ_succ]
 ring

theorem actual_3333_Gamma(s t U V S T:ℂ):
 (fullJet 1 (gl s t) (cl U V S T)).coeff q3333=
  S/U*gammaA s t+T/V*gammaB s t+gammaC s t:=by
 rw [three_3333_terms]
 simp [gl,cl,maskA,maskB,maskC,gammaA,gammaB,gammaC,Fin.prod_univ_succ]
 ring

def baseMon(s t U V:ℂ):ℂ:=U^(s/2-2)*V^(t/2-2)
def baseDen(s t:ℂ):ℂ:=(s-2)*(t-2)*(s+t-2)

def termA(s t U V:ℂ):ℂ:= -2*baseMon s t U V*gammaA s t/baseDen s t
def termB(s t U V S T:ℂ):ℂ:= -2*baseMon s t U V*(U*T/(S*V))*gammaB s t/baseDen s t
def termC(s t U V S:ℂ):ℂ:= -2*baseMon s t U V*(U/S)*gammaC s t/baseDen s t

theorem literal_3333_density(s t U V S T:ℂ)(u:U≠0)(s0:S≠0):
 (-2:ℂ)*baseMon s t U V*(U/S)*
   (fullJet 1 (gl s t) (cl U V S T)).coeff q3333/baseDen s t=
 termA s t U V+termB s t U V S T+termC s t U V S:=by
 rw [actual_3333_Gamma]
 unfold termA termB termC
 have Q:U/S*(S/U*gammaA s t+T/V*gammaB s t+gammaC s t)=
     gammaA s t+(U*T/(S*V))*gammaB s t+U/S*gammaC s t:=by
  rw [mul_add,mul_add,←mul_assoc (U/S) (S/U),show U/S*(S/U)=1 by field_simp [u,s0],one_mul,
     ←mul_assoc (U/S) (T/V),div_mul_div_comm]
 rw [mul_assoc ((-2:ℂ)*baseMon s t U V) (U/S),Q]
 ring

def density22(q:ℕ)(s t U V S T:ℂ):ℂ:=
 (-2:ℂ)*baseMon s t U V*
  (fullJet q (gl s t) (cl U V S T)).coeff (q22pp q)/baseDen s t
theorem literal_22pp_density(q:ℕ)(s t U V S T:ℂ):
 density22 q s t U V S T=(-2:ℂ)*baseMon s t U V*gamma22 q s t/((q.factorial:ℂ)*baseDen s t):=by
 rw [density22,actual_22pp_Gamma]
 rw [←mul_div_assoc,div_div]

#print axioms actual_22pp_Gamma
#print axioms actual_3333_Gamma
#print axioms literal_3333_density
end AdS5CFT4.Protected.HiddenTen

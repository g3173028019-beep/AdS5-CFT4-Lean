import AdS5CFT4.Moduli.TenS5ChiralE6CubicOrder
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
def dR(i j k:Idx):ℝ:=(dSymbolZ i j k:ℝ)
def colAlpha(a:ℝ)(i:Idx):ℝ:=1+a*supportReal i
def colBeta(b:ℝ)(i:Idx):ℝ:=b*(xSign i:ℝ)
def transformedD(A:M27)(i j k:Idx):ℝ:=∑u:Idx,(∑v:Idx,(∑w:Idx,dR u v w*A w k)*A v j)*A u i
def dPolynomial(a b:ℝ)(i j k:Idx):ℝ:=
 colAlpha a i*colAlpha a j*colAlpha a k*dR i j k+
 colBeta b i*colAlpha a j*colAlpha a k*dR (xPartner i) j k+
 colAlpha a i*colBeta b j*colAlpha a k*dR i (xPartner j) k+
 colAlpha a i*colAlpha a j*colBeta b k*dR i j (xPartner k)+
 colBeta b i*colBeta b j*colAlpha a k*dR (xPartner i) (xPartner j) k+
 colBeta b i*colAlpha a j*colBeta b k*dR (xPartner i) j (xPartner k)+
 colAlpha a i*colBeta b j*colBeta b k*dR i (xPartner j) (xPartner k)+
 colBeta b i*colBeta b j*colBeta b k*dR (xPartner i) (xPartner j) (xPartner k)
lemma actual_mix_col(a b:ℝ)(r n:Idx):mixMatrix a b r n=(if r=n then colAlpha a n else 0)+(if r=xPartner n then colBeta b n else 0):=by
 by_cases h:r=n <;>by_cases hp:r=xPartner n <;>simp [mixMatrix,P,X,mono,colAlpha,colBeta,Matrix.one_apply,Matrix.diagonal,Matrix.smul_apply,smul_eq_mul,h,hp] <;>try ring
 have E:xPartner n≠n:=by intro E;apply h;exact hp.trans E
 simp [E]
lemma actual_col_sum(a b:ℝ)(n:Idx)(f:Idx→ℝ):(∑r:Idx,f r*mixMatrix a b r n)=colAlpha a n*f n+colBeta b n*f (xPartner n):=by
 simp_rw [actual_mix_col,mul_add,sum_add_distrib,mul_ite,mul_zero];simp;ring
/-- Actual triple contraction reduces to eight sparse column terms. -/
theorem actual_cubic_transform(a b:ℝ)(i j k:Idx):transformedD (mixMatrix a b) i j k=dPolynomial a b i j k:=by
 unfold transformedD;simp_rw [actual_col_sum];unfold dPolynomial;ring
/-- Exact polynomial coefficient expansion, all coefficients are the
literal earlier integer support functions. -/
theorem actual_cubic_polynomial(a b:ℝ)(i j k:Idx):dPolynomial a b i j k=(cubicBase i j k:ℝ)+a*(cubic10 i j k:ℝ)+a^2*(cubicK i j k:ℝ)+a^3*(cubic30 i j k:ℝ)+b*(cubic01 i j k:ℝ)+a*b*(cubic11 i j k:ℝ)+a^2*b*(cubic21 i j k:ℝ)+b^2*(cubic02 i j k:ℝ)+a*b^2*(cubic12 i j k:ℝ)+b^3*(cubic03 i j k:ℝ):=by
 unfold dPolynomial colAlpha colBeta dR supportReal cubicBase cubic10 cubicK cubic30 cubic01 cubic11 cubic21 cubic02 cubic12 cubic03
 simp only [cubicBase];push_cast;ring
lemma dR_swap12(i j k:Idx):dR i j k=dR j i k:=by unfold dR;rw [actual_dSymbol_swap12]
lemma dR_swap23(i j k:Idx):dR i j k=dR i k j:=by unfold dR;rw [actual_dSymbol_swap23]
lemma actual_poly_swap12(a b:ℝ)(i j k:Idx):dPolynomial a b i j k=dPolynomial a b j i k:=by
 unfold dPolynomial
 rw [dR_swap12 i j k,dR_swap12 (xPartner i) j k,dR_swap12 i (xPartner j) k,dR_swap12 i j (xPartner k),dR_swap12 (xPartner i) (xPartner j) k,dR_swap12 (xPartner i) j (xPartner k),dR_swap12 i (xPartner j) (xPartner k),dR_swap12 (xPartner i) (xPartner j) (xPartner k)];ring
lemma actual_poly_swap23(a b:ℝ)(i j k:Idx):dPolynomial a b i j k=dPolynomial a b i k j:=by
 unfold dPolynomial
 rw [dR_swap23 i j k,dR_swap23 (xPartner i) j k,dR_swap23 i (xPartner j) k,dR_swap23 i j (xPartner k),dR_swap23 (xPartner i) (xPartner j) k,dR_swap23 (xPartner i) j (xPartner k),dR_swap23 i (xPartner j) (xPartner k),dR_swap23 (xPartner i) (xPartner j) (xPartner k)];ring
lemma actual_transform_swap12(a b:ℝ)(i j k:Idx):transformedD (mixMatrix a b) i j k=transformedD (mixMatrix a b) j i k:=by rw [actual_cubic_transform,actual_cubic_transform,actual_poly_swap12]
lemma actual_transform_swap23(a b:ℝ)(i j k:Idx):transformedD (mixMatrix a b) i j k=transformedD (mixMatrix a b) i k j:=by rw [actual_cubic_transform,actual_cubic_transform,actual_poly_swap23]
/-- From exact finite certificate, true finite mixed matrix preserves
physical cubic whenever the hyperbolic identity holds. -/
theorem actual_mix_preserves_of_cert(a b:ℝ)(i j k:Idx)(h:2*a+a^2-b^2=0)(C:cubicOK i j k):transformedD (mixMatrix a b) i j k=dR i j k:=by
 obtain ⟨H10,H30,H01,H11,H21,H02,H12,H03⟩:=C
 have E10:(cubic10 i j k:ℝ)=2*(cubicK i j k:ℝ):=by exact_mod_cast H10
 have E30:(cubic30 i j k:ℝ)=0:=by exact_mod_cast H30
 have E01:(cubic01 i j k:ℝ)=0:=by exact_mod_cast H01
 have E11:(cubic11 i j k:ℝ)=0:=by exact_mod_cast H11
 have E21:(cubic21 i j k:ℝ)=0:=by exact_mod_cast H21
 have E02:(cubic02 i j k:ℝ)= -(cubicK i j k:ℝ):=by exact_mod_cast H02
 have E12:(cubic12 i j k:ℝ)=0:=by exact_mod_cast H12
 have E03:(cubic03 i j k:ℝ)=0:=by exact_mod_cast H03
 rw [actual_cubic_transform,actual_cubic_polynomial,E10,E30,E01,E11,E21,E02,E12,E03]
 calc _=dR i j k+(2*a+a^2-b^2)*(cubicK i j k:ℝ):=by unfold dR cubicBase;ring
      _=_:=by rw [h,zero_mul,add_zero]
#print axioms actual_cubic_transform
#print axioms actual_cubic_polynomial
#print axioms actual_mix_preserves_of_cert
end AdS5CFT4.Moduli.ChiralE6

import AdS5CFT4.SUSY.MWFierzLift
import AdS5CFT4.SUSY.ClassicalSYMVariation

/-! The actual flat classical gaugino odd bracket at arbitrary
covariant first jets D_iψ, using the SAME δA lower-gamma and
δψ=1/2 Γ^iΓ^j F_ij conventions as the prior gauge-field closure.
The infinitesimal curvature variation is antisymmetrized, not
a freely chosen coefficient. Split its bivector into the
Clifford product and its true metric trace. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWGaugino
open IIBSpin ClassicalSYM MWFierz
abbrev Jets:=I10→V32

def dirac(D:Jets):V32:=∑i:I10,g10 i*ᵥ D i
def aCoeff(η:V32)(D:Jets)(i j:I10):ℂ:=sig10 j*vectorBil η (D i) j
def fChange(η:V32)(D:Jets)(i j:I10):ℂ:=aCoeff η D i j-aCoeff η D j i
def oneChange(ε η:V32)(D:Jets):V32:=
 ∑i:I10,∑j:I10,((1/2:ℂ)*fChange η D i j) • ((g10 i*g10 j)*ᵥ ε)
def bracket(ε η:V32)(D:Jets):V32:=oneChange ε η D+oneChange η ε D

lemma bivector_trace(i j:I10):g10 i*g10 j-g10 j*g10 i=(2:ℂ) • (g10 i*g10 j-(metric i j) • (1:M32)):=by
 have E:=metric_cliff i j
 have F:g10 j*g10 i=(2*metric i j) • (1:M32)-g10 i*g10 j:=eq_sub_of_add_eq ((add_comm _ _).trans E)
 rw [F,smul_sub,smul_smul]
 module
lemma component_split(c:ℂ)(i j:I10)(ε:V32):
 ((1/2:ℂ)*c) • ((g10 i*g10 j)*ᵥ ε)-((1/2:ℂ)*c) • ((g10 j*g10 i)*ᵥ ε)=
  c • ((g10 i*g10 j)*ᵥ ε)-c • ((metric i j) • ε):=by
 rw [←smul_sub,←Matrix.sub_mulVec,bivector_trace,Matrix.smul_mulVec,smul_smul,
  show (1/2:ℂ)*c*2=c by ring,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,smul_sub]

lemma one_expanded(ε η:V32)(D:Jets):oneChange ε η D=
 ∑i:I10,∑j:I10,(aCoeff η D i j • ((g10 i*g10 j)*ᵥ ε)-aCoeff η D i j • (metric i j • ε)):=by
 calc
  _=(∑i:I10,∑j:I10,((1/2:ℂ)*aCoeff η D i j) • ((g10 i*g10 j)*ᵥ ε))-
     (∑i:I10,∑j:I10,((1/2:ℂ)*aCoeff η D j i) • ((g10 i*g10 j)*ᵥ ε)):=by
    simp only [oneChange,fChange,mul_sub,sub_smul,Finset.sum_sub_distrib]
  _=(∑i:I10,∑j:I10,((1/2:ℂ)*aCoeff η D i j) • ((g10 i*g10 j)*ᵥ ε))-
     (∑i:I10,∑j:I10,((1/2:ℂ)*aCoeff η D i j) • ((g10 j*g10 i)*ᵥ ε)):=by
    apply congrArg (fun x:V32=>(∑i:I10,∑j:I10,((1/2:ℂ)*aCoeff η D i j) • ((g10 i*g10 j)*ᵥ ε))-x)
    rw [Finset.sum_comm]
  _=∑i:I10,∑j:I10,(((1/2:ℂ)*aCoeff η D i j) • ((g10 i*g10 j)*ᵥ ε)-
     ((1/2:ℂ)*aCoeff η D i j) • ((g10 j*g10 i)*ᵥ ε)):=by simp only [Finset.sum_sub_distrib]
  _=_:=Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>component_split _ _ _ _))

lemma metric_a(ε η:V32)(D:Jets)(i j:I10):
 aCoeff η D i j • (metric i j • ε)=if i=j then vectorBil η (D i) i • ε else 0:=by
 by_cases h:i=j
 · subst j
   unfold aCoeff metric
   rw [if_pos rfl,if_pos rfl,smul_smul]
   have E:sig10 i*vectorBil η (D i) i*sig10 i=vectorBil η (D i) i:=by
    rw [show sig10 i*vectorBil η (D i) i*sig10 i=(sig10 i*sig10 i)*vectorBil η (D i) i by ring,sig_sq,one_mul]
   rw [E]
 · rw [metric,if_neg h,zero_smul,smul_zero,if_neg h]
lemma bil_dirac(η:V32)(D:Jets):bil η (dirac D) chargeC=∑i:I10,vectorBil η (D i) i:=by
 unfold dirac bil vectorBil
 simp only [Matrix.mulVec_sum,dotProduct_sum,Matrix.mulVec_mulVec,bil]

def inner(ε η w:V32):V32:=∑j:I10,(sig10 j*vectorBil η w j) • (g10 j*ᵥ ε)
theorem one_split(ε η:V32)(D:Jets):
 oneChange ε η D=(∑i:I10,g10 i*ᵥ inner ε η (D i))-(bil η (dirac D) chargeC) • ε:=by
 rw [one_expanded]
 simp only [Finset.sum_sub_distrib]
 have A:(∑i:I10,∑j:I10,aCoeff η D i j • ((g10 i*g10 j)*ᵥ ε))=
     ∑i:I10,g10 i*ᵥ inner ε η (D i):=by
  unfold aCoeff inner
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
 have B:(∑i:I10,∑j:I10,aCoeff η D i j • (metric i j • ε))=
     (bil η (dirac D) chargeC) • ε:=by
  simp_rw [metric_a]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [←Finset.sum_smul,bil_dirac]
 rw [A,B]

/-- Actual curvature variation is precisely the directional response
of the original two-form evaluated on independent first jets. -/
lemma variation_coeff_actual(η:V32)(D:Jets)(i j:I10):
 fChange η D i j=bil η (D i) (chargeC*lowerGamma j)-bil η (D j) (chargeC*lowerGamma i):=by
 unfold fChange aCoeff lowerGamma
 rw [mul_smul_comm,mul_smul_comm,bil_smul,bil_smul,vectorBil,vectorBil]
#print axioms variation_coeff_actual
#print axioms one_split
end AdS5CFT4.SUSY.MWGaugino

import AdS5CFT4.SUSY.DynamicNestedReverse
/-! Translate the measured selected raw source into the
ordinary cyclic antisymmetric trace conventions. The single
common coefficient is *calibrated* to the old independently
checked planar H₃ convention, not derived from loop integrals.
The exact finite-color reverse reads from the full Bargmann
functional; no hypothetical off-diagonal matrix is fitted. -/
noncomputable section
namespace AdS5CFT4.SUSY.DynamicNested
open AdS5CFT4.Protected.KonishiN1
open AdS5CFT4.Protected.Gaussian (inner)
abbrev C:=ℂ
def commonCoeff(m s:C):C:=s/(4*m^3)
theorem exact_cyclic_weights{n m s:C}(h:m^2=n)(hm:m≠0)(hn:n≠0):
 commonCoeff m s * (-(24*n^2)) * (3/m^3)/(2/n)= -9*s ∧
 commonCoeff m s * (-(12*n)) * (2/n)/(3/m^3)= -2*s:=by
 constructor <;> unfold commonCoeff <;>rw [←h] <;>field_simp [hm] <;>ring
theorem finite_cyclic_Gram{N:ℕ}(hN:0<N):
 (4/(N:ℂ)^2) *((N:ℂ)^2-1)=4*(1-1/(N:ℂ)^2) ∧
 (9/(N:ℂ)^3)*(2*(N:ℂ)*((N:ℂ)^2-1))=18*(1-1/(N:ℂ)^2):=by
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 constructor <;>field_simp [H]<;>ring
theorem normalized_reverse_on_B{N:ℕ}(hN:0<N):
 suBra N (rawD3 (cubic N))=(-(24*(N:ℂ)^2)*((N:ℂ)^2-1)) • (1:Ferm N):=by
 rw [exact_reverse_bra hN,true_cubic_gram]
 congr 1;ring
theorem raw_reverse_exact_adjoint_on_pair{N:ℕ}(hN:0<N)(P:Poly N):
 suBra N (rawD3 P)=inner ((-(12*(N:ℂ))) • cubic N) P • (1:Ferm N):=by
 rw [exact_reverse_bra hN]
 -- conjugate linearity against the *actual* scalar measure,
 -- with this real coefficient.
 congr 1
 unfold AdS5CFT4.Protected.Gaussian.inner
 simp only [MvPolynomial.smul_eval,map_mul,map_neg,map_ofNat,Complex.conj_natCast,neg_mul]
 rw [←MeasureTheory.integral_const_mul,←MeasureTheory.integral_neg]
 apply MeasureTheory.integral_congr_ae
 filter_upwards [] with z
 ring
#print axioms exact_cyclic_weights
#print axioms normalized_reverse_on_B
#print axioms raw_reverse_exact_adjoint_on_pair
end AdS5CFT4.SUSY.DynamicNested

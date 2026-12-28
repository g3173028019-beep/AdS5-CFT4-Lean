import AdS5CFT4.SUSY.RChannelTreePoleLimit

/-! Independent normalization check of the three surviving
direct p=2 pole coefficients. Use the original separately
measured spin-two/vector Mellin residues and true normalized
BF scalar cubic product. Account for the sign of (s−2)
versus (2−s), and the checked harmonic normalization:
Y00=−2, Y10=6(σ−τ), Y11=−12[(σ+τ)/2−1/6].
No assumed continuous-Hahn data or higher spin tower. -/
noncomputable section
namespace AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Protected.MixedQuartic
open AdS5CFT4.Protected.MixedQuartic.RelativeAction
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead (C0)
open AdS5CFT4.Protected.Witten.MixedExchange (charge)
open Real

def independentTensor(A c:ℝ):ℝ:=
 (T A)^2/4*spinExternal 0*tenResidue 2 c
def independentVector(A c:ℝ):ℝ:=
 -(V22 A*Vpp A 2*spinExternal 0*vecResidue 2 c)/3
def independentScalar(A:ℝ):ℝ:=
 normalizedCubicProduct (S222 A) (S2pp A 2) 0/6

lemma gamma_two:Gamma (2:ℝ)=1:=by
 rw [show (2:ℝ)=(1:ℕ)+1 by norm_num,Gamma_nat_eq_factorial];norm_num

theorem normalized_tensor_match {A:ℝ}(hA:0<A)(c:ℝ):
 directResidue A c 0=independentTensor A c:=by
 unfold independentTensor
 rw [show (T A)^2/4=((T A)^2/2)/2 by ring,tensor_equal_crossed hA,spin_external]
 norm_num [directResidue,Pi.smul_apply,smul_eq_mul,tenResidue,C0,SourceBridge.scale,gamma_two,charge]
 field_simp [hA.ne',pi_ne_zero] <;>ring
theorem normalized_vector_match {A:ℝ}(hA:0<A)(c:ℝ):
 directResidue A c 1=independentVector A c:=by
 unfold independentVector
 rw [vector_equal hA,spin_external]
 norm_num [directResidue,Pi.smul_apply,smul_eq_mul,vecResidue,C0,SourceBridge.scale,gamma_two,charge]
 field_simp [hA.ne',pi_ne_zero] <;>ring
theorem normalized_scalar_match {A:ℝ}(hA:0<A)(c:ℝ):
 directResidue A c 2=independentScalar A:=by
 unfold independentScalar
 rw [actual_cubic_product,scalar_equal hA]
 norm_num [directResidue,Pi.smul_apply,smul_eq_mul,SourceBridge.scale,gamma_two,charge]
 field_simp [hA.ne',pi_ne_zero] <;>ring

theorem actual_three_normalizations {A:ℝ}(hA:0<A)(c:ℝ):
 directResidue A c=![independentTensor A c,independentVector A c,independentScalar A,0,0,0]:=by
 funext i
 fin_cases i
 · simpa using normalized_tensor_match hA c
 · simpa using normalized_vector_match hA c
 · simpa using normalized_scalar_match hA c
 all_goals norm_num [directResidue,Pi.smul_apply,smul_eq_mul]

#print axioms normalized_tensor_match
#print axioms normalized_vector_match
#print axioms normalized_scalar_match
#print axioms actual_three_normalizations
end AdS5CFT4.SUSY.RChannel

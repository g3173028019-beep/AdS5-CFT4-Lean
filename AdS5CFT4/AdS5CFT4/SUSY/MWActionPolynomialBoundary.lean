import AdS5CFT4.SUSY.MWActionPolynomialBulk
/-! True coefficientwise local total derivative for the
bilinear part of the classical action variation, on
actual polynomial gauge and gaugino fields. Two distinct
Grassmann generator slots are measured by read2. The
already verified cubic Fierz term is a separate identity;
this is not a gauge-fixed quantum Ward theorem or a
claim for arbitrary spacetime boundary conditions. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.MWAction
open IIBSpin ClassicalSYM AdS5CFT4.Gauge

section Generic
variable {R:Type*}[CommRing R][Algebra ℂ R]{V:Type*}[AddCommGroup V][Module R V]{N:ℕ}
lemma transfer_first_variation(B:Bosons N R)(ψ χ:OddSpin N V)(d h:FermionJet N V):
 linearPart B ψ χ d h=
 (∑i:I10,kineticPair (R:=R) i ψ (covJet B χ h i))-half R • boundaryJet ψ χ d h:=by
 have H:boundaryJet ψ χ d h=
   -(eulerPair B ψ χ d)+(∑i:I10,kineticPair (R:=R) i ψ (covJet B χ h i)):=by
  calc
   _=∑i:I10,(kineticPair (R:=R) i (covJet B ψ d i) χ+kineticPair (R:=R) i ψ (covJet B χ h i)):=by
    unfold boundaryJet
    apply Finset.sum_congr rfl;intro i _
    exact (cov_pair_boundary B ψ χ d h i).symm
   _=_:=by
    unfold eulerPair
    simp only [Finset.sum_add_distrib]
    have E:(∑i:I10,kineticPair (R:=R) i (covJet B ψ d i) χ)=
      -(∑i:I10,kineticPair (R:=R) i χ (covJet B ψ d i)):=by
     rw [←Finset.sum_neg_distrib]
     apply Finset.sum_congr rfl;intro i _
     exact kinetic_antisymmetric i χ (covJet B ψ d i)
    rw [E]
 rw [actual_first_variation]
 apply eq_sub_of_add_eq
 calc
  _=eulerPair B ψ χ d+(half R+half R) • boundaryJet ψ χ d h:=by module
  _=eulerPair B ψ χ d+boundaryJet ψ χ d h:=by rw [half_twice,one_smul]
  _=_:=by rw [H];abel
end Generic

def taggedPsi(θ:Fin 2)(P:PF N):OddSpin N (CoeffOdd P4 (Fin 2)):=taggedSpin θ P
def taggedChi(e:Fin 2)(B:Bosons N P4)(ε:V32):OddSpin N (CoeffOdd P4 (Fin 2)):=
 taggedSpin e (gauginoFieldDirection ε B)
def coefficientFermionFirst(B:Bosons N P4)(ε:V32)(P:PF N)(e θ:Fin 2):P4:=
 read2 e θ (linearPart B (taggedPsi θ P) (taggedChi e B ε)
    (reducedJet pc (taggedPsi θ P)) (reducedJet pc (taggedChi e B ε)))
def coefficientFermionBoundary(B:Bosons N P4)(ε:V32)(P:PF N)(e θ:Fin 2):P4:=
 read2 e θ (boundaryJet (taggedPsi θ P) (taggedChi e B ε)
    (reducedJet pc (taggedPsi θ P)) (reducedJet pc (taggedChi e B ε)))
theorem literal_fermion_first(B:Bosons N P4)(ε:V32)(P:PF N)(e θ:Fin 2)(h:e≠θ):
 coefficientFermionFirst B ε P e θ=
 -Gauge.bulk pc kBoson metricWeight B (gaugeFieldDirection ε P)-
 MvPolynomial.C (1/2:ℂ)*coefficientFermionBoundary B ε P e θ:=by
 unfold coefficientFermionFirst coefficientFermionBoundary
 rw [transfer_first_variation,map_sub,map_smul,map_sum]
 have H:(∑i:I10,read2 e θ (kineticPair i (taggedPsi θ P)
       (covJet B (taggedChi e B ε) (reducedJet pc (taggedChi e B ε)) i)))=
   fieldDerivativePair B ε P e θ:=by
  unfold fieldDerivativePair taggedPsi taggedChi
  simp only [actual_tag_covJet]
 rw [H,actual_polynomial_derivative_bulk B ε P e θ h]
 rfl

def fermionBoundaryCurrent(B:Bosons N P4)(ε:V32)(P:PF N)(e θ:Fin 2)(μ:Space):P4:=
 read2 e θ (kineticPair (labelEquiv.symm (.inl μ)) (taggedPsi θ P) (taggedChi e B ε))
theorem actual_fermion_boundary_derivative(B:Bosons N P4)(ε:V32)(P:PF N)(e θ:Fin 2):
 coefficientFermionBoundary B ε P e θ=∑μ:Space,MvPolynomial.pderiv μ (fermionBoundaryCurrent B ε P e θ μ):=
 polynomial_boundary_read e θ (taggedPsi θ P) (taggedChi e B ε)

def bosonBoundaryCurrent(B:Bosons N P4)(ε:V32)(P:PF N)(μ:Space):P4:=
 ∑j:Label,metricWeight (.inl μ)*metricWeight j*
   pair (tensor pc B (.inl μ) j) (gaugeFieldDirection ε P j)
theorem actual_boson_boundary_derivative(B:Bosons N P4)(ε:V32)(P:PF N):
 Gauge.boundary pc kBoson metricWeight B (gaugeFieldDirection ε P)=
 ∑μ:Space,MvPolynomial.pderiv μ (bosonBoundaryCurrent B ε P μ):=by
 unfold Gauge.boundary bosonBoundaryCurrent
 rw [kBoson_four,one_mul,Fintype.sum_sum_type]
 simp only [baseD,Sum.elim_inl,Sum.elim_inr,AddMonoidHom.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
 apply Finset.sum_congr rfl;intro μ _
 rw [map_sum]
 apply Finset.sum_congr rfl;intro j _
 change metricWeight (.inl μ)*metricWeight j*MvPolynomial.pderiv μ _=_
 unfold metricWeight
 rw [←map_mul,MvPolynomial.pderiv_C_mul]

/-- Actual first variation of the normalized bosonic and
fermionic kinetic/Yukawa density (bilinear in the two
distinct Grassmann generators) equals the true local
coordinate divergence on arbitrary polynomial fields. -/
theorem actual_total_derivative(B:Bosons N P4)(ε:V32)(P:PF N)(e θ:Fin 2)(h:e≠θ):
 Gauge.firstDensity pc kBoson metricWeight B (gaugeFieldDirection ε P)-
 coefficientFermionFirst B ε P e θ=
 ∑μ:Space,MvPolynomial.pderiv μ
   (bosonBoundaryCurrent B ε P μ+MvPolynomial.C (1/2:ℂ)*fermionBoundaryCurrent B ε P e θ μ):=by
 rw [Gauge.first_variation,literal_fermion_first B ε P e θ h,
    actual_boson_boundary_derivative,actual_fermion_boundary_derivative]
 simp only [map_add,MvPolynomial.pderiv_C_mul,Finset.sum_add_distrib,Finset.mul_sum]
 abel
#print axioms transfer_first_variation
#print axioms literal_fermion_first
#print axioms actual_boson_boundary_derivative
#print axioms actual_total_derivative
end AdS5CFT4.SUSY.MWAction

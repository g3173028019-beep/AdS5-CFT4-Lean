import AdS5CFT4.Protected.GravitinoTenProduct
/-! Reduction of the actual external vector-spinor row of the IIB
Rarita–Schwinger operator. RR terms from AdS and sphere contribute
+3/(2L) and −5/(2L) respectively to the physical mass coefficient.
The nonzero sphere spinor and its true Dirac eigenvalue are inputs
from the already checked global spinor harmonics, not a mass table. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex
open scoped BigOperators
def fiveDerivative(a:I)(A:VectorJet):V4:=∑b:I,∑c:I,gamma3 a b c *ᵥ A b c
def fiveMass(a:I)(ψ:VectorSpin):V4:=∑c:I,gamma2 a c *ᵥψ c
def AShift(L:ℝ)(ψ:VectorSpin)(A:VectorJet)(b c:I):V4:=
 A b c-(1/(2*(L:ℂ))) • (gLower b *ᵥψ c)
def SShift(L:ℝ)(u:V4)(S:VectorSpin)(i:I):V4:=
 S i+(Complex.I/(2*(L:ℂ))) • (τ i *ᵥ u)
def fiveRS(m:ℂ)(a:I)(ψ:VectorSpin)(A:VectorJet):V4:=fiveDerivative a A+m • fiveMass a ψ
lemma external_RR_sum(a:I)(ψ:VectorSpin):
 (∑b:I,∑c:I,gamma3 a b c *ᵥ(gLower b *ᵥψ c))=(-3:ℂ) • fiveMass a ψ:=by
 simp_rw [Matrix.mulVec_mulVec]
 rw [sum_comm]
 have E(c:I):(∑b:I,(gamma3 a b c*gLower b) *ᵥψ c)=(-3:ℂ) • (gamma2 a c *ᵥψ c):=by
   rw [←Matrix.sum_mulVec,middle_contract,Matrix.smul_mulVec]
 simp_rw [E,←smul_sum]
 rfl
lemma external_shift(L:ℝ)(a:I)(ψ:VectorSpin)(A:VectorJet):
 fiveDerivative a (AShift L ψ A)=fiveDerivative a A+(3/(2*(L:ℂ))) • fiveMass a ψ:=by
 unfold fiveDerivative AShift
 simp_rw [Matrix.mulVec_sub,Matrix.mulVec_smul,sum_sub_distrib,←smul_sum]
 rw [external_RR_sum,smul_smul]
 have E:(1/(2*(L:ℂ)))*(-3)= -(3/(2*(L:ℂ))):=by ring
 rw [E,neg_smul,sub_neg_eq_add]
lemma internal_dirac_shift(L:ℝ)(u:V4)(S:VectorSpin)(e:ℂ)(h:dS S=e • u):
 dS (SShift L u S)=(e+5*Complex.I/(2*(L:ℂ))) • u:=by
 unfold dS SShift
 simp_rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,tau_square,Matrix.one_mulVec,sum_add_distrib]
 rw [show (∑i:I,τ i *ᵥS i)=dS S from rfl,h]
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
 ext i
 simp [Pi.smul_apply,smul_eq_mul,nsmul_eq_mul]
 ring
lemma original_external_split{L:ℝ}(hL:0<L)(u:V4)(S:VectorSpin)(ψ:VectorSpin)(A:VectorJet)(a:I):
 tenExternal L u S ψ A a=
 right (tens u (fiveDerivative a (AShift L ψ A)))+
 Complex.I • right (tens (dS (SShift L u S)) (fiveMass a ψ)):=by
 unfold tenExternal
 simp_rw [killA_read hL,killS_read hL,triple_AAA,triple_ASA]
 change (∑b:I,∑c:I,right (tens u (gamma3 a b c *ᵥAShift L ψ A b c)))+
    (∑i:I,∑c:I,Complex.I • right (tens (τ i *ᵥ SShift L u S i) (gamma2 a c *ᵥψ c)))=_
 rw [show (∑b:I,∑c:I,right (tens u (gamma3 a b c *ᵥAShift L ψ A b c)))=
   right (tens u (fiveDerivative a (AShift L ψ A))) by
   simp_rw [right_tens_sum_a];rfl]
 simp_rw [←smul_sum]
 -- the two factor sums are literal tensor multilinearity.
 have E(i:I):(∑c:I,right (tens (τ i *ᵥ SShift L u S i) (gamma2 a c *ᵥψ c)))=
   right (tens (τ i *ᵥ SShift L u S i) (fiveMass a ψ)):=by
   rw [right_tens_sum_a];rfl
 simp_rw [E,right_tens_sum_s]
 rfl
theorem external_mass_read{L:ℝ}(hL:0<L)(u:V4)(S:VectorSpin)(ψ:VectorSpin)(A:VectorJet)(a:I)
 (e:ℂ)(h:dS S=e • u):
 tenExternal L u S ψ A a=right (tens u (fiveRS (Complex.I*e-1/(L:ℂ)) a ψ A)):=by
 rw [original_external_split hL,external_shift,internal_dirac_shift L u S e h,tens_smul_left,right_smul,smul_smul]
 unfold fiveRS
 ext p;rcases p with p|p
 · simp [right]
 · simp [right,tens,mul_assoc,mul_left_comm,mul_comm,Complex.I_mul_I,sub_eq_add_neg]
   ring_nf
   simp [Complex.I_sq]
   ring
def scaledJet(L:ℝ)(S:VectorSpin):VectorSpin:=fun i=>(1/(L:ℂ)) • S i
lemma scaled_eigen(L:ℝ)(u:V4)(S:VectorSpin)(e:ℂ)(h:dS S=e • u):
 dS (scaledJet L S)=(e/(L:ℂ)) • u:=by
 unfold dS scaledJet
 simp_rw [Matrix.mulVec_smul,←smul_sum]
 rw [show (∑i:I,τ i *ᵥS i)=dS S from rfl,h,smul_smul]
 congr 1;ring
/-- All selected actual positive/negative S5 spinor wave families.
The label heavyU belongs to the dilatino's convention; its
gravitino mass is the *lighter* branch because the RR coefficient
has the opposite sign. -/
theorem physical_light_tower{L:ℝ}(hL:0<L)(k:ℕ)(ψ:VectorSpin)(A:VectorJet)(a:I):
 tenExternal L (heavyU k) (scaledJet L (heavyS k)) ψ A a=0↔
 fiveRS (((k:ℂ)+3/2)/(L:ℂ)) a ψ A=0:=by
 rw [external_mass_read hL _ _ _ _ _ _ (scaled_eigen L _ _ _ (heavy_eigen k)),right_tens_injective _ _ (heavy_nonzero k)]
 have E:Complex.I*(-Complex.I*((k:ℂ)+5/2)/(L:ℂ))-1/(L:ℂ)=((k:ℂ)+3/2)/(L:ℂ):=by
   ring_nf;simp [Complex.I_sq];ring
 rw [E]
theorem physical_heavy_tower{L:ℝ}(hL:0<L)(k:ℕ)(ψ:VectorSpin)(A:VectorJet)(a:I):
 tenExternal L (lightU k) (scaledJet L (lightS k)) ψ A a=0↔
 fiveRS (-((k:ℂ)+7/2)/(L:ℂ)) a ψ A=0:=by
 rw [external_mass_read hL _ _ _ _ _ _ (scaled_eigen L _ _ _ (light_eigen k)),right_tens_injective _ _ (light_nonzero k)]
 have E:Complex.I*(Complex.I*((k:ℂ)+5/2)/(L:ℂ))-1/(L:ℂ)= -((k:ℂ)+7/2)/(L:ℂ):=by
   ring_nf;simp [Complex.I_sq];ring
 rw [E]
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.external_mass_read
#print axioms AdS5CFT4.Protected.Gravitino.physical_light_tower
#print axioms AdS5CFT4.Protected.Gravitino.physical_heavy_tower

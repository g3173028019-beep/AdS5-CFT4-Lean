import AdS5CFT4.SUSY.SingletonPhysicalGenerators
/-! Actual one-site N=4 Poincare supercharges from the
unrestricted oscillator module. In the mixed fixed
a_1,c_3,c_4 sector, Q³ Z=ψ₄, Q⁴ Z=−ψ₃, and the next
same-chirality supercharge turns the other fermion into F⁺.
These real CAR signs determine the finite-color protected
combination independently of the measured anomalous matrix. -/
noncomputable section
open BigOperators Finset
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open Singleton AdS5CFT4.SUSY
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
open MvPolynomial
def clet(a:Fin 4):Multiplet:=ExteriorAlgebra.ι ℂ (rBasis a)
def aa:Bos:=X (.inl (0:Fin 2))
def Zletter:Fock:=(1:Bos) ⊗ₜ[ℂ] (clet 2*clet 3)
def Uletter:Fock:=aa ⊗ₜ[ℂ] clet 2
def Vletter:Fock:=aa ⊗ₜ[ℂ] clet 3
def Fletter:Fock:=(aa*aa) ⊗ₜ[ℂ] 1
lemma c_contract(i j:Fin 4):
 insert (rCovector i) (clet j)=(if i=j then 1 else 0) • (1:Multiplet):=by
 unfold insert clet
 rw [CliffordAlgebra.contractLeft_ι]
 simp [rPairing,Algebra.smul_def,eq_comm]
lemma zz_contract(i:Fin 4):
 insert (rCovector i) (clet 2*clet 3)=
  (if i=2 then 1 else 0) • clet 3-(if i=3 then 1 else 0) • clet 2:=by
 unfold insert clet
 rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι]
 fin_cases i <;> simp [rPairing,mul_smul_comm,Algebra.smul_def]
lemma q2_Z:Q 0 2 Zletter=Vletter:=by
 simp [Zletter,Vletter,Q,Module.End.mul_apply,zz_contract,aa]
lemma q3_Z:Q 0 3 Zletter= -Uletter:=by
 simp [Zletter,Uletter,Q,Module.End.mul_apply,zz_contract,aa,TensorProduct.tmul_neg]
lemma q2_U:Q 0 2 Uletter=Fletter:=by
 simp [Uletter,Fletter,Q,Module.End.mul_apply,c_contract,aa]
lemma q3_V:Q 0 3 Vletter=Fletter:=by
 simp [Vletter,Fletter,Q,Module.End.mul_apply,c_contract,aa]
lemma q2_V:Q 0 2 Vletter=0:=by
 simp [Vletter,Q,Module.End.mul_apply,c_contract]
lemma q3_U:Q 0 3 Uletter=0:=by
 simp [Uletter,Q,Module.End.mul_apply,c_contract]
lemma q2_F:Q 0 2 Fletter=0:=by
 simp [Fletter,Q,Module.End.mul_apply,insert]
lemma q3_F:Q 0 3 Fletter=0:=by
 simp [Fletter,Q,Module.End.mul_apply,insert]
#print axioms q2_Z
#print axioms q3_Z
#print axioms q2_U
#print axioms q3_V
end AdS5CFT4.SUSY.GaugeScalarMixed

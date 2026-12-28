import AdS5CFT4.SUSY.HarmonicPairGenerators
/-! Actual independent diagonal scaling of all two-site oscillator
variables. The center phase will set a,c ↦ z and b ↦ z⁻¹
at one site; no dimension-changing extra oscillator. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open MvPolynomial CliffordAlgebra
open scoped Classical TensorProduct

variable {I : Type*} [DecidableEq I]
def scaleB (d : Bool×I→ℂ) : B I→ₐ[ℂ] B I :=
  aeval (fun i=>C (d i)*X i)
@[simp] lemma scale_X (d : Bool×I→ℂ) (i : Bool×I) :
    scaleB d (X i)=C (d i)*X i := aeval_X _ _

lemma scale_derivative (d : Bool×I→ℂ) (i : Bool×I) (p : B I) :
    pderiv i (scaleB d p)=C (d i)*scaleB d (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleB]
  | add p q hp hq => simp [hp,hq,mul_add]
  | mul_X p j hp =>
    simp only [map_mul,pderiv_mul,scale_X,hp,pderiv_X,Pi.single_apply]
    by_cases h:i=j <;> simp [h,eq_comm] <;> ring

def scaleV (d : Bool×I→ℂ) : FV I→ₗ[ℂ] FV I where
  toFun v q:=d q*v q
  map_add' u v:=by ext q; simp [mul_add]
  map_smul' a v:=by ext q; simp; ring

def scaleF (d : Bool×I→ℂ) : F I→ₐ[ℂ] F I := ExteriorAlgebra.map (scaleV d)

lemma scale_basisV (d : Bool×I→ℂ) (s : Bool) (i : I) :
    scaleV d (basisV s i)=d (s,i) • basisV s i := by
  ext q
  by_cases h:q=(s,i)
  · subst q; simp [scaleV,basisV]
  · simp [scaleV,basisV,h]

lemma scale_cov (d : Bool×I→ℂ) (s : Bool) (i : I) :
    (cov s i).comp (scaleV d)=d (s,i) • cov s i := by ext v;rfl

theorem scale_contract (d : Bool×I→ℂ) (s : Bool) (i : I) (p : F I) :
    contractLeft (cov s i) (scaleF d p) =
      d (s,i) • scaleF d (contractLeft (cov s i) p) := by
  rw [scaleF,actual_contract_natural,scale_cov]
  simp only [map_smul,LinearMap.smul_apply]

def phase (d : Bool×BI→ℂ) (e : Bool×Fin 4→ℂ) : PairOp :=
  TensorProduct.map (scaleB d).toLinearMap (scaleF e).toLinearMap
@[simp] lemma phase_tmul (d : Bool×BI→ℂ) (e : Bool×Fin 4→ℂ) (p : B BI) (v : F (Fin 4)) :
    phase d e (p⊗ₜ[ℂ]v)=scaleB d p⊗ₜ[ℂ]scaleF e v := by simp [phase]

theorem phase_BC (d : Bool×BI→ℂ) (e : Bool×Fin 4→ℂ) (s : Bool) (i : BI) :
    phase d e * BC s i = d (s,i) • (BC s i * phase d e) := by
  apply TensorProduct.ext'
  intro p v
  simp only [Module.End.mul_apply,LinearMap.smul_apply,phase_tmul,BC_tmul,map_mul,
    scale_X,smul_mul_assoc,C_mul',TensorProduct.smul_tmul']

theorem phase_BA (d : Bool×BI→ℂ) (e : Bool×Fin 4→ℂ) (s : Bool) (i : BI) :
    BA s i * phase d e = d (s,i) • (phase d e * BA s i) := by
  apply TensorProduct.ext'
  intro p v
  simp only [Module.End.mul_apply,LinearMap.smul_apply,phase_tmul,BA_tmul,
    scale_derivative,C_mul',TensorProduct.smul_tmul']

theorem phase_FC (d : Bool×BI→ℂ) (e : Bool×Fin 4→ℂ) (s : Bool) (i : Fin 4) :
    phase d e * FC s i = e (s,i) • (FC s i * phase d e) := by
  apply TensorProduct.ext'
  intro p v
  simp only [Module.End.mul_apply,LinearMap.smul_apply,phase_tmul,FC_tmul,map_mul,
    scaleF,ExteriorAlgebra.map_apply_ι,scale_basisV,map_smul,smul_mul_assoc,TensorProduct.tmul_smul]

theorem phase_FA (d : Bool×BI→ℂ) (e : Bool×Fin 4→ℂ) (s : Bool) (i : Fin 4) :
    FA s i * phase d e = e (s,i) • (phase d e * FA s i) := by
  apply TensorProduct.ext'
  intro p v
  simp only [Module.End.mul_apply,LinearMap.smul_apply,phase_tmul,FA_tmul,
    scale_contract,TensorProduct.tmul_smul]

#print axioms phase_BC
#print axioms phase_BA
#print axioms phase_FC
#print axioms phase_FA
end AdS5CFT4.SUSY.HarmonicPair

import AdS5CFT4.SUSY.HarmonicPairExteriorRotation
import AdS5CFT4.SUSY.SingletonCanonicalAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Map
/-! Two actual sites: full bosonic Bargmann polynomial times full
Grassmann Fock, with simultaneous real SO(2) site rotation. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open MvPolynomial
open scoped Classical TensorProduct
abbrev BI := Singleton.Canonical.BI
abbrev SI := Singleton.Canonical.SI
abbrev PairFock := B BI ⊗[ℂ] F (Fin 4)
abbrev PairOp := Module.End ℂ PairFock

def T (θ : ℝ) : PairOp :=
  TensorProduct.map (rotB (I:=BI) θ).toLinearMap (rotF (I:=Fin 4) θ).toLinearMap

def BC (s : Bool) (i : BI) : PairOp :=
  TensorProduct.map (LinearMap.mulLeft ℂ (X (s,i):B BI)) LinearMap.id
def BA (s : Bool) (i : BI) : PairOp :=
  TensorProduct.map (pderiv (R:=ℂ) (s,i)).toLinearMap LinearMap.id
def FC (s : Bool) (i : Fin 4) : PairOp :=
  TensorProduct.map LinearMap.id (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (basisV s i)))
def FA (s : Bool) (i : Fin 4) : PairOp :=
  TensorProduct.map LinearMap.id (CliffordAlgebra.contractLeft (cov s i))

@[simp] lemma T_tmul (θ : ℝ) (p : B BI) (q : F (Fin 4)) :
  T θ (p⊗ₜ[ℂ]q)=rotB θ p⊗ₜ[ℂ]rotF θ q := by simp [T]
@[simp] lemma BC_tmul (s : Bool) (i : BI) (p : B BI) (q : F (Fin 4)) :
  BC s i (p⊗ₜ[ℂ]q)=(X (s,i)*p)⊗ₜ[ℂ]q := by simp [BC]
@[simp] lemma BA_tmul (s : Bool) (i : BI) (p : B BI) (q : F (Fin 4)) :
  BA s i (p⊗ₜ[ℂ]q)=pderiv (s,i) p⊗ₜ[ℂ]q := by simp [BA]
@[simp] lemma FC_tmul (s : Bool) (i : Fin 4) (p : B BI) (q : F (Fin 4)) :
  FC s i (p⊗ₜ[ℂ]q)=p⊗ₜ[ℂ](ExteriorAlgebra.ι ℂ (basisV s i)*q) := by simp [FC]
@[simp] lemma FA_tmul (s : Bool) (i : Fin 4) (p : B BI) (q : F (Fin 4)) :
  FA s i (p⊗ₜ[ℂ]q)=p⊗ₜ[ℂ]CliffordAlgebra.contractLeft (cov s i) q := by simp [FA]

theorem creator_bos_rotation (θ : ℝ) (s : Bool) (i : BI) :
  T θ*BC s i=w θ s false • (BC false i*T θ)+w θ s true • (BC true i*T θ) := by
  apply TensorProduct.ext'
  intro p v
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    T_tmul,BC_tmul,map_mul,rotB_X,bx,add_mul]
  simp only [smul_mul_assoc,MvPolynomial.C_mul',TensorProduct.add_tmul,TensorProduct.smul_tmul']

theorem annihilator_bos_rotation (θ : ℝ) (t : Bool) (i : BI) :
  BA t i*T θ=w θ false t • (T θ*BA false i)+w θ true t • (T θ*BA true i) := by
  apply TensorProduct.ext'
  intro p v
  simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,T_tmul,BA_tmul,
    actual_boson_chain,MvPolynomial.C_mul',TensorProduct.add_tmul,TensorProduct.smul_tmul']

theorem creator_ferm_rotation (θ : ℝ) (s : Bool) (i : Fin 4) :
  T θ*FC s i=w θ s false • (FC false i*T θ)+w θ s true • (FC true i*T θ) := by
  apply TensorProduct.ext'
  intro p v
  simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,T_tmul,FC_tmul,
    map_mul,rotF,ExteriorAlgebra.map_apply_ι,actual_basis_rot,map_add,map_smul,
    add_mul,smul_mul_assoc,TensorProduct.tmul_add,TensorProduct.tmul_smul]

theorem annihilator_ferm_rotation (θ : ℝ) (t : Bool) (i : Fin 4) :
  FA t i*T θ=w θ false t • (T θ*FA false i)+w θ true t • (T θ*FA true i) := by
  apply TensorProduct.ext'
  intro p v
  simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,T_tmul,FA_tmul,
    actual_fermion_chain,TensorProduct.tmul_add,TensorProduct.tmul_smul]

#print axioms creator_bos_rotation
#print axioms annihilator_bos_rotation
#print axioms creator_ferm_rotation
#print axioms annihilator_ferm_rotation
end AdS5CFT4.SUSY.HarmonicPair

import AdS5CFT4.SUSY.HarmonicPairBosRotation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
/-! Actual fermionic Berezin derivative covariance under two-site
rotation, on the whole exterior algebra and arbitrary degrees. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical
open CliffordAlgebra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem actual_contract_natural (L : V →ₗ[ℂ] W) (φ : W →ₗ[ℂ] ℂ)
    (p : ExteriorAlgebra ℂ V) :
    CliffordAlgebra.contractLeft φ (ExteriorAlgebra.map L p) =
      ExteriorAlgebra.map L (CliffordAlgebra.contractLeft (φ.comp L) p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap a => simp [contractLeft_algebraMap]
  | add p q hp hq => simp [hp,hq]
  | ι_mul p v hp =>
    change contractLeft φ (ExteriorAlgebra.map L (ExteriorAlgebra.ι ℂ v*p)) =
      ExteriorAlgebra.map L (contractLeft (φ.comp L) (ExteriorAlgebra.ι ℂ v*p))
    rw [map_mul,ExteriorAlgebra.map_apply_ι,contractLeft_ι_mul,
      contractLeft_ι_mul,map_sub,map_smul,map_mul,ExteriorAlgebra.map_apply_ι,hp]
    rfl

variable {I : Type*} [DecidableEq I]
abbrev FV (I : Type*) := Bool×I → ℂ
abbrev F (I : Type*) := ExteriorAlgebra ℂ (FV I)

def basisV (p : Bool) (i : I) : FV I := fun q => if q=(p,i) then 1 else 0
def cov (p : Bool) (i : I) : FV I →ₗ[ℂ] ℂ := LinearMap.proj (p,i)

def rotV (θ : ℝ) : FV I →ₗ[ℂ] FV I where
  toFun v q := w θ false q.1 * v (false,q.2)+w θ true q.1*v (true,q.2)
  map_add' u v := by ext q; simp; ring
  map_smul' a v := by ext q; simp; ring

def rotF (θ : ℝ) : F I →ₐ[ℂ] F I := ExteriorAlgebra.map (rotV θ)

lemma actual_basis_rot (θ : ℝ) (p : Bool) (i : I) :
  rotV θ (basisV p i) =
    w θ p false • basisV false i + w θ p true • basisV true i := by
  ext ⟨q,j⟩
  cases p <;> cases q <;> by_cases h:j=i <;> simp [basisV,rotV,h]

lemma cov_comp_rot (θ : ℝ) (t : Bool) (i : I) :
    (cov t i).comp (rotV θ) = w θ false t • cov false i+w θ true t • cov true i := by
  ext v; rfl

theorem actual_fermion_chain (θ : ℝ) (t : Bool) (i : I) (p : F I) :
    contractLeft (cov t i) (rotF θ p) =
       w θ false t • rotF θ (contractLeft (cov false i) p)+
       w θ true t • rotF θ (contractLeft (cov true i) p) := by
  rw [rotF,actual_contract_natural,cov_comp_rot]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]

#print axioms actual_contract_natural
#print axioms actual_basis_rot
#print axioms actual_fermion_chain
end AdS5CFT4.SUSY.HarmonicPair

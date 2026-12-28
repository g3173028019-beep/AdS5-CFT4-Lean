import AdS5CFT4.SUSY.HarmonicPairCenterPhase
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
/-! Genuine occupation basis of the physical two-site oscillator
space. An actual diagonal scale acts multiplicatively on the
Bargmann exponents and on each measured occupied fermionic mode. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open MvPolynomial Finset
open scoped Classical TensorProduct

local instance : LinearOrder (Bool×Fin 4) := LinearOrder.lift' (Fintype.equivFin (Bool×Fin 4)) (Fintype.equivFin _).injective

abbrev Occ := (Bool×BI→₀ℕ) × Finset (Bool×Fin 4)
def exteriorBasis : Module.Basis (Finset (Bool×Fin 4)) ℂ (F (Fin 4)) :=
  (Pi.basisFun ℂ (Bool×Fin 4)).ExteriorAlgebra

def basis : Module.Basis Occ ℂ PairFock :=
  (MvPolynomial.basisMonomials (Bool×BI) ℂ).tensorProduct exteriorBasis

def readFer (s : Finset (Bool×Fin 4)) : Fin s.card → Bool×Fin 4 :=
    Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm s).2

def bWeight (d : Bool×BI→ℂ) (m : Bool×BI→₀ℕ) : ℂ :=
    ∏ q ∈ m.support, d q ^ m q

def fWeight (e : Bool×Fin 4→ℂ) (s : Finset (Bool×Fin 4)) : ℂ :=
    ∏ k : Fin s.card, e (readFer s k)

lemma b_monomial_scale (d : Bool×BI→ℂ) (m : Bool×BI→₀ℕ) :
    scaleB d (monomial m 1)=bWeight d m • monomial m 1 := by
  rw [monic_monomial_eq]
  simp only [Finsupp.prod, map_prod,map_pow,scale_X,mul_pow,prod_mul_distrib,bWeight]
  simp_rw [← map_pow]
  rw [← map_prod,C_mul']

lemma base_coordinate (p : Bool×Fin 4) :
    (Pi.basisFun ℂ (Bool×Fin 4)) p = basisV p.1 p.2 := by
  rw [Pi.basisFun_apply]
  funext q
  by_cases h:q=p
  · subst q; simp [basisV]
  · simp [basisV,Pi.single_apply,h,Ne.symm h]

lemma fer_basis_read (s : Finset (Bool×Fin 4)) :
    exteriorBasis s=ExteriorAlgebra.ιMulti ℂ s.card (fun k => basisV (readFer s k).1 (readFer s k).2) := by
  rw [exteriorBasis,ExteriorAlgebra.basis_apply]
  apply congrArg (ExteriorAlgebra.ιMulti ℂ s.card)
  funext k
  change (Pi.basisFun ℂ (Bool×Fin 4)) (readFer s k) = _
  exact base_coordinate (readFer s k)


lemma f_exterior_scale (e : Bool×Fin 4→ℂ) (s : Finset (Bool×Fin 4)) :
    scaleF e (exteriorBasis s)=fWeight e s • exteriorBasis s := by
  rw [fer_basis_read,scaleF,ExteriorAlgebra.map_apply_ιMulti]
  change ExteriorAlgebra.ιMulti ℂ s.card (fun k => scaleV e (basisV (readFer s k).1 (readFer s k).2)) = _
  simp_rw [scale_basisV]
  exact (ExteriorAlgebra.ιMulti ℂ s.card).map_smul_univ _ _

theorem actual_phase_diagonal (d : Bool×BI→ℂ) (e : Bool×Fin 4→ℂ) (o : Occ) :
    phase d e (basis o)=(bWeight d o.1*fWeight e o.2) • basis o := by
  obtain ⟨m,s⟩:=o
  have H : basis (m,s) = monomial m (1:ℂ)⊗ₜ[ℂ]exteriorBasis s := by unfold basis; simp
  rw [H]
  rw [phase_tmul,b_monomial_scale,f_exterior_scale,TensorProduct.tmul_smul]
  simp only [Prod.fst,Prod.snd,TensorProduct.smul_tmul',smul_smul,mul_comm (fWeight e s) (bWeight d m)]

#print axioms actual_phase_diagonal
end AdS5CFT4.SUSY.HarmonicPair

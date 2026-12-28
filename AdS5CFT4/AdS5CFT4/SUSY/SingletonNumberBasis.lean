import AdS5CFT4.SUSY.SingletonOscillators
import AdS5CFT4.SUSY.RMultiplet
import AdS5CFT4.SUSY.AnalyticWardEuler
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Actual full oscillator occupation basis, including arbitrary
bosonic derivatives. The fermionic Euler action is the previously
proved true exterior-degree operation, not a degree assigned to
an abstract list of states. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open MvPolynomial Finset
open scoped TensorProduct

abbrev Occupation:=(BI→₀ℕ)×Finset (Fin 4)
def basis:Module.Basis Occupation ℂ Fock:=
 (MvPolynomial.basisMonomials BI ℂ).tensorProduct oneParticleBasis

theorem basis_read(m:BI→₀ℕ)(s:Finset (Fin 4)):
 basis (m,s)=monomial m 1 ⊗ₜ[ℂ] oneParticleBasis s:=by
 unfold basis;simp

def bosNum(i:BI):Op:=bCreate i*bAnnih i
def na(m:BI→₀ℕ):ℕ:=∑ i:Fin 2,m (.inl i)
def nb(m:BI→₀ℕ):ℕ:=∑ i:Fin 2,m (.inr i)
def aTotal:Op:=∑i:Fin 2,bosNum (.inl i)
def bTotal:Op:=∑i:Fin 2,bosNum (.inr i)
def cTotal:Op:=∑i:Fin 4,fCreate i*fAnnih i

theorem bosNum_read(i:BI)(m:BI→₀ℕ)(s:Finset (Fin 4)):
 bosNum i (basis (m,s))=(m i:ℂ) • basis (m,s):=by
 rw [basis_read]
 simp only [bosNum,Module.End.mul_apply,bAnnih_tmul,bCreate_tmul]
 rw [X_mul_pderiv_monomial]
 simp [TensorProduct.smul_tmul',Nat.cast_smul_eq_nsmul]

theorem cTotal_tmul(p:Bos)(v:Multiplet):
 cTotal (p ⊗ₜ[ℂ] v)=p ⊗ₜ[ℂ] (AnalyticWard.euler v):=by
 unfold cTotal
 simp only [LinearMap.sum_apply,Module.End.mul_apply,fAnnih_tmul,fCreate_tmul]
 rw [←TensorProduct.tmul_sum,AnalyticWard.euler_apply]
 rfl

theorem cTotal_read(m:BI→₀ℕ)(s:Finset (Fin 4)):
 cTotal (basis (m,s))=(s.card:ℂ) • basis (m,s):=by
 rw [basis_read,cTotal_tmul]
 have H:AnalyticWard.euler (oneParticleBasis s)=(s.card:ℂ) • oneParticleBasis s:=
  AnalyticWard.euler_basis (R:=ℂ) s
 rw [H,TensorProduct.tmul_smul]

theorem aTotal_read(m:BI→₀ℕ)(s:Finset (Fin 4)):
 aTotal (basis (m,s))=(na m:ℂ) • basis (m,s):=by
 unfold aTotal na
 simp only [LinearMap.sum_apply,bosNum_read,←sum_smul,Nat.cast_sum]

theorem bTotal_read(m:BI→₀ℕ)(s:Finset (Fin 4)):
 bTotal (basis (m,s))=(nb m:ℂ) • basis (m,s):=by
 unfold bTotal nb
 simp only [LinearMap.sum_apply,bosNum_read,←sum_smul,Nat.cast_sum]

/-- The actual Beisert (4.13) dimension and central charge.
A positive physical scalar occurs at empty bosonic occupation
but fermionic degree two, not at the auxiliary oscillator vacuum. -/
def energy:Op:=1+(1/2:ℂ) • (aTotal+bTotal)
def central:Op:=1-(1/2:ℂ) • aTotal+(1/2:ℂ) • bTotal-(1/2:ℂ) • cTotal

def dim(m:BI→₀ℕ):ℂ:=1+((na m:ℂ)+nb m)/2
def charge(m:BI→₀ℕ)(s:Finset (Fin 4)):ℂ:=
 1-((na m:ℂ)-nb m+s.card)/2

theorem energy_read(m:BI→₀ℕ)(s:Finset (Fin 4)):
 energy (basis (m,s))=dim m • basis (m,s):=by
 change basis (m,s)+(1/2:ℂ) • (aTotal (basis (m,s))+bTotal (basis (m,s)))=
   dim m • basis (m,s)
 rw [aTotal_read,bTotal_read,←add_smul,smul_smul]
 nth_rw 1 [←one_smul ℂ (basis (m,s))]
 rw [←add_smul]
 congr 1
 unfold dim;ring

theorem central_read(m:BI→₀ℕ)(s:Finset (Fin 4)):
 central (basis (m,s))=charge m s • basis (m,s):=by
 change basis (m,s)-(1/2:ℂ) • aTotal (basis (m,s))+
   (1/2:ℂ) • bTotal (basis (m,s))-(1/2:ℂ) • cTotal (basis (m,s))=
     charge m s • basis (m,s)
 rw [aTotal_read,bTotal_read,cTotal_read,smul_smul,smul_smul,smul_smul]
 nth_rw 1 [←one_smul ℂ (basis (m,s))]
 rw [←sub_smul,←add_smul,←sub_smul]
 congr 1
 unfold charge;ring

def physical:Fock→Prop:=fun v=>central v=0
def legal(m:BI→₀ℕ)(s:Finset (Fin 4)):Prop:=na m+s.card=nb m+2

theorem charge_zero_iff(m:BI→₀ℕ)(s:Finset (Fin 4)):
 charge m s=0 ↔ legal m s:=by
 unfold charge legal
 constructor
 · intro H
   have T:=congrArg Complex.re H
   simp at T
   exact_mod_cast (show (na m:ℝ)+(s.card:ℝ)=(nb m:ℝ)+2 by linarith)
 · intro H
   have T:(na m:ℂ)+s.card=(nb m:ℂ)+2:=by exact_mod_cast H
   linear_combination -T/2

theorem legal_basis(m:BI→₀ℕ)(s:Finset (Fin 4)):
 physical (basis (m,s)) ↔ legal m s:=by
 unfold physical
 rw [central_read,smul_eq_zero]
 simp only [(basis.ne_zero (m,s)),or_false]
 exact charge_zero_iff m s

#print axioms basis_read
#print axioms bosNum_read
#print axioms cTotal_read
#print axioms central_read
#print axioms legal_basis
end AdS5CFT4.SUSY.Singleton

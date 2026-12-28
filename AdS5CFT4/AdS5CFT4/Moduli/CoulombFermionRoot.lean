import AdS5CFT4.Moduli.CoulombVectorFourier
import AdS5CFT4.Moduli.CoulombHessian
import AdS5CFT4.SUSY.ClassicalSYMFermionJet
import AdS5CFT4.SUSY.DInstantonEuclideanSlash
/-! Actual adjoint gaugino Yukawa operator on arbitrary finite
diagonal commuting scalar positions. The odd coefficient vectors
are the original exterior-algebra-valued variables; the displayed
root extraction acts on those coefficients before quadratic products.
No independently assigned W fermion mass replaces the Yukawa term. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion
open Gauge Matrix Complex Finset SUSY.ClassicalSYM SUSY.IIBSpin
open scoped BigOperators

def compactVacuum {N:ℕ}(x:Positions N):Gauge.Bosons N ℂ:=
    pack (fun _=>0) (fun I=>diagonal (fun a=> -Complex.I*(x a I:ℂ)))

theorem actual_odd_diag_entry {N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V]
    (b:Fin N→ℂ)(Z:OddColor N V)(i j:Fin N):
    oddComm (diagonal b) Z i j=(b i-b j) • Z i j:=by
  change ((∑k:Fin N,diagonal b i k • Z k j)-(∑k:Fin N,diagonal b k j • Z i k))=_
  simp only [Matrix.diagonal_apply,ite_smul,zero_smul]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq]
  simp [sub_smul]

theorem actual_yukawa_root {N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V]
    (x:Positions N)(ψ:OddSpin N V)(I:ScalarLabel)(s:S32)(a b:Fin N):
    adjointOdd (compactVacuum x (.inr I)) ψ s a b=
      (-Complex.I*(displacement x a b I:ℂ)) • ψ s a b:=by
  change oddComm (diagonal (fun a=> -Complex.I*(x a I:ℂ))) (ψ s) a b=_
  rw [actual_odd_diag_entry]
  congr 1
  unfold displacement
  push_cast;ring

/-- Real four-momentum covector; the remaining six numbers come only
from the original scalar-color commutator, not derivatives in physical
extra coordinates. -/
def tenCoeff(p:Space→ℝ)(d:ScalarLabel→ℝ)(i:I10):ℝ:=
    Sum.elim p (fun I=> -d I) (labelEquiv i)
def lorentzSlash(q:I10→ℝ):M32:=∑i:I10,(q i:ℂ) • g10 i

def fourierJets {N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V]
    (p:Space→ℝ)(ψ:OddSpin N V):FermionJet N V:=
    fun i=>Sum.elim (fun μ=>(Complex.I*(p μ:ℂ)) • ψ) (fun _=>0) (labelEquiv i)

theorem actual_cov_root {N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V]
    (x:Positions N)(p:Space→ℝ)(ψ:OddSpin N V)(i:I10)(s:S32)(a b:Fin N):
    covJet (compactVacuum x) ψ (fourierJets p ψ) i s a b=
      (Complex.I*(tenCoeff p (displacement x a b) i:ℂ)) • ψ s a b:=by
  unfold covJet fourierJets tenCoeff
  cases h:labelEquiv i with
  | inl μ=>
    have Z:adjointOdd (compactVacuum x (.inl μ)) ψ s a b=0:=by
      change oddComm (0:EvenColor N ℂ) (ψ s) a b=0
      simp [oddComm,leftOdd,rightOdd]
    simp [Z,h]
  | inr I=>
    simp only [Sum.elim_inr,zero_add]
    change adjointOdd (compactVacuum x (.inr I)) ψ s a b = (Complex.I*((-displacement x a b I:ℝ):ℂ)) • ψ s a b
    rw [actual_yukawa_root,Complex.ofReal_neg]
    congr 1;ring

theorem actual_Dirac_root {N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V]
    (x:Positions N)(p:Space→ℝ)(ψ:OddSpin N V)(s:S32)(a b:Fin N):
    SUSY.ClassicalSYM.dirac (compactVacuum x) ψ (fourierJets p ψ) s a b=
      ∑t:S32,(Complex.I • lorentzSlash (tenCoeff p (displacement x a b))) s t • ψ t a b:=by
  unfold SUSY.ClassicalSYM.dirac spinAct
  simp only [Finset.sum_apply,Matrix.sum_apply,Matrix.smul_apply,spinGamma,Matrix.map_apply,
    Algebra.algebraMap_self_apply,actual_cov_root,smul_smul,lorentzSlash]
  rw [Finset.sum_comm]
  simp_rw [Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul,mul_comm]

def lorentzNorm(q:I10→ℝ):ℂ:=∑i:I10,sig10 i*(q i:ℂ)^2

theorem actual_lorentz_slash_square(q:I10→ℝ):
    lorentzSlash q*lorentzSlash q=lorentzNorm q • (1:M32):=by
  have P:lorentzSlash q*lorentzSlash q=∑i:I10,∑j:I10,((q i:ℂ)*(q j:ℂ)) • (g10 i*g10 j):=by
    unfold lorentzSlash
    simp only [Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have H:lorentzSlash q*lorentzSlash q+lorentzSlash q*lorentzSlash q=
      (2*lorentzNorm q) • (1:M32):=by
    rw [P]
    have E:(∑i:I10,∑j:I10,((q i:ℂ)*(q j:ℂ)) • (g10 i*g10 j))=
        ∑i:I10,∑j:I10,((q i:ℂ)*(q j:ℂ)) • (g10 j*g10 i):=by
      rw [Finset.sum_comm];simp [mul_comm]
    nth_rw 2 [E]
    rw [←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib,←smul_add,cliff10,smul_ite,smul_zero,smul_smul]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [←Finset.sum_smul]
    congr 1
    unfold lorentzNorm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;ring
  apply Matrix.ext;intro i j
  have E:=congrArg (fun M:M32=>M i j) H
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at E ⊢
  linear_combination E/2

theorem actual_label_signature(i:I10):sig10 i=
    Sum.elim (fun μ:Space=>(ScalarPhoton.eta μ:ℂ)) (fun _:ScalarLabel=>1) (labelEquiv i):=by
  cases i with
  | inl i=>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · have E:labelEquiv (.inl (Fin.last 4))=.inr 0:=by
        change (Fin.lastCases (motive:=fun _=>Label) (Sum.inr 0) (fun μ=>Sum.inl μ) (Fin.last 4))=Sum.inr 0
        rw [Fin.lastCases_last]
      rw [E]
      norm_num [sig10]
    · have E:labelEquiv (.inl j.castSucc)=.inl j:=by
        change (Fin.lastCases (motive:=fun _=>Label) (Sum.inr 0) (fun μ=>Sum.inl μ) j.castSucc)=Sum.inl j
        rw [Fin.lastCases_castSucc]
      rw [E]
      fin_cases j <;> norm_num [sig10,ScalarPhoton.eta]
  | inr i=> rfl

theorem physical_lorentz_norm(p:Space→ℝ)(d:ScalarLabel→ℝ):
    lorentzNorm (tenCoeff p d)=((ScalarPhoton.mdot p p+massSq d:ℝ):ℂ):=by
  unfold lorentzNorm
  simp_rw [actual_label_signature,tenCoeff]
  rw [Equiv.sum_comp labelEquiv (fun l:Label=>
    Sum.elim (fun μ:Space=>(ScalarPhoton.eta μ:ℂ)) (fun _:ScalarLabel=>1) l*
     ((Sum.elim p (fun I=> -d I) l:ℝ):ℂ)^2)]
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  unfold ScalarPhoton.mdot massSq
  push_cast
  congr 1
  · apply sum_congr rfl; intro i _; ring
  · apply sum_congr rfl; intro i _; ring

theorem actual_W_fermion_mass_square(p:Space→ℝ)(d:ScalarLabel→ℝ):
    lorentzSlash (tenCoeff p d)*lorentzSlash (tenCoeff p d)=
      ((ScalarPhoton.mdot p p+massSq d:ℝ):ℂ) • (1:M32):=by
  rw [actual_lorentz_slash_square,physical_lorentz_norm]

theorem actual_W_fermion_dispersion(p:Space→ℝ)(d:ScalarLabel→ℝ){v:V32}(vn:v≠0)
    (h:lorentzSlash (tenCoeff p d)*ᵥv=0):
    ScalarPhoton.mdot p p+massSq d=0:=by
  have E:=congrArg (fun u:V32=>lorentzSlash (tenCoeff p d)*ᵥu) h
  rw [Matrix.mulVec_mulVec,actual_W_fermion_mass_square,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at E
  exact_mod_cast (smul_eq_zero.mp E).resolve_right vn

#print axioms actual_yukawa_root
#print axioms actual_Dirac_root
#print axioms actual_W_fermion_mass_square
#print axioms actual_W_fermion_dispersion
end AdS5CFT4.Moduli.CoulombFermion

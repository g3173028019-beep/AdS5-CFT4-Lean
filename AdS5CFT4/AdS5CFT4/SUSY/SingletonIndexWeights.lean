import AdS5CFT4.SUSY.SingletonIndexQuotient
import AdS5CFT4.SUSY.IndexBPSLetters
/-! Match the actual oscillator cohomology Hamiltonian to the
original SCI charge convention. The exterior singleton realizes
negative spinW on the degree-one gaugino, and the complementary
degree-three weights are positive spinW. No imposed gap filter. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
open AdS5CFT4.SUSY.IndexQ
def e2(t:Occupation):ℤ:=2+(na t.1:ℤ)+(nb t.1:ℤ)
def jLeft2(t:Occupation):ℤ:=(t.1 (.inl 0):ℤ)-(t.1 (.inl 1):ℤ)
def jRight2(t:Occupation):ℤ:=(t.1 (.inr 0):ℤ)-(t.1 (.inr 1):ℤ)
def rCharge(t:Occupation)(k:Fin 3):ℤ:=∑a∈t.2,-spinW a k
def rOperator(k:Fin 3):Op:=∑a:Fin 4,(-(spinW a k:ℂ)) • R a a
def jLeftOp:Op:=bosNum (.inl 0)-bosNum (.inl 1)
def jRightOp:Op:=bosNum (.inr 0)-bosNum (.inr 1)
lemma rEigen_full(t:Occupation)(k:Fin 3):
 (∑a:Fin 4,(-(spinW a k:ℂ))*rEig a t.2)=(rCharge t k:ℂ):=by
 unfold rEig rCharge
 simp_rw [mul_sub,Finset.sum_sub_distrib]
 rw [←Finset.sum_mul]
 have H:(∑a:Fin 4,-(spinW a k:ℂ))=0:=by
  rw [Finset.sum_neg_distrib]
  have W:(∑a:Fin 4,(spinW a k:ℂ))=0:=by exact_mod_cast trace_spin k
  rw [W,neg_zero]
 rw [H,zero_mul,sub_zero]
 push_cast
 simp_rw [mul_ite,mul_one,mul_zero]
 rw [←Finset.sum_filter]
 congr 1
 ext a;simp
theorem r_charge_read(t:Occupation)(k:Fin 3):rOperator k (basis t)=(rCharge t k:ℂ) • basis t:=by
 rcases t with ⟨m,s⟩
 unfold rOperator
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,Rdiag_read,smul_smul,←Finset.sum_smul]
 rw [rEigen_full (m,s)]
theorem left_charge_read(t:Occupation):jLeftOp (basis t)=(jLeft2 t:ℂ) • basis t:=by
 rcases t with ⟨m,s⟩
 unfold jLeftOp jLeft2
 rw [LinearMap.sub_apply,bosNum_read,bosNum_read]
 push_cast
 exact (sub_smul (m (.inl 0):ℂ) (m (.inl 1):ℂ) (basis (m,s))).symm
theorem right_charge_read(t:Occupation):jRightOp (basis t)=(jRight2 t:ℂ) • basis t:=by
 rcases t with ⟨m,s⟩
 unfold jRightOp jRight2
 rw [LinearMap.sub_apply,bosNum_read,bosNum_read]
 push_cast
 exact (sub_smul (m (.inr 0):ℂ) (m (.inr 1):ℂ) (basis (m,s))).symm
theorem energy2_read(t:Occupation):(2:ℂ) • energy (basis t)=(e2 t:ℂ) • basis t:=by
 rcases t with ⟨m,s⟩
 rw [energy_read,smul_smul]
 congr 1
 unfold e2 dim
 push_cast;ring
lemma sum_rCharge(t:Occupation):∑k:Fin 3,rCharge t k=
 (t.2.card:ℤ)-4*(if 0∈t.2 then 1 else 0):=by
 unfold rCharge
 rw [Finset.sum_comm]
 have H(a:Fin 4):∑k:Fin 3,-spinW a k=1-(if a=0 then (4:ℤ) else 0):=by fin_cases a <;>decide
 simp_rw [H]
 rw [Finset.sum_sub_distrib]
 simp
def actualGap(t:Occupation):ℤ:=e2 t-2*jLeft2 t-∑k:Fin 3,rCharge t k
theorem gap_read(t:Occupation)(ht:legal t.1 t.2):actualGap t=4*(hEig t:ℤ):=by
 unfold actualGap e2 jLeft2 hEig
 rw [sum_rCharge]
 have H:(na t.1:ℤ)+(t.2.card:ℤ)=(nb t.1:ℤ)+2:=by exact_mod_cast ht
 unfold na at *
 rw [Fin.sum_univ_two] at *
 by_cases S:0∈t.2 <;>simp [S] <;>omega
#print axioms r_charge_read
#print axioms left_charge_read
#print axioms right_charge_read
#print axioms energy2_read
#print axioms gap_read
end AdS5CFT4.SUSY.Singleton.IndexDifferential

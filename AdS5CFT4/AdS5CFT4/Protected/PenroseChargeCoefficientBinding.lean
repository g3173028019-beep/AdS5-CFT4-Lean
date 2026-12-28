import AdS5CFT4.Protected.PenroseNullLaplacian
import AdS5CFT4.Protected.PenroseChargeHarmonicInverse
import Mathlib.LinearAlgebra.Finsupp.LSum
noncomputable section
namespace AdS5CFT4.Protected.PenroseCharge
open MvPolynomial Finset
open scoped Classical
abbrev E2:=Fin 2→₀ℕ
abbrev E4:=Fin 4→₀ℕ
abbrev Q:=MvPolynomial (Fin 2) T
def expSplit:(A→₀ℕ)≃+(E2×E4):=(Finsupp.domCongr (finSumFinEquiv (m:=2) (n:=4)).symm).trans Finsupp.sumFinsuppAddEquivProdFinsupp
def join(m:E2)(d:E4):A→₀ℕ:=expSplit.symm (m,d)
def c6 : P≃ₗ[ℂ] ((A→₀ℕ)→₀ℂ):=AddMonoidAlgebra.coeffLinearEquiv ℂ
def c4 : T≃ₗ[ℂ] (E4→₀ℂ):=AddMonoidAlgebra.coeffLinearEquiv ℂ
def c2 : Q≃ₗ[ℂ] (E2→₀T):=AddMonoidAlgebra.coeffLinearEquiv ℂ
def split:P≃ₗ[ℂ]Q := c6.trans ((Finsupp.domLCongr expSplit.toEquiv).trans ((Finsupp.curryLinearEquiv ℂ).trans ((Finsupp.mapRange.linearEquiv c4.symm).trans c2.symm)))
lemma split_coeff(p:P)(m:E2)(d:E4):((split p).coeff m).coeff d=p.coeff (join m d):=by
 change (Finsupp.domCongr expSplit.toEquiv p.coeff) (m,d)=p.coeff (join m d)
 simp [join,Finsupp.domCongr,Finsupp.equivMapDomain_apply]
lemma join_left(m:E2)(d:E4)(i:Fin 2):join m d (Fin.castAdd 4 i)=m i:=by
 simp [join,expSplit,Finsupp.domCongr_symm,Finsupp.equivMapDomain_apply]
 rw [finSumFinEquiv_symm_apply_castAdd];rfl
lemma join_right(m:E2)(d:E4)(i:Fin 4):join m d (Fin.natAdd 2 i)=d i:=by
 simp [join,expSplit,Finsupp.domCongr_symm,Finsupp.equivMapDomain_apply]
 rw [finSumFinEquiv_symm_apply_natAdd];rfl
lemma join_add(m u:E2)(d v:E4):join (m+u) (d+v)=join m d+join u v:=by exact expSplit.symm.map_add (m,d) (u,v)
lemma join_singleL(i:Fin 2)(n:ℕ):join (Finsupp.single i n) 0=Finsupp.single (Fin.castAdd 4 i) n:=by
 apply Finsupp.ext;intro j
 obtain ⟨k,rfl⟩:∃k:Fin 2⊕Fin 4,finSumFinEquiv k=j:=(finSumFinEquiv (m:=2) (n:=4)).surjective j
 cases k with
 | inl k=>rw [finSumFinEquiv_apply_left,join_left];simp [Finsupp.single_apply,Fin.ext_iff]
 | inr k=>rw [finSumFinEquiv_apply_right,join_right];simp [Finsupp.single_apply,Fin.ext_iff] <;>omega
lemma join_singleR(i:Fin 4)(n:ℕ):join 0 (Finsupp.single i n)=Finsupp.single (Fin.natAdd 2 i) n:=by
 apply Finsupp.ext;intro j
 obtain ⟨k,rfl⟩:∃k:Fin 2⊕Fin 4,finSumFinEquiv k=j:=(finSumFinEquiv (m:=2) (n:=4)).surjective j
 cases k with
 | inl k=>rw [finSumFinEquiv_apply_left,join_left];simp [Finsupp.single_apply,Fin.ext_iff] <;>omega
 | inr k=>rw [finSumFinEquiv_apply_right,join_right];simp [Finsupp.single_apply,Fin.ext_iff]
lemma join_shiftL(m:E2)(d:E4)(i:Fin 2)(n:ℕ):join (m+Finsupp.single i n) d=join m d+Finsupp.single (Fin.castAdd 4 i) n:=by
 simpa only [add_zero,join_singleL] using join_add m (Finsupp.single i n) d 0
lemma join_shiftR(m:E2)(d:E4)(i:Fin 4)(n:ℕ):join m (d+Finsupp.single i n)=join m d+Finsupp.single (Fin.natAdd 2 i) n:=by
 simpa only [add_zero,join_singleR] using join_add m 0 d (Finsupp.single i n)
lemma tt_coeff(f:T)(d:E4)(i:Fin 4):
 (pderiv i (pderiv i f)).coeff d=((d i:ℂ)+1)*((d i:ℂ)+2)*f.coeff (d+Finsupp.single i 2):=by
 rw [coeff_pderiv,coeff_pderiv]
 rw [show d+Finsupp.single i 1+Finsupp.single i 1=d+Finsupp.single i 2 by rw [add_assoc,←Finsupp.single_add] <;>rfl]
 simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one];ring
lemma actual_transverse_row(p:P)(m:E2):(split (transLap p)).coeff m=lap4 ((split p).coeff m):=by
 apply MvPolynomial.ext;intro d
 rw [split_coeff,lap4_read]
 have E:transLap p=∑i:Fin 4,pderiv (Fin.natAdd 2 i) (pderiv (Fin.natAdd 2 i) p):=by simp [transLap,Fin.sum_univ_succ] <;>ring
 rw [E,coeff_sum,coeff_sum]
 apply sum_congr rfl;intro i _
 rw [twice_coeff,tt_coeff,join_right,split_coeff,join_shiftR]
lemma actual_null_row(p:P)(m:E2):(split (nullLap p)).coeff m=
 C (4*((m 0:ℂ)+1)*((m 1:ℂ)+1)) * (split p).coeff (m+Finsupp.single 0 1+Finsupp.single 1 1)+lap4 ((split p).coeff m):=by
 apply MvPolynomial.ext;intro d
 rw [split_coeff,MvPolynomial.coeff_add,coeff_C_mul,split_coeff,←actual_transverse_row,split_coeff]
 unfold nullLap
 rw [MvPolynomial.coeff_add,←map_ofNat C 4,coeff_C_mul,mixed_coeff]
 have L0:Fin.castAdd 4 (0:Fin 2)=(0:A):=rfl
 have L1:Fin.castAdd 4 (1:Fin 2)=(1:A):=rfl
 rw [←L0,←L1,join_left,join_left,join_shiftL,join_shiftL]
 ring
def rowExp(J a:ℕ):E2:=Finsupp.single 0 (J+a)+Finsupp.single 1 a
lemma rowExp_succ(J a:ℕ):rowExp J a+Finsupp.single 0 1+Finsupp.single 1 1=rowExp J (a+1):=by
 apply Finsupp.ext;intro i;fin_cases i <;>simp [rowExp,Finsupp.single_apply] <;>omega
def readRow(p:P)(J a:ℕ):T:=(split p).coeff (rowExp J a)
theorem checked_harmonic_recurrence(p:P)(J a:ℕ)(H:nullLap p=0):rate J a • readRow p J (a+1)+lap4 (readRow p J a)=0:=by
 have E:=actual_null_row p (rowExp J a)
 rw [H,map_zero,rowExp_succ] at E
 simp only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at E
 have u:rowExp J a 0=J+a:=by simp [rowExp]
 have v:rowExp J a 1=a:=by simp [rowExp]
 rw [u,v] at E
 have K:4*((J+a:ℕ):ℂ)+0=4*((J+a:ℕ):ℂ):=by ring
 have Hc:4*(((J+a:ℕ):ℂ)+1)*((a:ℂ)+1)=rate J a:=by unfold rate;push_cast;ring
 rw [Hc,C_mul'] at E
 change rate J a • ((split p).coeff (rowExp J (a+1)))+lap4 ((split p).coeff (rowExp J a))=0
 exact E.symm
#print axioms split_coeff
#print axioms actual_transverse_row
#print axioms checked_harmonic_recurrence
end AdS5CFT4.Protected.PenroseCharge

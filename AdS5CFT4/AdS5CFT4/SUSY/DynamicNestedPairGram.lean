import AdS5CFT4.SUSY.DynamicNestedVertex
/-! Independently measured two-polarization exterior Bargmann
Gram for the actual finite-color pair. Contraction is the
unweighted spin CAR (not derivative-level weighted CAR). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DynamicNested
open AdS5CFT4.Localization.MixedColor
open DerivativeFermion
set_option backward.isDefEq.respectTransparency false
def pair{N:ℕ}(p q:UnitIndex N):Ferm N:=χ (0,p)*χ (1,q)
def pairBra{N:ℕ}(p q:UnitIndex N):Op 2 N:=A (1,q)*A (0,p)
theorem pair_wick{N:ℕ}(p q r s:UnitIndex N):
 pairBra p q (pair r s)=if p=r∧q=s then 1 else 0:=by
 simp only [pairBra,pair,Module.End.mul_apply,car_mul,A_letter,A_vac]
 by_cases E:p=r <;>by_cases F:q=s <;>simp [δ,Prod.mk.injEq,E,F,A_letter]
def rawBra(N:ℕ):Op 2 N:=∑i:Fin N,∑j:Fin N,pairBra (i,j) (j,i)
def centerBra(N:ℕ):Op 2 N:=∑i:Fin N,∑j:Fin N,pairBra (i,i) (j,j)
def suBra(N:ℕ):Op 2 N:=rawBra N-(1/(N:ℂ)) • centerBra N
lemma raw_pair_expand(N:ℕ):rawF N=∑i:Fin N,∑j:Fin N,pair (i,j) (j,i):=by
 simp [rawF,Matrix.trace,Matrix.diag,Matrix.mul_apply,Ψ,pair]
lemma center_pair_expand(N:ℕ):centerF N=∑i:Fin N,∑j:Fin N,pair (i,i) (j,j):=by
 simp [centerF,Matrix.trace,Matrix.diag,Ψ,pair,Finset.sum_mul,Finset.mul_sum]
 rw [Finset.sum_comm]
lemma rawBra_pair{N:ℕ}(p q:UnitIndex N):
 rawBra N (pair p q)=if q=dual p then 1 else 0:=by
 rcases p with ⟨i,j⟩
 rcases q with ⟨k,l⟩
 simp only [rawBra,LinearMap.sum_apply,pair_wick,Prod.mk.injEq,dual]
 by_cases H:k=j∧l=i<;>simp [H,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]
lemma centerBra_pair{N:ℕ}(p q:UnitIndex N):
 centerBra N (pair p q)=if p.1=p.2∧q.1=q.2 then 1 else 0:=by
 rcases p with ⟨i,j⟩
 rcases q with ⟨k,l⟩
 simp only [centerBra,LinearMap.sum_apply,pair_wick,Prod.mk.injEq]
 by_cases E:i=j <;>by_cases H:k=l<;>simp [E,H,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]
lemma raw_raw(N:ℕ):rawBra N (rawF N)=(N:ℂ)^2 • (1:Ferm N):=by
 rw [raw_pair_expand]
 simp [map_sum,rawBra_pair,dual,pow_two,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
lemma raw_center(N:ℕ):rawBra N (centerF N)=(N:ℂ) • (1:Ferm N):=by
 rw [center_pair_expand]
 simp [map_sum,rawBra_pair,dual,Prod.mk.injEq,Finset.sum_ite_eq,Finset.sum_ite_eq',←Nat.cast_smul_eq_nsmul ℂ]
lemma center_raw(N:ℕ):centerBra N (rawF N)=(N:ℂ) • (1:Ferm N):=by
 rw [raw_pair_expand]
 simp [map_sum,centerBra_pair,eq_comm,Finset.sum_ite_eq,Finset.sum_ite_eq',←Nat.cast_smul_eq_nsmul ℂ]
lemma center_center(N:ℕ):centerBra N (centerF N)=(N:ℂ)^2 • (1:Ferm N):=by
 rw [center_pair_expand]
 simp [map_sum,centerBra_pair,pow_two,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
theorem true_pair_gram{N:ℕ}(hN:0<N):
 suBra N (suF N)=((N:ℂ)^2-1) • (1:Ferm N):=by
 unfold suBra suF
 simp only [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,raw_raw,raw_center,center_raw,center_center,smul_sub,smul_smul]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E]<;>ring
#print axioms pair_wick
#print axioms true_pair_gram
end AdS5CFT4.SUSY.DynamicNested

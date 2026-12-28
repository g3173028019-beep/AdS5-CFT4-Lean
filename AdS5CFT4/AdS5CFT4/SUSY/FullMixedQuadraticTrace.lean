import AdS5CFT4.SUSY.FullMixedQuadraticFock
import AdS5CFT4.SUSY.GaugeScalarMixedColor
/-! A true SU(N) quadratic trace in the whole mixed Fock.
It is the original sum of the projected color trace metric,
not an assumed color-singlet coordinate. The direct and
graded exchanged reads are obtained from two literal
annihilators on the actual state. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (Ix color)
open GaugeScalarMixed (metric metric_sym true_pair_color)
def traceMode{K L N:ℕ}(u:LPair K L):Mix K L N:=
 ∑r:CPair N,metric r.1 r.2 • pairCreate (u,r) (vacuum K L N)
def kδ{N:ℕ}(r s:Ix N):ℂ:=if r=s then 1 else 0
def labelRead{K L:ℕ}(u v:LPair K L):ℂ:=
 ld u.1 v.1*ld u.2 v.2+koszul u.1 v.1*ld u.1 v.2*ld u.2 v.1
lemma metric_select{N:ℕ}(p q:Ix N):
 (∑r:Ix N,∑s:Ix N,metric r s*(kδ p r*kδ q s))=metric p q:=by
 unfold kδ
 have H(r s:Ix N):metric r s*((if p=r then (1:ℂ) else 0)*(if q=s then 1 else 0))=
  if p=r then if q=s then metric r s else 0 else 0:=by
  by_cases A:p=r <;>by_cases B:q=s <;>simp [A,B]
 simp_rw [H]
 have S(r:Ix N):(∑s:Ix N,if p=r then (if q=s then metric r s else 0) else 0)=
  if p=r then metric r q else 0:=by
  by_cases A:p=r <;>simp only [A,ite_true,ite_false,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ]
 simp_rw [S]
 simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
lemma metric_read_coeff{K L N:ℕ}(u v:LPair K L)(p q:Ix N):
 (∑r:CPair N,metric r.1 r.2*
  ((ld u.1 v.1*kδ p r.1)*(ld u.2 v.2*kδ q r.2)+
  koszul u.1 v.1*(ld u.1 v.2*kδ p r.2)*(ld u.2 v.1*kδ q r.1)))=
 labelRead u v*metric p q:=by
 rw [Fintype.sum_prod_type]
 have E(r s:Ix N):metric r s*((ld u.1 v.1*kδ p r)*(ld u.2 v.2*kδ q s)+
  koszul u.1 v.1*(ld u.1 v.2*kδ p s)*(ld u.2 v.1*kδ q r))=
  (ld u.1 v.1*ld u.2 v.2)*(metric r s*(kδ p r*kδ q s))+
  (koszul u.1 v.1*ld u.1 v.2*ld u.2 v.1)*(metric r s*(kδ q r*kδ p s)):=by ring
 simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum]
 rw [metric_select,metric_select,metric_sym q p]
 unfold labelRead
 ring
theorem read_trace{K L N:ℕ}(u v:LPair K L)(p q:Ix N):
 pairRemove (u,p,q) (traceMode (N:=N) v)= (labelRead u v*metric p q) • vacuum K L N:=by
 unfold traceMode
 simp only [map_sum,map_smul,read_pair,smul_smul,←Finset.sum_smul,first,second,delta_split]
 change (∑r:CPair N,metric r.1 r.2*
  ((ld u.1 v.1*kδ p r.1)*(ld u.2 v.2*kδ q r.2)+
  koszul u.1 v.1*(ld u.1 v.2*kδ p r.2)*(ld u.2 v.1*kδ q r.1))) • vacuum K L N=_
 rw [metric_read_coeff]
def swapLabels{K L:ℕ}(u:LPair K L):LPair K L:=(u.2,u.1)
theorem actual_trace_exchange{K L N:ℕ}(u:LPair K L):
 traceMode (N:=N) (swapLabels u)=koszul u.1 u.2 • traceMode u:=by
 unfold traceMode
 have T(v:LPair K L):(∑r:CPair N,metric r.1 r.2 • pairCreate (v,r) (vacuum K L N))=
  ∑r:Ix N,∑s:Ix N,metric r s • pairCreate (v,r,s) (vacuum K L N):=Fintype.sum_prod_type _
 rw [T,T]
 rw [Finset.sum_comm (f:=fun r s:Ix N=>metric r s • pairCreate (swapLabels u,r,s) (vacuum K L N))]
 simp only [Finset.smul_sum]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 change metric s r • (create (u.2,s)*create (u.1,r)) (vacuum K L N)=
  koszul u.1 u.2 • metric r s • (create (u.1,r)*create (u.2,s)) (vacuum K L N)
 rw [metric_sym s r,creation_exchange (u.2,s) (u.1,r),LinearMap.smul_apply,smul_smul,smul_smul,k_sym u.2 u.1,mul_comm (koszul u.1 u.2)]
#print axioms read_trace
#print axioms actual_trace_exchange
end AdS5CFT4.SUSY.FullMixed

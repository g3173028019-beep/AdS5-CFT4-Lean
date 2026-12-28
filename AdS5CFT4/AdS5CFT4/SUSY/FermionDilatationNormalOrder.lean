import AdS5CFT4.SUSY.FermionDilatationCAR
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
/-! Actual normal ordering of the finite-N gauge-current Casimir
in the single gaugino-letter closed SU(1|1) subsector. The original
U(N) entry contraction has two fundamental color loops and two
center contractions. No planar limit or independent-trace basis. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace
def normalGauge {N:ℕ}(i j:Fin N):Op N:=
 ∑k:Fin N,∑l:Fin N,
  (ordered (i,k) (j,k) (j,l) (i,l)-ordered (i,k) (j,k) (l,i) (l,j)-
   ordered (k,j) (k,i) (j,l) (i,l)+ordered (k,j) (k,i) (l,i) (l,j))
def contractGauge {N:ℕ}(i j:Fin N):Op N:=
 ∑k:Fin N,∑l:Fin N,
  (δ (j,k) (j,l) • E (i,k) (i,l)-δ (j,k) (l,i) • E (i,k) (l,j)-
   δ (k,i) (j,l) • E (k,j) (i,l)+δ (k,i) (l,i) • E (k,j) (l,j))
theorem actual_gauge_order {N:ℕ}(i j:Fin N):
 gauge i j*gauge j i=normalGauge i j+contractGauge i j:=by
 unfold gauge normalGauge contractGauge
 rw [Finset.sum_mul]
 simp_rw [Finset.mul_sum]
 rw [←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 rw [←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro l _
 simp only [sub_mul,mul_sub,exact_normal_order]
 abel

lemma contractLL {N:ℕ}(i j:Fin N):
 (∑k:Fin N,∑l:Fin N,δ (j,k) (j,l) • E (i,k) (i,l))=∑k:Fin N,E (i,k) (i,k):=by
 apply Finset.sum_congr rfl
 intro k _
 simp [δ,Prod.mk.injEq,ite_smul]
lemma contractRR {N:ℕ}(i j:Fin N):
 (∑k:Fin N,∑l:Fin N,δ (k,i) (l,i) • E (k,j) (l,j))=∑k:Fin N,E (k,j) (k,j):=by
 apply Finset.sum_congr rfl
 intro k _
 simp [δ,Prod.mk.injEq,ite_smul]
lemma contractLR {N:ℕ}(i j:Fin N):
 (∑k:Fin N,∑l:Fin N,δ (j,k) (l,i) • E (i,k) (l,j))=E (i,i) (j,j):=by
 simp [δ,Prod.mk.injEq,ite_and,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma contractRL {N:ℕ}(i j:Fin N):
 (∑k:Fin N,∑l:Fin N,δ (k,i) (j,l) • E (k,j) (i,l))=E (j,j) (i,i):=by
 simp [δ,Prod.mk.injEq,ite_and,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem contracted_rows {N:ℕ}(i j:Fin N):
 contractGauge i j=(∑k:Fin N,E (i,k) (i,k))-E (i,i) (j,j)-
 E (j,j) (i,i)+(∑k:Fin N,E (k,j) (k,j)):=by
 unfold contractGauge
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,contractLL,contractLR,contractRL,contractRR]

def gaugeCasimir(N:ℕ):Op N:=∑i:Fin N,∑j:Fin N,gauge i j*gauge j i
def normalCasimir(N:ℕ):Op N:=∑i:Fin N,∑j:Fin N,normalGauge i j
lemma two_center(N:ℕ):
 (∑i:Fin N,∑j:Fin N,E (i,i) (j,j))=centerCreate N*centerRemove N:=by
 unfold centerCreate centerRemove E
 rw [Finset.sum_mul]
 simp_rw [Finset.mul_sum]
lemma left_loop(N:ℕ):
 (∑i:Fin N,∑j:Fin N,∑k:Fin N,E (i,k) (i,k))=(N:ℂ) • count N:=by
 unfold count
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,Finset.smul_sum]
lemma right_loop(N:ℕ):
 (∑i:Fin N,∑j:Fin N,∑k:Fin N,E (k,j) (k,j))=(N:ℂ) • count N:=by
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ]
 rw [Finset.sum_comm]
 rfl
theorem all_contractions(N:ℕ):
 (∑i:Fin N,∑j:Fin N,contractGauge i j)=(2*(N:ℂ)) • count N-(2:ℂ) • (centerCreate N*centerRemove N):=by
 simp only [contracted_rows,Finset.sum_add_distrib,Finset.sum_sub_distrib,left_loop,right_loop,two_center]
 rw [Finset.sum_comm (f:=fun i j:Fin N=>E (j,j) (i,i)),two_center]
 module
theorem actual_Casimir_normal_order(N:ℕ):
 gaugeCasimir N=normalCasimir N+(2*(N:ℂ)) • count N-(2:ℂ) • (centerCreate N*centerRemove N):=by
 unfold gaugeCasimir normalCasimir
 simp only [actual_gauge_order,Finset.sum_add_distrib,all_contractions]
 abel

/-- Source Beisert hep-th/0307015 (1.2),(2.16),(2.22),
specialized to the two same-polarized fermion letters:
h(1)=1. This selects the original graded matrix anticommutator
vertex; in its normal ordering the matrix is gauge i j.
The one-loop H is in units gYM² N/(8π²), not all-loop Δ. -/
def H(N:ℕ):Op N:= (-(N:ℂ)⁻¹) • normalCasimir N
theorem exact_H{N:ℕ}(hN:0<N):
 H N=(2:ℂ) • count N-(2/(N:ℂ)) • (centerCreate N*centerRemove N)-((N:ℂ)⁻¹) • gaugeCasimir N:=by
 have E:normalCasimir N=gaugeCasimir N-(2*(N:ℂ)) • count N+(2:ℂ) • (centerCreate N*centerRemove N):=by
  rw [actual_Casimir_normal_order];abel
 rw [H,E]
 match_scalars <;>field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring
theorem all_traceless_singlets{N L:ℕ}(hN:0<N)(w:Fock N)
 (hg:∀i j:Fin N,gauge i j w=0)(hc:centerRemove N w=0)(hL:count N w=(L:ℂ) • w):
 H N w=(2*(L:ℂ)) • w:=by
 rw [exact_H hN]
 simp [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,hL,hc,
  gaugeCasimir,LinearMap.sum_apply,hg,smul_smul]
#print axioms actual_gauge_order
#print axioms actual_Casimir_normal_order
#print axioms exact_H
#print axioms all_traceless_singlets
end AdS5CFT4.SUSY.FermionD2

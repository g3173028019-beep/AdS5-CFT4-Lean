import AdS5CFT4.SUSY.DynamicNestedLift
import AdS5CFT4.SUSY.DynamicNestedScalarDerivative
/-! Actual normal-ordered selected D₃ source from Beisert
hep-th/0307015 Eq(5.24): three scalar entry derivatives
nested against a genuine two-polarization fermionic matrix.
Overall coefficient is ∼ in source; here all original
finite-color factors and center subtraction are evaluated.
No claim of independent graph normalization. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.DynamicNested
open AdS5CFT4.Localization.MixedColor
open AdS5CFT4.Protected.KonishiN1
set_option backward.isDefEq.respectTransparency false
def Ψ(N:ℕ)(α:Fin 2):OddMat N:=fun i j=>DerivativeFermion.χ (α,i,j)
def eps2(α β:Fin 2):ℂ:=if α=0∧β=1 then 1 else if α=1∧β=0 then -1 else 0
def traceLeft{N:ℕ}(A:OddMat N):OddMat N→ₗ[ℂ]Ferm N where
 toFun B:=trace (A*B)
 map_add' B C:=by rw [Matrix.mul_add,Matrix.trace_add]
 map_smul' c B:=by rw [Matrix.mul_smul,Matrix.trace_smul];rfl
def rawF(N:ℕ):Ferm N:=trace (Ψ N 0*Ψ N 1)
def centerF(N:ℕ):Ferm N:=trace (Ψ N 0)*trace (Ψ N 1)
def suF(N:ℕ):Ferm N:=rawF N-(1/(N:ℂ)) • centerF N
lemma graded_pair(N:ℕ)(α β:Fin 2):trace (Ψ N β*Ψ N α)= -trace (Ψ N α*Ψ N β):=by
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Ψ]
 rw [Finset.sum_comm]
 have E(i j:Fin N):DerivativeFermion.χ (β,j,i)*DerivativeFermion.χ (α,i,j)=
   -(DerivativeFermion.χ (α,i,j)*DerivativeFermion.χ (β,j,i)):=DerivativeFermion.letter_swap _ _
 simp_rw [E,Finset.sum_neg_distrib]
lemma graded_center(N:ℕ)(α β:Fin 2):trace (Ψ N β)*trace (Ψ N α)= -(trace (Ψ N α)*trace (Ψ N β)):=by
 simp only [Matrix.trace,Matrix.diag,Ψ,Finset.sum_mul,Finset.mul_sum]
 rw [Finset.sum_comm]
 have E(i j:Fin N):DerivativeFermion.χ (β,j,j)*DerivativeFermion.χ (α,i,i)=
   -(DerivativeFermion.χ (α,i,i)*DerivativeFermion.χ (β,j,j)):=DerivativeFermion.letter_swap _ _
 simp_rw [E,Finset.sum_neg_distrib]
lemma trace_diag_read{N:ℕ}(A B:OddMat N):
 traceLeft A (Matrix.diagonal (fun _ :Fin N=>trace B))=trace A*trace B:=by
 change trace (A*Matrix.diagonal (fun _ :Fin N=>trace B))=_
 simp [Matrix.trace,Matrix.diag,Matrix.mul_diagonal,Finset.sum_mul]
lemma actual_Ktrace(N:ℕ)(α β:Fin 2):
 (∑p:UnitIndex N,∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r •
    traceLeft (Ψ N α) (oddAd (unit (dual p)) (oddAd (unit (dual q)) (oddAd (unit (dual r)) (Ψ N β)))))=
  traceLeft (Ψ N α) (Kodd N (Ψ N β)):=by
 simp only [Kodd,K2odd,LinearMap.sum_apply,Module.End.mul_apply,map_sum,map_smul,LinearMap.smul_apply]
theorem actual_pair_contract(N:ℕ):
 (∑α:Fin 2,∑β:Fin 2,eps2 α β • traceLeft (Ψ N α) (Kodd N (Ψ N β)))=
   -(4*(N:ℂ)^2) • rawF N+(4*(N:ℂ)) • centerF N:=by
 simp only [actual_nested_odd,map_add,map_smul,trace_diag_read]
 norm_num [eps2,Fin.sum_univ_two,rawF,centerF,traceLeft,graded_pair N 0 1,graded_center N 0 1]
 module
/-- The source Eq(5.24) written as an actual entrywise
normal ordered cubic-to-pair map, for the selected bare
dimension-three scalar polynomial (no spectator fields). -/
def rawD3{N:ℕ}(P:Poly N):Ferm N:=
 ∑α:Fin 2,∑β:Fin 2,eps2 α β •
  (∑p:UnitIndex N,∑q:UnitIndex N,∑r:UnitIndex N,
   (∑a:Fin 3,∑b:Fin 3,∑c:Fin 3,eps3 a b c*readCoef a b c p q r P) •
      traceLeft (Ψ N α) (oddAd (unit (dual p)) (oddAd (unit (dual q)) (oddAd (unit (dual r)) (Ψ N β)))))
theorem actual_raw_cubic_to_pair{N:ℕ}(hN:0<N):rawD3 (cubic N)= -(24*(N:ℂ)^2) • suF N:=by
 unfold rawD3
 simp only [actual_flavor_read,mul_smul,←Finset.smul_sum]
 have H(α β:Fin 2):
  eps2 α β • ((6:ℂ) • traceLeft (Ψ N α) (Kodd N (Ψ N β)))=
  (6:ℂ) • (eps2 α β • traceLeft (Ψ N α) (Kodd N (Ψ N β))):=smul_comm _ _ _
 simp_rw [actual_Ktrace,H]
 simp_rw [←Finset.smul_sum]
 rw [actual_pair_contract]
 unfold suF
 simp only [smul_add,smul_sub,smul_smul]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars <;>field_simp [E] <;>ring
#print axioms actual_pair_contract
#print axioms actual_raw_cubic_to_pair
end AdS5CFT4.SUSY.DynamicNested

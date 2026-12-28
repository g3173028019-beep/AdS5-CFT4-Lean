import AdS5CFT4.SUSY.DynamicNestedPairGram
import AdS5CFT4.SUSY.DynamicNestedReverseColor
/-! Actual reverse two-spin CAR contraction of each original
nested commutator on a pair, before any scalar derivative sums.
The tracefree bra correction vanishes because the original
adjoint action annihilates the identity color packet. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DynamicNested
open AdS5CFT4.Localization.MixedColor
open DerivativeFermion
set_option backward.isDefEq.respectTransparency false
def nOdd{N:ℕ}(U V W:M N)(Y:OddMat N):OddMat N:=
 oddAd U (oddAd V (oddAd W Y))
lemma nOdd_packet{N:ℕ}(U V W X:M N)(x:Ferm N):
 nOdd U V W (packet X x)=packet (nTriple U V W X) x:=by
 simp [nOdd,nTriple,oddAd_packet]
lemma packet_mul_packet{N:ℕ}(X Y:M N)(x y:Ferm N):
 packet X x*packet Y y=packet (X*Y) (x*y):=by
 ext i j
 simp only [Matrix.mul_apply,packet,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.sum_smul]
 simp_rw [mul_comm]
lemma packet_trace{N:ℕ}(X:M N)(x:Ferm N):trace (packet X x)=X.trace • x:=by
 simp [packet,Matrix.trace,Matrix.diag,Finset.sum_smul]
lemma pair_expand{N:ℕ}(U V W:M N)(α β:Fin 2):
 traceLeft (Ψ N α) (nOdd U V W (Ψ N β))=
  ∑p:UnitIndex N,∑q:UnitIndex N,trace (unit p*nTriple U V W (unit q)) •
   (χ (α,p)*χ (β,q)):=by
 change trace (Ψ N α*nOdd U V W (Ψ N β))=_
 conv_lhs=>rw [packet_span (Ψ N α),packet_span (Ψ N β)]
 simp only [nOdd,map_sum,Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,oddAd_packet,packet_mul_packet,packet_trace,Ψ]
 rw [Finset.sum_comm]
 rfl
lemma rawBra_color{N:ℕ}(U V W:M N):
 rawBra N (traceLeft (Ψ N 0) (nOdd U V W (Ψ N 1)))=
  (∑q:UnitIndex N,trace (unit (dual q)*nTriple U V W (unit q))) • (1:Ferm N):=by
 rw [pair_expand]
 simp only [map_sum,map_smul]
 change (∑p:UnitIndex N,∑q:UnitIndex N,trace (unit p*nTriple U V W (unit q)) • rawBra N (pair p q))=_
 simp_rw [rawBra_pair]
 rw [Finset.sum_comm]
 have E(p q:UnitIndex N):q=dual p ↔ p=dual q:=by
  constructor <;>intro h
  · rw [h,dual_involutive]
  · rw [h,dual_involutive]
 simp_rw [E,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_smul]
lemma diag_packet_sum(N:ℕ):(∑i:Fin N,unit (i,i))=(1:M N):=by
 ext i j
 by_cases E:i=j
 · subst j;simp [Matrix.sum_apply,unit,AdS5CFT4.Localization.MixedColor.E,Matrix.single]
 · simp [Matrix.sum_apply,unit,AdS5CFT4.Localization.MixedColor.E,Matrix.single,E]
lemma centerBra_color{N:ℕ}(U V W:M N):
 centerBra N (traceLeft (Ψ N 0) (nOdd U V W (Ψ N 1)))=0:=by
 rw [pair_expand]
 simp only [map_sum,map_smul]
 change (∑p:UnitIndex N,∑q:UnitIndex N,trace (unit p*nTriple U V W (unit q)) • centerBra N (pair p q))=_
 simp_rw [centerBra_pair,Fintype.sum_prod_type]
 simp only [ite_and,smul_ite,smul_zero]
 simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_ite_irrel]
 have H(i:Fin N):
  (∑j:Fin N,trace (unit (i,i)*nTriple U V W (unit (j,j))))=0:=by
   let L: M N→ₗ[ℂ] ℂ:=(Matrix.traceLinearMap (Fin N) ℂ ℂ).comp
       ((LinearMap.mulLeft ℂ (unit (i,i))).comp ((brL U).comp ((brL V).comp (brL W))))
   change (∑j:Fin N,L (unit (j,j)))=0
   rw [←map_sum,diag_packet_sum]
   change trace (unit (i,i)*br U (br V (br W 1)))=0
   unfold br
   simp
 have H2(i:Fin N):(∑j:Fin N,trace (unit (i,i)*nTriple U V W (unit (j,j))) • (1:Ferm N))=0:=by rw [←Finset.sum_smul,H,zero_smul]
 apply Finset.sum_eq_zero
 intro i _
 apply Finset.sum_eq_zero
 intro j _
 by_cases E:i=j
 · subst j
   simpa using H2 i
 · simp [E]
theorem actual_reverse_pair{N:ℕ}(hN:0<N)(p q r:UnitIndex N):
 suBra N (traceLeft (Ψ N 0) (nOdd (unit (dual p)) (unit (dual q)) (unit (dual r)) (Ψ N 1)))=
  (-(N:ℂ)*coeff p q r) • (1:Ferm N):=by
 simp only [suBra,LinearMap.sub_apply,LinearMap.smul_apply,rawBra_color,centerBra_color,smul_zero,sub_zero,actual_reverse_nested_color]
#print axioms pair_expand
#print axioms rawBra_color
#print axioms centerBra_color
#print axioms actual_reverse_pair
end AdS5CFT4.SUSY.DynamicNested

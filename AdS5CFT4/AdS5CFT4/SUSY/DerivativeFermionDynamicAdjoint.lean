import AdS5CFT4.SUSY.DerivativeFermionWeightedAdjoint
import AdS5CFT4.SUSY.DerivativeFermionNilpotent
/-! Actual joining supercharge, the radial adjoint of Q₋ on
the whole finite-color exterior algebra. Its coefficient
carries the physical derivative norm ratio. The cutoffs are
fixed finite K,N; merge terms beyond K are absent, while every
pair of total positive jet weight ≤K is retained. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DerivativeFermion
def mjWeight {K N:ℕ}(p:Mode K N):ℝ:=radialWeight p.1.val
lemma modeWeight_read{K N:ℕ}(p:Mode K N):weight (ixEquiv K N p)=mjWeight p:=by simp [weight,mjWeight]
lemma C_Adj {K N:ℕ}(p:Mode K N):Adj (C p) ((mjWeight p:ℂ) • A p):=by
 simpa [modeWeight_read] using creation_adjoint (ixEquiv K N p)
lemma A_Adj {K N:ℕ}(p:Mode K N):Adj (A p) (((mjWeight p:ℂ)⁻¹) • C p):=by
 simpa [modeWeight_read] using annihilation_adjoint (ixEquiv K N p)
def CΦ(K N m:ℕ)(i j:Fin N):Op K N:=LinearMap.mulLeft ℂ (Φ K N m i j)
def AΦ(K N:ℕ):ℕ→Fin N→Fin N→Op K N
 | 0,_,_=>0
 | n+1,i,j=>if h:n<K then (radialWeight n:ℂ) • A (⟨n,h⟩,i,j) else 0
theorem entry_adjoint(K N m:ℕ)(i j:Fin N):Adj (CΦ K N m i j) (AΦ K N m i j):=by
 cases m with
 | zero=>intro u v;simp [CΦ,AΦ,Φ]
 | succ n=>
   by_cases h:n<K
   · have E:AΦ K N (n+1) i j=(radialWeight n:ℂ) • A (⟨n,h⟩,i,j):=by simp [AΦ,h]
     unfold CΦ
     rw [show Φ K N (n+1)=ψ K N n from rfl,ψ_read h,E]
     exact C_Adj (⟨n,h⟩,i,j)
   · intro u v;simp [CΦ,AΦ,Φ,ψ,h]
def joinPacket(K N m:ℕ)(i j:Fin N):Op K N:=
 (1/2:ℂ) • ∑p∈Finset.antidiagonal m,∑k:Fin N,AΦ K N p.2 k j*AΦ K N p.1 i k
lemma create_split_packet {K N:ℕ}(p:Mode K N):
 (LinearMap.mulLeft ℂ (dgen p):Op K N)=
 (1/2:ℂ) • ∑x∈Finset.antidiagonal (p.1.val+1),∑k:Fin N,
  CΦ K N x.1 p.2.1 k*CΦ K N x.2 k p.2.2:=by
 apply LinearMap.ext
 intro w
 simp only [LinearMap.mulLeft_apply,dgen,dΦ,conv,Matrix.smul_apply,Matrix.sum_apply,Matrix.mul_apply,
  smul_mul_assoc,Finset.sum_mul,LinearMap.smul_apply,LinearMap.sum_apply,Module.End.mul_apply,CΦ,mul_assoc]
lemma split_adjoint{K N:ℕ}(p:Mode K N):
 Adj (LinearMap.mulLeft ℂ (dgen p)) (joinPacket K N (p.1.val+1) p.2.1 p.2.2):=by
 rw [create_split_packet]
 unfold joinPacket
 have H:Adj
  (∑x∈Finset.antidiagonal (p.1.val+1),∑k:Fin N,CΦ K N x.1 p.2.1 k*CΦ K N x.2 k p.2.2)
  (∑x∈Finset.antidiagonal (p.1.val+1),∑k:Fin N,AΦ K N x.2 k p.2.2*AΦ K N x.1 p.2.1 k):=by
  apply Adj_sum;intro x _
  apply Adj_sum;intro k _
  exact Adj_mul (entry_adjoint K N x.1 p.2.1 k) (entry_adjoint K N x.2 k p.2.2)
 simpa using Adj_smul H (1/2:ℂ)
def Qplus(K N:ℕ):Op K N:=∑p:Mode K N,
 (((mjWeight p:ℂ)⁻¹) • C p)*joinPacket K N (p.1.val+1) p.2.1 p.2.2
theorem actual_Q_adjoint(K N:ℕ):Adj (Q K N) (Qplus K N):=by
 unfold Q Qplus
 apply Adj_sum;intro p _
 exact Adj_mul (split_adjoint p) (A_Adj p)
theorem Qplus_square(K N:ℕ):Qplus K N*Qplus K N=0:=by
 have H:=Adj_mul (actual_Q_adjoint K N) (actual_Q_adjoint K N)
 rw [square_operator] at H
 apply LinearMap.ext
 intro w
 change (Qplus K N*Qplus K N) w=0
 have E:=H ((Qplus K N*Qplus K N) w) w
 rw [LinearMap.zero_apply,gram_zero_left] at E
 by_contra Z
 have B:=gram_positive ((Qplus K N*Qplus K N) w) Z
 rw [←E] at B
 norm_num at B

def rawH(K N:ℕ):Op K N:=Qplus K N*Q K N+Q K N*Qplus K N
theorem raw_H_norm(K N:ℕ)(w:Fock K N):
 gram (rawH K N w) w=gram (Q K N w) (Q K N w)+gram (Qplus K N w) (Qplus K N w):=by
 unfold rawH
 simp only [LinearMap.add_apply,Module.End.mul_apply,gram_add_left]
 rw [(Adj_symm (actual_Q_adjoint K N)) (Q K N w) w,actual_Q_adjoint K N (Qplus K N w) w]
theorem raw_H_nonnegative(K N:ℕ)(w:Fock K N):0≤(gram (rawH K N w) w).re:=by
 rw [raw_H_norm,Complex.add_re]
 exact add_nonneg (gram_nonneg _) (gram_nonneg _)
theorem conserved_Q(K N:ℕ):rawH K N*Q K N=Q K N*rawH K N:=by
 unfold rawH
 rw [add_mul,mul_add,mul_assoc (Qplus K N),square_operator,mul_zero,zero_add]
 rw [←mul_assoc (Q K N) (Q K N),square_operator,zero_mul,add_zero,mul_assoc]
#print axioms actual_Q_adjoint
#print axioms Qplus_square
#print axioms raw_H_nonnegative
#print axioms conserved_Q
end AdS5CFT4.SUSY.DerivativeFermion

import AdS5CFT4.Gauge.SO6CovariantCalculus
/-! The complete parity-even local scalar Euler row of the chosen
5d matrix action, before the unimodular tangent projection.
S=T⁻¹, P=D T, DP=D² T along one contracted direction.
The covariant inverse derivative DS=−S P S is essential.
The integration-by-parts density is kept explicitly; no compact
support or global spacetime integral is silently assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators

def scalarRow(S P DP:Mat):Mat:=(1/2:ℝ)•(S*DP*S-S*P*S*P*S)
def gaugeScalarRow(S F:Mat):Mat:=(-1/4:ℝ)•(S*F*S*F*S)
def potentialRow(g:ℝ)(T:Mat):Mat:=(-g^2)•((2:ℝ)•T-T.trace•(1:Mat))
def currentDerivative(S P DP:Mat):Mat:=bracket (-S*P*S) P+bracket S DP

def scalarBoundaryDerivative(S P DP H DH:Mat):ℝ:=
  -(DH*S*P*S+H*((-S*P*S)*P*S+S*DP*S+S*P*(-S*P*S))).trace/2

theorem actual_scalar_IBP(S P DP H DH:Mat):
    (H*S*P*S*P*S).trace/2-(DH*S*P*S).trace/2=
      (H*scalarRow S P DP).trace+scalarBoundaryDerivative S P DP H DH:=by
  unfold scalarRow scalarBoundaryDerivative
  simp only [Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,
    neg_mul,mul_neg,neg_neg,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_neg,Matrix.trace_smul,smul_eq_mul]
  rw [show H*(S*DP*S)=H*S*DP*S by noncomm_ring,
    show H*(S*P*S*P*S)=H*S*P*S*P*S by noncomm_ring]
  ring_nf
  simp only [←Matrix.mul_assoc] <;>ring

theorem actual_scalar_current_comm {T S:Mat}(L:T*S=1)(R:S*T=1)(P DP:Mat):
    bracket T (scalarRow S P DP)= -(1/2:ℝ)•currentDerivative S P DP:=by
  unfold scalarRow currentDerivative bracket
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    smul_sub,smul_add,neg_mul,mul_neg]
  have A:T*(S*DP*S)=(T*S)*DP*S:=by noncomm_ring
  have B:T*(S*P*S*P*S)=(T*S)*P*S*P*S:=by noncomm_ring
  have C:S*DP*S*T=S*DP*(S*T):=by noncomm_ring
  have D:S*P*S*P*S*T=S*P*S*P*(S*T):=by noncomm_ring
  rw [A,B,C,D,L,R]
  simp only [one_mul,mul_one,Matrix.mul_assoc]
  module

theorem actual_gauge_scalar_comm {T S:Mat}(L:T*S=1)(R:S*T=1)(F:Mat):
    bracket T (gaugeScalarRow S F)=(-1/4:ℝ)•bracket F (S*F*S):=by
  unfold bracket gaugeScalarRow
  simp only [Matrix.mul_smul,Matrix.smul_mul,←smul_sub]
  have E:T*(S*F*S*F*S)=(T*S)*F*S*F*S:=by noncomm_ring
  have K:S*F*S*F*S*T=S*F*S*F*(S*T):=by noncomm_ring
  rw [E,K,L,R,one_mul,mul_one]
  congr 1
  noncomm_ring

theorem actual_potential_comm(g:ℝ)(T:Mat):bracket T (potentialRow g T)=0:=by
  unfold bracket potentialRow
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,one_mul,mul_one]
  abel

def scalarEuler(g:ℝ)(T:Mat)(P DP:Ix→Mat)(F:Ix→Ix→Mat):Mat:=
  (∑i:Ix,lorentz i•scalarRow T⁻¹ (P i) (DP i))+
    (∑i:Ix,∑j:Ix,(lorentz i*lorentz j)•gaugeScalarRow T⁻¹ (F i j))+
    potentialRow g T

theorem actual_scalarEuler_comm {T:Mat}(hn:T.det≠0)(g:ℝ)
    (P DP:Ix→Mat)(F:Ix→Ix→Mat):
    bracket T (scalarEuler g T P DP F)=
      (-(1/2):ℝ)•(∑i:Ix,lorentz i•currentDerivative T⁻¹ (P i) (DP i))+
      (-(1/4):ℝ)•(∑i:Ix,∑j:Ix,(lorentz i*lorentz j)•bracket (F i j) (displacement T (F i j))):=by
  have L:=Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hn)
  have R:=Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hn)
  have A(X Y:Mat):bracket T (X+Y)=bracket T X+bracket T Y:=by unfold bracket;noncomm_ring
  have B(q:ℝ)(X:Mat):bracket T (q•X)=q•bracket T X:=by
    unfold bracket;rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  have sumBracket (f:Ix→Mat):bracket T (∑i:Ix,f i)=∑i:Ix,bracket T (f i):=by
    unfold bracket;rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  have HS:bracket T (∑i:Ix,lorentz i•scalarRow T⁻¹ (P i) (DP i))=
      (-(1/2):ℝ)•(∑i:Ix,lorentz i•currentDerivative T⁻¹ (P i) (DP i)):=by
    rw [sumBracket,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [B,actual_scalar_current_comm L R,smul_comm (lorentz i)]
  have HG:bracket T (∑i:Ix,∑j:Ix,(lorentz i*lorentz j)•gaugeScalarRow T⁻¹ (F i j))=
      (-(1/4):ℝ)•(∑i:Ix,∑j:Ix,(lorentz i*lorentz j)•bracket (F i j) (displacement T (F i j))):=by
    rw [sumBracket,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [sumBracket,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [B,actual_gauge_scalar_comm L R,smul_comm (lorentz i*lorentz j)]
    simp [displacement,neg_div]
  unfold scalarEuler
  rw [A,A,actual_potential_comm,add_zero,HS,HG]

#print axioms actual_scalar_IBP
#print axioms actual_scalar_current_comm
#print axioms actual_gauge_scalar_comm
#print axioms actual_scalarEuler_comm
end AdS5CFT4.Gauge.SO6

import AdS5CFT4.Localization.ChiralQuadratic
/-! Arbitrary even gap moments under the original interacting Weyl
Gaussian and any center-neutral homogeneous polynomial. The necessary
radial/center loop steps are the same mathematical identities used by
MassLocalEuler, MassLocalRadial and MassRadialGapAngle. Their broader
historical source closure imports physical moving massive operators;
the actual MatrixLoop source itself suffices for this independent leaf.
No new physical Ward assumption. -/
noncomputable section
open Real Finset MvPolynomial MeasureTheory
namespace AdS5CFT4.Localization.LargeChargeGap
open MatrixStein MatrixLoop MatrixVectorField ChiralQuadratic
abbrev Qp(N:ℕ):Poly N:=ChiralQuadratic.poly N

theorem radial_loop{N:ℕ}(r:Poly N):
    W (T N 2*r)=(N:ℝ)^2*W r+W (V 1 r):=by
  rw [loop N 1 r]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,T_zero,←map_mul,W_add,W_Cmul]
  ring

theorem center_loop{N:ℕ}(r:Poly N)(H:V 0 r=0):
    W ((T N 1)^2*r)=(N:ℝ)*W r:=by
  rw [pow_two,mul_assoc,loop N 0 (T N 1*r)]
  simp only [sum_range_zero,zero_mul,zero_add,v_mul,H,mul_zero,add_zero,v_T,
    Nat.reduceSub,zero_add,pow_one,one_mul,T_zero,W_Cmul]
  norm_num [W_Cmul]
  rw [←map_natCast (C (R:=ℝ) (σ:=Fin N)) N,W_Cmul]

theorem radial_tracefree{N:ℕ}(N0:0<N)(r:Poly N)(H:V 0 r=0):
    W (Qp N*r)=d N*W r+W (V 1 r):=by
  unfold Qp ChiralQuadratic.poly ChiralQuadratic.c ChiralQuadratic.d
  rw [add_mul,mul_assoc,W_add,W_Cmul,radial_loop,center_loop r H]
  have P:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [P] <;>ring

theorem V_add{N:ℕ}(k:ℕ)(p q:Poly N):V k (p+q)=V k p+V k q:=by
  simp only [V,map_add,mul_add,sum_add_distrib]

theorem V_sum{N:ℕ}{ι:Type*}(k:ℕ)(s:Finset ι)(f:ι→Poly N):
    V k (∑i∈s,f i)=∑i∈s,V k (f i):=by
  unfold V
  simp only [map_sum,mul_sum]
  rw [sum_comm]

theorem V_Cmul{N:ℕ}(k:ℕ)(a:ℝ)(p:Poly N):
    V k (C a*p)=C a*V k p:=by
  rw [v_mul,show V k (C a:Poly N)=0 by simp [V,pderiv_C],zero_mul,zero_add]

theorem neutral_Q{N:ℕ}(N0:0<N):V 0 (Qp N)=0:=by
  unfold Qp ChiralQuadratic.poly ChiralQuadratic.c
  rw [V_add,V_Cmul,pow_two,v_mul,v_T,v_T]
  change (2:Poly N)*T N 1+C (-(1/(N:ℝ)))*((1:Poly N)*T N 0*T N 1+T N 1*((1:Poly N)*T N 0))=0
  rw [T_zero]
  have H:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have I:(C (-(1/(N:ℝ))):Poly N)*C (N:ℝ)=-1:=by
    rw [←map_mul,show -(1/(N:ℝ))*(N:ℝ)= -1 by field_simp [H],map_neg,map_one]
  calc _=2*T N 1+2*((C (-(1/(N:ℝ))):Poly N)*C (N:ℝ))*T N 1:=by ring
       _=0:=by rw [I];ring

theorem degree_Q(N:ℕ):V 1 (Qp N)=C 2*Qp N:=by
  unfold Qp ChiralQuadratic.poly
  rw [V_add,V_Cmul,pow_two,v_mul,v_T,v_T]
  rw [show (C (2:ℝ):Poly N)=2 from map_ofNat _ _]
  norm_num
  ring

theorem V_pow_weight{N:ℕ}(k p:ℕ)(a:ℝ)(f:Poly N)(H:V k f=C a*f):
    V k (f^p)=C (a*p)*(f^p):=by
  induction p with
  | zero=>simp
  | succ p ih=>
    rw [pow_succ,v_mul,ih,H]
    push_cast
    simp only [map_add,map_mul,map_one,mul_add]
    ring

/-- Literal ordered gap power polynomial, including the p=0
constant needed by the cosine generating series. -/
def gapPower(N p:ℕ):Poly N:=∑i:Fin N,∑j:Fin N,(X i-X j)^(2*p)

theorem neutral_gap(N p:ℕ):V 0 (gapPower N p)=0:=by
  unfold gapPower
  simp_rw [V_sum]
  have H(i j:Fin N):V 0 (X i-X j)=C 0*(X i-X j):=by simp [v_sub,v_X]
  simp_rw [V_pow_weight 0 (2*p) 0 _ (H _ _),zero_mul,map_zero]
  simp

theorem degree_gap(N p:ℕ):V 1 (gapPower N p)=C (2*(p:ℝ))*gapPower N p:=by
  unfold gapPower
  simp_rw [V_sum]
  have H(i j:Fin N):V 1 (X i-X j)=C 1*(X i-X j):=by simp [v_sub,v_X]
  simp_rw [V_pow_weight 1 (2*p) 1 _ (H _ _),one_mul,Finset.mul_sum]
  push_cast
  rfl

theorem measured_recurrence{N:ℕ}(N0:0<N)(p k:ℕ):
    W (gapPower N p*(Qp N)^(k+1))=(d N+2*p+2*k)*W (gapPower N p*(Qp N)^k):=by
  let r:=gapPower N p*(Qp N)^k
  have H:V 0 r=0:=by
    unfold r
    rw [v_mul,neutral_gap,V_pow_weight 0 k 0 _ (by rw [neutral_Q N0,map_zero,zero_mul])]
    simp
  have V':V 1 r=C (2*(p:ℝ)+2*(k:ℝ))*r:=by
    unfold r
    rw [v_mul,degree_gap,V_pow_weight 1 k 2 _ (degree_Q N)]
    simp only [map_add]
    ring
  rw [show gapPower N p*(Qp N)^(k+1)=Qp N*r by unfold r;rw [pow_succ];ring,
      radial_tracefree N0 r H,V',W_Cmul]
  ring

theorem Q_recurrence{N:ℕ}(N0:0<N)(k:ℕ):
    W ((Qp N)^(k+1))=(d N+2*k)*W ((Qp N)^k):=by
  rw [pow_succ',radial_tracefree N0 _ (by rw [V_pow_weight 0 k 0 _ (by rw [neutral_Q N0,map_zero,zero_mul]),zero_mul,map_zero,zero_mul]),
    V_pow_weight 1 k 2 _ (degree_Q N),W_Cmul]
  ring

theorem Q_positive{N:ℕ}(N2:1<N)(p:ℕ):0<W ((Qp N)^p):=by
  induction p with
  | zero=>simp [W_one]
  | succ p ih=>
    rw [Q_recurrence (by omega:0<N)]
    have D:0<d N:=by
      unfold d
      have N':(1:ℝ)<N:=by exact_mod_cast N2
      nlinarith
    exact mul_pos (by positivity) ih

def angularMoment(N p:ℕ):ℝ:=W (gapPower N p)/W ((Qp N)^p)
theorem gap_radial_power{N:ℕ}(N2:1<N)(p k:ℕ):
    W (gapPower N p*(Qp N)^k)=angularMoment N p*W ((Qp N)^(k+p)):=by
  induction k with
  | zero=>
    simp only [pow_zero,mul_one,zero_add,angularMoment]
    field_simp [(Q_positive N2 p).ne']
  | succ k ih=>
    rw [measured_recurrence (by omega:0<N),ih,show k+1+p=k+p+1 by omega,Q_recurrence (by omega:0<N)]
    push_cast
    ring
#print axioms gap_radial_power
end AdS5CFT4.Localization.LargeChargeGap

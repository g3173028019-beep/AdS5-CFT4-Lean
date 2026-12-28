import AdS5CFT4.Perturbative.QSCSpinFourBaxter
/-! # Actual S=4 twist-two leading wrapping mirror transfer
Input: Bajnok--Janik--Łukowski arXiv:0811.4448v4 Eq.(17), the virtual
antisymmetric-multiplet sum, with g²=λ/(16π²). The Baxter polynomial
is the independently proved L=2,S=4 state, normalized P(±i/2)=1.
Compute the literal finite sum exactly, not a fitted rational formula.
No derivation of the mirror S-matrix itself or all-loop TBA is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Finset

def P(u:ℂ):ℂ:=35*u^4/12-65*u^2/24+9/64
theorem P_measured(u:ℂ):P u=(35/12)*Q4 u:=by unfold P Q4 evenQuartic;ring
theorem P_plus:P (I/2)=1:=by rw [P_measured,at_plus];norm_num
theorem P_minus:P (-I/2)=1:=by rw [P_measured,at_minus];norm_num

def d(Q:ℕ)(q:ℂ)(j:ℕ):ℂ:=2*(j:ℂ)-I*q-Q
def point(Q:ℕ)(q:ℂ)(j:ℕ):ℂ:=(q-I*((Q:ℂ)-1))/2+I*j
def summand(Q:ℕ)(q:ℂ)(j:ℕ):ℂ:=(1/d Q q j-1/d Q q (j+1))*P (point Q q j)
def T(Q:ℕ)(q:ℂ):ℂ:=∑ j∈range Q,summand Q q j

theorem d_step(Q:ℕ)(q:ℂ)(j:ℕ):d Q q (j+1)=d Q q j+2:=by unfold d;push_cast;ring
theorem point_literal(Q j:ℕ)(q:ℂ):point Q q j=I*(d Q q j+1)/2:=by
  unfold point d
  ring_nf
  rw [I_sq]
  ring

/-- The shifted polynomial is quadratic in the literal denominator
pair, due to the physical even Baxter polynomial at ±i/2. -/
theorem shifted_P(z:ℂ):P (I*(z+1)/2)=1+(25/24)*z*(z+2)+(35/192)*(z*(z+2))^2:=by
  unfold P
  ring_nf
  simp only [I_sq,I_pow_four]
  ring

theorem summand_split(Q j:ℕ)(q:ℂ)(A:d Q q j≠0)(B:d Q q (j+1)≠0):
    summand Q q j=1/d Q q j-1/d Q q (j+1)+25/12+(35/96)*d Q q j*(d Q q j+2):=by
  unfold summand
  rw [point_literal,shifted_P,d_step] at *
  field_simp [A,B]
  ring

theorem quadratic_sum (b:ℂ)(n:ℕ):
    (∑j∈range n,(2*(j:ℂ)+b)*(2*(j:ℂ)+b+2))=
      (n:ℂ)*b*(b+2)+2*(b+1)*(n:ℂ)*((n:ℂ)-1)+
      (2/3)*(n:ℂ)*((n:ℂ)-1)*(2*(n:ℂ)-1):=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [sum_range_succ,ih];push_cast;ring

theorem summed_pair(Q:ℕ)(q:ℂ):
    (∑j∈range Q,d Q q j*(d Q q j+2))=(Q:ℂ)*(((Q:ℂ)^2-4)/3-q^2):=by
  have H:=quadratic_sum (-I*q-Q) Q
  have E:(∑j∈range Q,d Q q j*(d Q q j+2))=
      ∑j∈range Q,(2*(j:ℂ)+(-I*q-Q))*(2*(j:ℂ)+(-I*q-Q)+2):=by
    apply sum_congr rfl
    intro j _
    unfold d
    ring
  rw [E,H]
  ring_nf
  rw [I_sq]
  ring

theorem telescope (f:ℕ→ℂ)(n:ℕ):(∑j∈range n,(f j-f (j+1)))=f 0-f n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [sum_range_succ,ih];ring

def D(Q:ℂ)(q:ℂ):ℂ:=q^2+Q^2
def A(Q:ℂ)(q:ℂ):ℂ:=(460+35*Q^2-105*q^2)/288
def numFactor(Q:ℂ)(q:ℂ):ℂ:=A Q q*D Q q-2
def closedT(Q:ℂ)(q:ℂ):ℂ:=Q*numFactor Q q/D Q q

theorem T_closed(Q:ℕ)(q:ℂ)(H:∀j≤Q,d Q q j≠0):
    T Q q=closedT Q q:=by
  have E:(T Q q)=∑j∈range Q,((1/d Q q j-1/d Q q (j+1))+25/12+(35/96)*d Q q j*(d Q q j+2)):=by
    unfold T
    apply sum_congr rfl
    intro j hj
    have J:=mem_range.mp hj
    exact summand_split Q j q (H _ (by omega)) (H _ (by omega))
  rw [E,sum_add_distrib,sum_add_distrib,telescope,sum_const,card_range]
  have P:(∑j∈range Q,(35/96:ℂ)*d Q q j*(d Q q j+2))=
      (35/96:ℂ)*∑j∈range Q,d Q q j*(d Q q j+2):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [P,summed_pair,nsmul_eq_mul]
  have B0:d Q q 0= -I*q-Q:=by unfold d;push_cast;ring
  have BQ:d Q q Q=(Q:ℂ)-I*q:=by unfold d;ring
  have DD:D Q q≠0:=by
    have K:(-I*q-Q)*((Q:ℂ)-I*q)= -D Q q:=by unfold D;ring_nf;rw [I_sq];ring
    exact neg_ne_zero.mp (K ▸ mul_ne_zero (B0 ▸ H 0 (by omega)) (BQ ▸ H Q le_rfl))
  have Z:1/d Q q 0-1/d Q q Q= -2*(Q:ℂ)/D Q q:=by
    field_simp [H 0 (by omega),H Q le_rfl,DD]
    rw [B0,BQ]
    unfold D
    ring_nf
    rw [I_sq]
    ring
  rw [Z]
  unfold closedT numFactor A
  field_simp [DD] <;>ring

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.shifted_P
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.T_closed

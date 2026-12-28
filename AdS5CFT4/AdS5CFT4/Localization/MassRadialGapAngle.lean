import AdS5CFT4.Localization.MassLocalSecondBand
import AdS5CFT4.Localization.TTStarHankel
/-! # True quartic gap mixed with the entire radial Gaussian tower
The center-invariant quartic gap is a homogeneous Cartan polynomial
of degree four. A genuine loop Ward fixes all its radial insertions.
The ratio to Q² radial weighting follows from the measured actual
quartic gap moment, not an independent angle/radius ansatz.
-/
noncomputable section
open Real Finset MvPolynomial
namespace AdS5CFT4.Localization.MassLocal
open MatrixStein MatrixVectorField ChiralQuadratic

theorem eul_sum{N:ℕ}{α:Type*}(k:ℕ)(S:Finset α)(f:α→Poly N):
    MatrixVectorField.V k (∑i∈S,f i)=∑i∈S,MatrixVectorField.V k (f i):=by
  unfold MatrixVectorField.V
  simp only [map_sum,mul_sum]
  rw [sum_comm]

theorem eul_pow_weight{N:ℕ}(k n:ℕ)(a:ℝ)(q:Poly N)(H:MatrixVectorField.V k q=C a*q):
    MatrixVectorField.V k (q^n)=C (a*n)*q^n:=by
  induction n with
  | zero=>simp [v_one]
  | succ n ih=>
    rw [pow_succ,v_mul,ih,H]
    push_cast
    simp only [map_add,map_mul,map_one,mul_add]
    ring

theorem eul_gap_neutral(N r:ℕ):MatrixVectorField.V 0 (gapPoly N r)=0:=by
  unfold gapPoly
  simp_rw [eul_sum]
  have H(i j:Fin N):MatrixVectorField.V 0 (X i-X j)=C 0*(X i-X j):=by
    simp [v_sub,v_X]
  simp_rw [eul_pow_weight 0 r 0 _ (H _ _),zero_mul,map_zero]
  simp

theorem eul_gap_weight(N r:ℕ):
    MatrixVectorField.V 1 (gapPoly N r)=C (r:ℝ)*gapPoly N r:=by
  unfold gapPoly
  simp_rw [eul_sum]
  have H(i j:Fin N):MatrixVectorField.V 1 (X i-X j)=C 1*(X i-X j):=by
    simp [v_sub,v_X]
  simp_rw [eul_pow_weight 1 r 1 _ (H _ _),one_mul,Finset.mul_sum]

theorem gap4_measured{N:ℕ}(N0:0<N):W (gapPoly N 4)=10*(N:ℝ)^2*d N:=by
  have H:=MassQuartic.pair_four N0
  rw [MatrixStein.measured]
  simp only [gapPoly_eval]
  exact H

theorem gap4_recurrence{N:ℕ}(N0:0<N)(k:ℕ):
    W (gapPoly N 4*(Qp N)^(k+1))=(d N+4+2*k)*W (gapPoly N 4*(Qp N)^k):=by
  let r:=gapPoly N 4*(Qp N)^k
  have H:MatrixVectorField.V 0 r=0:=by
    unfold r
    rw [v_mul,eul_gap_neutral,eul_power_zero N0 k,zero_mul,mul_zero,add_zero]
  have V:MatrixVectorField.V 1 r=C (4+2*(k:ℝ))*r:=by
    unfold r
    rw [v_mul,eul_gap_weight,eul_power_one]
    simp only [map_add]
    ring
  rw [show gapPoly N 4*(Qp N)^(k+1)=Qp N*r by unfold r;rw [pow_succ];ring,
    radial_traceless_loop N0 r H,V,W_Cmul]
  ring

def angleCoeff(N:ℕ):ℝ:=10*(N:ℝ)^2/(d N+2)

theorem gap4_radial_power{N:ℕ}(N0:0<N)(k:ℕ):
    W (gapPoly N 4*(Qp N)^k)=angleCoeff N*W ((Qp N)^(k+2)):=by
  induction k with
  | zero=>
    simp only [pow_zero,mul_one,zero_add,gap4_measured N0,(radial_moments N0).2.1,angleCoeff]
    have D:0<d N+2:=by unfold d;nlinarith [sq_nonneg (N:ℝ)]
    field_simp [D.ne']
  | succ k ih=>
    rw [gap4_recurrence N0 k,ih,show k+1+2=(k+2)+1 by omega,true_radial_recurrence N0 (k+2)]
    push_cast
    ring

open TTStarRadialMeasure
def halfQ(N:ℕ):Poly N:=C (1/2:ℝ)*Qp N
def liftRadial(N:ℕ):Polynomial ℝ →+* Poly N:=Polynomial.eval₂RingHom MvPolynomial.C (halfQ N)

theorem shape_d{N:ℕ}(N0:0<N):shape N=ChiralQuadratic.d N/2:=by
  unfold shape TTStarRadialMeasure.d ChiralQuadratic.d
  have H:1≤N^2:=Nat.succ_le_of_lt (pow_pos N0 _)
  simp [Nat.cast_sub H]

theorem Q_power_rising{N:ℕ}(N0:0<N)(k:ℕ):W ((Qp N)^k)=2^k*rising (shape N) k:=by
  induction k with
  | zero=>simp [W_one,rising_zero]
  | succ k ih=>
    rw [true_radial_recurrence N0 k,ih,pow_succ,rising_succ,shape_d N0]
    ring

theorem lift_monomial(N k:ℕ)(c:ℝ):
    liftRadial N (Polynomial.monomial k c)=C (c*(1/2:ℝ)^k)*(Qp N)^k:=by
  change Polynomial.eval₂ MvPolynomial.C (halfQ N) (Polynomial.monomial k c)=_
  rw [Polynomial.eval₂_monomial]
  unfold halfQ
  simp only [mul_pow,←map_pow,←mul_assoc,←map_mul]

theorem lift_actual_read{N:ℕ}(N2:1<N)(f:Polynomial ℝ):
    W (liftRadial N f)=TTStarRadialPolynomial.read N2 (y:=1) (by norm_num) f:=by
  have N0:0<N:=by omega
  induction f using Polynomial.induction_on' with
  | add f g H J=>rw [map_add,W_add,H,J,map_add]
  | monomial k c=>
    rw [lift_monomial,W_Cmul,Q_power_rising N0 k,TTStarRadialPolynomial.monomial_read]
    simp only [←mul_assoc]
    rw [show c*(1/2:ℝ)^k*2^k=c*((1/2:ℝ)^k*2^k) by ring,←mul_pow]
    norm_num

theorem angle_weighted_read{N:ℕ}(N0:0<N)(f:Polynomial ℝ):
    W (gapPoly N 4*liftRadial N f)=angleCoeff N*W ((Qp N)^2*liftRadial N f):=by
  induction f using Polynomial.induction_on' with
  | add f g H J =>
    simp only [map_add,mul_add,W_add,H,J]
  | monomial k c=>
    rw [lift_monomial]
    have A:gapPoly N 4*(C (c*(1/2:ℝ)^k)*(Qp N)^k)=
      C (c*(1/2:ℝ)^k)*(gapPoly N 4*(Qp N)^k):=by ring
    have B:(Qp N)^2*(C (c*(1/2:ℝ)^k)*(Qp N)^k)=
      C (c*(1/2:ℝ)^k)*(Qp N)^(k+2):=by rw [pow_add];ring
    rw [A,B,W_Cmul,W_Cmul,gap4_radial_power N0 k]
    ring

#print axioms gap4_radial_power
#print axioms lift_actual_read
#print axioms angle_weighted_read
end AdS5CFT4.Localization.MassLocal

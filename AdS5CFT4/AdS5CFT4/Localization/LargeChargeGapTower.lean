import AdS5CFT4.Localization.LargeChargeGapMeasured
import AdS5CFT4.Localization.MassRadialLaguerreMoments
/-! Actual arbitrary-rank Cartesian Gaussian Gram of the radial
maximal-trace tower and every weighted ordered gap power. The
true radial Gamma law of X=Tr(A₀²)/2 is matched by the independent
polynomial Euler recurrence; the gap insertion uses the proven
angular coefficient, not an independently assumed angular measure. -/
noncomputable section
open Real Finset MvPolynomial MeasureTheory
namespace AdS5CFT4.Localization.LargeChargeGap
open MatrixStein ChiralQuadratic TTStarRadialMeasure TTStarRadialPolynomial TTStarLaguerreTower TTStarHankel

def halfQ(N:ℕ):Poly N:=C (1/2:ℝ)*Qp N
def lift(N:ℕ):Polynomial ℝ→+*Poly N:=Polynomial.eval₂RingHom MvPolynomial.C (halfQ N)

theorem shape_eq{N:ℕ}(N0:0<N):shape N=ChiralQuadratic.d N/2:=by
  unfold shape TTStarRadialMeasure.d ChiralQuadratic.d
  have H:1≤N^2:=Nat.succ_le_of_lt (pow_pos N0 _)
  simp [Nat.cast_sub H]

theorem Q_rising{N:ℕ}(N0:0<N)(k:ℕ):W ((Qp N)^k)=2^k*rising (shape N) k:=by
  induction k with
  | zero=>simp [W_one,rising_zero]
  | succ k ih=>rw [Q_recurrence N0,ih,pow_succ,rising_succ,shape_eq N0];ring

theorem lift_monomial(N k:ℕ)(c:ℝ):
    lift N (Polynomial.monomial k c)=C (c*(1/2:ℝ)^k)*(Qp N)^k:=by
  change Polynomial.eval₂ MvPolynomial.C (halfQ N) (Polynomial.monomial k c)=_
  rw [Polynomial.eval₂_monomial]
  unfold halfQ
  simp only [mul_pow,←map_pow,←mul_assoc,←map_mul]

theorem lift_X(N:ℕ):lift N Polynomial.X=halfQ N:=by
  change Polynomial.eval₂ MvPolynomial.C (halfQ N) Polynomial.X=_
  rw [Polynomial.eval₂_X]

theorem lift_C(N:ℕ)(c:ℝ):lift N (Polynomial.C c)=C c:=by
  change Polynomial.eval₂ MvPolynomial.C (halfQ N) (Polynomial.C c)=_
  simp

theorem lift_read{N:ℕ}(N2:1<N)(f:Polynomial ℝ):
    W (lift N f)=TTStarRadialPolynomial.read N2 (y:=1) (by norm_num) f:=by
  induction f using Polynomial.induction_on' with
  | add f g H J=>rw [map_add,W_add,H,J,map_add]
  | monomial k c=>
    rw [lift_monomial,W_Cmul,Q_rising (by omega:0<N) k,TTStarRadialPolynomial.monomial_read]
    simp only [←mul_assoc]
    rw [show c*(1/2:ℝ)^k*2^k=c*((1/2:ℝ)^k*2^k) by ring,←mul_pow]
    norm_num

theorem gap_poly_read{N:ℕ}(N2:1<N)(p:ℕ)(f:Polynomial ℝ):
    W (gapPower N p*lift N f)=angularMoment N p*W ((Qp N)^p*lift N f):=by
  induction f using Polynomial.induction_on' with
  | add f g H J=>simp only [map_add,mul_add,W_add,H,J]
  | monomial k c=>
    rw [lift_monomial]
    have A:gapPower N p*(C (c*(1/2:ℝ)^k)*(Qp N)^k)=
      C (c*(1/2:ℝ)^k)*(gapPower N p*(Qp N)^k):=by ring
    have B:(Qp N)^p*(C (c*(1/2:ℝ)^k)*(Qp N)^k)=
      C (c*(1/2:ℝ)^k)*(Qp N)^(k+p):=by rw [pow_add];ring
    rw [A,B,W_Cmul,W_Cmul,gap_radial_power N2 p k]
    ring

def tower(N j:ℕ):Poly N:=lift N (MassLocal.Lp N j)
def towerNorm(N j:ℕ):ℝ:=h (shape N) j

theorem norm_tower{N:ℕ}(N2:1<N)(j:ℕ):
    W (tower N j*tower N j)=towerNorm N j:=by
  unfold tower towerNorm
  rw [←map_mul,lift_read N2,←pow_two]
  exact MassLocal.radial_read_sq N2 j

theorem tower_positive{N:ℕ}(N2:1<N)(j:ℕ):0<towerNorm N j:=by
  unfold towerNorm h
  positivity [rising_positive (shape_positive N2) j]

theorem scaled_Q_lift(N j p:ℕ):
    C (((2*(j:ℝ))⁻¹)^p)*(Qp N)^p=
      lift N ((Polynomial.C ((j:ℝ)⁻¹)*Polynomial.X)^p):=by
  have S:((2*(j:ℝ))⁻¹)=(j:ℝ)⁻¹*(1/2):=by
    by_cases J:j=0
    · subst j;simp
    · have Z:(j:ℝ)≠0:=by exact_mod_cast J
      field_simp [Z]
  rw [S]
  simp only [map_pow,map_mul,lift_C,lift_X,halfQ,mul_pow,mul_assoc]

def radialMoment{N:ℕ}(N2:1<N)(j p:ℕ):ℝ:=
  MassLocal.Rread N2 ((Polynomial.C ((j:ℝ)⁻¹)*Polynomial.X)^p*(MassLocal.Lp N j)^2)/towerNorm N j

def gapScaledPoly(N j p:ℕ):Poly N:=C (((2*(j:ℝ))⁻¹)^p)*gapPower N p

theorem tower_gap_exact{N:ℕ}(N2:1<N)(j p:ℕ):
    W (gapScaledPoly N j p*(tower N j*tower N j))/towerNorm N j=angularMoment N p*radialMoment N2 j p:=by
  unfold gapScaledPoly tower
  rw [mul_assoc,W_Cmul,←map_mul,gap_poly_read N2 p]
  rw [show ((2*(j:ℝ))⁻¹)^p*(angularMoment N p*W ((Qp N)^p*lift N (MassLocal.Lp N j*MassLocal.Lp N j)))=
      angularMoment N p*(((2*(j:ℝ))⁻¹)^p*W ((Qp N)^p*lift N (MassLocal.Lp N j*MassLocal.Lp N j))) by ring,
      ←W_Cmul,←mul_assoc,scaled_Q_lift,←map_mul,lift_read N2]
  unfold radialMoment MassLocal.Rread
  rw [←mul_div_assoc,pow_two]
#print axioms tower_gap_exact
end AdS5CFT4.Localization.LargeChargeGap

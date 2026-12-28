import AdS5CFT4.Localization.MassRadialGapAngle
import AdS5CFT4.Localization.MassRadialLaguerreMoments
/-! # True Cartan realization of the whole maximal-trace tower
Transfer the previously measured radial Gamma orthogonality to the
original Cartan model via the independently proved all-moment equality.
This constructs every finite-rank lower Gram and its nondegeneracy,
rather than postulating a diagonal basis in the interacting matrix.
-/
noncomputable section
open Real Finset Filter Set MvPolynomial Matrix
open scoped Topology
namespace AdS5CFT4.Localization.MassLocal
open MatrixStein ChiralQuadratic TTStarRadialMeasure TTStarHankel TTStarLaguerreTower

def tower(N n:ℕ):Poly N:=liftRadial N (Lp N n)
def lowerTower(N n:ℕ)(i:Fin n):Poly N:=liftRadial N (Polynomial.X^i.val)

theorem tower_norm{N:ℕ}(N2:1<N)(n:ℕ):W (tower N n*tower N n)=h (shape N) n:=by
  unfold tower
  rw [←map_mul,lift_actual_read N2,←pow_two]
  exact radial_read_sq N2 n

theorem tower_norm_positive{N:ℕ}(N2:1<N)(n:ℕ):0<W (tower N n*tower N n):=by
  rw [tower_norm N2]
  unfold h
  positivity [rising_positive (shape_positive N2) n]

theorem lowerTower_orthog{N:ℕ}(N2:1<N)(n:ℕ)(s:ℝ)(i:Fin n):
    cross (lowerTower N n) (tower N n) s 0 i=0:=by
  rw [cross,localMoment_zero,measured_read]
  unfold lowerTower tower
  rw [←map_mul,lift_actual_read N2]
  exact lower_power_zero N2 (by norm_num) i.isLt

theorem lowerTower_gram{N:ℕ}(N2:1<N)(n:ℕ)(s:ℝ):
    gram (lowerTower N n) s 0=moments (shape N) n:=by
  ext i j
  rw [gram,localMoment_zero,measured_read]
  unfold lowerTower TTStarHankel.moments
  rw [←map_mul,←pow_add,lift_actual_read N2,TTStarRadialPolynomial.power_read]

theorem lowerTower_det{N:ℕ}(N2:1<N)(n:ℕ)(s:ℝ):(gram (lowerTower N n) s 0).det≠0:=by
  rw [lowerTower_gram N2,true_hankel_det N2]
  apply ne_of_gt
  apply prod_pos
  intro i _
  unfold h
  positivity [rising_positive (shape_positive N2) i.val]

theorem lift_X(N:ℕ):liftRadial N Polynomial.X=halfQ N:=by
  change Polynomial.eval₂ MvPolynomial.C (halfQ N) Polynomial.X=_
  rw [Polynomial.eval₂_X]

theorem Qp_lift(N:ℕ):Qp N=C 2*liftRadial N Polynomial.X:=by
  rw [lift_X,halfQ,←mul_assoc,←map_mul]
  norm_num

theorem Qp_square_lift(N:ℕ):(Qp N)^2=C 4*liftRadial N (Polynomial.X^2):=by
  rw [Qp_lift N,mul_pow,←map_pow,←map_pow]
  norm_num

theorem tower_Q{N:ℕ}(N2:1<N)(n:ℕ):
    W ((tower N n*tower N n)*Qp N)=2*(shape N+2*n)*h (shape N) n:=by
  unfold tower
  rw [Qp_lift,show liftRadial N (Lp N n)*liftRadial N (Lp N n)*(C 2*liftRadial N Polynomial.X)=
    C 2*(liftRadial N Polynomial.X*(liftRadial N (Lp N n)*liftRadial N (Lp N n))) by ring,
    W_Cmul,←map_mul,←map_mul,lift_actual_read N2,←pow_two,radial_state_mean N2]
  ring

theorem tower_Q_square{N:ℕ}(N2:1<N)(n:ℕ):
    W ((Qp N)^2*(tower N n*tower N n))=
       4*((shape N)^2+shape N+6*(shape N)*n+6*(n:ℝ)^2)*h (shape N) n:=by
  unfold tower
  rw [Qp_square_lift,mul_assoc,W_Cmul,←map_mul,←map_mul,lift_actual_read N2,←pow_two,radial_state_second N2]
  ring

theorem gap2_weighted{N:ℕ}(N0:0<N)(p:Poly N):
    W (p*gapPoly N 2)=2*N*W (p*Qp N):=by
  rw [MatrixStein.measured,MatrixStein.measured]
  simp only [map_mul,gapPoly_eval,ChiralQuadratic.actual N0]
  simp_rw [MassWilson.centered_pair N0,show ∀x:cartan N,eval x p*(2*N*Q x)=2*N*(eval x p*Q x) by intro;ring,MeasureTheory.integral_const_mul]
  ring

theorem tower_first_jet{N:ℕ}(N2:1<N)(n:ℕ):
    firstJet (tower N n)=48*N*n*MassKernel.moment 3*h (shape N) n:=by
  have N0:0<N:=by omega
  unfold firstJet
  rw [gap2_weighted N0,tower_Q N2,tower_norm N2,MassPairs.measured_pair_two N0,shape_d N0]
  unfold ChiralQuadratic.d
  ring

theorem tower_gap4{N:ℕ}(N2:1<N)(n:ℕ):
    W ((tower N n*tower N n)*gapPoly N 4)=angleCoeff N*
      W ((Qp N)^2*(tower N n*tower N n)):=by
  unfold tower
  rw [mul_comm,←map_mul,angle_weighted_read (by omega:0<N),map_mul]

theorem tower_second_jet{N:ℕ}(N2:1<N)(n:ℕ):
    secondJet (tower N n)=
      -1200*(N:ℝ)^2*n*(ChiralQuadratic.d N+2*n)/(ChiralQuadratic.d N+2)*MassKernel.moment 5*h (shape N) n:=by
  have N0:0<N:=by omega
  unfold secondJet
  rw [tower_gap4 N2,tower_Q_square N2,tower_norm N2,MassQuartic.pair_four N0,shape_d N0]
  unfold angleCoeff
  have D:0<ChiralQuadratic.d N+2:=by unfold ChiralQuadratic.d;nlinarith [sq_nonneg (N:ℝ)]
  field_simp [D.ne']
  unfold ChiralQuadratic.d
  ring

#print axioms lowerTower_det
#print axioms tower_first_jet
#print axioms tower_second_jet
end AdS5CFT4.Localization.MassLocal

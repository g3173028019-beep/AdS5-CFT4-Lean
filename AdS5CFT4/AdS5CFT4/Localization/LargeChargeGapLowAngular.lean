import AdS5CFT4.Localization.LargeChargeGapMeasured
/-! Exact first angular normalization of the ordered pair distribution,
as needed by the true all-charge kernel bound. -/
noncomputable section
open Real Finset MvPolynomial MeasureTheory
namespace AdS5CFT4.Localization.LargeChargeGap
open MatrixStein ChiralQuadratic MassPairs MassRadius

theorem gap2_point{N:ℕ}(N0:0<N)(x:cartan N):
    eval x (gapPower N 1)=2*(N:ℝ)*Q x:=by
  rw [gap_eval]
  change pair 2 x=_
  rw [pair_two,projected N0]
  have H:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  change 2*N*R x-2*(traceX x)^2=_
  field_simp [H] <;>ring

theorem angular_one{N:ℕ}(N2:1<N):angularMoment N 1=2*(N:ℝ):=by
  unfold angularMoment
  have Q0:=Q_positive N2 1
  have E:W (gapPower N 1)=W (C (2*(N:ℝ))*(Qp N)^1):=by
    rw [measured,measured]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [map_mul,map_pow,eval_C,Q_eval (by omega:0<N),pow_one]
    exact gap2_point (by omega:0<N) x
  rw [E,W_Cmul]
  field_simp [Q0.ne']

theorem angular_zero{N:ℕ}(N2:1<N):angularMoment N 0=(N:ℝ)^2:=by
  unfold angularMoment
  have E:gapPower N 0=C ((N:ℝ)^2):=by
    unfold gapPower
    simp only [mul_zero,pow_zero]
    have J:(∑_i:Fin N,∑_j:Fin N,(1:Poly N))=(C (∑_i:Fin N,∑_j:Fin N,(1:ℝ)):Poly N):=by
      simp only [map_sum,map_one]
    rw [J]
    congr 1
    simp
    ring
  rw [E,pow_zero,W_one,div_one]
  rw [←mul_one (C ((N:ℝ)^2):Poly N),W_Cmul,W_one,mul_one]
#print axioms angular_one
#print axioms angular_zero
end AdS5CFT4.Localization.LargeChargeGap

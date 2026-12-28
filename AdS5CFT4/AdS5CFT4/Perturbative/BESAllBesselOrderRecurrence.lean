import AdS5CFT4.Perturbative.BESAllBesselDifferential
/-! Genuine arbitrary-order recurrence n J_n(2x)=
x(J_(n−1)(2x)+J_(n+1)(2x)) by original angular FTC,
including the first n=1 recurrence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real
open scoped Interval

def angularPrim(n:ℕ)(x θ:ℝ):ℝ:=
  phaseSign n/π*sin ((n:ℝ)*θ)*evenWave n x θ

def angularPrimDer(n:ℕ)(x θ:ℝ):ℝ:=
  phaseSign n/π*((n:ℝ)*cos ((n:ℝ)*θ)*evenWave n x θ+
    sin ((n:ℝ)*θ)*(if n%2=0 then 2*x*sin θ*sin (2*x*cos θ)
      else -(2*x*sin θ*cos (2*x*cos θ))))

theorem angularPrim_jet(n:ℕ)(x θ:ℝ):
    HasDerivAt (angularPrim n x) (angularPrimDer n x θ) θ:=by
  unfold angularPrim angularPrimDer evenWave
  have P:=((hasDerivAt_id' θ).const_mul (n:ℝ)).sin
  have E:= (hasDerivAt_cos θ).const_mul (2*x)
  by_cases H:n%2=0
  · simp only [H,if_true]
    convert (P.mul E.cos).const_mul (phaseSign n/π) using 1 <;> first | (funext a; simp only [Pi.mul_apply];ring) | ring
  · simp only [H,if_false]
    convert (P.mul E.sin).const_mul (phaseSign n/π) using 1 <;> first | (funext a; simp only [Pi.mul_apply];ring) | ring

theorem angularPrim_adjacent(n:ℕ)(x θ:ℝ):
    angularPrimDer (n+1) x θ=(n+1:ℝ)*jInt (n+1) x θ-
      x*(jInt n x θ+jInt (n+2) x θ):=by
  have E:cos ((n:ℝ)*θ)-cos (((n:ℝ)+2)*θ)=2*sin (((n:ℝ)+1)*θ)*sin θ:=by
    rw [show (n:ℝ)*θ=((n:ℝ)+1)*θ-θ by ring,show ((n:ℝ)+2)*θ=((n:ℝ)+1)*θ+θ by ring,
      cos_sub,cos_add]
    ring
  unfold angularPrimDer jInt evenWave
  rw [phaseSign_two]
  push_cast
  by_cases P:n%2=0
  · rw [phaseSign_succ_even n P]
    simp only [P,show (n+1)%2=1 by omega,show (n+2)%2=0 by omega,if_true,if_false]
    norm_num
    linear_combination phaseSign n/π*x*cos (2*x*cos θ)*E
  · rw [phaseSign_succ_odd n (by omega)]
    simp only [P,show (n+1)%2=0 by omega,show (n+2)%2=1 by omega,if_true,if_false]
    norm_num
    linear_combination phaseSign n/π*x*sin (2*x*cos θ)*E

theorem angularPrim_endpoint0(n:ℕ)(x:ℝ):angularPrim n x 0=0:=by simp [angularPrim]
theorem angularPrim_endpointPi(n:ℕ)(x:ℝ):angularPrim n x π=0:=by simp [angularPrim,sin_nat_mul_pi]

theorem allJ_order_rec(n:ℕ)(x:ℝ):
    (n+1:ℝ)*allJ (n+1) x=x*(allJ n x+allJ (n+2) x):=by
  -- Supply the exact continuous derivative via the measured pointwise identity.
  have C:Continuous (angularPrimDer (n+1) x):=by
    rw [show angularPrimDer (n+1) x=fun θ=>(n+1:ℝ)*jInt (n+1) x θ-
          x*(jInt n x θ+jInt (n+2) x θ) by funext θ; exact angularPrim_adjacent n x θ]
    exact ((jInt_cont (n+1) x).const_mul _).sub (((jInt_cont n x).add (jInt_cont (n+2) x)).const_mul _)
  have T:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π)
    (fun θ _=>angularPrim_jet (n+1) x θ) (C.intervalIntegrable _ _)
  rw [angularPrim_endpoint0,angularPrim_endpointPi,sub_self] at T
  simp_rw [angularPrim_adjacent] at T
  have A:IntervalIntegrable (fun y=>(n+1:ℝ)*jInt (n+1) x y) MeasureTheory.volume 0 π:=((jInt_cont (n+1) x).const_mul _).intervalIntegrable _ _
  have B:IntervalIntegrable (fun y=>x*(jInt n x y+jInt (n+2) x y)) MeasureTheory.volume 0 π:=(((jInt_cont n x).add (jInt_cont (n+2) x)).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub A B,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((jInt_cont n x).intervalIntegrable _ _) ((jInt_cont (n+2) x).intervalIntegrable _ _),
    jInt_integral,jInt_integral,jInt_integral] at T
  exact sub_eq_zero.mp T

#print axioms allJ_order_rec
end AdS5CFT4.Perturbative.BES

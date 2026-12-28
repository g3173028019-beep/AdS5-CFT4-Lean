import AdS5CFT4.Moduli.FullD3NullCircle
/-! Exact radial Euler acceleration on the original full D3 affine
null action, including the nonzero radial-velocity metric derivative.
At the circular radius the actual potential has strictly negative
second derivative, hence local fixed-charge radial barrier
instability. This is not stability of the full background. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Null
open Real Set Filter FullBlackD3
open scoped Topology

theorem potentialD_exact {B C r:ℝ}(rp:0<r):
    potentialD B C r=2*polynomial B C (r^4)/(r^3*(r^4+C)^2):=by
  unfold potentialD vXD
  rw [show (r^2)^2=r^4 by ring]
  by_cases h:r^4+C=0
  · simp [h]
  · field_simp [rp.ne',h] <;>ring

theorem polynomial_jet(B C s:ℝ):
    HasDerivAt (polynomial B C) (C+3*B-2*s) s:=by
  unfold polynomial
  convert (((hasDerivAt_id' s).pow 2).neg.fun_add
      ((hasDerivAt_id' s).const_mul (C+3*B))).add_const (B*C) using 1 <;>ring

theorem actual_potential_second_at_circle {B C:ℝ}(Bp:0≤B)(Cp:0<C):
    HasDerivAt (potentialD B C) (-8*sqrt (disc B C)/(critS B C+C)^2) (critR B C):=by
  let r:=critR B C
  have R:=critical_admissible Bp Cp
  have rp:0<r:=R.1.1
  have S:r^4=critS B C:=R.2
  have Z:polynomial B C (r^4)=0:=by rw [S,polynomial_factor Bp Cp];ring
  let K:ℝ→ℝ:=fun t=>2/(t^3*(t^4+C)^2)
  have DK:DifferentiableAt ℝ K r:=by
    unfold K
    fun_prop (disch:=positivity)
  have X:HasDerivAt (fun t:ℝ=>t^4) (4*r^3) r:=by
    simpa using hasDerivAt_pow 4 r
  have Y:HasDerivAt (polynomial B C) (C+3*B-2*r^4) (r^4):=polynomial_jet B C (r^4)
  have D:HasDerivAt (fun t:ℝ=>polynomial B C (t^4)) ((C+3*B-2*r^4)*(4*r^3)) r:=by
    change HasDerivAt (polynomial B C ∘ fun t:ℝ=>t^4) ((C+3*B-2*r^4)*(4*r^3)) r
    exact Y.comp r X
  have E:=DK.hasDerivAt.fun_mul D
  rw [Z,mul_zero,zero_add] at E
  have V:C+3*B-2*r^4= -sqrt (disc B C):=by rw [S];unfold critS;ring
  rw [V] at E
  have J:HasDerivAt (fun t:ℝ=>K t*polynomial B C (t^4))
      (-8*sqrt (disc B C)/(critS B C+C)^2) r:=by
    apply E.congr_deriv
    unfold K
    rw [←S]
    field_simp [rp.ne',show r^4+C≠0 by positivity] <;>ring
  apply J.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds rp] with t T
  rw [potentialD_exact T]
  unfold K
  ring

def fullForce(B C r dt dr dφ:ℝ):ℝ:=
  (-deriv (F B C) r*dt^2-deriv (F B C) r*dr^2/(F B C r)^2+deriv (S C) r*dφ^2)/2

theorem actual_full_force {B C r:ℝ}(Cp:0<C)(hp:admissible B r)(dt dr dφ:ℝ):
    HasDerivAt (fun x=>lag B C x dt dr dφ) (fullForce B C r dt dr dφ) r:=by
  have fp:=F_pos Cp hp
  have A:HasDerivAt (F B C) (deriv (F B C) r) r:=(F_differentiable (B:=B) Cp hp.1).hasDerivAt
  have S':HasDerivAt (S C) (deriv (S C) r) r:=(S_differentiable Cp hp.1).hasDerivAt
  have M:= (hasDerivAt_const r (dr^2)).fun_div A fp.ne'
  unfold lag fullForce
  apply ((((A.neg.mul_const (dt^2)).fun_add M).fun_add (S'.mul_const (dφ^2))).div_const 2).congr_deriv
  ring

theorem radial_momentum_deriv {B C:ℝ}{r v:ℝ→ℝ}{t dd:ℝ}(Cp:0<C)(hp:admissible B (r t))
    (R:HasDerivAt r (v t) t)(V:HasDerivAt v dd t):
    HasDerivAt (fun s=>radialMomentum B C (r s) (v s))
      (dd/F B C (r t)-(v t)^2*deriv (F B C) (r t)/(F B C (r t))^2) t:=by
  have A:= (F_differentiable (B:=B) Cp hp.1).hasDerivAt.comp t R
  apply (V.fun_div A (F_pos Cp hp).ne').congr_deriv
  simp only [Function.comp_apply]
  field_simp [(F_pos Cp hp).ne'] <;>ring

theorem actual_radial_EL_reduction {B C r:ℝ}(Cp:0<C)(hp:admissible B r)
    (dt dr dφ dd:ℝ)(null:lag B C r dt dr dφ=0)
    (EL:dd/F B C r-dr^2*deriv (F B C) r/(F B C r)^2=fullForce B C r dt dr dφ):
    dd= -(spin C r dφ)^2/2*potentialD B C r:=by
  have fp:=F_pos Cp hp
  have sp:=S_pos Cp hp.1
  have V:potentialD B C r=(deriv (F B C) r*S C r-F B C r*deriv (S C) r)/(S C r)^2:=
    (potential_deriv Cp hp.1 B).unique
      ((F_differentiable (B:=B) Cp hp.1).hasDerivAt.fun_div (S_differentiable Cp hp.1).hasDerivAt sp.ne')
  have H:=actual_radial_constraint Cp hp dt dr dφ null
  rw [V]
  unfold spin energy potential at H
  unfold fullForce at EL
  unfold spin
  field_simp [fp.ne',sp.ne'] at H EL ⊢
  apply (mul_left_inj' fp.ne').1
  linear_combination EL+deriv (F B C) r*H

theorem local_radial_rate_positive {B C J:ℝ}(Bp:0≤B)(Cp:0<C)(Jp:0<J):
    ∃s>0,HasDerivAt (fun r=>-J^2/2*potentialD B C r) s (critR B C):=by
  have D:=actual_potential_second_at_circle Bp Cp
  refine ⟨(-J^2/2)*(-8*sqrt (disc B C)/(critS B C+C)^2),?_,D.const_mul _⟩
  have A:=roots_data Bp Cp
  have P:sqrt (disc B C)>0:=sqrt_pos.mpr A.2.2
  have Q:0<critS B C+C:=by linarith
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos Jp)) (by norm_num)) (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos Q))

#print axioms actual_potential_second_at_circle
#print axioms actual_full_force
#print axioms radial_momentum_deriv
#print axioms actual_radial_EL_reduction
#print axioms local_radial_rate_positive
end AdS5CFT4.Moduli.FullBlackD3.Null

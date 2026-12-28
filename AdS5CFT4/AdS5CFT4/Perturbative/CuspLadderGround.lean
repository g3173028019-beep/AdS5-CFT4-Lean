import AdS5CFT4.Perturbative.CuspLadderSeparation

/-! φ=0 actual Pöschl–Teller ground wave from the derived
cylinder scalar rung. The bound-state energy is obtained
by the true differential jets, not the hypergeometric
eigenvalue formula as an input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real

def nu(κ:ℝ):ℝ:=(sqrt (1+κ)-1)/2
def ground(v x:ℝ):ℝ:=exp (-v*log (cosh (x/2)))
def q(v x:ℝ):ℝ:=v/2*(sinh (x/2)/cosh (x/2))
def q1(v x:ℝ):ℝ:=v/(4*cosh (x/2)^2)

theorem nu_equation(κ:ℝ)(K:0≤κ):nu κ*(nu κ+1)=κ/4:=by
  unfold nu
  nlinarith [Real.sq_sqrt (show 0≤1+κ by linarith)]

theorem nu_pos(κ:ℝ)(K:0<κ):0<nu κ:=by
  unfold nu
  have H:=Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) (show (1:ℝ)<1+κ by linarith)
  rw [Real.sqrt_one] at H
  linarith

theorem q_deriv(v x:ℝ):HasDerivAt (q v) (q1 v x) x:=by
  have A:HasDerivAt (fun t:ℝ=>sinh (t/2)) (cosh (x/2)/2) x:=by
    convert ((hasDerivAt_id x).div_const 2).sinh using 1 <;> (try simp only [id]) <;>ring
  have B:HasDerivAt (fun t:ℝ=>cosh (t/2)) (sinh (x/2)/2) x:=by
    convert ((hasDerivAt_id x).div_const 2).cosh using 1 <;> (try simp only [id]) <;>ring
  unfold q q1
  convert (A.div B (Real.cosh_pos _).ne').const_mul (v/2) using 1
  field_simp [(Real.cosh_pos (x/2)).ne']
  linear_combination -4*v*(Real.cosh_sq_sub_sinh_sq (x/2))

theorem ground_deriv(v x:ℝ):
    HasDerivAt (ground v) (-(q v x)*ground v x) x:=by
  have C:HasDerivAt (fun t:ℝ=>cosh (t/2)) (sinh (x/2)/2) x:=by
    convert ((hasDerivAt_id x).div_const 2).cosh using 1 <;> (try simp only [id]) <;>ring
  have D:=((C.log (Real.cosh_pos _).ne').const_mul (-v)).exp
  unfold ground q
  convert D using 1 <;>ring

def ground1(v x:ℝ):ℝ:=-(q v x)*ground v x
def ground2(v x:ℝ):ℝ:=((q v x)^2-q1 v x)*ground v x

theorem ground_second_jet(v x:ℝ):HasDerivAt (ground1 v) (ground2 v x) x:=by
  unfold ground1 ground2
  convert (q_deriv v x).neg.mul (ground_deriv v x) using 1 <;>simp only [Pi.neg_apply] <;>ring

theorem ground_positive(v x:ℝ):0<ground v x:=exp_pos _

theorem potential_factor(κ x:ℝ)(K:0≤κ):
    (q (nu κ) x)^2-q1 (nu κ) x=(nu κ)^2/4-kernel κ 0 (x,0):=by
  rw [zeroAngle_rung,sub_zero]
  have C:=nu_equation κ K
  unfold q q1
  field_simp [(Real.cosh_pos (x/2)).ne']
  linear_combination -64*(nu κ)^2*Real.cosh_sq_sub_sinh_sq (x/2)-64*C

theorem actual_ground_eigen(κ x:ℝ)(K:0≤κ):
    schrodinger κ 0 (ground (nu κ)) x=-(nu κ)^2/4*ground (nu κ) x:=by
  have D:deriv (ground (nu κ))=ground1 (nu κ):=by
    funext z;exact (ground_deriv (nu κ) z).deriv
  unfold schrodinger
  rw [D,(ground_second_jet (nu κ) x).deriv,ground2,potential_factor κ x K]
  ring

theorem actual_growing_mode(κ T S:ℝ)(K:0≤κ):
    deriv (fun s=>deriv (fun t=>separate (nu κ) (ground (nu κ)) t s) T) S=
      kernel κ 0 (T,S)*separate (nu κ) (ground (nu κ)) T S:=by
  apply (actual_separation κ 0 (nu κ) T S (ground _) (ground1 _) (ground2 _)
    (ground_deriv _) (ground_second_jet _)).2
  have H:=actual_ground_eigen κ (T-S) K
  linear_combination H

#print axioms nu_equation
#print axioms actual_ground_eigen
#print axioms actual_growing_mode
end AdS5CFT4.Perturbative.CuspLadder

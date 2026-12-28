import AdS5CFT4.Gauge.RindlerWedge
/-! Actual flat boundary right-wedge map. The physical conformal
boundary metric of the derived bulk geometry is −dt²+L²dH³².
The true Minkowski interval at distinct points has exactly the
hyperbolic invariant h−cosh(Δt/L), including the two Weyl factors. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real
def rho(s:ℝ):ℝ:=exp (-s)
def minkowskiBoost(L t s:ℝ):BAmbient:=boostEmbed (rho s) (t/L)
def flatInterval(L t s y z T S Y Z:ℝ):ℝ:=
  boostQuad (minkowskiBoost L t s-minkowskiBoost L T S)+(y-Y)^2+(z-Z)^2
def hInvariant(s y z S Y Z:ℝ):ℝ:=
  ((rho s)^2+(rho S)^2+(y-Y)^2+(z-Z)^2)/(2*rho s*rho S)
theorem true_boundary_weyl {L v a b c d:ℝ}{t s y z:ℝ→ℝ}(lp:0<L)
    (T:HasDerivAt t a v)(S:HasDerivAt s b v)(Y:HasDerivAt y c v)(Z:HasDerivAt z d v):
    boostQuad (deriv (fun u=>minkowskiBoost L (t u) (s u)) v)+(deriv y v)^2+(deriv z v)^2=
      (rho (s v))^2/L^2*(-a^2+L^2*(b^2+(exp (s v))^2*(c^2+d^2))):=by
  have R:HasDerivAt (fun u=>rho (s u)) (-rho (s v)*b) v:=by
    unfold rho
    apply S.neg.exp.congr_deriv;simp
  unfold minkowskiBoost
  rw [true_boost_pullback R (T.div_const L),Y.deriv,Z.deriv]
  unfold rho
  field_simp [lp.ne']
  linear_combination -L^2*(c^2+d^2)*(exp (s v)*exp (-(s v))+1)*exp_pair (s v)
theorem h_invariant_ge_one (s y z S Y Z:ℝ):1≤hInvariant s y z S Y Z:=by
  unfold hInvariant
  have sp:0<rho s:=exp_pos _
  have Sp:0<rho S:=exp_pos _
  apply (le_div_iff₀ (by positivity:0<2*rho s*rho S)).mpr
  nlinarith [sq_nonneg (rho s-rho S),sq_nonneg (y-Y),sq_nonneg (z-Z)]
theorem exact_flat_interval(L t s y z T S Y Z:ℝ):
    flatInterval L t s y z T S Y Z=
      2*rho s*rho S*(hInvariant s y z S Y Z-cosh ((t-T)/L)):=by
  simp [flatInterval,minkowskiBoost,boostQuad,boostEmbed,Pi.sub_apply,hInvariant,sub_div,cosh_sub]
  field_simp [show rho s≠0 from (exp_pos _).ne',show rho S≠0 from (exp_pos _).ne']
  linear_combination (rho s)^2*cosh_sq_sub_sinh_sq (t/L)+(rho S)^2*cosh_sq_sub_sinh_sq (T/L)
theorem right_wedge_onto {L:ℝ}(lp:0<L)(X:BAmbient)(P:|X 0|<X 1):
    ∃t s:ℝ,minkowskiBoost L t s=X:=by
  have q:0<boostQuad X:=by
    unfold boostQuad
    have h:=abs_lt.mp P
    nlinarith [mul_pos (show 0<X 1+X 0 by linarith [h.1]) (sub_pos.mpr h.2)]
  let R:=sqrt (boostQuad X)
  have rp:0<R:=sqrt_pos.mpr q
  have R2:R^2=boostQuad X:=sq_sqrt q.le
  let s:= -log R
  let t:=L*log ((X 1+X 0)/R)
  refine ⟨t,s,?_⟩
  have E:rho s=R:=by unfold rho s;rw [neg_neg,exp_log rp]
  have T:t/L=log ((X 1+X 0)/R):=by unfold t;field_simp [lp.ne']
  rw [minkowskiBoost,E,T]
  exact boost_reconstruction rp P R2.symm
#print axioms true_boundary_weyl
#print axioms exact_flat_interval
#print axioms right_wedge_onto
end AdS5CFT4.Gauge.Rindler

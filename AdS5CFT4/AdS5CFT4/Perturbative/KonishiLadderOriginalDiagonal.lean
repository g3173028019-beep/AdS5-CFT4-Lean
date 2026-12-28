import AdS5CFT4.Perturbative.KonishiLadderDiagonal

/-! The actual off-diagonal Drummond Eq.3.26 real power-series
representation has the previously used diagonal values as genuine
limits. Restrict to x,y real signed roots with |x|,|y|<1, nearby
away from zero; the graph identity itself is the cited input.
The real diagonal is the Euclidean collinear slice. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter
open scoped Topology

def divided(s:ℕ)(x y:ℝ):ℝ:=(Li (s+1) x-Li (s+1) y)/(x-y)
def off1(x y:ℝ):ℝ:=2*divided 1 x y-log (x*y)*divided 0 x y
def off2(x y:ℝ):ℝ:=6*divided 3 x y-3*log (x*y)*divided 2 x y+
    (log (x*y))^2/2*divided 1 x y

theorem div_limit(s:ℕ){x:ℝ}(P:|x|<1):
    Tendsto (divided s x) (𝓝[≠] x) (𝓝 (D s x)):=by
  -- Reversing numerator and denominator leaves the divided difference unchanged.
  have F:divided s x=slope (Li (s+1)) x:=by
    funext y
    unfold divided
    rw [slope_def_field]
    rw [show Li (s+1) x-Li (s+1) y= -(Li (s+1) y-Li (s+1) x) by ring,show x-y= -(y-x) by ring,neg_div_neg_eq]
  rw [F]
  exact (actual_li_derivative s P).tendsto_slope

theorem diag_log(x:ℝ)(X:x≠0):
    Tendsto (fun y=>log (x*y)) (𝓝[≠] x) (𝓝 (2*log x)):=by
  have L:ContinuousAt (fun y=>log (x*y)) x:=
    (Real.continuousAt_log (mul_ne_zero X X)).comp
      (show ContinuousAt (fun y=>x*y) x by fun_prop)
  have H:Tendsto (fun y=>log (x*y)) (𝓝[≠] x) (𝓝 (log (x*x))):=L.tendsto.mono_left nhdsWithin_le_nhds
  rwa [←pow_two,log_pow] at H

theorem actual_box_diagonal {x:ℝ}(X:x≠0)(P:|x|<1):
    Tendsto (off1 x) (𝓝[≠] x) (𝓝 (phi1 x)):=by
  unfold phi1 off1
  exact ((div_limit 1 P).const_mul 2).sub ((diag_log x X).mul (div_limit 0 P))

theorem actual_ladder_diagonal {x:ℝ}(X:x≠0)(P:|x|<1):
    Tendsto (off2 x) (𝓝[≠] x) (𝓝 (phi2 x)):=by
  have A:=div_limit 3 P
  have B:=div_limit 2 P
  have C:=div_limit 1 P
  have L:=diag_log x X
  have E: Tendsto (off2 x) (𝓝[≠] x)
    (𝓝 (6*D 3 x-3*(2*log x)*D 2 x+(2*log x)^2/2*D 1 x)):=
    ((A.const_mul 6).sub ((L.const_mul 3).mul B)).add (((L.pow 2).div_const 2).mul C)
  convert E using 1
  unfold phi2
  ring

#print axioms actual_box_diagonal
#print axioms actual_ladder_diagonal
end AdS5CFT4.Perturbative.KonishiLadder

import AdS5CFT4.Localization.JanusStrip
/-! # Finite two-ended radial strip and its FG asymptotic constant
Use χ=log(2/t)+½log C+log(1-c t²), C=cosh δ. This is the exact
convenient parametrization of any finite cutoff with its effective c(t),
and contains the given FG coefficient c=(4−cos2y tanh δ)/16 from
1403.6475 eq (3.70). The higher-order cutoff profile may vary with t.
We evaluate the actual strip integral before taking t to zero. -/
open Real MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.JanusCutoff
open JanusStrip
def χ (C c t:ℝ):=log (2/t)+log C/2+log (1-c*t^2)
def J (C x:ℝ):=2*x+sinh (2*x)/C
theorem integral (d x:ℝ):(∫u in -x..x,strip d u)=J (cosh d) x:=by
  have D(u:ℝ):HasDerivAt (fun t ↦t+sinh (2*t)/(2*cosh d)) (strip d u) u:=by
    unfold strip
    convert (hasDerivAt_id u).add (((hasDerivAt_id u).const_mul 2).sinh.div_const (2*cosh d)) using 1
    · funext t;simp only [Pi.add_apply,id_eq] <;> ring
    · simp only [id_eq,mul_one];field_simp [ne_of_gt (cosh_pos d)] <;> ring
  have I:Continuous (strip d):=by unfold strip;fun_prop (disch:=positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦D u) (I.intervalIntegrable _ _)]
  unfold J;rw [show 2*(-x)= -(2*x) by ring,sinh_neg];ring
theorem exponential {C c t:ℝ}(C0:0<C)(T:0< t)(P:0<1-c*t^2):
    exp (2*χ C c t)=4*C*(1-c*t^2)^2/t^2:=by
  unfold χ;rw [show 2*(log (2/t)+log C/2+log (1-c*t^2))=
    2*log (2/t)+log C+2*log (1-c*t^2) by ring]
  rw [show 2*log (2/t)=log (2/t)+log (2/t) by ring,show 2*log (1-c*t^2)=log (1-c*t^2)+log (1-c*t^2) by ring]
  have E:0<2/t:=div_pos (by norm_num) T
  simp only [exp_add,exp_log C0,exp_log E,exp_log P]
  ring
theorem eval {C c t:ℝ}(C0:0<C)(T:0< t)(P:0<1-c*t^2):
    J C (χ C c t)=2*χ C c t+2*(1-c*t^2)^2/t^2-t^2/(8*C^2*(1-c*t^2)^2):=by
  unfold J;rw [sinh_eq,exp_neg,exponential C0 T P];field_simp [C0.ne',T.ne',P.ne'];ring
def delta (C a b t:ℝ):=J C (χ C a t)-J 1 (χ 1 b t)
def regular (C a b t:ℝ):=log C+2*(log (1-a*t^2)-log (1-b*t^2))+4*(b-a)+
  2*(a^2-b^2)*t^2-t^2/(8*C^2*(1-a*t^2)^2)+t^2/(8*(1-b*t^2)^2)
theorem exact {C a b t:ℝ}(C0:0<C)(T:0< t)(A:0<1-a*t^2)(B:0<1-b*t^2):
    delta C a b t=regular C a b t:=by
  unfold delta;rw [eval C0 T A,eval zero_lt_one T B]
  unfold regular χ;rw [log_one];field_simp [C0.ne',T.ne',A.ne',B.ne'];ring
theorem cont {C a b:ℝ}(C0:0<C):ContinuousAt (regular C a b) 0:=by
  unfold regular;fun_prop (disch:=first | norm_num [C0.ne'] | positivity)
theorem at_zero (C a b:ℝ):regular C a b 0=log C+4*(b-a):=by simp [regular]
theorem at_limit {C a b:ℝ}(C0:0<C):
    Tendsto (delta C a b) (𝓝[>] 0) (𝓝 (log C+4*(b-a))):=by
  have L: Tendsto (regular C a b) (𝓝[>] 0) (𝓝 (log C+4*(b-a))):=by
    rw [←at_zero];exact (cont C0).tendsto.mono_left nhdsWithin_le_nhds
  apply L.congr'
  have A:∀ᶠ t:ℝ in 𝓝 0,0<1-a*t^2:=by
    exact (show ContinuousAt (fun t:ℝ ↦1-a*t^2) 0 by fun_prop).eventually (Ioi_mem_nhds (by norm_num))
  have B:∀ᶠ t:ℝ in 𝓝 0,0<1-b*t^2:=by
    exact (show ContinuousAt (fun t:ℝ ↦1-b*t^2) 0 by fun_prop).eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, A.filter_mono nhdsWithin_le_nhds,B.filter_mono nhdsWithin_le_nhds] with t T H K
  exact (exact C0 T H K).symm
def fg (d y:ℝ):=(4-cos (2*y)*tanh d)/16
theorem fg_limit (d y:ℝ):
    Tendsto (delta (cosh d) (fg d y) (fg 0 y)) (𝓝[>] 0)
       (𝓝 (log (cosh d)+cos (2*y)*tanh d/4)):=by
  convert at_limit (C:=cosh d) (a:=fg d y) (b:=fg 0 y) (cosh_pos _) using 1
  unfold fg;simp;ring
#print axioms exact
#print axioms fg_limit
end AdS5CFT4.Localization.JanusCutoff

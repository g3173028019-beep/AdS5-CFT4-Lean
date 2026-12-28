import AdS5CFT4.Perturbative.S4MirrorCentralSum
/-! Rational difference series for the spin-four dynamical-pole tower.
Prove the actual natural partial-sum endpoint independently of the
physical residue binding in the separate series leaf. The exact Q=1
boundary is retained; no termwise cancellation is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Real Finset Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def realH(q:ℝ):ℝ:=
  245*q*(4865*q^2+2911)/(8856*(245*q^4+455*q^2+164))+
  5*q*(163975*q^2+569549)/(8856*(35*q^4+130*q^2+27))
theorem H_zero:realH 0=0:=by norm_num [realH]
theorem H_one:realH 1=8315/3456:=by norm_num [realH]
theorem J_zero:Fr 1= -(8315/3456):=by rw [show -(8315/3456:ℝ)= -8315/3456 by ring];simpa [TwistTwo.pos] using Ffirst
def dynDelta(n:ℕ):ℝ:=realH ((n:ℝ)+2)+realH (n:ℝ)-2*realH ((n:ℝ)+1)+
    Fr ((n:ℝ)+2)-Fr ((n:ℝ)+1)
theorem realH_bound(q:ℝ)(Q:1≤q):0≤realH q ∧ realH q≤100/q:=by
  have q0:0<q:=by linarith
  have A:0<245*q^4+455*q^2+164:=by positivity
  have B:0<35*q^4+130*q^2+27:=by positivity
  have R:q≤q^3:=by nlinarith [mul_nonneg (show 0≤q^2-1 by nlinarith) q0.le]
  have X:245*q*(4865*q^2+2911)/(8856*(245*q^4+455*q^2+164))≤(1:ℝ)/q:=by
    rw [div_le_div_iff₀ (by positivity) q0]
    nlinarith [mul_nonneg (show 0≤q^4-q^2 by nlinarith [mul_nonneg (sq_nonneg q) (show 0≤q^2-1 by nlinarith)]) (by norm_num:0≤(245:ℝ)*2911)]
  have Y:5*q*(163975*q^2+569549)/(8856*(35*q^4+130*q^2+27))≤(20:ℝ)/q:=by
    rw [div_le_div_iff₀ (by positivity) q0]
    nlinarith [show q^2≤q^4 by nlinarith [mul_nonneg (sq_nonneg q) (show 0≤q^2-1 by nlinarith)]]
  constructor
  · unfold realH;positivity
  · unfold realH
    have Z:(1:ℝ)/q+20/q≤100/q:=by rw [←add_div];exact div_le_div_of_nonneg_right (by norm_num) q0.le
    exact (add_le_add X Y).trans Z
theorem H_lim:Tendsto (fun n:ℕ=>realH n) atTop (𝓝 0):=by
  have T:Tendsto (fun n:ℕ=>(100:ℝ)/(n:ℝ)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 100
  apply squeeze_zero' _ _ T
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n E
    exact (realH_bound n (by exact_mod_cast E)).1
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n E
    exact (realH_bound n (by exact_mod_cast E)).2
theorem dynDelta_partial(k:ℕ):
    (∑n∈range k,dynDelta n)=realH ((k:ℝ)+1)-realH (k:ℝ)-realH 1+realH 0+
      Fr ((k:ℝ)+1)-Fr 1:=by
  induction k with
  | zero=>norm_num
  | succ k ih=>rw [sum_range_succ,ih];unfold dynDelta;push_cast;ring
theorem dynDelta_lim:Tendsto (fun k:ℕ=>∑n∈range k,dynDelta n) atTop (𝓝 0):=by
  have A:Tendsto (fun k:ℕ=>realH ((k:ℝ)+1)) atTop (𝓝 0):=by simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H_lim.comp (tendsto_add_atTop_nat 1)
  have B:Tendsto (fun k:ℕ=>Fr ((k:ℝ)+1)) atTop (𝓝 0):=Fr_summable.tendsto_atTop_zero
  simp_rw [dynDelta_partial]
  have E:=((((A.sub H_lim).sub_const (realH 1)).add_const (realH 0)).add B).sub_const (Fr 1)
  simpa [H_zero,H_one,J_zero] using E
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.dynDelta_lim

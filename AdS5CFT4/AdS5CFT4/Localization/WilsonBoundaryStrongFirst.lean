import AdS5CFT4.Localization.WilsonBoundaryStrongQuarter
/-! Exact first (linear-sinh) contribution to the original
boundary-layer integral (157), before replacing the moving
kernel by its limiting approximation. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def B(d:ℝ):ℝ:=Real.sqrt (1+d^2)
def trigPrim(d t:ℝ):ℝ:=(Real.log (B d-Real.cos t)-Real.log (B d+Real.cos t))/(2*B d)
def first(g a:ℝ):ℝ:=2/π*∫t in (0:ℝ)..π/2,narrow (delta g a) (Real.sin t)*(4*π*g*Real.sin t)

lemma B_sq(d:ℝ):B d^2=1+d^2:=Real.sq_sqrt (by positivity)
lemma B_gt{d:ℝ}(D:0<d):1<B d:=by
  unfold B
  exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [sq_pos_of_pos D])

lemma trigPrim_D{d:ℝ}(D:0<d)(t:ℝ):
    HasDerivAt (trigPrim d) (Real.sin t/(d^2+Real.sin t^2)) t:=by
  have A:=B_gt D
  have P:0<B d-Real.cos t:=by linarith [Real.cos_le_one t]
  have Q:0<B d+Real.cos t:=by linarith [Real.neg_one_le_cos t]
  have U:HasDerivAt (fun x:ℝ=>B d-Real.cos x) (Real.sin t) t:=by
    simpa [sub_eq_add_neg] using (Real.hasDerivAt_cos t).neg.const_add (B d)
  have V:HasDerivAt (fun x:ℝ=>B d+Real.cos x) (-Real.sin t) t:=by
    simpa using (Real.hasDerivAt_cos t).const_add (B d)
  unfold trigPrim
  convert ((U.log P.ne').sub (V.log Q.ne')).div_const (2*B d) using 1
  · have E:(B d-Real.cos t)*(B d+Real.cos t)=d^2+Real.sin t^2:=by
      nlinarith [B_sq d,Real.sin_sq_add_cos_sq t]
    rw [←E]
    have N:0<B d:=zero_lt_one.trans A
    field_simp [P.ne',Q.ne',N.ne']
    ring

lemma trigPrim_quarter(d:ℝ):trigPrim d (π/2)=0:=by simp [trigPrim,Real.cos_pi_div_two]
lemma trigPrim_zero{d:ℝ}(D:0<d):trigPrim d 0= -Real.log ((1+B d)/d)/B d:=by
  have A:=B_gt D
  have M:B d-1=(d^2)/(B d+1):=by
    apply (eq_div_iff (by positivity: B d+1≠0)).mpr
    nlinarith [B_sq d]
  unfold trigPrim
  rw [Real.cos_zero,M,Real.log_div (pow_ne_zero _ D.ne') (by positivity),Real.log_pow,
    Real.log_div (by positivity :1+B d≠0) D.ne',add_comm 1 (B d)]
  norm_num
  ring

lemma actual_first_integral{d:ℝ}(D:0<d):
    (∫t in (0:ℝ)..π/2,Real.sin t/(d^2+Real.sin t^2))=Real.log ((1+B d)/d)/B d:=by
  have H:Continuous (fun t=>Real.sin t/(d^2+Real.sin t^2)):=
    Real.continuous_sin.div (continuous_const.add (Real.continuous_sin.pow 2)) (fun t=>(show 0<d^2+Real.sin t^2 by positivity).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>trigPrim_D D t) (H.intervalIntegrable _ _),
    trigPrim_quarter,trigPrim_zero D,zero_sub,neg_div,neg_neg]

theorem first_exact{g a:ℝ}(G:0<g)(A:0<a):
    first g a=2*a*Real.log ((1+B (delta g a))/(delta g a)):=by
  have D:=delta_pos G A
  have N:0<B (delta g a):=zero_lt_one.trans (B_gt D)
  unfold first narrow
  change 2/π*(∫t in (0:ℝ)..π/2,delta g a*B (delta g a)/(delta g a^2+Real.sin t^2)*(4*π*g*Real.sin t))=_
  have E(t:ℝ):delta g a*B (delta g a)/(delta g a^2+Real.sin t^2)*(4*π*g*Real.sin t)=
      (4*π*g*delta g a*B (delta g a))*(Real.sin t/(delta g a^2+Real.sin t^2)):=by ring
  simp_rw [E,intervalIntegral.integral_const_mul,actual_first_integral D]
  have E':4*π*g*delta g a=π*a:=by unfold delta;field_simp [G.ne'] <;> ring
  rw [E']
  field_simp [Real.pi_ne_zero,N.ne']
  <;> ring

theorem first_remainder{a:ℝ}(A:0<a):
    Tendsto (fun g:ℝ=>first g a-2*a*Real.log (8*g/a)) atTop (𝓝 0):=by
  have D:Tendsto (fun g:ℝ=>delta g a) atTop (𝓝 0):=by
    unfold delta
    have U:Tendsto (fun g:ℝ=>4*g) atTop atTop:=(tendsto_const_mul_atTop_of_pos (by norm_num:0<(4:ℝ))).mpr tendsto_id
    simpa [div_eq_mul_inv] using U.inv_tendsto_atTop.const_mul a
  have H:Tendsto (fun d:ℝ=>2*a*Real.log ((1+B d)/2)) (𝓝 0) (𝓝 0):=by
    have C:ContinuousAt (fun d:ℝ=>2*a*Real.log ((1+B d)/2)) 0:=by
      have U:Continuous B:=Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
      exact continuousAt_const.mul ((((continuous_const.add U).div_const 2).continuousAt).log (by simp [B]))
    simpa [B] using C.tendsto
  apply (H.comp D).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  change 2*a*Real.log ((1+B (delta g a))/2)=_
  have P:0<(1+B (delta g a))/delta g a:=by positivity [delta_pos G A,B_gt (delta_pos G A)]
  have Q:0<8*g/a:=by positivity
  rw [first_exact G A,←mul_sub,←Real.log_div P.ne' Q.ne']
  congr 2
  unfold delta
  field_simp [G.ne',A.ne']
  <;> ring

#print axioms first_exact
#print axioms first_remainder
end AdS5CFT4.Localization.BoundaryDressing

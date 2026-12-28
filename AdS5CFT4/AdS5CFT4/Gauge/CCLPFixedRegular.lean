import AdS5CFT4.Gauge.CCLPFixedBranchData
/-! Positive exterior compact-angle norm on the actual nearby
positive-charge/positive-spin branch. This is not a whole-spacetime
causality or mode-stability theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real Filter
open scoped Topology
theorem base_FF(a:ℝ):FF a (q0 a) (m0 a) (x0 a)=(q0 a)^2*(1+2*a):=by
  simp only [FF,R,q0,m0,x0];ring

theorem positive_mass_shape_along {a:ℝ}(ap:0<a)(au:a<1){b:ℝ→ℝ}
    (b0:b (x0 a)=a)(bd:HasDerivAt b 0 (x0 a)):
    ∀ᶠ x in 𝓝 (x0 a),0<m a (b x) ∧ 0<FF (b x) (q a (b x)) (m a (b x)) x:=by
  obtain ⟨Q,M,Q0,M0⟩:=along_parameters ap au b0 bd
  have C:ContinuousAt (fun x=>FF (b x) (q a (b x)) (m a (b x)) x) (x0 a):=by
    unfold FF R
    have B:=bd.continuousAt
    have S:=Q.continuousAt
    have T:=M.continuousAt
    exact (((T.const_mul 2).add (((B.pow 2).const_mul 2).mul S)).mul
      (continuousAt_id.add (B.pow 2))).sub (S.pow 2)
  have MP:0<m a (b (x0 a)):=by rw [M0];simp only [m0,q0];positivity
  have FP:0<FF (b (x0 a)) (q a (b (x0 a))) (m a (b (x0 a))) (x0 a):=by
    rw [b0,(fixed_base ap au).1,(fixed_base ap au).2,base_FF];unfold q0;positivity
  exact (M.continuousAt.eventually (lt_mem_nhds MP)).and (C.eventually (lt_mem_nhds FP))

theorem exterior_shape_pos {b qv mv x y:ℝ}(qp:0<qv)(mp:0<mv)(h:0<FF b qv mv x)(xy:x≤y):
    0<FF b qv mv y:=by
  have E: FF b qv mv y=FF b qv mv x+(2*mv+2*b^2*qv)*(y-x):=by unfold FF R;ring
  rw [E]
  exact add_pos_of_pos_of_nonneg h (mul_nonneg (by positivity) (sub_nonneg.mpr xy))

theorem torus_spacelike {b qv mv x s:ℝ}(bp:0<b)(bu:b<1)(qp:0<qv)(xp:0<x)
    (FP:0<FF b qv mv x)(sp:0<s)(su:s<1)(u v:ℝ)(ne:u≠0∨v≠0):
    AdS5CFT4.Gauge.CCLP.tangentMetric b b mv qv x s ![0,0,u,v] ![0,0,u,v]>0:=by
  have Xp:=Xpos bp bu
  have Rp:0<R b x:=by unfold R;positivity
  have Dp:0<D b x:=by unfold D;positivity
  have Kp:0<K b qv mv x:=by unfold K;positivity
  have Vp:0<1-s:=by linarith
  rw [actual_equal_tangent Xp.ne' Rp.ne']
  norm_num
  have P:0<s*u^2+(1-s)*v^2:=by
    rcases ne with n|n
    · exact add_pos_of_pos_of_nonneg (mul_pos sp (sq_pos_of_ne_zero n)) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos Vp (sq_pos_of_ne_zero n))
  have E:K b qv mv x*(s*u+(1-s)*v)*(s*u+(1-s)*v)+D b x*(s*u*u+(1-s)*v*v)
      =K b qv mv x*(s*u+(1-s)*v)^2+D b x*(s*u^2+(1-s)*v^2):=by ring
  rw [E]
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos Dp P)

#print axioms positive_mass_shape_along
#print axioms exterior_shape_pos
#print axioms torus_spacelike
end AdS5CFT4.Gauge.CCLPFixed

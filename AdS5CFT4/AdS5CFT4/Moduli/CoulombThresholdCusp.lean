import AdS5CFT4.Moduli.CoulombThresholdPhase
/-! Genuine one-sided square-root spectral cusp at any positive
threshold, including the precise absence of a cusp from every
other mass. No finite-difference fit or sampled numerical spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Set
open scoped Topology
def step(t s:ℝ):ℝ:=if t<s then sqrt (1-t/s) else 0
lemma step_original(m s:ℝ):threshold m s=step (4*m^2) s/(16*π^2):=by
 by_cases h:4*m^2<s <;>simp [threshold,step,h]
def cusp(t S h:ℝ):ℝ:=(step t (S+h)-step t S)/sqrt h
theorem actual_cusp_at{S:ℝ}(HS:0<S):
 Tendsto (cusp S S) (𝓝[>]0) (𝓝 (1/sqrt S)):=by
 have C:ContinuousAt (fun h:ℝ=>1/sqrt (S+h)) 0:=
  continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id))
   (by simpa using (sqrt_pos.mpr HS).ne')
 have E:Tendsto (fun h:ℝ=>1/sqrt (S+h)) (𝓝[>]0) (𝓝 (1/sqrt S)):=by
  simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h hp
 have hp:0<h:=hp
 have P:0<S+h:=add_pos HS hp
 unfold cusp step
 rw [if_pos (by linarith:S<S+h),if_neg (lt_irrefl S),sub_zero,
  show 1-S/(S+h)=h/(S+h) by field_simp [P.ne'];ring,
  Real.sqrt_div' _ P.le]
 field_simp [(sqrt_pos.mpr hp).ne',(sqrt_pos.mpr P).ne']
theorem actual_cusp_above{t S:ℝ}(above:S<t):
 Tendsto (cusp t S) (𝓝[>]0) (𝓝 0):=by
 apply tendsto_const_nhds.congr'
 have H:∀ᶠ h in 𝓝[>] (0:ℝ),h<t-S:=nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr above))
 filter_upwards [H] with h hh
 simp [cusp,step,not_lt.mpr above.le,not_lt.mpr (by linarith:S+h≤t)]
lemma step_jet{t S:ℝ}(t0:0≤t)(ht:t<S):
 HasDerivAt (step t) (t/(2*S^2*sqrt (1-t/S))) S:=by
 have S0:0<S:=t0.trans_lt ht
 have P:0<1-t/S:=sub_pos.mpr ((div_lt_one S0).mpr ht)
 have A:=((hasDerivAt_const S t).div (hasDerivAt_id S) S0.ne').const_sub 1
 have H:HasDerivAt (fun s:ℝ=>sqrt (1-t/s)) (t/(2*S^2*sqrt (1-t/S))) S:=by
  apply (A.sqrt P.ne').congr_deriv
  simp
  field_simp [S0.ne',(sqrt_pos.mpr P).ne']
  <;>ring
 apply H.congr_of_eventuallyEq
 filter_upwards [Ioi_mem_nhds ht] with s hs
 exact if_pos hs
theorem actual_cusp_below{t S:ℝ}(t0:0≤t)(ht:t<S):
 Tendsto (cusp t S) (𝓝[>]0) (𝓝 0):=by
 let f:=fun h:ℝ=>step t (S+h)
 have A:HasDerivAt (fun h:ℝ=>S+h) 1 0:=(hasDerivAt_id (0:ℝ)).const_add S
 let d:=t/(2*S^2*sqrt (1-t/S))
 have W:HasDerivAt (step t) d (S+0):=by simpa [d] using step_jet t0 ht
 have D:HasDerivAt f d 0:=by
  apply (W.comp 0 A).congr_deriv
  ring
 rw [hasDerivAt_iff_tendsto_slope] at D
 have E:Tendsto (fun h=>(step t (S+h)-step t S)/h) (𝓝[>]0) (𝓝 d):=by
  apply (D.mono_left (nhdsWithin_mono _ (by intro h hx;exact (show 0<h from hx).ne'))).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h hp
  simp [slope,vsub_eq_sub,f]
  ring
 have Q:Tendsto Real.sqrt (𝓝[>]0) (𝓝 0):=by
  simpa using (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 have T:=E.mul Q
 simp only [mul_zero] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h hp
 have hp:0<h:=hp
 unfold cusp
 field_simp [hp.ne',(sqrt_pos.mpr hp).ne']
 rw [Real.sq_sqrt hp.le]
 ring
theorem complete_single_cusp{t S:ℝ}(t0:0≤t)(S0:0<S):
 Tendsto (cusp t S) (𝓝[>]0) (𝓝 (if t=S then 1/sqrt S else 0)):=by
 rcases lt_trichotomy t S with h|h|h
 · simpa [h.ne] using actual_cusp_below t0 h
 · subst t
   simpa using actual_cusp_at S0
 · simpa [h.ne'] using actual_cusp_above h
def physicalCusp(m S h:ℝ):ℝ:=(threshold m (S+h)-threshold m S)/sqrt h
theorem actual_single_mass_cusp(m:ℝ){S:ℝ}(S0:0<S):
 Tendsto (physicalCusp m S) (𝓝[>]0)
  (𝓝 (if 4*m^2=S then 1/(16*π^2*sqrt S) else 0)):=by
 have H:0≤4*m^2:=by positivity
 have D:=(complete_single_cusp H S0).div_const (16*π^2)
 have E:(fun h=>cusp (4*m^2) S h/(16*π^2))=physicalCusp m S:=by
  funext h
  unfold cusp physicalCusp
  rw [step_original,step_original]
  ring
 rw [E] at D
 by_cases h:4*m^2=S <;>simp [h] at D ⊢
 · convert D using 1
   ring
 · exact D
#print axioms actual_cusp_at
#print axioms complete_single_cusp
#print axioms actual_single_mass_cusp
end AdS5CFT4.Moduli.CoulombThreshold

import AdS5CFT4.Localization.CoulombTorusJetBounds
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CoulombTorus
theorem two_jets{ι:Type*}{f f1 f2:ι→ℝ→ℝ}{u1 u2:ι→ℝ}{s:Set ℝ}{x:ℝ}
    (O:IsOpen s)(C:IsPreconnected s)(X:x∈s)
    (S0:Summable (fun v=>f v x))(S1:Summable u1)(S2:Summable u2)
    (J1:∀i y,y∈s→HasDerivAt (f i) (f1 i y) y)
    (J2:∀i y,y∈s→HasDerivAt (f1 i) (f2 i y) y)
    (B1:∀i y,y∈s→‖f1 i y‖≤u1 i)(B2:∀i y,y∈s→‖f2 i y‖≤u2 i):
    HasDerivAt (fun y=>∑'i,f i y) (∑'i,f1 i x) x ∧
    HasDerivAt (fun y=>deriv (fun z=>∑'i,f i z) y) (∑'i,f2 i x) x ∧
    Summable (fun i=>f1 i x) ∧ Summable (fun i=>f2 i x):=by
  have D(y:ℝ)(Y:y∈s):HasDerivAt (fun z=>∑'i,f i z) (∑'i,f1 i y) y:=
    hasDerivAt_tsum_of_isPreconnected S1 O C J1 B1 X S0 Y
  have A:Summable (fun i=>f1 i x):=Summable.of_norm_bounded S1 (fun i=>B1 i x X)
  have B:Summable (fun i=>f2 i x):=Summable.of_norm_bounded S2 (fun i=>B2 i x X)
  have D2:=hasDerivAt_tsum_of_isPreconnected S2 O C J2 B2 X A X
  have E:(fun y=>deriv (fun z=>∑'i,f i z) y)=ᶠ[𝓝 x](fun y=>∑'i,f1 i y):=by
    filter_upwards [O.mem_nhds X] with y Y
    exact (D y Y).deriv
  exact ⟨D x X,D2.congr_of_eventuallyEq E,A,B⟩

theorem family_jets{ι:Type*}(c d:ι→ℝ){s:Set ℝ}{x a K:ℝ}
    (O:IsOpen s)(C:IsPreconnected s)(X:x∈s)(A:0 < a)(K0:0≤K)
    (C0:∀i,0≤c i)
    (S:Summable (fun i=>powerKernel 7 (c i) (x-d i)))
    (D:∀i t,t∈s→a^2≤c i+(t-d i)^2)
    (U:∀i t,t∈s→powerKernel 7 (c i) (t-d i)≤K*powerKernel 7 (c i) (x-d i)):
    HasDerivAt (fun t=>∑'i,powerKernel 7 (c i) (t-d i)) (∑'i,jet 7 (c i) (x-d i)) x ∧
    HasDerivAt (fun t=>deriv (fun u=>∑'i,powerKernel 7 (c i) (u-d i)) t)
      (∑'i,jet2 7 (c i) (x-d i)) x ∧
    Summable (fun i=>jet 7 (c i) (x-d i)) ∧ Summable (fun i=>jet2 7 (c i) (x-d i)):=by
  apply two_jets (f:=fun i t=>powerKernel 7 (c i) (t-d i))
    (f1:=fun i t=>jet 7 (c i) (t-d i)) (f2:=fun i t=>jet2 7 (c i) (t-d i)) (u1:=fun i=>(14/a*K)*powerKernel 7 (c i) (x-d i))
    (u2:=fun i=>(238/a^2*K)*powerKernel 7 (c i) (x-d i)) O C X S
    (S.mul_left _) (S.mul_left _)
  · intro i t T
    have H:=kernel_jet (lt_of_lt_of_le (by positivity) (D i t T))
    simpa [Function.comp_def] using H.comp t ((hasDerivAt_id' t).sub_const (d i))
  · intro i t T
    have H:=kernel_jet2 (lt_of_lt_of_le (by positivity) (D i t T))
    simpa [Function.comp_def] using H.comp t ((hasDerivAt_id' t).sub_const (d i))
  · intro i t T
    exact (jet_bound A (C0 i) (D i t T)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (U i t T) (by positivity))
  · intro i t T
    exact (jet2_bound A (C0 i) (D i t T)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (U i t T) (by positivity))

#print axioms jet_bound
#print axioms jet2_bound
#print axioms family_jets
end AdS5CFT4.Localization.CoulombTorus

import AdS5CFT4.Moduli.D3MultiScalarNoHair
/-! Boundedness at each finite centre and one common asymptotic
scalar boundary value suffice; no extra a priori global-bound
assumption is needed. The intermediate compact region gives
the finite remaining bound from ordinary continuity. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.StaticScalar
open Real Set Filter Finset
open scoped Topology BigOperators

theorem uniform_bound {K:ℕ}(P:Fin K→D3Transverse)(f:D3Transverse→ℝ)(c:ℝ)
    (cont:ContinuousOn f (regular P))
    (near:∀j,∃r m:ℝ,0<r ∧ ∀y∈regular P,‖y-P j‖<r→|f y-c|≤m)
    (far:∀ε>0,∃R:ℝ,∀y∈regular P,R≤‖y‖→|f y-c|≤ε):
    ∃M:ℝ,0≤M ∧ ∀y∈regular P,|f y-c|≤M:=by
  choose ρ m rp hm using near
  obtain ⟨R,hR⟩:=far 1 zero_lt_one
  have RC:ContinuousOn (fun y=>|f y-c|) (region P ρ R):=
    ((cont.sub continuousOn_const).abs).mono (region_reg P ρ R rp)
  obtain ⟨B,BB⟩:=(region_compact P ρ R).bddAbove_image RC
  let M:=1+|B|+∑j,|m j|
  have Sm:0≤∑j:Fin K,|m j|:=by positivity
  have mp:0≤M:=by unfold M;positivity
  refine ⟨M,mp,?_⟩
  intro y hy
  by_cases e:R≤‖y‖
  · exact (hR y hy e).trans (by unfold M;linarith [abs_nonneg B,Sm])
  by_cases j:∃j,‖y-P j‖<ρ j
  · obtain ⟨j,hj⟩:=j
    have B0:|m j|≤∑i,|m i|:=
      single_le_sum (f:=fun i:Fin K=>|m i|) (fun i hi=>abs_nonneg _) (mem_univ j)
    have L:|f y-c|≤|m j|:=(hm j y hy hj).trans (le_abs_self _)
    unfold M
    linarith [abs_nonneg B]
  · have yR:y∈region P ρ R:=⟨(lt_of_not_ge e).le,fun j' => le_of_not_gt (fun E=>j ⟨j',E⟩)⟩
    have ff:|f y-c|≤B:=BB ⟨y,yR,rfl⟩
    have L:=ff.trans (le_abs_self B)
    unfold M
    linarith [abs_nonneg B,Sm]

theorem actual_local_bounded_throat_value {K:ℕ}(kp:0<K)(h c:ℝ)(hp:0≤h)
    (P:Fin K→D3Transverse)(Q:Fin K→ℝ)(qp:∀i,0<Q i)
    {f:D3Transverse→ℝ}{d:Grad}{D:Hess}(jets:Jets (regular P) f d D)
    (cont:ContinuousOn f (regular P))(eom:∀y∈regular P,bulkKG h P Q d y=0)
    (near:∀j,∃r m:ℝ,0<r ∧ ∀y∈regular P,‖y-P j‖<r→|f y-c|≤m)
    (far:∀ε>0,∃R:ℝ,∀y∈regular P,R≤‖y‖→|f y-c|≤ε)
    {y:D3Transverse}(hy:y∈regular P):f y=c:=by
  obtain ⟨M,mp,H⟩:=uniform_bound P f c cont near far
  exact actual_common_throat_value kp h c hp P Q qp jets cont eom M mp H far hy

/-- Any regular probe sequence approaching one of the D3
centres, in any direction, sees the identical boundary value;
no independent constant value can be assigned in different
throats within this source-free static scalar sector. -/
theorem same_all_throat_limits {K:ℕ}(P:Fin K→D3Transverse)(f:D3Transverse→ℝ)(c:ℝ)
    (same:∀y∈regular P,f y=c)(j:Fin K):
    Tendsto f (𝓝[regular P] (P j)) (𝓝 c):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s:=regular P)] with y hy
  exact (same y hy).symm

#print axioms uniform_bound
#print axioms actual_local_bounded_throat_value
#print axioms same_all_throat_limits
end AdS5CFT4.Moduli.Multi.StaticScalar

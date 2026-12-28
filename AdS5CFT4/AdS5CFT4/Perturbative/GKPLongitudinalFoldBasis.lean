import AdS5CFT4.Perturbative.GKPLongitudinalFoldL2

/-! Every original local C² longitudinal zero-frequency solution
belongs to the measured two-wave span. On an explicit sufficiently
small half-fold interval, ordinary L² selects exactly one real
direction. No endpoint prescription for the global periodic
imaginary-shift determinant is inferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_long_zero_span(p:Modulus){d:ℝ}(D:0<d)
    (H:∀x∈Ioo 0 d,radialVelocity p x≠0 ∧ accel p x≠0)
    {f f':ℝ→ℝ}(F:∀x∈Ioo 0 d,HasDerivAt f (f' x) x)
    (G:∀x∈Ioo 0 d,HasDerivAt f' (longV p x*f x) x):
    ∃a b:ℝ,EqOn f (longCombo p a b) (Ioo 0 d):=by
  let A:=fun x:ℝ=>longRegularVel p x*f x-longRegular p x*f' x
  let B:=fun x:ℝ=>foldQ p x*f' x-foldQvel p x*f x
  have DA(x:ℝ)(X:x∈Ioo 0 d):HasDerivAt A 0 x:=by
    convert ((actual_long_regular_second p D H X).mul (F x X)).sub
      ((actual_long_regular_jet p D H X).mul (G x X)) using 1
    ring
  have DB(x:ℝ)(X:x∈Ioo 0 d):HasDerivAt B 0 x:=by
    convert ((foldQ_jet p x (H x X).1).mul (G x X)).sub
      ((foldQ_second p x (H x X).1).mul (F x X)) using 1
    ring
  have C:IsPreconnected (Ioo (0:ℝ) d):=(convex_Ioo 0 d).isPreconnected
  obtain ⟨a,HA⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero C
    (fun x X=>(DA x X).differentiableAt.differentiableWithinAt)
    (fun x X=>(DA x X).deriv)
  obtain ⟨b,HB⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero C
    (fun x X=>(DB x X).differentiableAt.differentiableWithinAt)
    (fun x X=>(DB x X).deriv)
  refine ⟨a,b,fun x X=>?_⟩
  calc
    f x=(foldQ p x*longRegularVel p x-foldQvel p x*longRegular p x)*f x:=by
      rw [actual_fold_wronskian p x (H x X).1 (H x X).2,one_mul]
    _=A x*foldQ p x+B x*longRegular p x:=by unfold A B;ring
    _= _:=by rw [HA x X,HB x X];rfl

theorem actual_long_zero_domain(p:Modulus):
    ∃d>0,∀f f':ℝ→ℝ,
      (∀x∈Ioo 0 d,HasDerivAt f (f' x) x)→
      (∀x∈Ioo 0 d,HasDerivAt f' (longV p x*f x) x)→
      ∃a b:ℝ,EqOn f (longCombo p a b) (Ioo 0 d) ∧
        (IntegrableOn (fun x=>f x^2) (Ioo 0 d) ↔ a=0):=by
  obtain ⟨e,E,H⟩:=fold_neighborhood p
  obtain ⟨r,R,J⟩:=actual_regular_local_L2 p
  let d:=min e r
  have D:0<d:=lt_min E R
  have N:∀x∈Ioo 0 d,radialVelocity p x≠0 ∧ accel p x≠0:=
    fun x X=>H x ⟨X.1,X.2.trans_le (min_le_left _ _)⟩
  refine ⟨d,D,fun f f' F G=>?_⟩
  obtain ⟨a,b,S⟩:=actual_long_zero_span p D N F G
  refine ⟨a,b,S,?_⟩
  constructor
  · intro K
    by_contra A
    have T:Tendsto (fun x=>x*f x) (𝓝[>] 0) (𝓝 a):=by
      apply (combo_pole_limit p a b).congr'
      filter_upwards [Ioo_mem_nhdsGT D] with x X
      rw [S X]
    exact inverse_pole_not_L2 f A T D K
  · intro A
    have L:IntegrableOn (fun x=>longRegular p x^2) (Ioo 0 d):=J.mono_set
      (Ioo_subset_Ioo le_rfl (min_le_right e r))
    apply (L.const_mul (b^2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x X
    rw [S X,A]
    unfold longCombo
    ring

#print axioms actual_long_zero_span
#print axioms actual_long_zero_domain
end AdS5CFT4.Perturbative.GKP.Lame

import AdS5CFT4.Gauge.CCLPTwoJacobian
/-! Explicit inverse of the actual two-spin Jacobian. Normalized
real implicit function theorem yields both independent spins with
zero first derivative; no degeneracy hidden by equal-spin ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open Real Filter AdS5CFT4.SUSY.IndexHorizon
open scoped Topology

def invT(a b:ℝ):W→L[ℝ]W:=
  (((rb a b/determinant a b) • ContinuousLinearMap.fst ℝ ℝ ℝ+
      (-pb a b/determinant a b) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
   ((-ra a b/determinant a b) • ContinuousLinearMap.fst ℝ ℝ ℝ+
      (pa a b/determinant a b) • ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem inv_left {a b:ℝ}(hn:determinant a b≠0):
    (invT a b).comp (rawT a b)=ContinuousLinearMap.id ℝ W:=by
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext
  · simp [invT,rawT]
    field_simp [hn]
    unfold determinant
    ring
  · simp [invT,rawT]
    field_simp [hn]
    unfold determinant
    ring

theorem inv_right {a b:ℝ}(hn:determinant a b≠0):
    (rawT a b).comp (invT a b)=ContinuousLinearMap.id ℝ W:=by
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext
  · simp [invT,rawT]
    field_simp [hn]
    unfold determinant
    ring
  · simp [invT,rawT]
    field_simp [hn]
    unfold determinant
    ring

def normalized(a b:ℝ)(z:V):W:=invT a b (F a b z)

theorem normalized_derivative {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):
    HasStrictFDerivAt (normalized a b) (ContinuousLinearMap.snd ℝ ℝ W) (x0 a b,(a,b)):=by
  have D:=actual_full_jacobian ap au bp bu
  have E:=(invT a b).hasStrictFDerivAt.comp (x0 a b,(a,b)) D
  change HasStrictFDerivAt (normalized a b) _ _ at E
  apply E.congr_fderiv
  rw [←ContinuousLinearMap.comp_assoc,inv_left (determinant_pos ap au bp bu).ne',ContinuousLinearMap.id_comp]

theorem zero_iff {a b:ℝ}(hn:determinant a b≠0)(z:V):
    normalized a b z=0 ↔ F a b z=0:=by
  unfold normalized
  constructor
  · intro E
    have H:=congrArg (rawT a b) E
    change ((rawT a b).comp (invT a b)) (F a b z)=(rawT a b) 0 at H
    simpa [inv_right hn] using H
  · intro E;rw [E,map_zero]

theorem actual_two_spin_branch {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):
    ∃g:ℝ→W,g (x0 a b)=(a,b) ∧ HasDerivAt g (0:W) (x0 a b) ∧
      (∀ᶠ x in 𝓝 (x0 a b),F a b (x,g x)=0 ∧ 0<x ∧
        0<(g x).1 ∧ (g x).1<1 ∧ 0<(g x).2 ∧ (g x).2<1):=by
  have D:=normalized_derivative ap au bp bu
  let T:=ContinuousLinearMap.snd ℝ ℝ W
  let R:=ContinuousLinearMap.inr ℝ ℝ W
  change HasStrictFDerivAt (normalized a b) T _ at D
  have TR:T.comp R=ContinuousLinearMap.id ℝ W:=by ext z <;>simp [T,R]
  have inv:(T.comp R).IsInvertible:=TR ▸ ⟨ContinuousLinearEquiv.refl ℝ W,rfl⟩
  let g:=D.implicitFunctionOfProdDomain inv
  have E:=D.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  have g0:g (x0 a b)=(a,b):=E.self_of_nhds.mp rfl
  have Gd:=D.hasStrictFDerivAt_implicitFunctionOfProdDomain inv
  change HasStrictFDerivAt g (-((T.comp R).inverse ∘L (T.comp (ContinuousLinearMap.inl ℝ ℝ W)))) _ at Gd
  rw [TR,ContinuousLinearMap.inverse_id] at Gd
  have gd:HasDerivAt g (0:W) (x0 a b):=by
    apply Gd.hasFDerivAt.hasDerivAt.congr_deriv
    simp [T]
  have U:=D.tendsto_implicitFunctionOfProdDomain inv
  have J:Tendsto (fun x:ℝ=>(x,g x)) (𝓝 (x0 a b)) (𝓝 (x0 a b,(a,b))):=tendsto_id.prodMk_nhds U
  have H:x0 a b>0:=by unfold x0 rad2;positivity
  have N:normalized a b (x0 a b,(a,b))=0:=(zero_iff (determinant_pos ap au bp bu).ne' _).mpr (base_constraints ap au bp bu)
  have C:Tendsto (fun x=> (g x).1) (𝓝 (x0 a b)) (𝓝 a):=
    continuous_fst.continuousAt.tendsto.comp U
  have B:Tendsto (fun x=> (g x).2) (𝓝 (x0 a b)) (𝓝 b):=
    continuous_snd.continuousAt.tendsto.comp U
  refine ⟨g,g0,gd,?_⟩
  filter_upwards [J.eventually E,eventually_gt_nhds H,C.eventually (lt_mem_nhds ap),C.eventually (gt_mem_nhds au),
    B.eventually (lt_mem_nhds bp),B.eventually (gt_mem_nhds bu)] with x E1 xp cp cu dp du
  have V:=E1.mpr rfl
  rw [N] at V
  exact ⟨(zero_iff (determinant_pos ap au bp bu).ne' _).mp V,xp,cp,cu,dp,du⟩

#print axioms inv_left
#print axioms inv_right
#print axioms actual_two_spin_branch
end AdS5CFT4.Gauge.CCLPTwoFixed

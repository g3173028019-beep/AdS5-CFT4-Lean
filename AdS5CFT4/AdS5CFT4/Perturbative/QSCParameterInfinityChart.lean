import AdS5CFT4.Perturbative.QSCParameterUniformBounds
import AdS5CFT4.Perturbative.QSCZhukovskyInfinityChart
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A compact interval/family of genuinely positive
finite couplings shares one true inverse-rapidity
Zhukovsky chart. Analyticity and the exterior-root
condition hold jointly, not only at each separate g. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric Filter
open scoped Topology

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def chartSafe(g:ℝ)(w:ℂ):Prop:=
   1-4*(g:ℂ)^2*w^2∈slitPlane ∧ 1+infinityRad g w≠0 ∧ infinityScale g w≠0 ∧ ‖w*infinityScale g w‖<1

theorem chart_family_discr_cont(g:E   →   ℝ)(G:Continuous g):
    Continuous (fun q:E × ℂ  =>  1-4*(g q.1:ℂ)^2*q.2^2):=by
  have A:Continuous (fun q:E × ℂ  =>  (g q.1:ℂ)):=Complex.continuous_ofReal.comp (G.comp continuous_fst)
  exact continuous_const.sub ((continuous_const.mul (A.pow 2)).mul (continuous_snd.pow 2))

theorem chart_family_scale_at(g:E   →   ℝ)(G:Continuous g)(q:E × ℂ)
    (S:1-4*(g q.1:ℂ)^2*q.2^2∈slitPlane)(N:1+infinityRad (g q.1) q.2≠0):
    ContinuousAt (fun p:E × ℂ  =>  infinityScale (g p.1) p.2) q:=by
  have A:Continuous (fun p:E × ℂ  =>  (g p.1:ℂ)):=Complex.continuous_ofReal.comp (G.comp continuous_fst)
  let f:E × ℂ   →   ℂ:=fun p  =>  infinityRad (g p.1) p.2
  have F:ContinuousAt f q:=(chart_family_discr_cont g G).continuousAt.cpow continuousAt_const S
  let a:E × ℂ   →   ℂ:=fun p  =>  2*(g p.1:ℂ)
  let b:E × ℂ   →   ℂ:=fun p  =>  1+f p
  have A0:ContinuousAt a q:=continuousAt_const.mul A.continuousAt
  have B0:ContinuousAt b q:=continuousAt_const.add F
  have C0:ContinuousAt (a/b) q:=ContinuousAt.div A0 B0 N
  exact C0

theorem chart_safe_neighborhood(g:E   →   ℝ)(G:Continuous g)(Pos:∀x,0<g x)(x:E):
    {q:E × ℂ|chartSafe (g q.1) q.2}∈𝓝 (x,0):=by
  let q0:E × ℂ:=(x,0)
  have T:(1-4*(g x:ℂ)^2*(0:ℂ)^2)∈slitPlane:=by simp
  have V:1+infinityRad (g x) 0≠0:=by simp [infinityRad]
  have A:=chart_family_scale_at g G q0 T V
  have D:=chart_family_discr_cont g G
  have S:∀ᶠ q in 𝓝 q0,1-4*(g q.1:ℂ)^2*q.2^2∈slitPlane:=
    D.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds T)
  have F:ContinuousAt (fun q:E × ℂ  =>  infinityRad (g q.1) q.2) q0:=D.continuousAt.cpow continuousAt_const T
  have N:∀ᶠ q in 𝓝 q0,1+infinityRad (g q.1) q.2≠0:=
    (continuousAt_const.add F).eventually_ne V
  have Z:infinityScale (g x) 0≠0:=by rw [infinity_scale_zero];exact ofReal_ne_zero.mpr (Pos x).ne'
  have Z0:∀ᶠ q in 𝓝 q0,infinityScale (g q.1) q.2≠0:=A.eventually_ne Z
  have C:ContinuousAt (fun q:E × ℂ  =>  q.2*infinityScale (g q.1) q.2) q0:=continuousAt_snd.mul A
  have C0:∀ᶠ q in 𝓝 q0,‖q.2*infinityScale (g q.1) q.2‖<1:=
    C.norm.eventually_lt continuousAt_const (by simp [q0])
  filter_upwards [S,N,Z0,C0] with q S N Z0 C0
  exact ⟨S,N,Z0,C0⟩

theorem family_uniform_center_neighborhood (A:Set (E × ℂ))
    (N:∀x:E,A∈𝓝 (x,0)):
    ∃ρ:ℝ,0<ρ ∧ ρ≤1 ∧ ∀x:E,∀w:ℂ,‖w‖≤ρ → (x,w)∈A:=by
  let O:Set (E × ℂ):=interior A
  have OO:IsOpen O:=isOpen_interior
  have P:(Set.univ:Set E) ×ˢ ({0}:Set ℂ)⊆O:=by
    intro q Q
    have J:q.2=0:=Q.2
    rw [show q=(q.1,0) by ext <;>simp [J]]
    exact mem_interior_iff_mem_nhds.mpr (N q.1)
  obtain ⟨U,V,UO,VO,HU,HV,Z⟩:=generalized_tube_lemma isCompact_univ isCompact_singleton OO P
  have V0:(0:ℂ)∈V:=HV (by simp)
  obtain ⟨δ,D,J⟩:=Metric.isOpen_iff.mp VO 0 V0
  let ρ:=min (δ/2) 1
  refine ⟨ρ,lt_min (by linarith) zero_lt_one,min_le_right _ _,?_⟩
  intro x w W
  have T:w∈ball (0:ℂ) δ:=by
    rw [mem_ball,dist_eq_norm,sub_zero]
    exact W.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have I0:(x,w)∈O:=Z ⟨HU (Set.mem_univ x),J T⟩
  exact interior_subset I0

theorem chart_safe_uniform(g:E  →  ℝ)(G:Continuous g)(Pos:∀x,0<g x):
    ∃ρ:ℝ,0<ρ ∧ ρ≤1 ∧ ∀x:E,∀w:ℂ,‖w‖≤ρ → chartSafe (g x) w:=
  family_uniform_center_neighborhood {q:E × ℂ|chartSafe (g q.1) q.2}
    (chart_safe_neighborhood g G Pos)

theorem chart_scale_analytic_at(g:ℝ)(w:ℂ)(S:chartSafe g w):
    AnalyticAt ℂ (infinityScale g) w:=by
  have A:AnalyticAt ℂ (fun z:ℂ  =>  1-4*(g:ℂ)^2*z^2) w:=by fun_prop
  have B:AnalyticAt ℂ (infinityRad g) w:=A.cpow (analyticAt_const (v:=(1/2:ℂ))) S.1
  exact (analyticAt_const (v:=2*(g:ℂ))).div ((analyticAt_const (v:=(1:ℂ))).add B) S.2.1

#print axioms chart_safe_uniform
#print axioms chart_scale_analytic_at
end AdS5CFT4.Perturbative.QSC.MixedQ

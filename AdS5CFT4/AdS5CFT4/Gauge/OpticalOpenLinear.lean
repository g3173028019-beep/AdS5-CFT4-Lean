import AdS5CFT4.Gauge.CompactLinearBand
import Mathlib.Analysis.ODE.ExistUnique
noncomputable section
namespace AdS5CFT4.Gauge.CompactLinear
open Real Filter Set
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem compact_linear_unique{A:ℝ→End E}{l r0 u:ℝ}(C:ContinuousOn A (Icc l u))(R:r0∈Ioo l u)
    (f g:ℝ→E)(F:∀t∈Ioo l u,HasDerivAt f (A t (f t)) t)
    (G:∀t∈Ioo l u,HasDerivAt g (A t (g t)) t)(E0:f r0=g r0):EqOn f g (Ioo l u):=by
  obtain ⟨M,MB⟩:=(isCompact_Icc.image_of_continuousOn C.norm).bddAbove
  let K:NNReal:=⟨max 0 M,le_max_left _ _⟩
  have L(t:ℝ)(ht:t∈Icc l u):LipschitzWith K (A t):=by
    have B:‖A t‖≤(K:ℝ):=(MB ⟨t,ht,rfl⟩).trans (le_max_right ..)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right B (norm_nonneg _))
  exact ODE_solution_unique_of_mem_Ioo (s:=fun _=>univ)
    (fun t ht=>(L t ⟨ht.1.le,ht.2.le⟩).lipschitzOnWith) R
    (fun t ht=>⟨F t ht,mem_univ _⟩) (fun t ht=>⟨G t ht,mem_univ _⟩) E0
def openLower(l r0 r:ℝ):ℝ:=(l+min r0 r)/2
def openUpper(u r0 r:ℝ):ℝ:=(u+max r0 r)/2
theorem open_linear_band{l u r0 r:ℝ}(R:r0∈Ioo l u)(S:r∈Ioo l u):
    l<openLower l r0 r∧openUpper u r0 r<u∧
      r0∈Ioo (openLower l r0 r) (openUpper u r0 r)∧r∈Ioo (openLower l r0 r) (openUpper u r0 r):=by
  have m:l<min r0 r:=lt_min R.1 S.1
  have M:max r0 r<u:=max_lt R.2 S.2
  unfold openLower openUpper
  exact ⟨by linarith,by linarith,⟨by linarith [min_le_left r0 r],by linarith [le_max_left r0 r]⟩,
    ⟨by linarith [min_le_right r0 r],by linarith [le_max_right r0 r]⟩⟩
theorem open_linear_exists{A:ℝ→End E}{l u r0:ℝ}(C:ContinuousOn A (Ioo l u))(R:r0∈Ioo l u)(a:E):
    ∃y:ℝ→E,y r0=a∧∀r∈Ioo l u,HasDerivAt y (A r (y r)) r:=by
  classical
  have B(r:ℝ)(hr:r∈Ioo l u):∃f:ℝ→E,f r0=a∧∀t∈Ioo (openLower l r0 r) (openUpper u r0 r),HasDerivAt f (A t (f t)) t:=by
    have H:=open_linear_band R hr
    exact compact_linear_exists (C.mono (fun t ht=>⟨H.1.trans_le ht.1,ht.2.trans_lt H.2.1⟩)) H.2.2.1 a
  let v(r:ℝ)(hr:r∈Ioo l u):ℝ→E:=(B r hr).choose
  have V(r:ℝ)(hr:r∈Ioo l u):v r hr r0=a∧∀t∈Ioo (openLower l r0 r) (openUpper u r0 r),HasDerivAt (v r hr) (A t (v r hr t)) t:=(B r hr).choose_spec
  let y:=fun r=>if h:r∈Ioo l u then v r h r else 0
  have Y(r:ℝ)(hr:r∈Ioo l u):y r=v r hr r:=dif_pos hr
  refine ⟨y,by rw [Y r0 R,(V r0 R).1],?_⟩
  intro r hr
  let f:=v r hr
  let a0:=openLower l r0 r
  let b0:=openUpper u r0 r
  have R0:=open_linear_band R hr
  have F:=V r hr
  have EQ:∀ᶠ t in 𝓝 r,y t=f t:=by
    filter_upwards [isOpen_Ioo.mem_nhds R0.2.2.2] with t T
    have ht:t∈Ioo l u:=⟨R0.1.trans T.1,T.2.trans R0.2.1⟩
    let g:=v t ht
    let a1:=max a0 (openLower l r0 t)
    let b1:=min b0 (openUpper u r0 t)
    have R1:=open_linear_band R ht
    have RR:r0∈Ioo a1 b1:=⟨max_lt R0.2.2.1.1 R1.2.2.1.1,lt_min R0.2.2.1.2 R1.2.2.1.2⟩
    have TT:t∈Ioo a1 b1:=⟨max_lt T.1 R1.2.2.2.1,lt_min T.2 R1.2.2.2.2⟩
    have Jf:∀x∈Ioo a1 b1,HasDerivAt f (A x (f x)) x:=fun x hx=>F.2 x ⟨(le_max_left ..).trans_lt hx.1,hx.2.trans_le (min_le_left ..)⟩
    have Jg:∀x∈Ioo a1 b1,HasDerivAt g (A x (g x)) x:=fun x hx=>(V t ht).2 x ⟨(le_max_right ..).trans_lt hx.1,hx.2.trans_le (min_le_right ..)⟩
    have C1:ContinuousOn A (Icc a1 b1):=C.mono (fun x hx=>⟨R0.1.trans_le ((le_max_left ..).trans hx.1),(hx.2.trans (min_le_left ..)).trans_lt R0.2.1⟩)
    rw [Y t ht]
    exact (compact_linear_unique C1 RR f g Jf Jg (F.1.trans (V t ht).1.symm) TT).symm
  have D:=F.2 r R0.2.2.2
  rw [←Y r hr] at D
  exact D.congr_of_eventuallyEq EQ
theorem open_linear_unique{A:ℝ→End E}{l u r0:ℝ}(C:ContinuousOn A (Ioo l u))(R:r0∈Ioo l u)
    (f g:ℝ→E)(F:∀t∈Ioo l u,HasDerivAt f (A t (f t)) t)
    (G:∀t∈Ioo l u,HasDerivAt g (A t (g t)) t)(E0:f r0=g r0):EqOn f g (Ioo l u):=by
  intro r hr
  have H:=open_linear_band R hr
  have B(t:ℝ)(ht:t∈Icc (openLower l r0 r) (openUpper u r0 r)):t∈Ioo l u:=⟨H.1.trans_le ht.1,ht.2.trans_lt H.2.1⟩
  exact compact_linear_unique (C.mono B) H.2.2.1 f g
    (fun t ht=>F t (B t ⟨ht.1.le,ht.2.le⟩)) (fun t ht=>G t (B t ⟨ht.1.le,ht.2.le⟩)) E0 H.2.2.2
#print axioms open_linear_exists
#print axioms open_linear_unique
end AdS5CFT4.Gauge.CompactLinear

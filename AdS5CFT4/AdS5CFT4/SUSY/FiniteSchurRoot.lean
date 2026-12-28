import AdS5CFT4.SUSY.FiniteSchurGapControl
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.GroupWithZero
/-! Quantitative unique isolated secular root in an explicit real
spectral window. Both the fixed point and its a posteriori error
bound are verified, not assumed by differentiability arguments. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I]

lemma secular_continuousOn(a g:ℝ)(hg:0<g)(c w:I→ℝ)(hc:∀i,g≤|a-c i|):
    ContinuousOn (secular a c w) (window a g):=by
  unfold secular shift
  apply continuousOn_const.add
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
    (fun x hx=>gap_denominator_ne a g x (c i) hg (hc i) hx)

theorem actual_unique_secular_root(a g:ℝ)(hg:0<g)(c w:I→ℝ)
    (hc:∀i,g≤|a-c i|)(hw:∀i,0≤w i)(hB:∑i,w i≤g^2/16):
    ∃!x:ℝ,x∈window a g∧x=secular a c w x:=by
  let f:ℝ→ℝ:=fun x=>x-secular a c w x
  have hL:a-g/2∈window a g:=⟨le_rfl,by linarith⟩
  have hR:a+g/2∈window a g:=⟨by linarith,le_rfl⟩
  have hlow:f (a-g/2)≤0:=sub_nonpos.mpr (actual_secular_maps_window a g _ hg c w hc hw hB hL).1
  have hhigh:0≤f (a+g/2):=sub_nonneg.mpr (actual_secular_maps_window a g _ hg c w hc hw hB hR).2
  have hcont:ContinuousOn f (window a g):=continuousOn_id.sub (secular_continuousOn a g hg c w hc)
  have E:0∈f '' Set.Icc (a-g/2) (a+g/2):=
    intermediate_value_Icc (by linarith :a-g/2≤a+g/2) hcont ⟨hlow,hhigh⟩
  obtain ⟨x,hx,hfx⟩:=E
  have hfix:x=secular a c w x:=sub_eq_zero.mp hfx
  refine ⟨x,⟨hx,hfix⟩,?_⟩
  intro y hy
  have H:=actual_secular_lipschitz a g x y hg c w hc hw hB hx hy.1
  rw [←hfix,←hy.2] at H
  have Z:|x-y|=0:=by linarith [abs_nonneg (x-y)]
  exact (sub_eq_zero.mp (abs_eq_zero.mp Z)).symm

theorem actual_root_interior(a g x:ℝ)(hg:0<g)(c w:I→ℝ)
    (hc:∀i,g≤|a-c i|)(hw:∀i,0≤w i)(hB:∑i,w i≤g^2/16)
    (hx:x∈window a g)(hfix:x=secular a c w x):|x-a|≤g/8:=by
  conv_lhs=>rw [hfix,secular,add_sub_cancel_left]
  exact (actual_shift_bound a g x hg c w hc hw hx).trans (small_total_shift _ _ hg hB)

theorem actual_root_residual(a g x y:ℝ)(hg:0<g)(c w:I→ℝ)
    (hc:∀i,g≤|a-c i|)(hw:∀i,0≤w i)(hB:∑i,w i≤g^2/16)
    (hx:x∈window a g)(hy:y∈window a g)(hfix:x=secular a c w x):
    |y-x|≤(4/3:ℝ)*|y-secular a c w y|:=by
  have H:=actual_secular_lipschitz a g y x hg c w hc hw hB hy hx
  rw [←hfix] at H
  have J:=abs_sub_le y (secular a c w y) x
  linarith

#print axioms actual_unique_secular_root
#print axioms actual_root_interior
#print axioms actual_root_residual
end AdS5CFT4.SUSY.FiniteSchur

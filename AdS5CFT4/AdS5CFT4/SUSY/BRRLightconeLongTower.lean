import AdS5CFT4.SUSY.BRRLightconeTail
/-! Genuine interacting-N=4 long-channel consequence of stress-multiplet
crossing. Unlike an ordinary identical-scalar argument this excludes the
protected term using its literal physical source on both crossed edges.
Physical long primary Δ equals the ordinary-block dimension minus four.
For every spin threshold and ε>0 there is a nonzero long OPE contribution
with physical twist <4+ε above that spin. This is an upper-twist tower,
not a proof of convergence of a designated trajectory exactly to twist 4. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

theorem actual_BRR_twist_after_finite_removal{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)
    (q:ℝ)(C:BRRLongCrossing d q)(S:InteriorSummable (allModes d))(W:ShiftedLong d)
    (R:∀i,DOBlockRead (d i))(κ:ℝ)(K:4<κ):
    ∃i,i∉s ∧ (d i).amplitude≠0 ∧ (d i).dim-((d i).spin:ℝ)<2*κ:=by
  have E:∃p,(remainingModes d s p).weight≠0 ∧ (remainingModes d s p).left<κ:=by
    by_contra! N
    apply actual_BRR_left_gap_impossible κ K
    intro x hx
    have X:x∈UnitOpen:=⟨hx.1,hx.2.trans (by norm_num)⟩
    have B:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
    exact actual_BRR_limit_comparison (remainingModes d s) (masked_positive _ (physical_modes_positive d) _)
      (masked_summable _ (physical_modes_positive d) S _) κ N
      (actual_BRR_remaining_limit d s q C S W R) x (1/2) X B hx.2.le
  obtain ⟨p,N,J⟩:=E
  have E:p.1∉s:=by
    by_contra! E
    apply N
    simp [remainingModes,maskedMode,E]
  have N1:(primaryMode (d p.1) p.2).weight≠0:=by
    intro Z;apply N;simp [remainingModes,maskedMode,E,allModes,Z]
  have F:(d p.1).amplitude≠0:=by
    intro Z;apply N1;simp [primaryMode,Z]
  have L:((d p.1).dim-((d p.1).spin:ℝ))/2≤(remainingModes d s p).left:=
    (actual_mode_twist (d p.1) p.2 N1).1
  exact ⟨p.1,E,F,by linarith⟩

/-- Physical input: interacting BRR c>3/4 short source at q=1/c;
nonnegative long radial measure, actual DO read and local primary
finiteness. The selected amplitude is a nonzero squared OPE weight. -/
theorem actual_BRR_nonprotected_high_spin{ι:Type*}(d:ι→PrimaryDatum)(c:ℝ)(C0:3/4<c)
    (C:BRRLongCrossing d (1/c))(S:InteriorSummable (allModes d))(W:ShiftedLong d)
    (R:∀i,DOBlockRead (d i))(Loc:∀M:ℝ,{i:ι|(d i).dim≤M}.Finite)
    (L:ℕ)(ε:ℝ)(E:0<ε):
    ∃i,L<(d i).spin ∧ (d i).amplitude≠0 ∧
      (d i).dim-4-((d i).spin:ℝ)<4+ε:=by
  let s:Finset ι:=(Loc ((L:ℝ)+8+ε)).toFinset
  obtain ⟨i,Ni,Wi,Ti⟩:=actual_BRR_twist_after_finite_removal d s (1/c) C S W R (4+ε/2) (by linarith)
  refine ⟨i,?_,Wi,by linarith⟩
  by_contra! B
  have P:(d i).dim≤(L:ℝ)+8+ε:=by
    have E:((d i).spin:ℝ)≤L:=by exact_mod_cast B
    linarith
  exact Ni (by simpa [s] using P)

#print axioms actual_BRR_twist_after_finite_removal
#print axioms actual_BRR_nonprotected_high_spin
end AdS5CFT4.SUSY.PositiveLightcone

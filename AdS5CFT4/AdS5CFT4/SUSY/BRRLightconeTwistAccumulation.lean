import AdS5CFT4.SUSY.BRRLightconeLowMaskVanish
import AdS5CFT4.SUSY.BRRLightconeTail
/-! Two-sided accumulation at physical twist four for the genuine
interacting N=4 stress multiplet long channel. Entire lower-twist
primary families are suppressed, including all descendants. The
protected contribution was removed by the literal crossing source.
No smooth trajectory identification or individual anomalous-dimension
asymptotics is claimed. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

def halfPrimaryTwist(d:PrimaryDatum):ℝ:=(d.dim-(d.spin:ℝ))/2
def highRemaining{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)(κ:ℝ):PrimaryCell ι→Mode:=
  primaryMask d (fun i=>i∉s ∧ ¬halfPrimaryTwist (d i)≤κ)

theorem actual_BRR_high_remaining_limit{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)
    (q:ℝ)(C:BRRLongCrossing d q)(S:InteriorSummable (allModes d))(W:ShiftedLong d)
    (R:∀i,DOBlockRead (d i))(κ:ℝ)(K:κ<4)
    (x:ℝ)(X:x∈UnitOpen)(B:x≤1/2):
    Tendsto (scaledTail (highRemaining d s κ) 2 x) (𝓝[<] (1:ℝ)) (𝓝 (longBoundary x)):=by
  have A:=actual_BRR_remaining_limit d s q C S W R x X
  have D:=actual_BRR_low_mask_vanish d q C S W R (fun i=>i∉s ∧ halfPrimaryTwist (d i)≤κ)
    κ (fun _ E=>E.2) K x X B
  have E:=A.sub D
  rw [sub_zero] at E
  apply E.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with y hy
  have J:=actual_primary_mask_partition d S (fun i=>i∉s) (fun i=>halfPrimaryTwist (d i)≤κ) x y X hy
  change lcSum (remainingModes d s) x y=
    lcSum (primaryMask d (fun i=>i∉s ∧ halfPrimaryTwist (d i)≤κ)) x y+
      lcSum (highRemaining d s κ) x y at J
  unfold scaledTail
  rw [J]
  ring

theorem actual_BRR_middle_after_finite_removal{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)
    (q:ℝ)(C:BRRLongCrossing d q)(S:InteriorSummable (allModes d))(W:ShiftedLong d)
    (R:∀i,DOBlockRead (d i))(k κ:ℝ)(K:k<4)(K4:4<κ):
    ∃i,i∉s ∧ (d i).amplitude≠0 ∧ k<halfPrimaryTwist (d i) ∧ halfPrimaryTwist (d i)<κ:=by
  by_contra N
  have J:∀p,(highRemaining d s k p).weight≠0→κ≤(highRemaining d s k p).left:=by
    intro p P
    have A:p.1∉s ∧ ¬halfPrimaryTwist (d p.1)≤k:=by
      by_contra U
      apply P
      unfold highRemaining primaryMask maskedMode
      dsimp only
      rw [if_neg U]
    have E:(primaryMode (d p.1) p.2).weight≠0:=by
      intro Z;apply P
      unfold highRemaining primaryMask maskedMode
      dsimp only
      rw [if_pos A]
      exact Z
    have F:(d p.1).amplitude≠0:=by
      intro Z;apply E;simp [primaryMode,Z]
    have H:κ≤halfPrimaryTwist (d p.1):=by
      by_contra! B
      exact N ⟨p.1,A.1,F,lt_of_not_ge A.2,B⟩
    exact H.trans (actual_mode_twist (d p.1) p.2 E).1
  apply actual_BRR_left_gap_impossible κ K4
  intro x hx
  have X:x∈UnitOpen:=⟨hx.1,hx.2.trans (by norm_num)⟩
  have Xb:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  let tail:=highRemaining d s k
  have P:Positive tail:=primary_mask_positive _ _
  have Q:InteriorSummable tail:=primary_mask_summable _ S _
  have E:∀ᶠ y in 𝓝[<] (1:ℝ),scaledTail tail 2 x y≤(rho x/rho (1/2))^κ*scaledTail tail 2 (1/2) y:=by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with y hy
    have Y:y∈UnitOpen:=hy
    have A:0≤(1-y)^(2:ℝ):=rpow_nonneg (by linarith [Y.2]) _
    have F:=mul_le_mul_of_nonneg_left (actual_left_comparison tail P Q κ J x (1/2) y X Xb Y hx.2.le) A
    simpa [scaledTail,mul_left_comm] using F
  exact le_of_tendsto_of_tendsto (actual_BRR_high_remaining_limit d s q C S W R k K x X hx.2.le)
    ((actual_BRR_high_remaining_limit d s q C S W R k K (1/2) Xb le_rfl).const_mul _) E

/-- Actual long primary tower with physical twist arbitrarily close to
four from the two-sided neighborhood. The source is the interacting
BRR short branch with q=1/c, c>3/4. All-coupling crossing, representation
unitarity and positive ordinary-block data are explicit inputs. -/
theorem actual_BRR_long_twist_four_accumulates{ι:Type*}(d:ι→PrimaryDatum)(c:ℝ)(C0:3/4<c)
    (C:BRRLongCrossing d (1/c))(S:InteriorSummable (allModes d))(W:ShiftedLong d)
    (R:∀i,DOBlockRead (d i))(Loc:∀M:ℝ,{i:ι|(d i).dim≤M}.Finite)
    (L:ℕ)(ε:ℝ)(E:0<ε):
    ∃i,L<(d i).spin ∧ (d i).amplitude≠0 ∧
      |(d i).dim-4-((d i).spin:ℝ)-4|<ε:=by
  let s:Finset ι:=(Loc ((L:ℝ)+8+ε)).toFinset
  obtain ⟨i,Ni,Wi,A,B⟩:=actual_BRR_middle_after_finite_removal d s (1/c) C S W R
    (4-ε/2) (4+ε/2) (by linarith) (by linarith)
  unfold halfPrimaryTwist at A B
  refine ⟨i,?_,Wi,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  by_contra! H
  have J:((d i).spin:ℝ)≤L:=by exact_mod_cast H
  have P:(d i).dim≤(L:ℝ)+8+ε:=by linarith
  exact Ni (by simpa [s] using P)

#print axioms actual_BRR_high_remaining_limit
#print axioms actual_BRR_middle_after_finite_removal
#print axioms actual_BRR_long_twist_four_accumulates
end AdS5CFT4.SUSY.PositiveLightcone

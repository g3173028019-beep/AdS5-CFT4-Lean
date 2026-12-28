import AdS5CFT4.SUSY.LightconeTwistGap
/-! Actual ordinary 4d radial block positive cells in two independent
ρ coordinates: B_{n,j} from the positive physical conformal block
expansion, the normalized Gegenbauer finite sum from the previously
verified Fourier word (j+1)^−1∑_{k=0}^j exp(i(j−2k)θ).
In the real lightcone chart ρ(x),ρ(y)>0 this gives left/right exponents
(Δ+n±(j−2k))/2. The standard representation support is explicit. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

structure PrimaryDatum where
  dim:ℝ
  spin:ℕ
  amplitude:ℝ
  amp_nonneg:0≤amplitude
  twist_pos:(spin:ℝ)<dim
  B:ℕ→ℕ→ℝ
  B_nonneg:∀n j,0≤B n j
  spin_support:∀n j,spin+n<j→B n j=0

abbrev InnerCell:=ℕ × ℕ × ℕ
abbrev PrimaryCell(ι:Type*):=ι × InnerCell

def primaryMode(d:PrimaryDatum)(p:InnerCell):Mode:=
  ⟨if p.2.2≤p.2.1 then d.amplitude*d.B p.1 p.2.1/(p.2.1+1:ℝ) else 0,
    (d.dim+(p.1:ℝ)+(p.2.1:ℝ)-2*(p.2.2:ℝ))/2,
    (d.dim+(p.1:ℝ)-(p.2.1:ℝ)+2*(p.2.2:ℝ))/2⟩

def allModes{ι:Type*}(d:ι→PrimaryDatum)(p:PrimaryCell ι):Mode:=primaryMode (d p.1) p.2

lemma primary_mode_nonneg(d:PrimaryDatum)(p:InnerCell):0≤(primaryMode d p).weight:=by
  unfold primaryMode
  dsimp only
  split_ifs
  · exact div_nonneg (mul_nonneg d.amp_nonneg (d.B_nonneg _ _)) (by positivity)
  · norm_num

lemma actual_mode_twist(d:PrimaryDatum)(p:InnerCell)(N:(primaryMode d p).weight≠0):
    (d.dim-(d.spin:ℝ))/2≤(primaryMode d p).left ∧
    (d.dim-(d.spin:ℝ))/2≤(primaryMode d p).right:=by
  have K:p.2.2≤p.2.1:=by
    by_contra E;apply N;simp [primaryMode,E]
  have J:p.2.1≤d.spin+p.1:=by
    by_contra! E;apply N;simp [primaryMode,d.spin_support _ _ E]
  have A:(p.2.2:ℝ)≤(p.2.1:ℝ):=by exact_mod_cast K
  have B:(p.2.1:ℝ)≤(d.spin:ℝ)+(p.1:ℝ):=by exact_mod_cast J
  unfold primaryMode
  dsimp only
  constructor <;>linarith

lemma physical_modes_positive{ι:Type*}(d:ι→PrimaryDatum):Positive (allModes d):=fun p=>primary_mode_nonneg _ _
lemma physical_modes_twist{ι:Type*}(d:ι→PrimaryDatum):PositiveTwist (allModes d):=by
  intro p N
  obtain ⟨L,R⟩:=actual_mode_twist (d p.1) p.2 N
  have E:0<((d p.1).dim-((d p.1).spin:ℝ))/2:=by linarith [(d p.1).twist_pos]
  exact ⟨E.trans_le L,E.trans_le R⟩

def primaryBlock(d:PrimaryDatum)(x y:ℝ):ℝ:=lcSum (primaryMode d) x y

def maskedMode{ι:Type*}(d:ι→Mode)(keep:ι→Prop)(i:ι):Mode:=
  ⟨if keep i then (d i).weight else 0,(d i).left,(d i).right⟩

def remainingModes{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι):PrimaryCell ι→Mode:=
  maskedMode (allModes d) (fun p=>p.1∉s)

def removedModes{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι):PrimaryCell ι→Mode:=
  maskedMode (allModes d) (fun p=>p.1∈s)

lemma masked_cell{ι:Type*}(d:ι→Mode)(keep:ι→Prop)(x y:ℝ)(i:ι):
    lcCell (maskedMode d keep) x y i=if keep i then lcCell d x y i else 0:=by
  unfold lcCell maskedMode
  dsimp only
  split_ifs <;> simp

lemma masked_positive{ι:Type*}(d:ι→Mode)(P:Positive d)(keep:ι→Prop):Positive (maskedMode d keep):=by
  intro i
  unfold maskedMode;dsimp only;split_ifs
  · exact P i
  · norm_num

lemma masked_summable{ι:Type*}(d:ι→Mode)(P:Positive d)(S:InteriorSummable d)(keep:ι→Prop):
    InteriorSummable (maskedMode d keep):=by
  intro x X y Y
  apply (S x X y Y).of_nonneg_of_le
  · intro i;rw [masked_cell];split_ifs <;> simp [lcCell_nonneg d P x y X Y i]
  · intro i;rw [masked_cell];split_ifs <;> simp [lcCell_nonneg d P x y X Y i]

theorem actual_removed_primary_sum{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)
    (S:InteriorSummable (allModes d))(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):
    lcSum (removedModes d s) x y=∑i∈s,primaryBlock (d i) x y:=by
  have R:Summable (lcCell (removedModes d s) x y):=masked_summable (allModes d) (physical_modes_positive d) S (fun p:PrimaryCell ι=>p.1∈s) x X y Y
  have M(p:PrimaryCell ι):0≤lcCell (removedModes d s) x y p:=
    lcCell_nonneg _ (masked_positive _ (physical_modes_positive d) _) x y X Y p
  have A:∀i:ι,Summable (fun p:InnerCell=>lcCell (removedModes d s) x y (i,p)):=
    ((summable_prod_of_nonneg M).mp R).1
  unfold lcSum
  rw [R.tsum_prod' A]
  have F(i:ι):(∑'p:InnerCell,lcCell (removedModes d s) x y (i,p))=
      if i∈s then primaryBlock (d i) x y else 0:=by
    by_cases E:i∈s
    · simp only [removedModes,masked_cell,E,if_pos,primaryBlock,lcSum]
      rfl
    · simp [removedModes,masked_cell,E]
  simp_rw [F]
  rw [tsum_eq_sum (s:=s) (fun i hi=>by simp [hi])]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hi]

theorem actual_primary_tail_split{ι:Type*}(d:ι→PrimaryDatum)(s:Finset ι)
    (S:InteriorSummable (allModes d))(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):
    lcFour (allModes d) x y=1+(∑i∈s,primaryBlock (d i) x y)+lcSum (remainingModes d s) x y:=by
  have A:Summable (lcCell (removedModes d s) x y):=masked_summable (allModes d) (physical_modes_positive d) S (fun p:PrimaryCell ι=>p.1∈s) x X y Y
  have B:Summable (lcCell (remainingModes d s) x y):=masked_summable (allModes d) (physical_modes_positive d) S (fun p:PrimaryCell ι=>p.1∉s) x X y Y
  have E:lcCell (allModes d) x y=fun p=>lcCell (removedModes d s) x y p+lcCell (remainingModes d s) x y p:=by
    funext p
    by_cases H:p.1∈s <;> simp [removedModes,remainingModes,masked_cell,H]
  unfold lcFour
  rw [show lcSum (allModes d) x y=lcSum (removedModes d s) x y+lcSum (remainingModes d s) x y by
    unfold lcSum;rw [E,A.tsum_add B]]
  rw [actual_removed_primary_sum d s S x y X Y]
  ring

#print axioms actual_mode_twist
#print axioms actual_removed_primary_sum
#print axioms actual_primary_tail_split
end AdS5CFT4.SUSY.PositiveLightcone

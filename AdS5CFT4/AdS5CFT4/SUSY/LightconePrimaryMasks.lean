import AdS5CFT4.SUSY.LightconePhysicalModes
/-! Exact regrouping and partition of arbitrary original primary sectors
in the actual convergent positive radial cell measure. This is needed
to remove infinite low-twist families without accidentally retaining
their higher-left-exponent descendants. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

def primaryMask{ι:Type*}(d:ι→PrimaryDatum)(keep:ι→Prop):PrimaryCell ι→Mode:=
  maskedMode (allModes d) (fun p=>keep p.1)

lemma primary_mask_positive{ι:Type*}(d:ι→PrimaryDatum)(keep:ι→Prop):Positive (primaryMask d keep):=
  masked_positive _ (physical_modes_positive d) _

lemma primary_mask_summable{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))(keep:ι→Prop):
    InteriorSummable (primaryMask d keep):=masked_summable _ (physical_modes_positive d) S _

theorem actual_primary_mask_sum{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (keep:ι→Prop)(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):
    Summable (fun i=>if keep i then primaryBlock (d i) x y else 0) ∧
    lcSum (primaryMask d keep) x y=∑'i,if keep i then primaryBlock (d i) x y else 0:=by
  have R:Summable (lcCell (primaryMask d keep) x y):=primary_mask_summable d S keep x X y Y
  have M(p:PrimaryCell ι):0≤lcCell (primaryMask d keep) x y p:=
    lcCell_nonneg _ (primary_mask_positive _ _) x y X Y p
  have A:=((summable_prod_of_nonneg M).mp R)
  have F(i:ι):(∑'p:InnerCell,lcCell (primaryMask d keep) x y (i,p))=
      if keep i then primaryBlock (d i) x y else 0:=by
    by_cases E:keep i
    · simp only [primaryMask,masked_cell,E,if_pos,primaryBlock,lcSum]
      rfl
    · simp [primaryMask,masked_cell,E]
  refine ⟨?_,?_⟩
  · simpa only [F] using A.2
  · unfold lcSum
    rw [R.tsum_prod' A.1]
    simp_rw [F]

theorem actual_primary_mask_partition{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (keep low:ι→Prop)(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):
    lcSum (primaryMask d keep) x y=
      lcSum (primaryMask d (fun i=>keep i ∧ low i)) x y+
      lcSum (primaryMask d (fun i=>keep i ∧ ¬low i)) x y:=by
  have A:=primary_mask_summable d S (fun i=>keep i ∧ low i) x X y Y
  have B:=primary_mask_summable d S (fun i=>keep i ∧ ¬low i) x X y Y
  have E:lcCell (primaryMask d keep) x y=fun p=>
      lcCell (primaryMask d (fun i=>keep i ∧ low i)) x y p+
      lcCell (primaryMask d (fun i=>keep i ∧ ¬low i)) x y p:=by
    funext p
    by_cases H:keep p.1 <;> by_cases J:low p.1 <;> simp [primaryMask,masked_cell,H,J]
  unfold lcSum
  rw [E,A.tsum_add B]

lemma actual_primary_mask_le_all{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (keep:ι→Prop)(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):
    lcSum (primaryMask d keep) x y≤lcSum (allModes d) x y:=by
  apply (primary_mask_summable d S keep x X y Y).tsum_le_tsum _ (S x X y Y)
  intro i
  rw [primaryMask,masked_cell]
  split_ifs
  · exact le_rfl
  · exact lcCell_nonneg _ (physical_modes_positive d) x y X Y i

#print axioms actual_primary_mask_sum
#print axioms actual_primary_mask_partition
end AdS5CFT4.SUSY.PositiveLightcone

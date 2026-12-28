import AdS5CFT4.SUSY.CollinearNormalizedBlockUniqueness
/-! Construct the actual common normalized descendant table from
positive measured primaries, rather than postulating its universality.
The explicit physical head input says B_{0,spin}>0 and every other
level-zero spin is absent. A representative at each occupied
dimension/spin defines the normalized table; same-block measured
consistency makes it independent of the choice. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter PositiveLightcone RadialPrimary CrossedDO
open scoped Topology Classical

structure PhysicalPrimaryHead(d:PrimaryDatum):Prop where
  amplitude_pos:0<d.amplitude
  head_pos:0<d.B 0 d.spin
  head_only:∀j,j≠d.spin→d.B 0 j=0

def normalizedDescTable{ι:Type*}(d:ι→PrimaryDatum)(p:PrimaryKey)(n j:ℕ):ℝ:=
  if h:∃i,ordinaryKey d i=p then
    (d (Classical.choose h)).B n j/(d (Classical.choose h)).B 0 (d (Classical.choose h)).spin
  else if n=0 ∧ p.2=j then 1 else 0

theorem actual_normalizedTable_head{ι:Type*}(d:ι→PrimaryDatum)(H:∀i,PhysicalPrimaryHead (d i)):
    headUnit (normalizedDescTable d):=by
  intro p j
  unfold normalizedDescTable
  by_cases E:∃i,ordinaryKey d i=p
  · rw [dif_pos E]
    let i:=Classical.choose E
    have K:=congrArg Prod.snd (Classical.choose_spec E)
    change (d i).spin=p.2 at K
    change (d i).B 0 j/(d i).B 0 (d i).spin=_
    by_cases J:j=p.2
    · rw [J,←K,div_self (H i).head_pos.ne']
      simp
    · have P:j≠(d i).spin:=by simpa [K] using J
      rw [(H i).head_only j P,zero_div]
      simp [Ne.symm J]
  · rw [dif_neg E]
    simp

theorem actual_normalizedTable_read{ι:Type*}(d:ι→PrimaryDatum)
    (H:∀i,PhysicalPrimaryHead (d i))
    (W:∀i,((d i).spin:ℝ)+6<(d i).dim)
    (R:∀i,DOBlockRead (d i))(S:∀i,InteriorSummable (primaryMode (d i))):
    StandardDescRead d (normalizedDescTable d):=by
  intro i n j
  unfold normalizedDescTable
  have E:∃a,ordinaryKey d a=ordinaryKey d i:=⟨i,rfl⟩
  rw [dif_pos E]
  let k:=Classical.choose E
  have F:=congrArg Prod.fst (Classical.choose_spec E)
  have G:=congrArg Prod.snd (Classical.choose_spec E)
  change (d k).dim=(d i).dim at F
  change (d k).spin=(d i).spin at G
  have L:=actual_normalized_desc_consistency (d i) (d k) (W i) (W k) (R i) (R k) (S i) (S k)
    (H i).amplitude_pos (H k).amplitude_pos (H i).head_pos (H k).head_pos F.symm G.symm n j
  exact ((div_eq_iff (H i).head_pos.ne').mp L).trans (mul_comm _ _)

theorem actual_common_normalized_desc_table{ι κ:Type*}(d:ι→PrimaryDatum)(e:κ→PrimaryDatum)
    (H:∀i,PhysicalPrimaryHead (d i))(J:∀k,PhysicalPrimaryHead (e k))
    (W:ShiftedLong d)(V:ShiftedLong e)(R:∀i,DOBlockRead (d i))(T:∀k,DOBlockRead (e k))
    (S:InteriorSummable (allModes d))(U:InteriorSummable (allModes e)):
    ∃D:DescCoefficients,headUnit D ∧ StandardDescRead d D ∧ StandardDescRead e D:=by
  let f:Sum ι κ→PrimaryDatum:=Sum.elim d e
  have P:∀i,PhysicalPrimaryHead (f i):=Sum.rec H J
  have Wf:∀i,((f i).spin:ℝ)+6<(f i).dim:=Sum.rec W V
  have Rf:∀i,DOBlockRead (f i):=Sum.rec R T
  have Sf:∀i,InteriorSummable (primaryMode (f i)):=
    Sum.rec (actual_single_primary_summable d S) (actual_single_primary_summable e U)
  have A:=actual_normalizedTable_read f P Wf Rf Sf
  exact ⟨normalizedDescTable f,actual_normalizedTable_head f P,
    fun i n j=>A (.inl i) n j,fun k n j=>A (.inr k) n j⟩

#print axioms actual_common_normalized_desc_table
end AdS5CFT4.SUSY.CollinearVisible

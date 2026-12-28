import AdS5CFT4.SUSY.CollinearVisiblePhysicalInverse
/-! Actual finite mass on a selected left/right exponent fiber. The
positive reference weights differ on a fixed fiber only by a strictly
positive constant, so stripping them retains absolute summability.
This enables the measured Fourier/Gegenbauer spin projection at a
fixed radial energy, not a formal difference of divergent tsums. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter PositiveLightcone
open scoped Topology Classical

def rawModeCell{ι:Type*}(q:ι→Mode)(l r:ℝ)(i:ι):ℝ:=
  if (q i).left=l ∧ (q i).right=r then (q i).weight else 0

lemma actual_rawModeCell_summable{ι:Type*}(q:ι→Mode)(P:Positive q)(S:InteriorSummable q)(l r:ℝ):
    Summable (rawModeCell q l r):=by
  let C:=leftRef^l*rightRef^r
  have C0:0<C:=by unfold C leftRef rightRef;positivity
  have J:Summable (fun i=>if (q i).left=l ∧ (q i).right=r then modeRefWeight (q i) else 0):=by
    apply (actual_modeRefWeight_summable q S).of_nonneg_of_le
    · intro i;split_ifs <;> simp [actual_modeRefWeight_nonneg (q i) (P i)]
    · intro i;split_ifs <;> simp [actual_modeRefWeight_nonneg (q i) (P i)]
  apply (J.mul_left C⁻¹).congr
  intro i
  unfold rawModeCell
  by_cases E:(q i).left=l ∧ (q i).right=r
  · simp [modeRefWeight,E.1,E.2,C]
    have L:leftRef^l≠0:=by unfold leftRef;positivity
    have R:rightRef^r≠0:=by unfold rightRef;positivity
    field_simp [L,R] <;>ring
  · simp [E]

abbrev AngularCell(ι:Type*):=ι×ℕ×ℕ

def shellEquiv(ι:Type*):ℕ×AngularCell ι≃PrimaryCell ι where
  toFun p:=(p.2.1,p.2.2.1,p.2.2.2,p.1)
  invFun p:=(p.2.2.2,p.1,p.2.1,p.2.2.1)
  left_inv :=fun _=>rfl
  right_inv:=fun _=>rfl

def shellCell{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t:ℕ)(p:ℕ×AngularCell ι):ℝ:=
  if (d p.2.1).dim+(p.2.2.1:ℝ)=E ∧ (p.2.2.2:ℝ)-2*(p.1:ℝ)=t then
    (primaryMode (d p.2.1) (p.2.2.1,p.2.2.2,p.1)).weight else 0

def shellTotal{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t:ℕ):ℝ:=∑'p,shellCell d E t p

lemma actual_shellCell_read{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t:ℕ)(p:ℕ×AngularCell ι):
    shellCell d E t p=rawModeCell (allModes d) ((E+(t:ℝ))/2) ((E-(t:ℝ))/2) (shellEquiv ι p):=by
  unfold shellCell rawModeCell shellEquiv allModes
  dsimp only [Equiv.coe_fn_mk,primaryMode]
  have J:((d p.2.1).dim+(p.2.2.1:ℝ)=(E:ℝ) ∧ (p.2.2.2:ℝ)-2*(p.1:ℝ)=t)↔
    ((d p.2.1).dim+(p.2.2.1:ℝ)+(p.2.2.2:ℝ)-2*(p.1:ℝ))/2=(E+t)/2 ∧
    ((d p.2.1).dim+(p.2.2.1:ℝ)-(p.2.2.2:ℝ)+2*(p.1:ℝ))/2=(E-t)/2:=by
    constructor <;> rintro ⟨A,B⟩ <;> constructor <;> linarith
  simp only [J]
  rfl

lemma actual_shellCell_summable{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))(E:ℝ)(t:ℕ):
    Summable (shellCell d E t):=by
  have H:=actual_rawModeCell_summable (allModes d) (physical_modes_positive d) S ((E+(t:ℝ))/2) ((E-(t:ℝ))/2)
  exact ((shellEquiv ι).summable_iff.mpr H).congr (fun p=>(actual_shellCell_read d E t p).symm)

lemma actual_shellCell_nonneg{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t:ℕ)(p:ℕ×AngularCell ι):
    0≤shellCell d E t p:=by
  unfold shellCell
  split_ifs
  · exact primary_mode_nonneg _ _
  · norm_num

theorem actual_shellTotal_read{ι:Type*}(d:ι→PrimaryDatum)(E:ℝ)(t:ℕ):
    shellTotal d E t=rawModeGroup (allModes d) ((E+(t:ℝ))/2) ((E-(t:ℝ))/2):=by
  unfold shellTotal rawModeGroup
  simp_rw [actual_shellCell_read]
  exact (shellEquiv ι).tsum_eq (rawModeCell (allModes d) ((E+(t:ℝ))/2) ((E-(t:ℝ))/2))

#print axioms actual_shellTotal_read
#print axioms actual_shellCell_summable
end AdS5CFT4.SUSY.CollinearVisible

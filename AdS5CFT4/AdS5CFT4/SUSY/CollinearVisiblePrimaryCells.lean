import AdS5CFT4.SUSY.CollinearVisibleAngularInverse
import AdS5CFT4.SUSY.RadialPrimaryDescendantSum
/-! Rebind the measured angular shell to true universal normalized
ordinary conformal-block descendants. The input is an explicit common
relative B_{n,j}/B_{0,spin} table. The actual positive primary
reference weight uses the same original amplitude and a fixed
positive radial reference; actual per-spin coefficient sums are
summable because they are the k=0 terms of the physical radial sum. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter PositiveLightcone PositiveCrossing RadialPrimary RadialSpectralInverse
open scoped Topology Classical

def ordinaryKey{ι:Type*}(d:ι→PrimaryDatum)(i:ι):PrimaryKey:=((d i).dim,(d i).spin)

def primaryRef{ι:Type*}(d:ι→PrimaryDatum)(i:ι):ℝ:=
  (d i).amplitude*(d i).B 0 (d i).spin*rightRef^(d i).dim

def visiblePrimaryMeasure{ι:Type*}(d:ι→PrimaryDatum)(p:PrimaryKey):ℝ:=
  keyWeight (ordinaryKey d) (primaryRef d) p

def StandardDescRead{ι:Type*}(d:ι→PrimaryDatum)(D:DescCoefficients):Prop:=
  ∀i n j,(d i).B n j=(d i).B 0 (d i).spin*D (ordinaryKey d i) n j

def measuredSpinCell{ι:Type*}(d:ι→PrimaryDatum)(j:ℕ)(p:ι×ℕ):ℝ:=
  (d p.1).amplitude*(d p.1).B p.2 j*rightRef^((d p.1).dim+(p.2:ℝ))

lemma actual_measuredSpinCell_nonneg{ι:Type*}(d:ι→PrimaryDatum)(j:ℕ)(p:ι×ℕ):0≤measuredSpinCell d j p:=by
  unfold measuredSpinCell
  exact mul_nonneg (mul_nonneg (d p.1).amp_nonneg ((d p.1).B_nonneg _ _))
    (rpow_nonneg (by norm_num [rightRef]) _)

lemma actual_measuredSpinCell_raw{ι:Type*}(d:ι→PrimaryDatum)(j:ℕ)(p:ι×ℕ):
    measuredSpinCell d j p=(j+1:ℝ)*lcCell (allModes d) (sampleA 0) (sampleA 0) (p.1,p.2,j,0):=by
  unfold measuredSpinCell lcCell allModes primaryMode
  rw [actual_sampleA_rho]
  simp only [sampleRight,Nat.cast_zero,neg_zero,exp_zero,mul_one,zero_le,if_true,mul_zero,sub_zero,add_zero]
  have R:0<rightRef:=by norm_num [rightRef]
  rw [mul_assoc ((d p.1).amplitude*(d p.1).B p.2 j/(j+1:ℝ)),←Real.rpow_add R]
  have E:((d p.1).dim+(p.2:ℝ)+(j:ℝ))/2+((d p.1).dim+(p.2:ℝ)-(j:ℝ))/2=(d p.1).dim+(p.2:ℝ):=by ring
  rw [E]
  field_simp

lemma actual_measuredSpinCell_summable{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))(j:ℕ):
    Summable (measuredSpinCell d j):=by
  let f:ι×ℕ→PrimaryCell ι:=fun p=>(p.1,p.2,j,0)
  have I:Function.Injective f:=by
    intro p q H
    exact Prod.ext (congrArg (fun s:PrimaryCell ι=>s.1) H) (congrArg (fun s:PrimaryCell ι=>s.2.1) H)
  have E:Summable (fun p=>lcCell (allModes d) (sampleA 0) (sampleA 0) (f p)):=
    (S (sampleA 0) (actual_sampleA_unit 0) (sampleA 0) (actual_sampleA_unit 0)).comp_injective I
  exact (E.mul_left (j+1:ℝ)).congr (fun p=>(actual_measuredSpinCell_raw d j p).symm)

lemma actual_primary_read{ι:Type*}(d:ι→PrimaryDatum)(D:DescCoefficients)(W:StandardDescRead d D)(j:ℕ):
    measuredSpinCell d j=cellFromPrimary (ordinaryKey d) (primaryRef d) rightRef D j:=by
  funext p
  unfold measuredSpinCell cellFromPrimary primaryRef
  rw [W p.1 p.2 j,Real.rpow_add (by norm_num [rightRef]),Real.rpow_natCast]
  ring

lemma actual_visiblePrimary_zero_below{ι:Type*}(d:ι→PrimaryDatum)(e:ℝ)(E:e≤0)(j:ℕ):
    visiblePrimaryMeasure d (e,j)=0:=by
  unfold visiblePrimaryMeasure keyWeight
  have J:IsEmpty (KeyFiber (ordinaryKey d) (e,j)):=⟨fun p=>by
    have F:=congrArg Prod.fst p.2
    change (d p.1).dim=e at F
    linarith [(d p.1).twist_pos,Nat.cast_nonneg (α:=ℝ) (d p.1).spin]⟩
  letI:=J
  simp

theorem actual_descendant_spin_group{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (D:DescCoefficients)(W:StandardDescRead d D)(e:ℝ)(j:ℕ):
    Summable (fun n:ℕ=>descRow rightRef D (visiblePrimaryMeasure d) e j n) ∧
    groupWeight (totalEnergy (ordinaryKey d)) (measuredSpinCell d j) e=
      spinTotal rightRef D (visiblePrimaryMeasure d) e j:=by
  have H:=actual_primary_read d D W j
  have T:Summable (cellFromPrimary (ordinaryKey d) (primaryRef d) rightRef D j):=by rw [←H];exact actual_measuredSpinCell_summable d S j
  have N(p:ι×ℕ):0≤cellFromPrimary (ordinaryKey d) (primaryRef d) rightRef D j p:=by
    rw [←H]
    exact actual_measuredSpinCell_nonneg d j p
  unfold visiblePrimaryMeasure
  rw [H]
  exact actual_descendant_group (ordinaryKey d) (primaryRef d) rightRef D e j T N

#print axioms actual_measuredSpinCell_summable
#print axioms actual_descendant_spin_group
end AdS5CFT4.SUSY.CollinearVisible

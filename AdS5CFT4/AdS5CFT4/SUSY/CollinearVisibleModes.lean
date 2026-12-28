import AdS5CFT4.SUSY.CollinearCauchyPhysicalInverse
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Measure.OpenPos
/-! Literal dDisc-visible positive radial cells. Every original primary
amplitude is multiplied by its actual monodromy factor, not by a
hypothetical constant phase. Original descendant exponents/coefficient
tables are preserved. Normal convergence on bounded interior
coordinates upgrades measured almost-everywhere inverse to equality
of the actual visible correlator at every separated interior point. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Complex Set Filter MeasureTheory MarginalSpin PositiveLightcone PositiveCrossing CrossedDO ComplexSpin CollinearCauchy
open scoped Topology Classical

def visibleDatum(d:PrimaryDatum):PrimaryDatum:=
  {d with amplitude:=brRPhase d*d.amplitude
          amp_nonneg:=mul_nonneg (actual_brRPhase_nonneg d) d.amp_nonneg}

def visibleModes{ι:Type*}(d:ι→PrimaryDatum):PrimaryCell ι→Mode:=allModes (visibleDatum∘d)

lemma actual_visible_cell{ι:Type*}(d:ι→PrimaryDatum)(x y:ℝ)(p:PrimaryCell ι):
    lcCell (visibleModes d) x y p=brRPhase (d p.1)*lcCell (allModes d) x y p:=by
  unfold visibleModes lcCell allModes primaryMode visibleDatum
  dsimp only [Function.comp_apply]
  split_ifs <;> ring

lemma actual_visible_summable{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d)):
    InteriorSummable (visibleModes d):=by
  intro x X y Y
  apply ((S x X y Y).mul_left 2).of_nonneg_of_le
  · exact lcCell_nonneg _ (physical_modes_positive _) x y X Y
  · intro p
    rw [actual_visible_cell]
    exact mul_le_mul_of_nonneg_right (actual_brRPhase_le_two _) (lcCell_nonneg _ (physical_modes_positive d) x y X Y p)

theorem actual_visible_sum{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):
    lcSum (visibleModes d) x y=∑'i,brRPhase (d i)*primaryBlock (d i) x y:=by
  rw [show visibleModes d=allModes (visibleDatum∘d) by rfl,
    actual_brR_all_primary_sum (visibleDatum∘d) (actual_visible_summable d S) x y X Y]
  apply tsum_congr
  intro i
  unfold primaryBlock lcSum
  rw [←tsum_mul_left]
  apply tsum_congr
  intro p
  exact actual_visible_cell d x y (i,p)

lemma actual_visible_dDisc{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (S:InteriorSummable (allModes d))(a r:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen)(RA:r<a):
    (brRPacket d W R).dDisc 4 a r=((brRFactor a r*lcSum (visibleModes d) r a:ℝ):ℂ):=by
  rw [actual_BRRCrossed_long_dDisc d W R S a r A P RA,actual_visible_sum d S r a P A]

lemma actual_lcSum_continuous_left{ι:Type*}(q:ι→Mode)(P:Positive q)(T:PositiveTwist q)(S:InteriorSummable q)
    (a c:ℝ)(A:a∈UnitOpen)(C:c∈UnitOpen):
    ContinuousOn (fun r=>lcSum q r a) (Ioo 0 c):=by
  unfold lcSum
  refine continuousOn_tsum (u:=lcCell q c a) (f:=fun i r=>lcCell q r a i) ?_ (S c C a A) ?_
  · intro i
    unfold lcCell
    have E:ContinuousOn (fun r=>rho r^(q i).left) (Ioo 0 c):=
      radial_cont.continuousOn.rpow_const (fun r hr=>Or.inl (radial_pos hr.1 (hr.2.trans C.2)).ne')
    exact (continuousOn_const.mul E).mul continuousOn_const
  · intro i r hr
    have U:r∈UnitOpen:=⟨hr.1,hr.2.trans C.2⟩
    rw [Real.norm_of_nonneg (lcCell_nonneg _ P r a U A i)]
    by_cases Z:(q i).weight=0
    · simp [lcCell,Z]
    unfold lcCell
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (radial_pos U.1 U.2).le (radial_mono U C hr.2.le) (T i Z).1.le) (P i))
      (rpow_nonneg (radial_pos A.1 A.2).le _)

theorem actual_visible_pointwise_inverse
    {ι κ:Type*}[Countable ι][Countable κ](d:ι→PrimaryDatum)(e:κ→PrimaryDatum)
    (W:ShiftedLong d)(V:ShiftedLong e)(R:∀i,DOBlockRead (d i))(T:∀j,DOBlockRead (e j))
    (S:InteriorSummable (allModes d))(U:InteriorSummable (allModes e))
    (a b:ℝ)(A:a∈UnitOpen)(B:b∈UnitOpen)(BA:b<a)
    (H:∀n:ℕ,brRComplexInversion d W R a b ((n:ℂ)+1)=brRComplexInversion e V T a b ((n:ℂ)+1)):
    ∀r∈Ioo 0 (rho b),lcSum (visibleModes d) r a=lcSum (visibleModes e) r a:=by
  have E:=actual_BRRCrossed_collinear_endpoint_inverse d e W V R T S U a b A B BA H
  have C:rho b∈UnitOpen:=⟨radial_pos B.1 B.2,radial_lt_one B.2⟩
  have F:∀ᵐ r ∂endpointMeasure (rho b),lcSum (visibleModes d) r a=lcSum (visibleModes e) r a:=by
    filter_upwards [E,ae_restrict_mem measurableSet_Ioo] with r hr J
    have P:r∈UnitOpen:=⟨J.1,J.2.trans C.2⟩
    have RA:r<a:=(J.2.trans_le (radial_le_source B)).trans BA
    rw [actual_visible_dDisc d W R S a r A P RA,actual_visible_dDisc e V T U a r A P RA] at hr
    have F0:brRFactor a r≠0:=by
      unfold brRFactor
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (sub_pos.mpr A.2).ne' A.1.ne'))
        (pow_ne_zero _ (div_ne_zero (sub_pos.mpr P.2).ne' P.1.ne'))
    exact mul_left_cancel₀ F0 (Complex.ofReal_injective hr)
  exact Measure.eqOn_open_of_ae_eq F isOpen_Ioo
    (actual_lcSum_continuous_left _ (physical_modes_positive _) (physical_modes_twist _) (actual_visible_summable d S) a _ A C)
    (actual_lcSum_continuous_left _ (physical_modes_positive _) (physical_modes_twist _) (actual_visible_summable e U) a _ A C)

#print axioms actual_visible_pointwise_inverse
end AdS5CFT4.SUSY.CollinearVisible

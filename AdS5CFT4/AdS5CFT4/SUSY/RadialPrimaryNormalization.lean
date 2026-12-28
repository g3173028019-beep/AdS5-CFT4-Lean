import AdS5CFT4.SUSY.RadialPrimaryPhysicalMeasure

/-! Remove the known reference-power and primary block
normalization from the recovered physical primary measure.
The common nonzero standard a₀(E,ℓ) is explicit; identical
primary keys determine a SUM of physical OPE squares, never
the individual degenerate operators. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialPrimary
open Real Filter Set PositiveCrossing RadialAngular RadialSpectralInverse
open scoped Classical

def primaryOPEsq {ι:Type*}(d:ι→AngularDatum)(p:PrimaryKey):ℝ:=
  ∑'i:KeyFiber (primaryKey d) p,‖(baseData d i.1).coupling‖^2

def PrimaryNormalization {ι:Type*}(d:ι→AngularDatum)(A0:PrimaryKey→ℝ):Prop:=
  ∀i,(d i).radial.coeff 0=A0 (primaryKey d i)

def normFactor(A0:PrimaryKey→ℝ)(p:PrimaryKey):ℝ:=
  A0 p*highR^p.1*(1/2:ℝ)^p.2

lemma actual_primary_normalization {ι:Type*}(d:ι→AngularDatum)
    (A0:PrimaryKey→ℝ)(W:PrimaryNormalization d A0)(p:PrimaryKey):
    primaryMeasure d p=normFactor A0 p*primaryOPEsq d p:=by
  unfold primaryMeasure keyWeight primaryOPEsq
  rw [←tsum_mul_left]
  apply tsum_congr
  intro i
  have A:=congrArg Prod.fst i.2
  have B:=congrArg Prod.snd i.2
  change (baseData d i.1).dim+4=p.1 at A
  change (baseData d i.1).spin=p.2 at B
  unfold primaryCell radialCell weight cellEnergy normFactor
  simp only [Nat.cast_zero,add_zero]
  have Q:(baseData d i.1).radial.coeff 0=A0 p:=by
    change (d i.1).radial.coeff 0=A0 p
    rw [W i.1,i.2]
  rw [Q,A,B]
  ring

theorem normalized_primary_inverse {ι κ:Type*}(d:ι→AngularDatum)(d':κ→AngularDatum)
    (A0:PrimaryKey→ℝ)(W:PrimaryNormalization d A0)(W':PrimaryNormalization d' A0)
    (E:primaryMeasure d=primaryMeasure d')(p:PrimaryKey)(N:A0 p≠0):
    primaryOPEsq d p=primaryOPEsq d' p:=by
  have A:=congrFun E p
  rw [actual_primary_normalization d A0 W,actual_primary_normalization d' A0 W'] at A
  have K:normFactor A0 p≠0:=mul_ne_zero
    (mul_ne_zero N (rpow_pos_of_pos high_pos _).ne') (by positivity)
  exact mul_left_cancel₀ K A

#print axioms actual_primary_normalization
#print axioms normalized_primary_inverse
end AdS5CFT4.SUSY.RadialPrimary

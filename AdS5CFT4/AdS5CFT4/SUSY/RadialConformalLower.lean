import AdS5CFT4.SUSY.RadialConformalRep

/-! The actual lower-spin vector-spinor contraction of a
translation with a primary (j_e,j_w). Both spinful components
are the ordinary Clebsch highest combinations of the measured
compact twistor operators, not an assumed null descendant. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialConformal
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable (R:Rep V)

def oneLow(v:V)(e:ℝ):V:=((2*e:ℝ):ℂ) • P R 1 0 v-P R 0 0 (L R false v)
def bothLow(v:V)(e f:ℝ):V:=
 ((2*e*(2*f):ℝ):ℂ) • P R 1 1 v-
 ((2*f:ℝ):ℂ) • P R 0 1 (L R false v)-
 ((2*e:ℝ):ℂ) • P R 1 0 (L R true v)+P R 0 0 (L R false (L R true v))
def oneGap(d e f:ℝ):ℝ:=d-e+f-1
def bothGap(d e f:ℝ):ℝ:=d-e-f-2

variable {R}{v:V}{d e f:ℝ}(p:Primary R v d e f)
include p
lemma loweredEast:WeightVec R (L R false v) d (e-1) f:=by
 simpa using weight_L p.toWeightVec false
lemma loweredWest:WeightVec R (L R true v) d e (f-1):=by
 simpa using weight_L p.toWeightVec true
lemma loweredBoth:WeightVec R (L R false (L R true v)) d (e-1) (f-1):=by
 simpa using weight_L (loweredWest p) false
lemma J_east_bothL:J R false (L R false (L R true v))=((2*e:ℝ):ℂ) • L R true v:=by
 have F:=JL R false (L R true v)
 rw [J_east_otherL p,map_zero,sub_zero,(loweredWest p).east] at F
 rw [F];push_cast;module
lemma J_west_bothL:J R true (L R false (L R true v))=((2*f:ℝ):ℂ) • L R false v:=by
 have F:=JotherL R true (L R true v)
 change J R true (L R false (L R true v))=L R false (J R true (L R true v)) at F
 rw [F,J_west_L p,map_smul]

theorem K_one10:K R 1 0 (oneLow R v e)=((2*e*oneGap d e f:ℝ):ℂ) • v:=by
 unfold oneLow oneGap
 rw [map_sub,map_smul,KP_on_weight p.toWeightVec 1 0 1 0,KP_on_weight (loweredEast p) 1 0 0 0]
 norm_num [H_read p.toWeightVec,J_east_L p]
 push_cast;module
theorem K_one00:K R 0 0 (oneLow R v e)=(-(oneGap d e f):ℂ) • L R false v:=by
 unfold oneLow oneGap
 rw [map_sub,map_smul,KP_on_weight p.toWeightVec 0 0 1 0,KP_on_weight (loweredEast p) 0 0 0 0]
 norm_num [H_read (loweredEast p)]
 push_cast;module

theorem K_both11:K R 1 1 (bothLow R v e f)=((2*e*(2*f)*bothGap d e f:ℝ):ℂ) • v:=by
 unfold bothLow bothGap
 rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,
  KP_on_weight p.toWeightVec 1 1 1 1,KP_on_weight (loweredEast p) 1 1 0 1,
  KP_on_weight (loweredWest p) 1 1 1 0,KP_on_weight (loweredBoth p) 1 1 0 0]
 norm_num [H_read p.toWeightVec,J_east_L p,J_west_L p]
 push_cast;module

theorem K_both01:K R 0 1 (bothLow R v e f)=((-(2*f*bothGap d e f):ℝ):ℂ) • L R false v:=by
 unfold bothLow bothGap
 rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,
  KP_on_weight p.toWeightVec 0 1 1 1,KP_on_weight (loweredEast p) 0 1 0 1,
  KP_on_weight (loweredWest p) 0 1 1 0,KP_on_weight (loweredBoth p) 0 1 0 0]
 norm_num [H_read (loweredEast p),J_west_bothL p]
 push_cast;module

theorem K_both10:K R 1 0 (bothLow R v e f)=((-(2*e*bothGap d e f):ℝ):ℂ) • L R true v:=by
 unfold bothLow bothGap
 rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,
  KP_on_weight p.toWeightVec 1 0 1 1,KP_on_weight (loweredEast p) 1 0 0 1,
  KP_on_weight (loweredWest p) 1 0 1 0,KP_on_weight (loweredBoth p) 1 0 0 0]
 norm_num [H_read (loweredWest p),J_east_bothL p]
 push_cast;module

theorem K_both00:K R 0 0 (bothLow R v e f)=((bothGap d e f:ℝ):ℂ) • L R false (L R true v):=by
 unfold bothLow bothGap
 rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,
  KP_on_weight p.toWeightVec 0 0 1 1,KP_on_weight (loweredEast p) 0 0 0 1,
  KP_on_weight (loweredWest p) 0 0 1 0,KP_on_weight (loweredBoth p) 0 0 0 0]
 norm_num [H_read (loweredBoth p)]
 rw [←LL R v]
 push_cast;module

#print axioms K_one10
#print axioms K_one00
#print axioms K_both11
#print axioms K_both01
#print axioms K_both10
#print axioms K_both00
end AdS5CFT4.SUSY.RadialConformal

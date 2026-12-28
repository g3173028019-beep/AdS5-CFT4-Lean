import AdS5CFT4.Perturbative.MHVDoubleBoxTwoCuts
/-! A genuine nonsingular complexified four-dimensional double-cut
point. Each of the four on-shell momentum pairs adds to +I or -I.
The selected external helicity amplitude and all three uncut
propagators are nonzero, so the cut numerator theorem is not an
empty-regular-domain assertion. A real Minkowski scattering region
is not asserted for these independent complex spinors. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxSew
open MHVCut Matrix

def sampleFirst : Kin where
  u := ![![1,0],![0,1],![1,1],![1,-1],![1,2],![1,3]]
  v := ![![1,0],![0,1],![-(1/2),-(1/2)],![-(1/2),1/2],![3,-1],![-2,1]]
  leftMom := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mom,Matrix.add_apply]
  rightMom := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mom,Matrix.add_apply,Matrix.neg_apply]

def sample : TwoCut where
  first:=sampleFirst
  c:=![1,4]
  d:=![1,5]
  cr:=![5,-1]
  dr:=![-4,1]
  conserve:=by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sampleFirst,p,mom,Matrix.add_apply]

theorem sample_first_regular : Regular sampleFirst := by
  constructor <;> norm_num [sampleFirst,ag,angle]
theorem sample_right_regular : Regular (innerRight sample) := by
  constructor <;> norm_num [innerRight,sample,sampleFirst,ag,angle]

theorem sample_rails :
    dL sample=2 ∧ dM sample= -4 ∧ dR sample= -10 ∧ d2 sampleFirst= -3 := by
  constructor
  · change d1 sampleFirst=2
    rw [actual_d1]
    norm_num [sampleFirst,ag,MHVCut.sq,angle]
  constructor
  · change (mom sample.c sample.cr-p sampleFirst 4).det= -4
    unfold p
    rw [det_difference]
    norm_num [sample,sampleFirst,angle]
  constructor
  · unfold dR
    rw [actual_d2]
    norm_num [sample,second,sampleFirst,ag,MHVCut.sq,angle]
  · rw [actual_d2]
    norm_num [sampleFirst,ag,MHVCut.sq,angle]

theorem sample_tree : s sampleFirst=1 ∧ t sampleFirst= -(1/2) ∧ tree sampleFirst=1/2 := by
  constructor
  · rw [actual_s];norm_num [sampleFirst,ag,MHVCut.sq,angle]
  constructor
  · rw [actual_t];norm_num [sampleFirst,ag,MHVCut.sq,angle]
  · norm_num [tree,sampleFirst,ag,PTden,angle]

theorem actual_nonzero_double_cut : literalCut sample= -(1/320) := by
  obtain ⟨L,M,R,X⟩:=sample_rails
  obtain ⟨S,T,E⟩:=sample_tree
  have H:=actual_triple_cut_numerator sample sample_first_regular sample_right_regular
    (by rw [L];norm_num) (by rw [R];norm_num) (by rw [M];norm_num)
    (by change d2 sampleFirst≠0;rw [X];norm_num)
  change literalCut sample*dL sample*dM sample*dR sample=
    s sampleFirst^2*t sampleFirst*tree sampleFirst at H
  rw [L,M,R,S,T,E] at H
  linear_combination H/80

end AdS5CFT4.Perturbative.DoubleBoxSew
#print axioms AdS5CFT4.Perturbative.DoubleBoxSew.actual_nonzero_double_cut

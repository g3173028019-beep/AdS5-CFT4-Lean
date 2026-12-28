import AdS5CFT4.Perturbative.MHVDoubleBoxTripleDet
import AdS5CFT4.Perturbative.MHVDoubleBoxCutRatio
/-! Iterated s-channel cut through both massless pairs of the actual
planar double box, with four internal N=4 superstates summed by the
degree-24 coefficient. The shared central propagator and the actual
subchannel invariants are derived from momentum conservation.
No physical one-loop integrand completion used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxSew
open MHVCut Matrix

structure TwoCut where
  first : Kin
  c : W
  d : W
  cr : W
  dr : W
  conserve : p first 4+p first 5=mom c cr+mom d dr

def second (K : TwoCut) : Kin where
  u := ![K.first.u 0,K.first.u 1,K.first.u 2,K.first.u 3,K.c,K.d]
  v := ![K.first.v 0,K.first.v 1,K.first.v 2,K.first.v 3,K.cr,K.dr]
  leftMom := K.first.leftMom.trans K.conserve
  rightMom := K.first.rightMom.trans (congrArg Neg.neg K.conserve)

def innerRight (K : TwoCut) : Kin where
  u := ![K.first.u 4,K.first.u 5,K.first.u 2,K.first.u 3,K.c,K.d]
  v := ![K.first.v 4,K.first.v 5,K.first.v 2,K.first.v 3,K.cr,K.dr]
  leftMom := K.conserve
  rightMom := (second K).rightMom

theorem mom_neg (x y : W) : mom (-x) y= -mom x y := by
  ext i j
  simp [mom,Pi.neg_apply]

def innerLeft (K : TwoCut) : Kin where
  u := ![K.first.u 0,K.first.u 1,-K.d,-K.c,K.first.u 4,K.first.u 5]
  v := ![K.first.v 0,K.first.v 1,K.dr,K.cr,K.first.v 4,K.first.v 5]
  leftMom := K.first.leftMom
  rightMom := by
    change mom (-K.d) K.dr+mom (-K.c) K.cr= -(p K.first 4+p K.first 5)
    rw [mom_neg,mom_neg,K.conserve]
    abel

def dL (K : TwoCut) := d1 K.first
def dR (K : TwoCut) := d2 (second K)
def dM (K : TwoCut) := (mom K.c K.cr-p K.first 4).det
theorem right_s (K : TwoCut) : s (innerRight K)=s K.first := by
  unfold s
  exact congrArg Matrix.det K.first.leftMom.symm
theorem right_t (K : TwoCut) : t (innerRight K)=d2 K.first := by
  unfold t d2
  change (p K.first 5+p K.first 2).det=(p K.first 3+p K.first 4).det
  have H:p K.first 5+p K.first 2= -(p K.first 3+p K.first 4) := by
    have E: p K.first 2+p K.first 3= -(p K.first 4+p K.first 5):=K.first.rightMom
    calc
      _=(p K.first 2+p K.first 3)+(p K.first 4+p K.first 5)-
        (p K.first 3+p K.first 4):=by abel
      _=_:=by rw [E];abel
  rw [H,Matrix.det_neg]
  norm_num
theorem right_d1 (K : TwoCut) : d1 (innerRight K)=dM K := rfl
theorem right_d2 (K : TwoCut) : d2 (innerRight K)=dR K := rfl

theorem left_s (K : TwoCut) : s (innerLeft K)=s K.first := rfl
theorem left_t (K : TwoCut) : t (innerLeft K)=d1 (second K) := by
  unfold t d1
  change (p K.first 1+mom (-K.d) K.dr).det=(mom K.c K.cr-p K.first 0).det
  rw [mom_neg]
  congr 1
  have H : p K.first 0+p K.first 1=mom K.c K.cr+mom K.d K.dr := (second K).leftMom
  calc
    _=(p K.first 0+p K.first 1)-mom K.d K.dr-p K.first 0 := by abel
    _=_:=by rw [H];abel
theorem left_d1 (K : TwoCut) : d1 (innerLeft K)=dL K := rfl
theorem left_d2 (K : TwoCut) : d2 (innerLeft K)=dM K := by
  unfold d2 dM
  change (mom (-K.c) K.cr+p K.first 4).det=(mom K.c K.cr-p K.first 4).det
  rw [mom_neg,show -mom K.c K.cr+p K.first 4= -(mom K.c K.cr-p K.first 4) by abel,
    Matrix.det_neg]
  norm_num

def literalCut (K : TwoCut) : ℂ :=
  coefficient (K.first.u 0) (K.first.u 1) (K.first.u 2) (K.first.u 3)
    (K.first.u 4) (K.first.u 5) K.c K.d /
    (ptL K.first*ptL (innerRight K)*ptR (innerRight K))

theorem actual_right_sew (K : TwoCut) (R : Regular K.first) (S : Regular (innerRight K)) :
    literalCut K=cut K.first*loopCutRatio (innerRight K) := by
  unfold literalCut cut loopCutRatio ptL ptR ptE
  rw [actual_three_tree_state_sum,MHVCut.actual_state_sum]
  have H:
    PTden (K.first.u 4) (K.first.u 5) (K.first.u 2) (K.first.u 3)≠0:=ptR_ne K.first R
  change (angle (K.first.u 4) (K.first.u 5))^4*(angle K.c K.d)^4*
    (angle (K.first.u 0) (K.first.u 2))^4 /
      (ptL K.first*ptL (innerRight K)*ptR (innerRight K))=
    ((angle (K.first.u 4) (K.first.u 5))^4*
      (angle (K.first.u 0) (K.first.u 2))^4/(ptL K.first*ptR K.first))*
      ((angle K.c K.d)^4*ptR K.first/(ptL (innerRight K)*ptR (innerRight K)))
  field_simp [ptL_ne K.first R,ptR_ne K.first R,ptL_ne (innerRight K) S,ptR_ne (innerRight K) S]

theorem actual_triple_cut_numerator (K : TwoCut) (R : Regular K.first)
    (S : Regular (innerRight K))
    (hL : dL K≠0) (hR : dR K≠0) (hM : dM K≠0)
    (h2 : d2 K.first≠0) :
    literalCut K*dL K*dM K*dR K= s K.first^2*t K.first*tree K.first := by
  have H:=actual_ratio (innerRight K) S (by rw [right_d1];exact hM)
    (by rw [right_d2];exact hR)
  rw [right_s,right_t,right_d1,right_d2] at H
  rw [actual_right_sew K R S,actual_scalar_box_cut K.first R hL h2,H]
  change (-(s K.first*t K.first)*tree K.first/(dL K*d2 K.first)*
    (-s K.first*d2 K.first/(dM K*dR K)))*dL K*dM K*dR K=
      s K.first^2*t K.first*tree K.first
  field_simp [hL,hR,hM,h2]
  <;>ring

end AdS5CFT4.Perturbative.DoubleBoxSew
#print axioms AdS5CFT4.Perturbative.DoubleBoxSew.actual_right_sew
#print axioms AdS5CFT4.Perturbative.DoubleBoxSew.actual_triple_cut_numerator

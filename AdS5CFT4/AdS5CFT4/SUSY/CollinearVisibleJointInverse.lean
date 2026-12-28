import AdS5CFT4.SUSY.CollinearVisibleSampleChart
import AdS5CFT4.SUSY.CompactJointAtomicMoments
/-! Actual dDisc-visible radial spectral tomography from the verified
two-index wedge. The literal samples are moments of q=exp(-left) and
s=exp(-left-right), with positive reference weights. Only zero-weight
cells are harmlessly clipped to compact coordinates. This inversion
resolves aggregate pairs of left/right radial exponents, including all
descendants, with no local finiteness or twist-gap separation needed. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter PositiveLightcone PositiveCrossing
open scoped Topology Classical

def modeRefWeight(q:Mode):ℝ:=q.weight*leftRef^q.left*rightRef^q.right
def modeQ(q:Mode):ℝ:=exp (-max 0 q.left)
def modeS(q:Mode):ℝ:=exp (-max 0 (q.left+q.right))

lemma actual_modeQ_compact(q:Mode):modeQ q∈Icc (0:ℝ) 1:=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))⟩
lemma actual_modeS_compact(q:Mode):modeS q∈Icc (0:ℝ) 1:=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))⟩

lemma actual_modeRefWeight_summable{ι:Type*}(q:ι→Mode)(S:InteriorSummable q):Summable (fun i=>modeRefWeight (q i)):=by
  have E:=S (sampleX 0 0) (actual_sampleX_unit 0 0) (sampleA 0) (actual_sampleA_unit 0)
  apply E.congr
  intro i
  unfold lcCell modeRefWeight
  rw [actual_sampleX_rho,actual_sampleA_rho]
  simp [sampleLeft,sampleRight]

lemma actual_modeRefWeight_nonneg(q:Mode)(P:0≤q.weight):0≤modeRefWeight q:=by
  unfold modeRefWeight leftRef rightRef
  positivity

theorem actual_joint_sample_cell{ι:Type*}(q:ι→Mode)(T:PositiveTwist q)(n m:ℕ)(i:ι):
    lcCell q (sampleX n m) (sampleA m) i=modeRefWeight (q i)*(modeQ (q i))^n*(modeS (q i))^m:=by
  by_cases Z:(q i).weight=0
  · simp [lcCell,modeRefWeight,Z]
  obtain ⟨L,R⟩:=T i Z
  unfold lcCell modeRefWeight modeQ modeS
  rw [actual_sampleX_rho,actual_sampleA_rho,max_eq_right L.le,max_eq_right (add_pos L R).le]
  unfold sampleLeft sampleRight
  have A:0≤leftRef:=by norm_num [leftRef]
  have B:0≤rightRef:=by norm_num [rightRef]
  rw [mul_rpow A (exp_pos _).le,mul_rpow B (exp_pos _).le,
    ←Real.exp_mul,←Real.exp_mul,←Real.exp_natCast_mul,←Real.exp_natCast_mul]
  have F:Real.exp ((-(n:ℝ)-(m:ℝ))*(q i).left)*Real.exp (-(m:ℝ)*(q i).right)=
      Real.exp ((n:ℝ)*(-(q i).left))*Real.exp ((m:ℝ)*(-( (q i).left+(q i).right))) :=by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  calc
    _=(q i).weight*leftRef^(q i).left*rightRef^(q i).right*
      (Real.exp ((-(n:ℝ)-(m:ℝ))*(q i).left)*Real.exp (-(m:ℝ)*(q i).right)):=by ring
    _=_:=by rw [F];ring

def actualModeGroup{ι:Type*}(q:ι→Mode)(l r:ℝ):ℝ:=
  ∑'i,if (q i).left=l ∧ (q i).right=r then modeRefWeight (q i) else 0

lemma actual_mode_group_read{ι:Type*}(q:ι→Mode)(T:PositiveTwist q)(l r:ℝ)(L:0<l)(R:0<r):
    jointAtomGroup (modeQ∘q) (modeS∘q) (modeRefWeight∘q) (exp (-l)) (exp (-(l+r)))=
      actualModeGroup q l r:=by
  unfold jointAtomGroup actualModeGroup
  apply tsum_congr
  intro i
  by_cases Z:(q i).weight=0
  · simp [modeRefWeight,Z]
  obtain ⟨A,B⟩:=T i Z
  have E:(modeQ (q i)=exp (-l) ∧ modeS (q i)=exp (-(l+r)))↔((q i).left=l ∧ (q i).right=r):=by
    unfold modeQ modeS
    rw [max_eq_right A.le,max_eq_right (add_pos A B).le]
    constructor
    · rintro ⟨F,G⟩
      have J:=Real.exp_injective F
      have K:=Real.exp_injective G
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨F,G⟩
      simp [F,G]
  simp only [Function.comp_apply,E]

theorem actual_joint_radial_mode_inverse{ι κ:Type*}[Countable ι][Countable κ](q:ι→Mode)(p:κ→Mode)
    (Q:Positive q)(P:Positive p)(T:PositiveTwist q)(V:PositiveTwist p)
    (S:InteriorSummable q)(U:InteriorSummable p)
    (E:∀n m:ℕ,lcSum q (sampleX n m) (sampleA m)=lcSum p (sampleX n m) (sampleA m)):
    ∀l r:ℝ,0<l→0<r→actualModeGroup q l r=actualModeGroup p l r:=by
  have H(n m:ℕ):(∑'i,modeRefWeight (q i)*(modeQ (q i))^n*(modeS (q i))^m)=
      ∑'j,modeRefWeight (p j)*(modeQ (p j))^n*(modeS (p j))^m:=by
    simp_rw [←actual_joint_sample_cell q T n m,←actual_joint_sample_cell p V n m]
    exact E n m
  have J:∀x y,jointAtomGroup (modeQ∘q) (modeS∘q) (modeRefWeight∘q) x y=
      jointAtomGroup (modeQ∘p) (modeS∘p) (modeRefWeight∘p) x y:=
    actual_joint_compact_inverse
      (q:=modeQ∘q) (s:=modeS∘q) (w:=modeRefWeight∘q)
      (q':=modeQ∘p) (s':=modeS∘p) (w':=modeRefWeight∘p)
      (Q:=fun i=>actual_modeQ_compact (q i)) (Q':=fun j=>actual_modeQ_compact (p j))
      (R:=fun i=>actual_modeS_compact (q i)) (R':=fun j=>actual_modeS_compact (p j))
      (W:=fun i=>actual_modeRefWeight_nonneg (q i) (Q i)) (W':=fun j=>actual_modeRefWeight_nonneg (p j) (P j))
      (S:=actual_modeRefWeight_summable q S) (S':=actual_modeRefWeight_summable p U) H
  intro l r L R
  simpa only [actual_mode_group_read q T l r L R,actual_mode_group_read p V l r L R] using J (exp (-l)) (exp (-(l+r)))

#print axioms actual_joint_sample_cell
#print axioms actual_joint_radial_mode_inverse
end AdS5CFT4.SUSY.CollinearVisible

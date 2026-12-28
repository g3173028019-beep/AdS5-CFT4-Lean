import AdS5CFT4.Moduli.FullD3NullCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! Critical impact radius for incident massless particles with
zero brane longitudinal momentum. The geometrical-optics candidate
cross section is the measured five-dimensional impact ball, not a
surface area of S5 or an exact high-frequency wave theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Null
open Real Set MeasureTheory Metric

theorem strict_maximum {B C r:ℝ}(Bp:0≤B)(Cp:0<C)(rp:0<r)(H:r≠critR B C):
    potential B C r<potential B C (critR B C):=by
  have Rc:0<critR B C:=(critical_admissible Bp Cp).1.1
  rcases lt_or_gt_of_ne H with h|h
  · have M:StrictMonoOn (potential B C) (Icc r (critR B C)):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro x X;exact (potential_deriv Cp (rp.trans_le X.1) B).continuousAt.continuousWithinAt
      · intro x X
        rw [interior_Icc] at X
        have xp:=rp.trans X.1
        rw [(potential_deriv Cp xp B).deriv]
        exact (derivative_sign Bp Cp xp).1.mpr X.2
    exact M (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  · have M:StrictAntiOn (potential B C) (Icc (critR B C) r):=by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · intro x X;exact (potential_deriv Cp (Rc.trans_le X.1) B).continuousAt.continuousWithinAt
      · intro x X
        rw [interior_Icc] at X
        have xp:=Rc.trans X.1
        rw [(potential_deriv Cp xp B).deriv]
        exact (derivative_sign Bp Cp xp).2.2.mpr X.1
    exact M (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

def vMax(B C:ℝ):ℝ:=potential B C (critR B C)
def bCrit(B C:ℝ):ℝ:=1/sqrt (vMax B C)
def allowed(B C b r:ℝ):ℝ:=1-b^2*potential B C r

theorem max_pos {B C:ℝ}(Bp:0≤B)(Cp:0<C):0<vMax B C:=positive_potential Cp (critical_admissible Bp Cp).1
theorem bCrit_pos {B C:ℝ}(Bp:0≤B)(Cp:0<C):0<bCrit B C:=one_div_pos.mpr (sqrt_pos.mpr (max_pos Bp Cp))
theorem bCrit_sq {B C:ℝ}(Bp:0≤B)(Cp:0<C):(bCrit B C)^2=1/vMax B C:=by
  unfold bCrit;rw [div_pow,one_pow,sq_sqrt (max_pos Bp Cp).le]

theorem max_le {B C r:ℝ}(Bp:0≤B)(Cp:0<C)(rp:0<r):potential B C r≤vMax B C:=by
  unfold vMax
  by_cases H:r=critR B C
  · rw [H]
  · exact (strict_maximum Bp Cp rp H).le

theorem barrier_iff {B C b:ℝ}(Bp:0≤B)(Cp:0<C)(bp:0≤b):
    (∀r,admissible B r→0<allowed B C b r)↔b<bCrit B C:=by
  have P:=max_pos Bp Cp
  have S:=bCrit_pos Bp Cp
  constructor
  · intro A
    have H:=A (critR B C) (critical_admissible Bp Cp).1
    unfold allowed at H
    change 0<1-b^2*vMax B C at H
    apply (sq_lt_sq₀ bp S.le).1
    rw [bCrit_sq Bp Cp,lt_div_iff₀ P]
    linarith
  · intro H r R
    have J: b^2*vMax B C<1:=by
      have Q: b^2<(bCrit B C)^2:=(sq_lt_sq₀ bp S.le).2 H
      rw [bCrit_sq Bp Cp,lt_div_iff₀ P] at Q
      exact Q
    unfold allowed
    have M:=mul_le_mul_of_nonneg_left (max_le Bp Cp R.1) (sq_nonneg b)
    linarith

theorem supercritical_forbidden {B C b:ℝ}(Bp:0≤B)(Cp:0<C)(H:bCrit B C<b):
    allowed B C b (critR B C)<0:=by
  have S:=bCrit_pos Bp Cp
  have J: (bCrit B C)^2<b^2:=(sq_lt_sq₀ S.le (S.trans H).le).2 H
  rw [bCrit_sq Bp Cp,div_lt_iff₀ (max_pos Bp Cp)] at J
  exact sub_neg.mpr J

theorem subcritical_uniform {B C b:ℝ}(Bp:0≤B)(Cp:0<C)(bp:0≤b)(H:b<bCrit B C):
    ∃δ>0,∀r,admissible B r→δ≤allowed B C b r:=by
  have Z:0<allowed B C b (critR B C):=(barrier_iff Bp Cp bp).2 H _ (critical_admissible Bp Cp).1
  refine ⟨_,Z,?_⟩
  intro r R
  unfold allowed
  have M:=mul_le_mul_of_nonneg_left (max_le Bp Cp R.1) (sq_nonneg b)
  change b^2*potential B C r≤b^2*potential B C (critR B C) at M
  exact sub_le_sub_left M 1

theorem critical_unique_zero {B C r:ℝ}(Bp:0≤B)(Cp:0<C)(rp:0<r):
    allowed B C (bCrit B C) r=0↔r=critR B C:=by
  have M:=max_pos Bp Cp
  unfold allowed
  rw [bCrit_sq Bp Cp]
  constructor
  · intro H
    by_contra! N
    have E:=strict_maximum Bp Cp rp N
    change potential B C r<vMax B C at E
    have J:0<1/vMax B C:=one_div_pos.mpr M
    have Q:=mul_lt_mul_of_pos_left E J
    rw [one_div_mul_cancel M.ne'] at Q
    linarith
  · rintro rfl
    change 1-1/vMax B C*vMax B C=0
    rw [one_div_mul_cancel M.ne'];ring

abbrev ImpactSpace:=EuclideanSpace ℝ (Fin 5)
def geometricSet(B C:ℝ):Set ImpactSpace:=
  {x|∀r,admissible B r→0<allowed B C ‖x‖ r}

theorem true_impact_ball {B C:ℝ}(Bp:0≤B)(Cp:0<C):
    geometricSet B C=Metric.ball 0 (bCrit B C):=by
  ext x
  rw [Metric.mem_ball,dist_zero_right]
  exact barrier_iff Bp Cp (norm_nonneg x)

def geometricCross(B C:ℝ):ℝ:=(volume (geometricSet B C)).toReal

theorem geometric_cross_exact {B C:ℝ}(Bp:0≤B)(Cp:0<C):
    geometricCross B C=(8*π^2/15)*(bCrit B C)^5:=by
  rw [geometricCross,true_impact_ball Bp Cp,
    InnerProductSpace.volume_ball_of_dim_odd (k:=2) (show Module.finrank ℝ ImpactSpace=2*2+1 by simp) _ _]
  norm_num [ImpactSpace,Nat.doubleFactorial,ENNReal.toReal_ofReal (by positivity [bCrit_pos Bp Cp])]
  rw [ENNReal.toReal_ofReal (bCrit_pos Bp Cp).le,ENNReal.toReal_ofReal (show 0≤π^2*8/15 by positivity)] <;> ring

theorem extremal_critical_radius {L:ℝ}(Lp:0<L):critR 0 (L^4)=L:=by
  have L4:0≤L^4:=by positivity
  unfold critR critS disc
  simp only [mul_zero,zero_mul,add_zero,sq_sqrt L4,sub_zero]
  rw [sqrt_sq L4,show (L^4+L^4)/2=L^4 by ring,
    show L^4=(L^2)^2 by ring,sqrt_sq (sq_nonneg _),sqrt_sq Lp.le]

theorem extremal_impact {L:ℝ}(Lp:0<L):bCrit 0 (L^4)=sqrt 2*L:=by
  have C:0<L^4:=by positivity
  unfold bCrit vMax
  rw [extremal_critical_radius Lp,potential_exact C Lp]
  have V:vX 0 (L^4) (L^2)=1/(2*L^2):=by unfold vX;field_simp [Lp.ne'];ring
  rw [V]
  have S:0<sqrt (1/(2*L^2)):=sqrt_pos.mpr (by positivity)
  apply (sq_eq_sq₀ (one_div_pos.mpr S).le (by positivity)).1
  rw [div_pow,one_pow,sq_sqrt (by positivity :0≤1/(2*L^2)),mul_pow,sq_sqrt (by norm_num:0≤(2:ℝ))]
  field_simp [Lp.ne'] <;>ring

theorem extremal_cross {L:ℝ}(Lp:0<L):
    geometricCross 0 (L^4)=32*sqrt 2*π^2*L^5/15:=by
  rw [geometric_cross_exact (by norm_num) (by positivity:0<L^4),extremal_impact Lp,mul_pow,
    show (sqrt (2:ℝ))^5=((sqrt (2:ℝ))^2)^2*sqrt 2 by ring,
    sq_sqrt (by norm_num:0≤(2:ℝ))]
  ring

#print axioms strict_maximum
#print axioms barrier_iff
#print axioms subcritical_uniform
#print axioms true_impact_ball
#print axioms geometric_cross_exact
#print axioms extremal_cross
end AdS5CFT4.Moduli.FullBlackD3.Null

import AdS5CFT4.Perturbative.DefectEasyGreenBoundary

/-! Original radial inverse of −∂z²+p²+2/z², not merely
a solution of the homogeneous ODE. Glue the selected
regular and decaying solutions with the actual scaled
Wronskian −2p. The kernel is symmetric, continuous at
the source, and has the physical derivative jump −1. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectEasy
open Real Filter Set
open scoped Topology

def pot(p z:ℝ):ℝ:=p^2+c 3/z^2
def leftG(p a z:ℝ):ℝ:=regular (p*z)*decaying (p*a)/(2*p)
def rightG(p a z:ℝ):ℝ:=regular (p*a)*decaying (p*z)/(2*p)
def leftD(p a z:ℝ):ℝ:=p*regularD (p*z)*decaying (p*a)/(2*p)
def rightD(p a z:ℝ):ℝ:=regular (p*a)*p*decayingD (p*z)/(2*p)
def easyGreen(p a z:ℝ):ℝ:=if z≤a then leftG p a z else rightG p a z

theorem physical_left_jet(p a z:ℝ)(P:0 < p)(Z:0 < z):
    HasDerivAt (leftG p a) (leftD p a z) z:=by
  have M:HasDerivAt (fun t:ℝ=>p*t) p z:=by simpa using (hasDerivAt_id z).const_mul p
  convert (((regular_jet (p*z) (mul_pos P Z)).comp z M).mul_const (decaying (p*a))).div_const (2*p) using 1
  · rfl
  · unfold leftD;ring

theorem physical_right_jet(p a z:ℝ)(P:0 < p)(Z:0 < z):
    HasDerivAt (rightG p a) (rightD p a z) z:=by
  have M:HasDerivAt (fun t:ℝ=>p*t) p z:=by simpa using (hasDerivAt_id z).const_mul p
  convert (((decaying_jet (p*z) (mul_pos P Z)).comp z M).const_mul (regular (p*a))).div_const (2*p) using 1
  · rfl
  · unfold rightD;ring

theorem physical_left_second(p a z:ℝ)(P:0 < p)(Z:0 < z):
    HasDerivAt (leftD p a) (pot p z*leftG p a z) z:=by
  have M:HasDerivAt (fun t:ℝ=>p*t) p z:=by simpa using (hasDerivAt_id z).const_mul p
  convert ((((regular_second (p*z) (mul_pos P Z)).comp z M).const_mul p).mul_const (decaying (p*a))).div_const (2*p) using 1
  · rfl
  · unfold pot leftG
    rw [true_k3_mass]
    field_simp [P.ne',Z.ne']
    <;>ring

theorem physical_right_second(p a z:ℝ)(P:0 < p)(Z:0 < z):
    HasDerivAt (rightD p a) (pot p z*rightG p a z) z:=by
  have M:HasDerivAt (fun t:ℝ=>p*t) p z:=by simpa using (hasDerivAt_id z).const_mul p
  convert (((decaying_second (p*z) (mul_pos P Z)).comp z M).const_mul (regular (p*a)*p)).div_const (2*p) using 1
  · rfl
  · unfold pot rightG
    rw [true_k3_mass]
    field_simp [P.ne',Z.ne']
    <;>ring

theorem diagonal_glue(p a:ℝ):leftG p a a=rightG p a a:=rfl

theorem left_read(p a z:ℝ)(Z:z≤a):easyGreen p a z=leftG p a z:=if_pos Z
theorem right_read(p a z:ℝ)(Z:a≤z):easyGreen p a z=rightG p a z:=by
  rcases eq_or_lt_of_le Z with h|h
  · subst z;simp [easyGreen,diagonal_glue]
  · exact if_neg h.not_ge

theorem actual_green_symmetric(p a z:ℝ):easyGreen p a z=easyGreen p z a:=by
  rcases le_total z a with h|h
  · rw [left_read p a z h,right_read p z a h];rfl
  · rw [right_read p a z h,left_read p z a h];rfl

theorem actual_delta_jump(p a:ℝ)(P:0 < p)(A:0 < a):
    rightD p a a-leftD p a a= -1:=by
  have W:=unit_wronskian (p*a) (mul_pos P A)
  unfold rightD leftD
  field_simp [P.ne']
  linear_combination W

theorem actual_one_sided_jets(p a:ℝ)(P:0 < p)(A:0 < a):
    HasDerivWithinAt (easyGreen p a) (leftD p a a) (Iic a) a ∧
    HasDerivWithinAt (easyGreen p a) (rightD p a a) (Ici a) a:=by
  constructor
  · exact (physical_left_jet p a a P A).hasDerivWithinAt.congr
      (fun z Z=>left_read p a z Z) (left_read p a a le_rfl)
  · exact (physical_right_jet p a a P A).hasDerivWithinAt.congr
      (fun z Z=>right_read p a z Z) (right_read p a a le_rfl)

theorem left_boundary(p a:ℝ)(P:0 < p)(A:0 < a):
    Tendsto (easyGreen p a) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have M:Tendsto (fun z:ℝ=>p*z) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (((continuous_id.const_mul p).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with z Z
      exact mul_pos P Z
  have L:=((regular_zero.comp M).mul_const (decaying (p*a))).div_const (2*p)
  simp only [zero_mul,zero_div] at L
  apply L.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds A)] with z Z
  exact (left_read p a z Z).symm

theorem right_boundary(p a:ℝ)(P:0 < p):
    Tendsto (easyGreen p a) atTop (𝓝 0):=by
  have M:Tendsto (fun z:ℝ=>p*z) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos P).mpr tendsto_id
  have L:=((decay_at_infinity.comp M).const_mul (regular (p*a))).div_const (2*p)
  simp only [mul_zero,zero_div] at L
  apply L.congr'
  filter_upwards [eventually_ge_atTop a] with z Z
  exact (right_read p a z Z).symm

#print axioms physical_left_second
#print axioms physical_right_second
#print axioms actual_delta_jump
#print axioms left_boundary
#print axioms right_boundary
end AdS5CFT4.Perturbative.DefectEasy

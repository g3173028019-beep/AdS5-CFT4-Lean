import AdS5CFT4.Localization.MassKernel
/-! # Barnes mass modes at genuine magnetic half shifts
A real logarithm of the Weierstrass factor at z=d+iy. The unshifted,
and both crossing-root half shifts, all stay inside the zero-free
right-half-plane of the factors. The mass-dependent quadratic
normalization is kept rather than using a formal digamma fit. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.HalfShiftBarnes
open MassKernel
def mode (j : ℕ) (d y : ℝ) :=
  1/p j-p j*((p j+d)^2-y^2)/((p j+d)^2+y^2)^2

def logMode (j : ℕ) (d y : ℝ) :=
  p j/2*log (((p j+d)^2+y^2)/(p j)^2)-d+(d^2-y^2)/(2*p j)

def slopeMode (j : ℕ) (d y : ℝ) :=
  p j*y/((p j+d)^2+y^2)-y/p j

theorem p_one (j : ℕ) : 1≤p j := by unfold p; exact le_add_of_nonneg_left (Nat.cast_nonneg j)
theorem shifted_pos (j : ℕ) {d : ℝ} (hd : |d|≤1/2) : 0<p j+d := by
  have P:=p_one j
  linarith [(abs_le.mp hd).1]
theorem log_first (j : ℕ) {d : ℝ} (hd : |d|≤1/2) (y : ℝ) :
    HasDerivAt (logMode j d) (slopeMode j d y) y := by
  have T:=shifted_pos j hd
  have H:=p_pos j
  have D : 0<(p j+d)^2+y^2 := by positivity
  have Y:=hasDerivAt_id' y
  have F:=((((Y.pow 2).const_add ((p j+d)^2)).div_const ((p j)^2)).log (by
    change (((p j+d)^2+y^2)/(p j)^2)≠0;positivity)).const_mul (p j/2)
  have G:HasDerivAt (fun z:ℝ ↦ (d^2-z^2)/(2*p j)) (-(2*y)/(2*p j)) y := by
    convert ((Y.pow 2).const_sub (d^2)).div_const (2*p j) using 1 <;> ring
  have D' := (F.sub_const d).add G
  apply D'.congr_deriv
  unfold slopeMode
  dsimp
  field_simp
  <;> ring

theorem log_second (j : ℕ) {d : ℝ} (hd : |d|≤1/2) (y : ℝ) :
    HasDerivAt (slopeMode j d) (-mode j d y) y := by
  have T:=shifted_pos j hd
  have H:=p_pos j
  have D : 0<(p j+d)^2+y^2 := by positivity
  have Y:=hasDerivAt_id' y
  have F:=((Y.const_mul (p j)).div ((Y.pow 2).const_add ((p j+d)^2))
    (by change (p j+d)^2+y^2≠0;positivity)).sub (Y.div_const (p j))
  apply F.congr_deriv
  unfold mode
  dsimp
  field_simp
  <;> ring

theorem split (j : ℕ) {d : ℝ} (hd : |d|≤1/2) (y : ℝ) :
    mode j d y= d*(2*p j+d)/(p j*(p j+d)^2)+
      p j*y^2*(3*(p j+d)^2+y^2)/((p j+d)^2*((p j+d)^2+y^2)^2) := by
  have T:=shifted_pos j hd
  have H:=p_pos j
  have D : 0<(p j+d)^2+y^2 := by positivity
  unfold mode; field_simp;ring

theorem mode_bound (j : ℕ) {d : ℝ} (hd : |d|≤1/2) (y : ℝ) :
    |mode j d y|≤(5+48*y^2)/(p j)^2 := by
  have P:=p_one j
  have H:=p_pos j
  have T:=shifted_pos j hd
  have t : p j/2≤p j+d := by linarith [(abs_le.mp hd).1]
  have Y:=sq_nonneg y
  have t2 : (p j)^2/4≤(p j+d)^2 := by nlinarith [sq_nonneg (p j+d-p j/2)]
  have t4 : (p j)^4/16≤(p j+d)^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr t2) (show 0≤(p j+d)^2+(p j)^2/4 by positivity)]
  have B : |d*(2*p j+d)/(p j*(p j+d)^2)|≤5/(p j)^2 := by
    rw [abs_div,abs_mul,abs_of_pos (show 0<p j*(p j+d)^2 by positivity),
      abs_of_pos (show 0<2*p j+d by linarith)]
    have q : |d| *(2*p j+d)≤5*p j/4 := by
      calc
        _ ≤ (1/2)*(2*p j+d) := mul_le_mul_of_nonneg_right hd (by linarith)
        _ ≤ _ := by linarith [(abs_le.mp hd).2]
    calc
      _ ≤ (5*p j/4)/(p j*(p j+d)^2) := div_le_div_of_nonneg_right q (by positivity)
      _ = 5/(4*(p j+d)^2) := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [t2])
  have C : p j*y^2*(3*(p j+d)^2+y^2)/((p j+d)^2*((p j+d)^2+y^2)^2)
      ≤ 3*p j*y^2/(p j+d)^4 := by
    have D : 0<(p j+d)^2+y^2 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [show 0≤p j*(p j+d)^4*y^4 by positivity,
      show 0≤p j*(p j+d)^2*y^6 by positivity]
  have C' : 3*p j*y^2/(p j+d)^4≤48*y^2/(p j)^3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg Y (sub_nonneg.mpr t4)]
  have C'' : 48*y^2/(p j)^3≤48*y^2/(p j)^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr P) (sq_nonneg (p j))]
  rw [split j hd]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity : 0≤p j*y^2*(3*(p j+d)^2+y^2)/((p j+d)^2*((p j+d)^2+y^2)^2))]
  calc
    _ ≤ 5/(p j)^2+48*y^2/(p j)^2 := add_le_add B (C.trans (C'.trans C''))
    _ = _ := by ring

def kernel (d y : ℝ) := ∑' j,mode j d y
theorem summable_mode {d : ℝ} (hd : |d|≤1/2) (y : ℝ) :
    Summable (fun j ↦mode j d y) := by
  apply Summable.of_norm_bounded ((sum_moment (by decide : 1<2)).mul_left (5+48*y^2))
  intro j; rw [Real.norm_eq_abs]
  exact (mode_bound j hd y).trans_eq (by ring)

theorem kernel_bound {d : ℝ} (hd : |d|≤1/2) (y : ℝ) :
    |kernel d y|≤(5+48*y^2)*moment 2 := by
  unfold kernel moment
  have S:Summable (fun j ↦‖mode j d y‖) := (summable_mode hd y).norm
  rw [←tsum_mul_left, ←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm S).trans
  exact S.tsum_le_tsum (fun j ↦by rw [Real.norm_eq_abs];exact (mode_bound j hd y).trans_eq (by ring))
    ((sum_moment (by decide : 1<2)).mul_left _)

#print axioms log_second
#print axioms summable_mode
#print axioms kernel_bound
end AdS5CFT4.Localization.HalfShiftBarnes

import AdS5CFT4.Moduli.D3NullGreatCircle

/-! The static Maldacena loop with genuinely different S5 endpoints.
Physical input: classical F1 Nambu--Goto in the independently checked
D3 throat, and the Wilson scalar-coupling polarizations named by the
endpoint positions of the string. The angular great-circle truncation
is the actual round S5 great circle, not a new compact scalar model.
The three reduced velocities derive from the full product metric.
-/
noncomputable section
namespace AdS5CFT4.Moduli.InternalWilson
open Real Matrix AdS5CFT4.Moduli.Causal
open scoped BigOperators

def angleTangent (B : OrthoPair) (θ dθ : ℝ) : D3Transverse :=
  dθ • circleV B 1 θ

theorem actual_angle_jet (B : OrthoPair) {θ : ℝ → ℝ} {t dθ : ℝ}
    (h : HasDerivAt θ dθ t) :
    HasDerivAt (fun s ↦ (greatCircle B 1 (θ s)).val) (angleTangent B (θ t) dθ) t := by
  simpa [angleTangent] using! (greatCircle_jet B 1 (θ t)).scomp t h

theorem angle_norm (B : OrthoPair) (θ dθ : ℝ) :
    ‖angleTangent B θ dθ‖^2 = dθ^2 := by
  rw [angleTangent,norm_smul,Real.norm_eq_abs,circle_speed B (by norm_num),mul_one,sq_abs]

def parallelJet (dx : ℝ) (i : Fin 2) : FourTangent :=
  if i=0 then ![1,0,0,0] else ![0,dx,0,0]
def rJet (dz : ℝ) (i : Fin 2) : ℝ := if i=0 then 0 else dz
def sJet (B : OrthoPair) (θ dθ : ℝ) (i : Fin 2) : D3Transverse :=
  if i=0 then 0 else angleTangent B θ dθ

def induced (B : OrthoPair) (L z θ dx dz dθ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ productThroatMetric L z (parallelJet dx i) (parallelJet dx j)
    (rJet dz i) (rJet dz j) (sJet B θ dθ i) (sJet B θ dθ j)

theorem induced_exact (B : OrthoPair) (L z θ dx dz dθ : ℝ) :
    induced B L z θ dx dz dθ =
      !![-L^2/z^2,0;0,L^2/z^2*(dx^2+dz^2)+L^2*dθ^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [induced,productThroatMetric,parallelJet,rJet,sJet,minkowski4,
      Fin.sum_univ_four,real_inner_self_eq_norm_sq,angle_norm] <;> ring <;> simp

def speedSq (z dx dz dθ : ℝ) : ℝ := dx^2+dz^2+z^2*dθ^2
def speed (z dx dz dθ : ℝ) : ℝ := sqrt (speedSq z dx dz dθ)
def lag (L z dx dz dθ : ℝ) : ℝ := (L^2/z^2)*speed z dx dz dθ

/-- Exactly the negative Gram determinant of the original D3 metric
pullback, rather than a stipulated reduced string Lagrangian. -/
theorem original_NG (B : OrthoPair) (L z θ dx dz dθ : ℝ) (zp : 0 < z) :
    sqrt (-(induced B L z θ dx dz dθ).det)=lag L z dx dz dθ := by
  have H : -(induced B L z θ dx dz dθ).det = (L^2/z^2)^2 * speedSq z dx dz dθ := by
    rw [induced_exact,Matrix.det_fin_two_of]
    unfold speedSq
    field_simp [zp.ne'] <;> ring
  rw [H,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rfl

def pX (L z dx dz dθ : ℝ) : ℝ :=
  L^2/z^2*dx/speed z dx dz dθ
def pZ (L z dx dz dθ : ℝ) : ℝ :=
  L^2/z^2*dz/speed z dx dz dθ
def pTheta (L z dx dz dθ : ℝ) : ℝ :=
  L^2*dθ/speed z dx dz dθ
def zForce (L z dx dz dθ : ℝ) : ℝ :=
  -(2*L^2/z^3)*speed z dx dz dθ + (L^2/z^2)*(z*dθ^2)/speed z dx dz dθ

/-- Scalar polynomial square-root jet for the actual first variations. -/
theorem positive_quadratic_jet {A : ℝ} (ha : 0 < A) (b c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ sqrt (A+2*b*s+c*s^2)) (b/sqrt A) 0 := by
  have P := ((hasDerivAt_id (0:ℝ)).const_mul (2*b)).const_add A
  have Q := (hasDerivAt_pow 2 (0:ℝ)).const_mul c
  have H : HasDerivAt (fun s : ℝ ↦ A+2*b*s+c*s^2) (2*b) 0 := by
    convert P.fun_add Q using 1
    · rfl
    · norm_num
  have J := H.sqrt (by simpa using ha.ne')
  apply J.congr_deriv
  simp
  field_simp [(Real.sqrt_pos.2 ha).ne']

theorem x_jet (L z dx dz dθ : ℝ) (h : 0 < speedSq z dx dz dθ) :
    HasDerivAt (fun s ↦ lag L z (dx+s) dz dθ) (pX L z dx dz dθ) 0 := by
  have E : (fun s : ℝ ↦ lag L z (dx+s) dz dθ) =
      fun s ↦ L^2/z^2*sqrt (speedSq z dx dz dθ+2*dx*s+1*s^2) := by
    funext s
    unfold lag speed speedSq
    congr 2
    ring
  rw [E]
  simpa [pX,speed,mul_div_assoc] using (positive_quadratic_jet h dx 1).const_mul (L^2/z^2)

theorem radial_vel_jet (L z dx dz dθ : ℝ) (h : 0 < speedSq z dx dz dθ) :
    HasDerivAt (fun s ↦ lag L z dx (dz+s) dθ) (pZ L z dx dz dθ) 0 := by
  have E : (fun s : ℝ ↦ lag L z dx (dz+s) dθ) =
      fun s ↦ L^2/z^2*sqrt (speedSq z dx dz dθ+2*dz*s+1*s^2) := by
    funext s
    unfold lag speed speedSq
    congr 2
    ring
  rw [E]
  simpa [pZ,speed,mul_div_assoc] using (positive_quadratic_jet h dz 1).const_mul (L^2/z^2)

theorem theta_jet (L z dx dz dθ : ℝ) (zp : 0 < z) (h : 0 < speedSq z dx dz dθ) :
    HasDerivAt (fun s ↦ lag L z dx dz (dθ+s)) (pTheta L z dx dz dθ) 0 := by
  have E : (fun s : ℝ ↦ lag L z dx dz (dθ+s)) =
      fun s ↦ L^2/z^2*sqrt (speedSq z dx dz dθ+2*(z^2*dθ)*s+z^2*s^2) := by
    funext s
    unfold lag speed speedSq
    congr 2
    ring
  rw [E]
  apply ((positive_quadratic_jet h (z^2*dθ) (z^2)).const_mul (L^2/z^2)).congr_deriv
  unfold pTheta speed
  field_simp [zp.ne']
  <;>ring

theorem radial_position_jet (L z dx dz dθ : ℝ) (zp : 0 < z)
    (h : 0 < speedSq z dx dz dθ) :
    HasDerivAt (fun s ↦ lag L (z+s) dx dz dθ) (zForce L z dx dz dθ) 0 := by
  have E : (fun s : ℝ ↦ lag L (z+s) dx dz dθ) =
      fun s ↦ L^2/(z+s)^2 * sqrt (speedSq z dx dz dθ+2*(z*dθ^2)*s+dθ^2*s^2) := by
    funext s
    unfold lag speed speedSq
    congr 2
    ring
  rw [E]
  have H := (hasDerivAt_const (0:ℝ) (L^2)).div
    (((hasDerivAt_id (0:ℝ)).const_add z).pow 2) (by simpa using (pow_ne_zero 2 zp.ne'))
  have J := positive_quadratic_jet h (z*dθ^2) (dθ^2)
  have K := H.mul J
  apply K.congr_deriv
  simp [zForce,speed]
  field_simp [zp.ne',(Real.sqrt_pos.2 h).ne']
  <;>ring

#print axioms actual_angle_jet
#print axioms original_NG
#print axioms x_jet
#print axioms theta_jet
#print axioms radial_position_jet
end AdS5CFT4.Moduli.InternalWilson

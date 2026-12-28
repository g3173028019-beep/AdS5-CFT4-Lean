import AdS5CFT4.Perturbative.KonishiCrossingRadial
import AdS5CFT4.Perturbative.KonishiCrossingPointSplit
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Real radial correlation matrix of the selected avoided crossing.
The scale-dependent evolution is verified against the *actual*
finite matrix, not just the eigenvalue polynomial. The relative
off-diagonal log determines its signed mixing entry. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiCrossing
open Real Matrix Filter
open scoped Matrix Topology

def radialCorr (m d b t : ℝ) : Mat :=
  exp (-(m+radius d b)*t) • pPlus d b+
    exp (-(m-radius d b)*t) • pMinus d b

theorem radial_zero (m d b : ℝ) : radialCorr m d b 0=1 := by
  unfold radialCorr
  simp [exact_projector_sum]

theorem radial_eq (m d b t : ℝ) (B : b≠0) :
    H m d b*radialCorr m d b t=
    (exp (-(m+radius d b)*t)*(m+radius d b)) • pPlus d b+
      (exp (-(m-radius d b)*t)*(m-radius d b)) • pMinus d b := by
  obtain ⟨A,C⟩ := actual_projector_eigen m d b B
  unfold radialCorr
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,A,C,smul_smul,smul_smul]

theorem actual_radial_flow (m d b t : ℝ) (B : b≠0) (i j : Fin 2) :
    HasDerivAt (fun t=>radialCorr m d b t i j)
      (-(H m d b*radialCorr m d b t) i j) t := by
  rw [radial_eq m d b t B]
  have A:=(((hasDerivAt_id t).const_mul (-(m+radius d b))).exp).mul_const (pPlus d b i j)
  have C:=(((hasDerivAt_id t).const_mul (-(m-radius d b))).exp).mul_const (pMinus d b i j)
  convert A.add C using 1
  · funext x
    simp [radialCorr,id_eq]
  · simp [mul_comm,Matrix.smul_apply]
    ring

theorem radial_log_read (b : ℝ) (B : b≠0) :
    HasDerivAt (fun t=>radialCorr 0 0 b t 0 1) (-b) 0 := by
  have T:=actual_radial_flow 0 0 b 0 B 0 1
  simpa [radial_zero,H,block] using T

/-- Same sign and coefficient as the true point-split answer
(normalized before the unit singlet projection); the coordinate is
radial log squared distance. The sign can be flipped by a real
phase change of one of the states and does not affect the gap. -/
theorem exact_relative_log (b : ℝ) (B : b≠0) :
    Tendsto (fun t=>radialCorr 0 0 b t 0 1/t) (𝓝[≠] (0:ℝ)) (𝓝 (-b)) := by
  have H:=(radial_log_read b B).tendsto_slope
  apply H.congr'
  exact Eventually.of_forall (fun t=>by simp [slope,radial_zero,div_eq_mul_inv,mul_comm])

def ASource (J N : ℝ) := sqrt 2*J^2/(N*sqrt (2*J-1))
def mixingUnit (J N : ℝ) (M : ℕ) := sourceOverlap (singlet M) (ASource J N)
def extUnit (M : ℕ) : ℝ := 2/sqrt (2*(M:ℝ))

theorem mixingUnit_exact (J N : ℝ) (M : ℕ) (H : 0<M) :
    mixingUnit J N M=ASource J N/extUnit M := by
  have M0:0<(M:ℝ):=by exact_mod_cast H
  have P:0<sqrt (2*(M:ℝ)):=sqrt_pos.2 (by positivity)
  rw [mixingUnit,singlet_overlap M H]
  unfold extUnit
  field_simp [P.ne']
  rw [Real.sq_sqrt (show 0≤(M:ℝ)*2 by positivity)]
  ring

theorem mixingUnit_pos {J N : ℝ} (hj:1<J) (hn:0<N) (M:ℕ) (hm:0<M) :
    0<mixingUnit J N M := by
  rw [mixingUnit_exact J N M hm]
  unfold ASource extUnit
  have R:0<2*J-1:=by linarith
  have M0:0<(M:ℝ):=by exact_mod_cast hm
  positivity

theorem unit_physical_radial_log {J N : ℝ} (hj:1<J) (hn:0<N) (M:ℕ) (hm:0<M) :
    Tendsto (fun t=>radialCorr 0 0 (-mixingUnit J N M) t 0 1/t)
      (𝓝[≠] (0:ℝ)) (𝓝 (mixingUnit J N M)) := by
  simpa using exact_relative_log (-mixingUnit J N M) (neg_ne_zero.mpr (mixingUnit_pos hj hn M hm).ne')

/-- Unit radial OPE weight of the selected two-level sector:
input source overlaps only with the bare double trace at leading order. -/
def cPlusSq (J N : ℝ) (M:ℕ) (d:ℝ) :=
  (extUnit M)^2 * pPlus d (-mixingUnit J N M) 0 0
def cMinusSq (J N : ℝ) (M:ℕ) (d:ℝ) :=
  (extUnit M)^2 * pMinus d (-mixingUnit J N M) 0 0

theorem unit_weight_resonance {J N : ℝ} (hj:1<J) (hn:0<N) (M:ℕ) (hm:0<M) :
    cPlusSq J N M 0=(extUnit M)^2/2 ∧ cMinusSq J N M 0=(extUnit M)^2/2 ∧
    (2*J+radius 0 (-mixingUnit J N M))-(2*J-radius 0 (-mixingUnit J N M))=
      2*mixingUnit J N M := by
  have P:=mixingUnit_pos hj hn M hm
  obtain ⟨A,C,E⟩ := actual_equal_resonance (2*J) (-mixingUnit J N M) (neg_ne_zero.mpr P.ne')
  rw [abs_neg,abs_of_pos P] at E
  unfold cPlusSq cMinusSq
  rw [A,C]
  exact ⟨by ring,by ring,E⟩

#print axioms actual_radial_flow
#print axioms unit_physical_radial_log
#print axioms mixingUnit_exact
#print axioms unit_weight_resonance
end AdS5CFT4.Perturbative.KonishiCrossing

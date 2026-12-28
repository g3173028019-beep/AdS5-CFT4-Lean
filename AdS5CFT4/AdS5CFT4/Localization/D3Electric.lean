import AdS5CFT4.Localization.D3Slicing
/-! # Wilson D3: subcritical electric Legendre transform and stationary leaf
Choose the C4 gauge vanishing at u=0, with derivative the local AdS₅
five-volume coefficient. Importantly this homogeneous stationary leaf
does *not* follow by globally minimizing the constant-radius expression:
its derivative is a positive factor times a square. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonD3

def C4 (u : ℝ) := sinh u*cosh u^3-(sinh u*cosh u+u)/2
def amplitude (u κ : ℝ) := sqrt (sinh u^4+κ^2)
def dbi (u e : ℝ) := -cosh u^2*sinh u^2*sqrt (1-e^2)+C4 u
def energy (u κ : ℝ) := cosh u^2*amplitude u κ-C4 u
def field (u κ : ℝ) := κ/amplitude u κ

theorem potential_zero : C4 0=0 := by simp [C4]
theorem flux_deriv (u : ℝ) : HasDerivAt C4 (4*sinh u^2*cosh u^2) u := by
  have r := ((hasDerivAt_sinh u).mul ((hasDerivAt_cosh u).pow 3)).sub
    ((((hasDerivAt_sinh u).mul (hasDerivAt_cosh u)).add (hasDerivAt_id' u)).div_const 2)
  apply r.congr_deriv
  simp only [Pi.pow_apply];rw [show cosh u^3=cosh u*cosh u^2 by ring,Real.cosh_sq'];ring_nf;linear_combination (sinh u^2+1/2)*(cosh_sq_sub_sinh_sq u)

theorem amplitude_sq (u κ : ℝ) : amplitude u κ^2=sinh u^4+κ^2 := sq_sqrt (by positivity)
theorem amplitude_pos (u : ℝ) {κ : ℝ} (hκ : 0<κ) : 0<amplitude u κ := by unfold amplitude;positivity

theorem legendre_bound (u κ : ℝ) {e : ℝ} (he : e∈Icc (-1:ℝ) 1) :
    κ*(cosh u^2*e)-dbi u e≤energy u κ := by
  have h : 0≤1-e^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr he.2) (show 0≤1+e by linarith [he.1])]
  let r := sqrt (1-e^2)
  have r2 : r^2=1-e^2 := sq_sqrt h
  have pair : (κ*e+sinh u^2*r)^2+(κ*r-sinh u^2*e)^2=sinh u^4+κ^2 := by
    linear_combination (κ^2+sinh u^4)*r2
  have e' : κ*e+sinh u^2*r≤amplitude u κ := by
    by_contra! neg
    have p : 0≤amplitude u κ := sqrt_nonneg _
    have bad := sq_lt_sq' (by linarith : -(κ*e+sinh u^2*r)<amplitude u κ) neg
    nlinarith only [bad,pair,sq_nonneg (κ*r-sinh u^2*e),amplitude_sq u κ]
  have res := mul_le_mul_of_nonneg_left e' (sq_nonneg (cosh u))
  unfold dbi energy;change _-_≤_;dsimp [r] at res;nlinarith only [res]

theorem electric_on_shell {u κ : ℝ} (hu : 0<u) (hk : 0<κ) :
    field u κ∈Ioo (-1:ℝ) 1 ∧ κ*(cosh u^2*field u κ)-dbi u (field u κ)=energy u κ := by
  have s : 0<sinh u := sinh_pos_iff.mpr hu
  have r := amplitude_pos u hk
  have r2 := amplitude_sq u κ
  have cmp : κ<amplitude u κ := by nlinarith [pow_pos s 4]
  have f : 0<field u κ := div_pos hk r
  have g : field u κ<1 := (div_lt_one r).mpr cmp
  have den : sqrt (1-field u κ^2)=sinh u^2/amplitude u κ := by
    apply (sqrt_eq_iff_eq_sq (by nlinarith [mul_pos (sub_pos.mpr g) (show 0<1+field u κ by linarith)]) (by positivity)).mpr
    unfold field;field_simp;linear_combination r2
  refine ⟨⟨by linarith,g⟩,?_⟩
  unfold energy dbi;rw [den];unfold field;field_simp
  linear_combination -cosh u^2*r2

theorem radial_deriv (u : ℝ) {κ : ℝ} (hk : 0<κ) :
    HasDerivAt (fun s ↦ energy s κ)
      (2*sinh u*cosh u*(amplitude u κ-sinh u*cosh u)^2/amplitude u κ) u := by
  have pos : 0<sinh u^4+κ^2 := by positivity
  have A := ((((hasDerivAt_sinh u).pow 4).add_const (κ^2)).sqrt pos.ne')
  have R := (((hasDerivAt_cosh u).pow 2).mul A).sub (flux_deriv u)
  apply R.congr_deriv
  simp only [Pi.pow_apply,Pi.add_apply,Function.comp_apply]
  unfold amplitude
  field_simp [ne_of_gt (sqrt_pos.mpr pos)]
  ring

theorem stationary_iff {u κ : ℝ} (hu : 0<u) (hk : 0<κ) :
    deriv (fun s ↦ energy s κ) u=0 ↔ sinh u=κ := by
  rw [(radial_deriv u hk).deriv]
  have p := sinh_pos_iff.mpr hu
  have r := amplitude_pos u hk
  have c := cosh_pos u
  have sq := amplitude_sq u κ
  constructor
  · intro z
    have eq : amplitude u κ=sinh u*cosh u := by
      rcases div_eq_zero_iff.mp z with z|z
      · rcases mul_eq_zero.mp z with z|z
        · exact False.elim ((by positivity : 2*sinh u*cosh u≠0) z)
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
      · exact False.elim (r.ne' z)
    rw [eq,mul_pow,cosh_sq'] at sq
    nlinarith
  · intro e
    have q : amplitude u κ=sinh u*cosh u := by
      apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [mul_pow,cosh_sq',←e];ring
    rw [q,sub_self];simp
theorem saddle_amplitude {u : ℝ} (hu : 0≤u) :
    amplitude u (sinh u)=sinh u*cosh u := by
  apply (sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg (sinh_nonneg_iff.mpr hu) (cosh_pos _).le)).mpr
  rw [mul_pow,cosh_sq'];ring

theorem saddle_energy {u : ℝ} (hu : 0≤u) : energy u (sinh u)=(sinh u*cosh u+u)/2 := by
  rw [energy,saddle_amplitude hu,C4];ring
#print axioms stationary_iff
#print axioms saddle_energy
end AdS5CFT4.Localization.WilsonD3

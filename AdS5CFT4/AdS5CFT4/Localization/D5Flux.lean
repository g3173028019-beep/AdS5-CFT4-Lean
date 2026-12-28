import AdS5CFT4.Localization.WilsonDisk

/-! # Electric Legendre transform of the S⁴-wrapped probe D5
Reduced, Lorentzian worldvolume field e is physical, |e|<1. Its DBI
factor is sin⁴θ√(1−e²); the RR primitive below is normalized by the
five-form density 4sin⁴θ and regular at the north pole. We prove the
fixed-electric-displacement Routhian, then minimize it in the following
module. D5 DBI+WZ action and its charge quantization are physics inputs. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.D5Flux

def balance (θ : ℝ) := (3/2:ℝ)*(θ-sin θ*cos θ)
def potential (θ : ℝ) := balance θ-(sin θ)^3*cos θ
def dbi (θ e : ℝ) := -(sin θ)^4*sqrt (1-e^2)+potential θ*e

def displacement (θ e : ℝ) := (sin θ)^4*e/sqrt (1-e^2)+potential θ
def energySq (θ q : ℝ) := (sin θ)^8+(q-potential θ)^2
def tension (θ q : ℝ) := sqrt (energySq θ q)
def field (θ q : ℝ) := (q-potential θ)/tension θ q

theorem balance_deriv (θ : ℝ) : HasDerivAt balance (3*(sin θ)^2) θ := by
  have h := ((hasDerivAt_id' θ).sub ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ))).const_mul (3/2:ℝ)
  apply h.congr_deriv
  nlinarith only [sin_sq_add_cos_sq θ]

theorem flux_deriv (θ : ℝ) : HasDerivAt potential (4*(sin θ)^4) θ := by
  have h := (balance_deriv θ).sub (((hasDerivAt_sin θ).pow 3).mul (hasDerivAt_cos θ))
  apply h.congr_deriv
  simp only [Pi.pow_apply]
  linear_combination (norm:=ring_nf) -3*(sin θ)^2*(sin_sq_add_cos_sq θ)

theorem dbi_electric_deriv (θ : ℝ) {e : ℝ} (he : e∈Ioo (-1:ℝ) 1) :
    HasDerivAt (dbi θ) (displacement θ e) e := by
  have hb : 0<1-e^2 := by nlinarith only [mul_pos (sub_pos.mpr he.2) (show 0<1+e by linarith [he.1])]
  have h := (((((hasDerivAt_const e (1:ℝ)).sub ((hasDerivAt_id' e).pow 2)).sqrt hb.ne')).const_mul
    (-(sin θ)^4)).add ((hasDerivAt_id' e).const_mul (potential θ))
  apply h.congr_deriv
  unfold displacement
  simp only [Pi.sub_apply,Pi.pow_apply]
  ring

theorem energy_nonneg (θ q : ℝ) : 0≤energySq θ q := by unfold energySq;positivity

theorem tension_pos {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) π) (q : ℝ) : 0<tension θ q := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  unfold tension energySq;positivity

theorem energy_deriv (q θ : ℝ) : HasDerivAt (fun u ↦ energySq u q)
    (8*(sin θ)^4*(balance θ-q)) θ := by
  have h := ((hasDerivAt_sin θ).pow 8).add (((hasDerivAt_const θ q).sub (flux_deriv θ)).pow 2)
  apply h.congr_deriv
  simp only [Pi.sub_apply]
  unfold potential;ring

/-- Sharp support-function bound, including the critical endpoints. -/
theorem legendre_le (q θ : ℝ) {e : ℝ} (he : e∈Icc (-1:ℝ) 1) :
    q*e-dbi θ e ≤ tension θ q := by
  have h : 0≤1-e^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr he.2) (show 0≤1+e by linarith [he.1])]
  have sq : ((q-potential θ)*e+sin θ^4*sqrt (1-e^2))^2 ≤ energySq θ q := by
    unfold energySq
    have c := sq_sqrt h
    have E : ((q-potential θ)*e+sin θ^4*sqrt (1-e^2))^2+
        ((q-potential θ)*sqrt (1-e^2)-sin θ^4*e)^2=sin θ^8+(q-potential θ)^2 := by
      linear_combination (norm:=ring_nf) ((q-potential θ)^2+(sin θ)^8)*c
    linarith [sq_nonneg ((q-potential θ)*sqrt (1-e^2)-sin θ^4*e)]
  apply (le_sqrt_of_sq_le _)
  convert sq using 1
  unfold dbi;ring

theorem optimal_field {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) π) (q : ℝ) :
    field θ q∈Ioo (-1:ℝ) 1 ∧
    sqrt (1-(field θ q)^2)=(sin θ)^4/tension θ q := by
  have r := tension_pos hθ q
  have sz := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have rr : tension θ q^2=energySq θ q := sq_sqrt (energy_nonneg θ q)
  have c : (q-potential θ)^2<tension θ q^2 := by rw [rr,energySq];linarith [pow_pos sz 8]
  have ab : |q-potential θ|<tension θ q := (sq_lt_sq.mp c).trans_eq (abs_of_pos r)
  have H := abs_lt.mp ab
  constructor
  · rw [field];constructor
    · exact (lt_div_iff₀ r).mpr (by linarith [H.1])
    · exact (div_lt_iff₀ r).mpr (by linarith [H.2])
  · rw [←sqrt_sq (by positivity : (0:ℝ)≤(sin θ)^4/tension θ q)]
    congr 1
    unfold field
    field_simp [r.ne']
    rw [rr,energySq]
    ring

theorem electric_legendre_exact {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) π) (q : ℝ) :
    displacement θ (field θ q)=q ∧ q*field θ q-dbi θ (field θ q)=tension θ q := by
  have h := optimal_field hθ q
  have hr := tension_pos hθ q
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have rr : tension θ q^2=energySq θ q := sq_sqrt (energy_nonneg θ q)
  constructor
  · rw [displacement,h.2,field]
    field_simp [hr.ne',hs.ne'];ring
  · rw [dbi,h.2,field]
    field_simp [hr.ne']
    rw [rr,energySq];ring

#print axioms electric_legendre_exact
end AdS5CFT4.Localization.D5Flux

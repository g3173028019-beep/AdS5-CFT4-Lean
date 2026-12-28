import AdS5CFT4.Moduli.D3HawkingPage

/-! At the actual Hawking–Page crossing the small, locally unstable
black-hole saddle at H=L/2 is *not* the one degenerate with thermal AdS.
The O(N²) entropy and latent heat below use the independent D3 reduction,
not a fitted proportionality or an asserted equality of the full theories. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global
open Set Filter MeasureTheory Matrix
open scoped Interval Topology BigOperators

def angularHorizon (H : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := H^2 • (1:_)
def areaEntropy (G H : ℝ) := area3.real univ * Real.sqrt (angularHorizon H).det/(4*G)

theorem horizon_entropy {H : ℝ} (hH : 0<H) (G : ℝ) :
    areaEntropy G H = Real.pi^2*H^3/(2*G) := by
  have e : (angularHorizon H).det=(H^3)^2 := by
    simp [angularHorizon,det_smul]; ring
  rw [areaEntropy,e,Real.sqrt_sq (by positivity),unit3_area]
  ring

theorem free_signs {L G H : ℝ} (hL : 0<L) (hG : 0<G) (hH : 0<H) :
    (relativeFree L G H>0 ↔ H<L) ∧ (relativeFree L G H=0 ↔ H=L) ∧
    (relativeFree L G H<0 ↔ L<H) := by
  have e : relativeFree L G H=(Real.pi*H^2/(8*G*L^2)*(L+H))*(L-H) := by
    unfold relativeFree; field_simp; ring
  have hp : 0<Real.pi*H^2/(8*G*L^2)*(L+H) := by positivity
  rw [e]
  constructor
  · exact (mul_pos_iff_of_pos_left hp).trans sub_pos
  constructor
  · rw [mul_eq_zero,or_iff_right hp.ne',sub_eq_zero,eq_comm]
  · constructor
    · intro hn
      by_contra! hi
      exact (not_lt_of_ge (mul_nonneg hp.le (sub_nonneg.mpr hi))) hn
    · exact fun h ↦ mul_neg_of_pos_of_neg hp (sub_neg.mpr h)

theorem branch_temperatures {L H : ℝ} (hL : 0<L) (hH : 0<H) :
    temperature L H-Real.sqrt 2/(Real.pi*L)=
        (L-Real.sqrt 2*H)^2/(2*Real.pi*L^2*H) ∧
    (temperature L H=3/(2*Real.pi*L) ↔ H=L ∨ H=L/2) := by
  have hs := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  constructor
  · unfold temperature
    field_simp; ring_nf; rw [hs] <;> ring
  · have e : temperature L H-3/(2*Real.pi*L)=
          (H-L)*(2*H-L)/(2*Real.pi*L^2*H) := by
      unfold temperature; field_simp; ring
    rw [← sub_eq_zero,e,div_eq_zero_iff,or_iff_left (by positivity),mul_eq_zero]
    constructor <;> rintro (q|q)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith

def excessEnergy (L G H : ℝ) := relativeFree L G H + temperature L H*areaEntropy G H

theorem excess_energy_eq {L G H : ℝ} (hL : 0<L) (hG : 0<G) (hH : 0<H) :
    excessEnergy L G H=3*Real.pi*mass L H/(8*G) := by
  rw [excessEnergy,horizon_entropy hH]
  unfold relativeFree temperature mass
  field_simp; ring

theorem independent_area_thermodynamic {L G H : ℝ} (hL : 0<L) (hG : 0<G) (hH : 0<H) :
    deriv (relativeFree L G) H = -(areaEntropy G H)*deriv (temperature L) H := by
  have d1 : HasDerivAt (relativeFree L G)
      (Real.pi*(2*H-4*H^3/L^2)/(8*G)) H := by
    unfold relativeFree
    apply (((((hasDerivAt_id H).pow 2).const_mul Real.pi).div_const (8*G)).mul
      ((hasDerivAt_const H (1:ℝ)).sub (((hasDerivAt_id H).pow 2).div_const (L^2)))).congr_deriv
    simp; ring
  have d2 : HasDerivAt (temperature L) ((2/L^2-1/H^2)/(2*Real.pi)) H := by
    unfold temperature
    apply (((((hasDerivAt_id H).pow 2).const_mul 2).const_add (L^2)).div
      ((hasDerivAt_id H).const_mul (2*Real.pi*L^2)) (by change 2*Real.pi*L^2*H≠0; positivity)).congr_deriv
    <;> simp <;> field_simp <;> ring
  rw [d1.deriv,d2.deriv,horizon_entropy hH]
  field_simp; ring

/-- Jump in Bekenstein–Hawking entropy and energy relative to thermal
AdS at the free-energy crossing: πN² and 3N²/(2L), respectively. -/
theorem D3_latent_heat {gs α L G10 G5 r : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hr : 0<r) (N : ℕ)
    (quantized : magneticFiveFlux gs 1 (L^4) r = (2*Real.pi)^4*α^2*N)
    (iib : 16*Real.pi*G10 = (2*Real.pi)^7*gs^2*α^4)
    (reduced : EHZeroModeMatches L G10 G5) :
    temperature L L=3/(2*Real.pi*L) ∧ relativeFree L G5 L=0 ∧
    areaEntropy G5 L=Real.pi*N^2 ∧ excessEnergy L G5 L=3*(N:ℝ)^2/(2*L) := by
  have h := D3_five_newton_factor hg hα hL h10 h5 hr N quantized iib reduced
  refine ⟨(branch_temperatures hL hL).2.mpr (Or.inl rfl),(free_signs hL h5 hL).2.1.mpr rfl,?_,?_⟩
  · rw [horizon_entropy hL]
    linear_combination (norm := ring_nf) 4*Real.pi*h
  · rw [excess_energy_eq hL h5 hL]
    unfold mass
    field_simp at h ⊢
    linarith

#print axioms free_signs
#print axioms independent_area_thermodynamic
#print axioms D3_latent_heat
end AdS5CFT4.Moduli.Global

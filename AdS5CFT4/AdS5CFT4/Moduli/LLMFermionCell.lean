import AdS5CFT4.Moduli.LLMPoissonMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Phase-space area and oscillator energy of one actual planar LLM
annulus. δ=ℏ in the x₁,x₂ phase-space symplectic convention; one
cell has area 2πδ. Planar density and quadratic moment are integrated,
rather than assigned as labels. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Set MeasureTheory Metric
open scoped Topology
def annulus(a b:ℝ):Set ℂ:={z|a≤‖z‖ ∧ ‖z‖<b}
theorem annulus_meas(a b:ℝ):MeasurableSet (annulus a b):=
  measurable_norm measurableSet_Ico
theorem annulus_radial (g:ℝ→ℝ){a b:ℝ}(ha:0≤a)(hab:a≤b):
    (∫z in annulus a b,g ‖z‖)=2*π*(∫t in a..b,t*g t):=by
  rw [←integral_indicator (annulus_meas a b)]
  change (∫z:ℂ,(Ico a b).indicator g ‖z‖)=_
  rw [planar_radial]
  have eq(t:ℝ):t*(Ico a b).indicator g t=(Ico a b).indicator (fun t↦t*g t) t:=by
    by_cases h:t∈Ico a b <;>simp [Set.indicator,h]
  simp_rw [eq];rw [setIntegral_indicator measurableSet_Ico,intervalIntegral.integral_of_le hab]
  congr 1;apply setIntegral_congr_set
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne a,volume.ae_ne b] with t z n m
  simp only [mem_inter_iff,mem_Ioi,mem_Ico,mem_Ioc];constructor
  · rintro ⟨_,h,l⟩;exact ⟨lt_of_le_of_ne h n.symm,l.le⟩
  · rintro ⟨l,h⟩;exact ⟨ha.trans_lt l,l.le,lt_of_le_of_ne h m⟩
def edge(δ:ℝ)(n:ℕ):ℝ:=sqrt (2*δ*n)
def cell(δ:ℝ)(n:ℕ):Set ℂ:=annulus (edge δ n) (edge δ (n+1))
theorem edge_sq {δ:ℝ}(h:0<δ)(n:ℕ):(edge δ n)^2=2*δ*n:=Real.sq_sqrt (by positivity)
theorem edge_le {δ:ℝ}(h:0<δ):Monotone (edge δ):=by
  intro n m hn;apply Real.sqrt_le_sqrt;gcongr
theorem cell_bounded(δ:ℝ)(n:ℕ):cell δ n⊆closedBall 0 (edge δ (n+1)):=by
  intro z hz;simp only [Metric.mem_closedBall,dist_zero_right];exact hz.2.le
theorem cell_disjoint {δ:ℝ}(h:0<δ){i j:ℕ}(ne:i≠j):Disjoint (cell δ i) (cell δ j):=by
  rw [Set.disjoint_left];intro z hi hj
  rcases lt_or_gt_of_ne ne with l|l
  · exact (not_le_of_gt hi.2) ((edge_le h (Nat.succ_le_of_lt l)).trans hj.1)
  · exact (not_le_of_gt hj.2) ((edge_le h (Nat.succ_le_of_lt l)).trans hi.1)
theorem cell_mass {δ:ℝ}(h:0<δ)(n:ℕ):
    (∫_ in cell δ n,(1:ℝ))=2*π*δ :=by
  have e:=annulus_radial (fun _↦(1:ℝ)) (a:=edge δ n) (b:=edge δ (n+1)) (sqrt_nonneg _) (edge_le h (Nat.le_succ n))
  change (∫_:ℂ in cell δ n,(1:ℝ))=_ at e
  rw [e]
  simp only [mul_one,integral_id,edge_sq h];push_cast;ring
theorem cell_moment {δ:ℝ}(h:0<δ)(n:ℕ):
    (∫z in cell δ n,‖z‖^2/(2*δ))=2*π*δ*(n+1/2:ℝ) :=by
  have e:=annulus_radial (fun t↦t^2/(2*δ)) (a:=edge δ n) (b:=edge δ (n+1)) (sqrt_nonneg _) (edge_le h (Nat.le_succ n))
  change (∫z:ℂ in cell δ n,‖z‖^2/(2*δ))=_ at e
  rw [e]
  simp_rw [show ∀t:ℝ,t*(t^2/(2*δ))=t^3*(2*δ)⁻¹ by intro t;ring]
  rw [intervalIntegral.integral_mul_const,integral_pow]
  have ed(k:ℕ):(edge δ k)^4=(2*δ*k)^2:=by rw [←edge_sq h k];ring
  norm_num;rw [ed,ed]
  push_cast;field_simp;ring
#print axioms cell_mass
#print axioms cell_moment
end AdS5CFT4.Moduli.LLM

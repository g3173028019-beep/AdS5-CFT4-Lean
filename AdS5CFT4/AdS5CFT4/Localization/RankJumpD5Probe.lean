import Mathlib
/-! # Magnetic D3--D5 interface, reconstructed from Nagasaki--Yamaguchi
The probe has slope p=dx₃/dz, three boundary directions, and a genuine
unit S² with magnetic two-form. In AdS-radius units the DBI+WZ density
is z⁻⁴(sqrt((1+p²)(1+κ²))−κp). The WZ orientation and reduction of the
classical IIB action are physical input. We derive determinant, flux
normalization and calibration for the actual graph, not a vacuum label.
-/
open Matrix Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.RankJumpD5Probe
def ads (z p:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal (fun i ↦if i=0 then (1+p^2)/z^2 else 1/z^2)
def sphere (k θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![1,-k*sin θ;k*sin θ,(sin θ)^2]
def H (z p k θ:ℝ):Matrix (Fin 4⊕Fin 2) (Fin 4⊕Fin 2) ℝ:=fromBlocks (ads z p) 0 0 (sphere k θ)
theorem determinant (z p k θ:ℝ):(H z p k θ).det=(1+p^2)*(1+k^2)*(sin θ)^2/z^8:=by
  unfold H;rw [det_fromBlocks_zero₂₁];unfold ads sphere
  rw [det_diagonal,Fin.prod_univ_succ,det_fin_two];simp
  by_cases Z:z=0
  · simp [Z]
  · field_simp [Z] <;>ring
def DBI (p k:ℝ):=sqrt ((1+p^2)*(1+k^2))
def density (p k:ℝ):=DBI p k-k*p
theorem square (p k:ℝ):(DBI p k)^2=(1+p^2)*(1+k^2):=sq_sqrt (by positivity)
theorem calibrate (p k:ℝ):1≤density p k:=by
  unfold density
  have D:=square p k
  have L:0≤DBI p k:=sqrt_nonneg _
  have B:(1+k*p)^2≤(DBI p k)^2:=by rw [D];nlinarith [sq_nonneg (p-k)]
  by_cases T:0≤1+k*p
  · have X:1+k*p≤DBI p k:=(sq_le_sq₀ T L).mp B
    linarith
  · linarith
theorem saturates (k:ℝ):density k k=1:=by
  unfold density DBI;rw [←sq,sqrt_sq_eq_abs,abs_of_nonneg (by positivity)];ring
theorem unique (p k:ℝ):density p k=1↔p=k:=by
  constructor
  · intro E;unfold density at E
    have S:=square p k
    have D:DBI p k=1+k*p:=by linarith
    rw [D] at S
    nlinarith [sq_nonneg (p-k)]
  · intro E;subst p;exact saturates k
def flux (k:ℝ):= (∫θ in (0:ℝ)..π,(k/2)*sin θ)*(∫φ in (0:ℝ)..2*π,(1:ℝ))
theorem flux_value (k:ℝ):flux k=2*π*k:=by
  unfold flux;rw [intervalIntegral.integral_const_mul,integral_sin,cos_zero,cos_pi];simp;ring
def slope (lam:ℝ)(k:ℕ):=π*k/sqrt lam
theorem quantized {lam:ℝ}(L:0<lam)(k:ℕ):
    2*π/sqrt lam*(flux k/(4*π))=slope lam k:=by
  unfold slope;rw [flux_value];field_simp [pi_ne_zero,(sqrt_pos.mpr L).ne'] <;>ring
theorem physical_minimum (lam:ℝ)(k:ℕ)(p:ℝ):
    density (slope lam k) (slope lam k)≤density p (slope lam k):=by rw [saturates];exact calibrate _ _
#print axioms determinant
#print axioms unique
#print axioms quantized
end AdS5CFT4.Localization.RankJumpD5Probe

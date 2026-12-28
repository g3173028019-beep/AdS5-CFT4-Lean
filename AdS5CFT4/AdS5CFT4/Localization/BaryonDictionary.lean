import AdS5CFT4.Localization.BaryonVertex
import AdS5CFT4.Localization.BaryonStringEnergy
import AdS5CFT4.Localization.BaryonStringVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Selected smeared baryon binding energy from the true cutoff saddle
The radius is Z γ∫u²/sqrt(1−γ²u⁴). The D5 end tension is a
quarter of the N-string tension independently of the string
shape, hence γ=√15/4. The physical energy cutoff is z=Z e;
its actual straight-ray subtraction and the D5 mass are precisely
the normalized combination in BaryonStringEnergy. The resulting
binding energy has the exact coefficient in the symmetric
equal-length, fixed internal direction/smeared vertex branch;
the fully backreacted localized D5 with worldvolume electric
flux and arbitrary boundary baryon shape remain distinct.
-/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BaryonDictionary
open BaryonVertex BaryonStringShape BaryonStringEnergy BaryonStringVariation
def gamma:ℝ:=sqrt 15/4
theorem gamma_valid:gamma∈Ico (0:ℝ) 1:=by
  unfold gamma
  refine ⟨by positivity,?_⟩
  have A:=sq_sqrt (by norm_num : (0:ℝ)≤15)
  have B:sqrt (15:ℝ)<4:=by nlinarith [sqrt_nonneg (15:ℝ)]
  linarith
theorem gamma_pos:0 < gamma:=by unfold gamma;positivity
theorem selected_force:1/sqrt (1+(slope gamma 1)^2)=1/4:=
    (balance gamma_valid).2 rfl
theorem selected_root:sqrt (1-gamma^2)=1/4:=by rw [←end_force gamma_valid,selected_force]
theorem vertex_D {gs α L Z:ℝ}(G:0 < gs)(A:0 < α)(P:0 < Z)(N:ℕ)(R:L^4=4*π*gs*N*α^2):
    HasDerivAt (mass gs α L) (-((N:ℝ)*tension1 α*L^2)/(4*Z^2)) Z:=by
  have D:=((hasDerivAt_id' Z).inv P.ne').const_mul ((N:ℝ)*tension1 α*L^2/4)
  have E:HasDerivAt (fun z:ℝ ↦((N:ℝ)*tension1 α*L^2/4)*z⁻¹)
      (-((N:ℝ)*tension1 α*L^2)/(4*Z^2)) Z:=by
    apply D.congr_deriv
    field_simp [P.ne'] <;>ring
  apply E.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds P] with z Z
  rw [ratio G A Z N R];ring
/-- The radial-force prescription is the usual endpoint Legendre
complement of the NG action plus the genuine wrapped-mass derivative. -/
def totalForce(N:ℕ)(gs α L Z γ:ℝ):ℝ:=
    (N:ℝ)*tension1 α*L^2/Z^2*(ngD 1 (slope γ 1)-slope γ 1*deriv (ngD 1) (slope γ 1))+
      deriv (mass gs α L) Z
theorem total_force_balance {gs α L Z γ:ℝ}(GS:0 < gs)(A:0 < α)(L0:0 < L)(Z0:0 < Z)
    {N:ℕ}(N0:0 < N)(R:L^4=4*π*gs*N*α^2)(G:γ∈Ico (0:ℝ) 1):
    totalForce N gs α L Z γ=0↔γ=gamma:=by
  unfold totalForce
  rw [endpoint (by norm_num : (1:ℝ)≠0),(vertex_D GS A Z0 N R).deriv]
  have F:0 < (N:ℝ)*tension1 α*L^2/Z^2:=by unfold tension1;positivity
  have E: (N:ℝ)*tension1 α*L^2/Z^2*(1/(1^2*sqrt (1+(slope γ 1)^2)))+
      (-((N:ℝ)*tension1 α*L^2))/(4*Z^2)=
    ((N:ℝ)*tension1 α*L^2/Z^2)*(1/sqrt (1+(slope γ 1)^2)-1/4):=by ring
  rw [E,mul_eq_zero]
  simpa only [F.ne',false_or,sub_eq_zero,gamma] using balance G
def I:ℝ:=∫u in (0:ℝ)..1,kernel gamma u
theorem I_positive:0 < I:=by
  have A:IntervalIntegrable (fun u:ℝ ↦u^2) volume 0 1:=(continuous_id.pow 2).intervalIntegrable ..
  have B:IntervalIntegrable (kernel gamma) volume 0 1:=ContinuousOn.intervalIntegrable_of_Icc zero_le_one (kernel_on gamma_valid)
  have H:=intervalIntegral.integral_mono_on zero_le_one A B (fun u U ↦by
    unfold kernel
    have P:=sqrt_pos.2 (den_pos gamma_valid U)
    have Q:sqrt (den gamma u)≤1:=sqrt_le_one.2 (by unfold den;linarith [show 0≤gamma^2*u^4 by positivity])
    exact (le_div_iff₀ P).2 (mul_le_of_le_one_right (sq_nonneg _) Q))
  rw [integral_pow] at H
  norm_num at H
  unfold I;linarith only [H]
def ell(Z:ℝ):ℝ:=Z*radius gamma
theorem ell_exact(Z:ℝ):ell Z=Z*gamma*I:=by unfold ell I;rw [radius_eq];ring
theorem ell_positive {Z:ℝ}(P:0 < Z):0 < ell Z:=by rw [ell_exact];exact mul_pos (mul_pos P gamma_pos) I_positive
def cutoffEnergy(N:ℕ)(α L Z e:ℝ):ℝ:=(N:ℝ)*tension1 α*L^2/Z*normalized gamma e
def binding(N:ℕ)(α L Z:ℝ):ℝ:= -((N:ℝ)*tension1 α*L^2/Z)*gamma^2*I
theorem limit(N:ℕ)(α L Z:ℝ):
    Tendsto (cutoffEnergy N α L Z) (𝓝[>] (0:ℝ)) (𝓝 (binding N α L Z)):=by
  have H:=renormalized gamma_valid
  rw [selected_root,sub_self,zero_sub] at H
  unfold binding cutoffEnergy I
  convert H.const_mul ((N:ℝ)*tension1 α*L^2/Z) using 2 <;>ring
theorem E_times_ell(N:ℕ)(α L:ℝ){Z:ℝ}(P:Z≠0):
    binding N α L Z*ell Z= -((N:ℝ)*tension1 α*L^2)*gamma^3*I^2:=by
  unfold binding
  rw [ell_exact];field_simp [P] <;>ring
def coefficient:ℝ:=gamma^3*I^2/(2*π)
theorem coefficient_positive:0 < coefficient:=by
  unfold coefficient;exact div_pos (mul_pos (pow_pos gamma_pos _) (sq_pos_of_pos I_positive)) (by positivity)
theorem physical_scale(N:ℕ){α L Z lam:ℝ}(A:0 < α)(P:Z≠0)(H:L^4=lam*α^2):
    binding N α L Z*ell Z= -(N:ℝ)*sqrt lam*coefficient:=by
  rw [E_times_ell N α L P];unfold tension1 coefficient
  have Q:0≤lam:=by
    by_contra! Q
    have N:=mul_neg_of_neg_of_pos Q (sq_pos_of_pos A);rw [←H] at N;nlinarith [sq_nonneg (L^2)]
  have J:L^2=α*sqrt lam:=by
    apply (sq_eq_sq₀ (sq_nonneg _) (mul_nonneg A.le (sqrt_nonneg _))).1
    rw [mul_pow,sq_sqrt Q];linear_combination H
  rw [J];field_simp [A.ne',pi_ne_zero] <;> ring
#print axioms total_force_balance
#print axioms selected_force
#print axioms limit
#print axioms physical_scale
end AdS5CFT4.Localization.BaryonDictionary

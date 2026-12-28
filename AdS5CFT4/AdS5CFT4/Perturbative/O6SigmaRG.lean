import AdS5CFT4.Perturbative.O6SigmaShell

/-! The actual selected shell determinant changes the inverse
coupling of the bosonic O(6) GKP low-energy worldsheet.
Use t=2π/√λ=1/(2g), with g=√λ/(4π). The one-loop
coefficient below comes from measured S⁵ Gram/Hessian and
shell integral. The infrared RG scale marks failure of
perturbative running; it is not a proof of a particle mass
or the exact nonperturbative normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Sigma
open Real Filter Set
open scoped Topology

def beta0:ℝ:=2/π

def measuredStiffness(t Λ μ:ℝ):ℝ:=
  t⁻¹+2*deriv (shellLog μ Λ) 0

def stiffness(t Λ μ:ℝ):ℝ:=t⁻¹-beta0*log (Λ/μ)

theorem measured_running(t:ℝ){μ Λ:ℝ}(M:0<μ)(L:μ≤Λ):
    measuredStiffness t Λ μ=stiffness t Λ μ:=by
  rw [measuredStiffness,(true_shell_derivative M L).deriv,stiffness,beta0]
  ring

theorem stiffness_jet(t:ℝ){Λ μ:ℝ}(L:0<Λ)(M:0<μ):
    HasDerivAt (stiffness t Λ) (beta0/μ) μ:=by
  have E:∀ᶠ z:ℝ in 𝓝 μ,stiffness t Λ z=t⁻¹-beta0*(log Λ-log z):=by
    filter_upwards [eventually_gt_nhds M] with z Z
    unfold stiffness
    rw [Real.log_div L.ne' Z.ne']
  have H:=(((hasDerivAt_log M.ne').const_sub (log Λ)).const_mul beta0).const_sub t⁻¹
  have J:HasDerivAt (fun z=>t⁻¹-beta0*(log Λ-log z)) (beta0/μ) μ:=by
    convert H using 1 <;>ring
  exact J.congr_of_eventuallyEq E

def running(t Λ μ:ℝ):ℝ:=(stiffness t Λ μ)⁻¹

theorem one_loop_beta(t:ℝ){Λ μ:ℝ}(L:0<Λ)(M:0<μ)(S:0<stiffness t Λ μ):
    HasDerivAt (running t Λ) (-(beta0/μ)*(running t Λ μ)^2) μ:=by
  unfold running
  convert (stiffness_jet t L M).inv S.ne' using 1
  ring

def oneScale(t Λ:ℝ):ℝ:=Λ*exp (-(1/(beta0*t)))

theorem zero_stiffness {t Λ:ℝ}(T:0<t)(L:0<Λ):
    0<oneScale t Λ ∧ stiffness t Λ (oneScale t Λ)=0:=by
  have A:0<beta0:=by unfold beta0;positivity
  have P:0<oneScale t Λ:=mul_pos L (exp_pos _)
  refine ⟨P,?_⟩
  have H:Λ/oneScale t Λ=exp (1/(beta0*t)):=by
    unfold oneScale
    rw [exp_neg]
    field_simp [L.ne',(exp_pos _).ne']
  unfold stiffness
  rw [H,Real.log_exp]
  field_simp [A.ne',T.ne'];ring

theorem actual_perturbative_region {t Λ μ:ℝ}(T:0<t)(L:0<Λ)(M:0<μ):
    0<stiffness t Λ μ ↔ oneScale t Λ<μ:=by
  have A:0<beta0:=by unfold beta0;positivity
  have P:0<oneScale t Λ:=(zero_stiffness T L).1
  have E:stiffness t Λ μ=beta0*(log μ-log (oneScale t Λ)):=by
    unfold stiffness oneScale
    rw [Real.log_div L.ne' M.ne',Real.log_mul L.ne' (exp_pos _).ne',Real.log_exp]
    field_simp [A.ne',T.ne']
    <;>ring
  rw [E,mul_pos_iff_of_pos_left A,sub_pos]
  exact Real.log_lt_log_iff P M

theorem gkp_normalization {g Λ:ℝ}(G:0<g):
    oneScale (1/(2*g)) Λ=Λ*exp (-π*g):=by
  unfold oneScale beta0
  congr 2
  field_simp [pi_ne_zero,G.ne']
  <;>ring

theorem lambda_normalization {lam Λ:ℝ}(L:0<lam):
    oneScale (2*π/sqrt lam) Λ=Λ*exp (-sqrt lam/4):=by
  unfold oneScale beta0
  congr 2
  field_simp [pi_ne_zero,(sqrt_pos.2 L).ne']
  <;>ring

#print axioms measured_running
#print axioms one_loop_beta
#print axioms actual_perturbative_region
#print axioms gkp_normalization
end AdS5CFT4.Perturbative.O6Sigma

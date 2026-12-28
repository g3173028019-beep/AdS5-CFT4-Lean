import AdS5CFT4.Gauge.HYBoundaryCurvature
/-! # Reconstructed second-gradient neutral Einstein fluid transport
Absolute tensor units follow from the first-gradient η and the independent
black-brane scale 1/(πT). The three nonlinear probe strengths are independent; the original nonlinear metric Einstein row is checked separately in HYEinsteinOnShell.
and the actual renormalized Brown–York limits determine all three λ_i.
The relaxation coefficient is separately compared with the actual cubic
sound pole, not inferred from the Haack–Yarom relation.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity
open Real Filter Set Row
open scoped Topology
def lambda1 (η T:ℝ):=η/(π*T)*transport shear2
def lambda2 (η T:ℝ):=η/(π*T)*transport mixed
def lambda3 (η T:ℝ):=η/(π*T)*transport vortex2
def relaxation (T:ℝ):=transport changing/(π*T)
theorem physical_tensor (η T z c:ℝ):
    Tendsto (fun t=>η/(π*T)*BY.brownYork z c t) (𝓝[>] 0)
      (𝓝 (EJ.probe z (lambda1 η T) (lambda2 η T) (lambda3 η T))):=by
  have h:=(BY.full_cutoff_limit z c).const_mul (η/(π*T))
  convert h using 2;unfold EJ.probe lambda1 lambda2 lambda3;ring
theorem unique_transport {η T:ℝ} {a b c:ℝ} (H:∀z:ℝ,EJ.probe z a b c=EJ.probe z (lambda1 η T) (lambda2 η T) (lambda3 η T)):
    a=lambda1 η T ∧ b=lambda2 η T ∧ c=lambda3 η T:=by
  have x:=H 1;have y:=H (-1);have z:=H 0
  norm_num [EJ.probe,EJ.strength] at x y z
  exact ⟨by linarith,by linarith,by linarith⟩
theorem nonlinear_coefficients {η T:ℝ} (hT:0<T):
    lambda1 η T=η/(2*π*T) ∧ lambda2 η T= -η*log 2/(π*T) ∧ lambda3 η T=0 ∧
    2*η*relaxation T-4*lambda1 η T-lambda2 η T=0:=by
  simp only [lambda1,lambda2,lambda3,relaxation,transport]
  refine ⟨?_,?_,?_,?_⟩ <;>field_simp [pi_ne_zero,hT.ne'] <;>ring
#print axioms physical_tensor
#print axioms nonlinear_coefficients
end AdS5CFT4.Gauge.FluidGravity


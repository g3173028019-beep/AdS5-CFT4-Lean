import AdS5CFT4.Gauge.GlobalDiracRotation
import AdS5CFT4.Gauge.GlobalGravitonMasterBoundary
/-! Actual two-component regular Dirac radial modes for mL=3/2,
the light neutral dilatino zero S⁵ harmonic (mass from the
independent IIB KK analysis). Spatial S³ spin harmonics have
κ=±(ℓ+3/2); this standard angular input is distinct from internal
S⁵ harmonic index. Use the genuine ν=1 Jacobi upper function
and reconstruct the lower using the ORIGINAL first-order equation.
The half-angle transform fixes the actual ω shift. No full angular
completeness or negative-frequency quantum Fock construction. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalDirac
open Real Set Filter
open scoped Topology
namespace Regular

def massDimensionless:ℝ:=3/2
def kappa(neg:Bool)(l:ℕ):ℝ:=if neg then -((l:ℝ)+3/2) else (l:ℝ)+3/2
def eff(neg:Bool)(l:ℕ):ℕ:=l+(if neg then 1 else 0)
def energy(neg:Bool)(l n:ℕ):ℝ:=GlobalGraviton.frequency .vector (eff neg l) n
def frequency(neg:Bool)(l n:ℕ):ℝ:=energy neg l n+1/2
def upper(neg:Bool)(l n:ℕ):ℝ→ℝ:=GlobalGraviton.actualPhi .vector (eff neg l) n
def denom(neg:Bool)(l n:ℕ):ℝ:=energy neg l n+diagConst massDimensionless (kappa neg l)
def lower(neg:Bool)(l n:ℕ)(ρ:ℝ):ℝ:=
    (-deriv (upper neg l n) ρ+W massDimensionless (kappa neg l) ρ*upper neg l n ρ)/denom neg l n
def WD(μ κ ρ:ℝ):ℝ:= -κ/(sin ρ)^2-μ/(cos ρ)^2
theorem actual_energy(neg:Bool)(l n:ℕ):
    frequency neg l n= (7/2:ℝ)+l+2*n+(if neg then 1 else 0):=by
  unfold frequency energy
  rw [GlobalGraviton.actual_frequency]
  cases neg <;>simp [GlobalGraviton.nu,eff] <;>push_cast <;>ring
theorem denom_positive(neg:Bool)(l n:ℕ):0<denom neg l n:=by
  have E:denom neg l n=if neg then (4:ℝ)+2*n else 6+2*l+2*n:=by
    unfold denom energy
    rw [GlobalGraviton.actual_frequency]
    cases neg <;>simp [eff,GlobalGraviton.nu,diagConst,massDimensionless,kappa] <;>push_cast <;>ring
  rw [E]
  split_ifs <;>positivity

theorem actual_W_jet (μ κ:ℝ){ρ:ℝ}(sp:sin ρ≠0)(cp:cos ρ≠0):
    HasDerivAt (W μ κ) (WD μ κ ρ) ρ:=by
  have A:=((Real.hasDerivAt_cos ρ).div (Real.hasDerivAt_sin ρ) sp).const_mul κ
  have B:=((Real.hasDerivAt_sin ρ).div (Real.hasDerivAt_cos ρ) cp).const_mul μ
  have H:=A.sub B
  convert H using 1
  · funext t;unfold W;simp only [Pi.sub_apply,Pi.div_apply];ring
  · unfold WD
    field_simp [sp,cp]
    have E:=sin_sq_add_cos_sq ρ
    linear_combination (κ*cos ρ^2+μ*sin ρ^2)*E
theorem actual_factor_potential (μ κ:ℝ){ρ:ℝ}(sp:sin ρ≠0)(cp:cos ρ≠0):
    (W μ κ ρ)^2+WD μ κ ρ+(diagConst μ κ)^2=
      κ*(κ-1)/(sin ρ)^2+μ*(μ-1)/(cos ρ)^2:=by
  unfold W WD diagConst
  field_simp [sp,cp]
  linear_combination (κ^2*cos ρ^2+μ^2*sin ρ^2)*(sin_sq_add_cos_sq ρ)
theorem actual_angular_parameter (neg:Bool)(l:ℕ):
    kappa neg l*(kappa neg l-1)=((eff neg l:ℝ)+1)^2-1/4:=by
  cases neg <;>simp [kappa,eff] <;>push_cast <;>ring

theorem actual_upper_ODE(neg:Bool)(l n:ℕ){ρ:ℝ}(sp:0<sin ρ)(cp:0<cos ρ):
    deriv (deriv (upper neg l n)) ρ+
      ((energy neg l n)^2-(kappa neg l*(kappa neg l-1))/(sin ρ)^2-
          (massDimensionless*(massDimensionless-1))/(cos ρ)^2)*upper neg l n ρ=0:=by
  have xp:0<GlobalGraviton.angleX ρ:=by unfold GlobalGraviton.angleX;positivity
  have xh:GlobalGraviton.angleX ρ<1:=by
    unfold GlobalGraviton.angleX
    nlinarith [sin_sq_add_cos_sq ρ,sq_pos_of_pos cp]
  have H:=GlobalGraviton.actual_KI_mode .vector (eff neg l) n xp xh
  rw [actual_angular_parameter]
  norm_num [upper,energy,massDimensionless,GlobalGraviton.nu] at H ⊢
  exact H

theorem upper_first_exists(neg:Bool)(l n:ℕ){ρ:ℝ}(sp:0<sin ρ)(cp:0<cos ρ):
    DifferentiableAt ℝ (upper neg l n) ρ:=by
  have xp:0<GlobalGraviton.angleX ρ:=by unfold GlobalGraviton.angleX;positivity
  have xh:GlobalGraviton.angleX ρ<1:=by
    unfold GlobalGraviton.angleX;nlinarith [sin_sq_add_cos_sq ρ,sq_pos_of_pos cp]
  exact (GlobalGraviton.actual_phi_first .vector (eff neg l) n xp xh).differentiableAt
theorem upper_second_exists(neg:Bool)(l n:ℕ){ρ:ℝ}(sp:0<sin ρ)(cp:0<cos ρ):
    DifferentiableAt ℝ (deriv (upper neg l n)) ρ:=by
  have xp:0<GlobalGraviton.angleX ρ:=by unfold GlobalGraviton.angleX;positivity
  have xh:GlobalGraviton.angleX ρ<1:=by
    unfold GlobalGraviton.angleX;nlinarith [sin_sq_add_cos_sq ρ,sq_pos_of_pos cp]
  exact (GlobalGraviton.actual_phi_second .vector (eff neg l) n xp xh).differentiableAt

theorem actual_lower_deriv(neg:Bool)(l n:ℕ){ρ:ℝ}(sp:0<sin ρ)(cp:0<cos ρ):
    HasDerivAt (lower neg l n)
      ((-deriv (deriv (upper neg l n)) ρ+WD massDimensionless (kappa neg l) ρ*upper neg l n ρ+
        W massDimensionless (kappa neg l) ρ*deriv (upper neg l n) ρ)/denom neg l n) ρ:=by
  have A:=(upper_first_exists neg l n sp cp).hasDerivAt
  have B:=(upper_second_exists neg l n sp cp).hasDerivAt
  have E:=(B.neg.add ((actual_W_jet massDimensionless (kappa neg l) sp.ne' cp.ne').fun_mul A)).div_const (denom neg l n)
  convert E using 1
  · rfl
  · ring
theorem actual_first_order(neg:Bool)(l n:ℕ){ρ:ℝ}(sp:0<sin ρ)(cp:0<cos ρ):
    rotatedPot massDimensionless (kappa neg l) ρ
      (upper neg l n ρ,lower neg l n ρ)
      (deriv (upper neg l n) ρ,deriv (lower neg l n) ρ)=
      energy neg l n•(upper neg l n ρ,lower neg l n ρ):=by
  have D:=denom_positive neg l n
  have U:=actual_upper_ODE neg l n sp cp
  have F:=actual_factor_potential massDimensionless (kappa neg l) sp.ne' cp.ne'
  have B:deriv (deriv (upper neg l n)) ρ+
      ((energy neg l n)^2-((W massDimensionless (kappa neg l) ρ)^2+
         WD massDimensionless (kappa neg l) ρ+(diagConst massDimensionless (kappa neg l))^2))*upper neg l n ρ=0:=by
    rw [F];linear_combination U
  apply Prod.ext
  · simp [rotatedPot,J,X,Z]
    rw [(actual_lower_deriv neg l n sp cp).deriv]
    unfold lower
    unfold denom at D ⊢
    field_simp [D.ne']
    linear_combination -B
  · simp [rotatedPot,J,X,Z]
    unfold lower denom
    unfold denom at D
    field_simp [D.ne'] <;>ring

def originalMode(neg:Bool)(l n:ℕ)(ρ:ℝ):Pair:=rot ρ (upper neg l n ρ,lower neg l n ρ)
theorem actual_original_jet(neg:Bool)(l n:ℕ){ρ:ℝ}(sp:0<sin ρ)(cp:0<cos ρ):
    HasDerivAt (originalMode neg l n)
      (rotDerivative ρ (upper neg l n ρ,lower neg l n ρ)
        (deriv (upper neg l n) ρ,deriv (lower neg l n) ρ)) ρ:=by
  have H:HasDerivAt (lower neg l n) (deriv (lower neg l n) ρ) ρ:=
    (actual_lower_deriv neg l n sp cp).differentiableAt.hasDerivAt
  exact actual_rotation_derivative (((upper_first_exists neg l n sp cp).hasDerivAt).prodMk H)
theorem actual_original_mode(neg:Bool)(l n:ℕ){ρ:ℝ}(sp:0<sin ρ)(cp:0<cos ρ):
    pot massDimensionless (kappa neg l) ρ
      (originalMode neg l n ρ) (deriv (originalMode neg l n) ρ)=
      frequency neg l n•originalMode neg l n ρ:=by
  rw [(actual_original_jet neg l n sp cp).deriv]
  exact original_H_of_rotated massDimensionless (kappa neg l) ρ (energy neg l n) sp.ne' cp.ne'
    _ _ (actual_first_order neg l n sp cp)

#print axioms actual_energy
#print axioms actual_first_order
#print axioms actual_original_mode
end Regular
end AdS5CFT4.Gauge.GlobalDirac

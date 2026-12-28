import AdS5CFT4.Gauge.STUHydroForceDecomposition
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Matrix Real Complex AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.HydroSpectrum
open scoped BigOperators
abbrev HCV:=Fin 3→ℂ

def hydroViscosity(Q:Charge)(G h:ℝ):ℝ:=common 1 G*entropy0 Q h

def hydroDComplex(Q:Charge)(G h:ℝ):Matrix (Fin 3) (Fin 3) ℂ:=fun i j=>((Temp Q 1 h*driftMatrix (hydroFactor Q G h) (hydroForce Q G h) i j:ℝ):ℂ)
def hydroShiftC(Q:Charge)(G h:ℝ)(e:ℂ)(n:HCV):HCV:=fun i=>n i-(boundaryDensity Q 1 G h i/hydroEnthalpy Q G h:ℝ)*e

def hydroEnergyWard(Q:Charge)(G h:ℝ)(s k e v:ℂ):ℂ:=s*e+Complex.I*k*(hydroEnthalpy Q G h:ℂ)*v

def hydroMomentumWard(Q:Charge)(G h:ℝ)(s k e v:ℂ):ℂ:=
    (hydroEnthalpy Q G h:ℂ)*s*v+Complex.I*k*e/3+(4*hydroViscosity Q G h/3:ℝ)*k^2*v

def hydroChargeWard(Q:Charge)(G h:ℝ)(s k e v:ℂ)(n:HCV)(i:Fin 3):ℂ:=
    s*n i+Complex.I*k*(boundaryDensity Q 1 G h i:ℂ)*v+k^2*(hydroDComplex Q G h *ᵥ hydroShiftC Q G h e n) i

def hydroDiffusionWard(Q:Charge)(G h:ℝ)(s k e:ℂ)(n:HCV)(i:Fin 3):ℂ:=
    s*hydroShiftC Q G h e n i+k^2*(hydroDComplex Q G h *ᵥ hydroShiftC Q G h e n) i

theorem actual_hydro_viscosity_horizon{Q:Charge}{G h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):hydroViscosity Q G h=rootP Q h^3/(16*Real.pi*G):=by
  rw [root_three hp qp]
  unfold hydroViscosity common
  norm_num;ring

theorem hydro_enthalpy_pos{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i):0<hydroEnthalpy Q G h:=by unfold hydroEnthalpy common;positivity [horizonM_pos hp qp]

theorem hydro_complex_actual_drift{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(a:STUIncoherent.Vec):
    hydroDComplex Q G h *ᵥ (fun i=>(a i:ℂ))=fun i=>(diffusion Q G h a i:ℂ):=by
  funext i
  rw [actual_hydro_drift_read gp hp qp]
  unfold hydroDComplex Matrix.mulVec dotProduct
  simp [Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
  push_cast;ring

theorem actual_hydro_longitudinal_block{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(s k e v:ℂ)(n:HCV)(i:Fin 3):
    hydroChargeWard Q G h s k e v n i=hydroDiffusionWard Q G h s k e n i+
      (boundaryDensity Q 1 G h i/hydroEnthalpy Q G h:ℝ)*hydroEnergyWard Q G h s k e v:=by
  unfold hydroChargeWard hydroDiffusionWard hydroEnergyWard
  let a:=hydroShiftC Q G h e n
  change s*n i+Complex.I*k*(boundaryDensity Q 1 G h i:ℂ)*v+k^2*(hydroDComplex Q G h *ᵥ a) i = s*(n i-(boundaryDensity Q 1 G h i/hydroEnthalpy Q G h:ℝ)*e)+k^2*(hydroDComplex Q G h *ᵥ a) i+(boundaryDensity Q 1 G h i/hydroEnthalpy Q G h:ℝ)*(s*e+Complex.I*k*(hydroEnthalpy Q G h:ℂ)*v)
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (hydro_enthalpy_pos gp hp qp).ne'] <;>ring

theorem actual_hydro_longitudinal_equivalence{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(s k e v:ℂ)(n:HCV):
    (hydroEnergyWard Q G h s k e v=0∧hydroMomentumWard Q G h s k e v=0∧∀i,hydroChargeWard Q G h s k e v n i=0)↔
    (hydroEnergyWard Q G h s k e v=0∧hydroMomentumWard Q G h s k e v=0∧∀i,hydroDiffusionWard Q G h s k e n i=0):=by
  constructor <;>rintro ⟨E,M,C⟩ <;>refine ⟨E,M,?_⟩
  · intro i
    have H:=C i
    rw [actual_hydro_longitudinal_block gp hp qp,E,mul_zero,add_zero] at H
    exact H
  · intro i
    rw [actual_hydro_longitudinal_block gp hp qp,E,C i,mul_zero,add_zero]
#print axioms actual_hydro_longitudinal_block
#print axioms actual_hydro_longitudinal_equivalence
end AdS5CFT4.Gauge.STUIncoherent

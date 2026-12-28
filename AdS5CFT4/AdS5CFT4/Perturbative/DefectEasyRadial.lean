import AdS5CFT4.Perturbative.DefectEasyMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Genuine radial differential operator of the selected easy
scalar. With its measured off-diagonal mass c/z², the
zero-tangential-momentum flat problem has two independent
Euler powers. Under the AdS₄ Weyl field rescaling Φ=zφ,
the shifted mass c−2 is obtained. Near-boundary Hilbert
integrability distinguishes the two branches for k≥2.
No full defect correlator or other mixed gauge/scalar mass
sector is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectEasy
open Real Filter MeasureTheory Set
open scoped Topology

def c(k:ℕ):ℝ:=((k:ℝ)^2-1)/4
def powerHi(k:ℕ):ℝ:=((k:ℝ)+1)/2
def powerLo(k:ℕ):ℝ:=(1-(k:ℝ))/2

theorem measured_coefficient(k:ℕ)(z:ℝ):
    (((z:ℂ)⁻¹)^2*(((k:ℂ)^2-1)/4))=((c k/z^2:ℝ):ℂ):=by
  unfold c;push_cast
  rw [inv_pow,div_eq_mul_inv];ring

def flat(k:ℕ)(f:ℝ→ℝ)(z:ℝ):ℝ:=deriv (deriv f) z-(c k/z^2)*f z
def ads(k:ℕ)(f:ℝ→ℝ)(z:ℝ):ℝ:=z^2*deriv (deriv f) z-2*z*deriv f z-(c k-2)*f z

theorem first_power(r z:ℝ)(h:0<z):deriv (fun x:ℝ=>x^r) z=r*z^(r-1):=
  (Real.hasDerivAt_rpow_const (Or.inl h.ne')).deriv

theorem second_power(r z:ℝ)(h:0<z):
    deriv (deriv (fun x:ℝ=>x^r)) z=r*(r-1)*z^(r-2):=by
  have E : deriv (fun x:ℝ=>x^r) =ᶠ[𝓝 z] (fun x=>r*x^(r-1)):=by
    filter_upwards [eventually_gt_nhds h] with x hx
    exact first_power r x hx
  rw [E.deriv_eq]
  have D:HasDerivAt (fun x:ℝ=>r*x^(r-1)) (r*((r-1)*z^(r-1-1))) z:=
    (Real.hasDerivAt_rpow_const (Or.inl h.ne')).const_mul r
  rw [D.deriv,show r-1-1=r-2 by ring,mul_assoc]

theorem actual_flat_power(k:ℕ)(r z:ℝ)(h:0<z):
    flat k (fun x:ℝ=>x^r) z=(r*(r-1)-c k)*(z^r/z^2):=by
  unfold flat
  rw [second_power r z h,Real.rpow_sub h,Real.rpow_ofNat]
  ring

theorem actual_ads_power(k:ℕ)(r z:ℝ)(h:0<z):
    ads k (fun x:ℝ=>x^r) z=(r*(r-3)-(c k-2))*z^r:=by
  unfold ads
  rw [second_power r z h, first_power r z h,Real.rpow_sub h,Real.rpow_sub h,Real.rpow_ofNat,Real.rpow_one]
  field_simp [h.ne'] <;>ring

theorem indicial(k:ℕ)(r:ℝ):r*(r-1)-c k=(r-powerHi k)*(r-powerLo k):=by
  unfold c powerHi powerLo;ring

theorem both_branches(k:ℕ)(z:ℝ)(h:0<z):
    flat k (fun x:ℝ=>x^(powerHi k)) z=0 ∧ flat k (fun x:ℝ=>x^(powerLo k)) z=0:=by
  simp [actual_flat_power k _ z h,indicial]

theorem Weyl_shift_power(k:ℕ)(r z:ℝ)(h:0<z):
    ads k (fun x:ℝ=>x^(r+1)) z=z^3*flat k (fun x:ℝ=>x^r) z:=by
  rw [actual_ads_power k _ z h,actual_flat_power k _ z h,Real.rpow_add h,Real.rpow_one]
  field_simp [h.ne'] <;>ring

theorem true_dimensions(k:ℕ)(z:ℝ)(h:0<z):
    ads k (fun x:ℝ=>x^(powerHi k+1)) z=0 ∧
      ads k (fun x:ℝ=>x^(powerLo k+1)) z=0:=by
  rw [Weyl_shift_power k _ z h,Weyl_shift_power k _ z h]
  rw [(both_branches k z h).1,(both_branches k z h).2]
  simp

theorem mass_gap_branch(k:ℕ):
    c k-2=(powerHi k+1)*(powerHi k-2) ∧
      (c k-2)+(9/4:ℝ)=(k:ℝ)^2/4:=by
  unfold c powerHi;constructor <;>ring

/-- For the physical rescaled AdS field the KG radial
measure at fixed time is z⁻²dz, so its norm density is
the flat φ². Here the latter is measured on 0<z<1. -/
theorem radial_square_integrability(r:ℝ):
    IntegrableOn (fun z:ℝ=>(z^r)^2) (Ioo 0 1) ↔ -1<2*r:=by
  have E:∀z∈Ioo (0:ℝ) 1, (z^r)^2=z^(2*r):=by
    intro z hz
    rw [←Real.rpow_natCast (z^r) 2,←Real.rpow_mul hz.1.le]
    push_cast;rw [mul_comm]
  rw [integrableOn_congr_fun E measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)]

/-- On a unit-radius Poincaré AdS₄ equal-time slice the
induced volume is z⁻³ and the unit lapse factor z.
Thus the actual KG radial density after Weyl rescaling is
exactly the flat square, pointwise away from the boundary. -/
theorem KG_density(z r:ℝ)(h:0<z):
    (z⁻¹)^3*z*(z*z^r)^2=(z^r)^2:=by
  field_simp [h.ne'] <;>ring

theorem preferred_branch(k:ℕ)(hk:2≤k):
    IntegrableOn (fun z:ℝ=>(z^(powerHi k))^2) (Ioo 0 1) ∧
      ¬IntegrableOn (fun z:ℝ=>(z^(powerLo k))^2) (Ioo 0 1):=by
  rw [radial_square_integrability,radial_square_integrability]
  have K:(2:ℝ)≤k:=by exact_mod_cast hk
  unfold powerHi powerLo
  constructor <;>linarith

theorem k_one_boundary_choice:
    IntegrableOn (fun z:ℝ=>(z^(powerHi 1))^2) (Ioo 0 1) ∧
      IntegrableOn (fun z:ℝ=>(z^(powerLo 1))^2) (Ioo 0 1):=by
  rw [radial_square_integrability,radial_square_integrability]
  norm_num [powerHi,powerLo]

#print axioms both_branches
#print axioms Weyl_shift_power
#print axioms preferred_branch
#print axioms k_one_boundary_choice
end AdS5CFT4.Perturbative.DefectEasy

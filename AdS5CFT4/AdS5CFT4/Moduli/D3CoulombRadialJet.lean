import AdS5CFT4.Moduli.D3RealMomentProfiles
import AdS5CFT4.Moduli.D3MagneticBianchi
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Differentiate the actual homogeneous angular mode pulled back along
Cartesian lines, not an assumed separated RR equation. The first
formula is valid for any ambient angular extension; the final radial
and tangential coefficients depend only on its sphere restriction. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Mode
open Real
open scoped BigOperators
def modeWarp (C:ℝ)(k:ℕ)(Y:D3Transverse→ℝ)(x:D3Transverse) :=
  C/‖x‖^(k+4)*Y (‖x‖⁻¹ • x)
def path (r:ℝ)(o v:D3Transverse)(t:ℝ):=r • o+t • v

theorem norm_jet {r:ℝ}(hr:0<r)(o:FiveSphere)(v:D3Transverse) :
    HasDerivAt (fun t↦‖path r o v t‖) (inner ℝ (o:D3Transverse) v) 0 :=by
  have vel:HasDerivAt (path r o v) v 0:=by
    change HasDerivAt (fun t:ℝ↦r • (o:D3Transverse)+t • v) v 0
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add (r • (o:D3Transverse)))
  have n0:‖path r o v 0‖=r:=by simp [path,norm_smul,Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere]
  have d:=vel.norm_sq.sqrt (by rw [n0]; positivity)
  convert d using 1
  · funext t; exact (sqrt_sq (norm_nonneg _)).symm
  · rw [n0,sqrt_sq hr.le]; simp only [path,zero_smul,add_zero,real_inner_smul_left]
    field_simp <;> ring

theorem direction_jet {r:ℝ}(hr:0<r)(o:FiveSphere)(v:D3Transverse):
    HasDerivAt (fun t↦‖path r o v t‖⁻¹ • path r o v t)
      (r⁻¹ • (v-inner ℝ (o:D3Transverse) v • (o:D3Transverse))) 0 :=by
  have vel:HasDerivAt (path r o v) v 0:=by
    change HasDerivAt (fun t:ℝ↦r • (o:D3Transverse)+t • v) v 0
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add (r • (o:D3Transverse)))
  have n0:‖path r o v 0‖=r:=by simp [path,norm_smul,Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere]
  have dr := ((norm_jet hr o v).inv (by rw [n0]; exact hr.ne')).fun_smul vel
  convert dr using 1; simp only [Pi.inv_apply]; rw [n0]; simp only [path,zero_smul,add_zero,smul_sub,smul_smul]
  ext i; simp only [PiLp.smul_apply,PiLp.sub_apply,PiLp.add_apply,smul_eq_mul]; field_simp; ring

theorem mode_jet {r:ℝ}(hr:0<r)(o:FiveSphere)(v:D3Transverse)(C:ℝ)(k:ℕ)
    (Y:D3Transverse→ℝ)(hy:DifferentiableAt ℝ Y (o:D3Transverse)):
    HasDerivAt (fun t↦modeWarp C k Y (path r o v t))
      (C/r^(k+5)*(-((k:ℝ)+4)*inner ℝ (o:D3Transverse) v*Y o+
        fderiv ℝ Y o (v-inner ℝ (o:D3Transverse) v • (o:D3Transverse)))) 0 :=by
  have n0:‖path r o v 0‖=r:=by simp [path,norm_smul,Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere]
  have base:‖path r o v 0‖⁻¹ • path r o v 0=(o:D3Transverse):=by
    rw [n0]; simp [path,smul_smul,hr.ne']
  have yvel:=hy.hasFDerivAt.comp_hasDerivAt_of_eq 0 (direction_jet hr o v) base.symm
  have w0:‖path r o v 0‖^(k+4)≠0:=by rw [n0]; positivity
  have amp:=(hasDerivAt_const 0 C).div ((norm_jet hr o v).pow (k+4)) w0
  convert amp.fun_mul yvel using 1
  · funext t; simp [modeWarp,Pi.div_apply,Pi.pow_apply]
  · simp only [Pi.div_apply,Pi.pow_apply,Function.comp_apply,base,n0,map_smul,smul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    rw [show k+4-1=k+3 by omega]
    rw [show r⁻¹ • path r o v 0=(o:D3Transverse) by simpa only [n0] using base]
    simp only [pow_add]; field_simp; ring

#print axioms mode_jet
end AdS5CFT4.Moduli.Multipoles.Mode

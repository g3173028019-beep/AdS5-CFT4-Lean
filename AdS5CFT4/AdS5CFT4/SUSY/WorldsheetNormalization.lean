import AdS5CFT4.SUSY.WorldsheetSextic

/-! # Changing from the world-sheet α′/4 to spacetime α′
The string amplitude is the convergent Euler-Gamma product; the separate
three limits below are not postulated flat-space expansion coefficients.
The shared Newton/polarization/kinematic stu factor is stripped out. -/
open Filter Set Real
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.WorldContact
open Localization.VirasoroEuler Localization.VirasoroLowEnergy Localization.VirasoroContact Localization.IIBR4Constant

def string3 (s t u l:ℝ):=(F s t u (l/4)-1)/(l^3*(s*t*u))
def string5 (s t u l:ℝ):=(F s t u (l/4)-1-(l/4)^3*C3 s t u)/(l^5*(s*t*u))
def string6 (s t u l:ℝ):=(F s t u (l/4)-1-(l/4)^3*C3 s t u-(l/4)^5*C5 s t u)/(l^6*(s*t*u))

theorem quarter:Tendsto (fun l:ℝ↦l/4) punct punct:=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · simpa using ((tendsto_id (α:=ℝ) (x:=𝓝 0)).div_const 4).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with l h
    change l≠0 at h;change l/4≠0;exact div_ne_zero h (by norm_num)

theorem w3 {s t u:ℝ}(K:s+t+u=0)(N:s*t*u≠0):Tendsto (string3 s t u) punct (𝓝 (zeta 3/32)):=by
  have H:=((tree_contact K N).comp quarter).div_const (4^3:ℝ)
  rw [show zeta 3/32=(2*zeta 3)/4^3 by ring];apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with l h;change l≠0 at h;unfold string3;simp only [Function.comp_apply]
  field_simp

theorem w5 {s t u:ℝ}(K:s+t+u=0)(N:s*t*u≠0):Tendsto (string5 s t u) punct (𝓝 ((s^2+t^2+u^2)*zeta 5/1024)):=by
  have H:=((fifth_contact K N).comp quarter).div_const (4^5:ℝ)
  rw [show (1024:ℝ)=4^5 by norm_num];apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with l h;change l≠0 at h;unfold string5;simp only [Function.comp_apply]
  field_simp

theorem w6 {s t u:ℝ}(K:s+t+u=0)(N:s*t*u≠0):Tendsto (string6 s t u) punct (𝓝 (s*t*u*(zeta 3)^2/2048)):=by
  have H:=((sixth K).comp quarter).div_const ((4:ℝ)^6*(s*t*u))
  rw [show s*t*u*(zeta 3)^2/2048=(C3 s t u^2/2)/(4^6*(s*t*u)) by unfold C3 term3;field_simp;ring]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with l h;change l≠0 at h;unfold string6;simp only [Function.comp_apply]
  field_simp

#print axioms w6
end AdS5CFT4.SUSY.WorldContact

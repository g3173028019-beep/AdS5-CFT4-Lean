import AdS5CFT4.Perturbative.HubbardRelative
import Mathlib.Analysis.SpecificLimits.Basic

/-! Bound pair of the actual relative Hubbard operator.
The selected upper branch is localized at the coincident
hole/down-electron site and lies outside the unconfined
relative continuum. Its eigenvalue and normalizability
are obtained from the genuine hopping and contact conditions,
not a BDS dispersion assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hubbard
open Real

def gap(b U:ℝ):ℝ:=sqrt (U^2+4*b^2)
def rho(b U:ℝ):ℝ:=2*b/(gap b U+U)
def energy(b U:ℝ):ℝ:=gap b U-U
def wave(r:ℝ)(j:ℤ):ℝ:=r^j.natAbs

theorem gap_sq(b U:ℝ):(gap b U)^2=U^2+4*b^2:=by
  unfold gap;exact Real.sq_sqrt (by positivity)

theorem gap_pos {b U:ℝ}(B:0<b)(V:0<U):0<gap b U:=by
  unfold gap; positivity

theorem gap_gt_band {b U:ℝ}(B:0<b)(V:0<U):2*b<gap b U:=by
  have H:=gap_sq b U
  have P:=gap_pos B V
  by_contra! C
  have T:0≤(2*b-gap b U)*(2*b+gap b U):=mul_nonneg (sub_nonneg.mpr C) (by positivity)
  nlinarith [sq_pos_of_pos V]

theorem rho_interval {b U:ℝ}(B:0<b)(V:0<U):0<rho b U ∧ rho b U<1:=by
  have H:=gap_gt_band B V
  unfold rho
  have G:0<gap b U+U:=by linarith
  exact ⟨div_pos (by positivity) G,(div_lt_one G).2 (by linarith)⟩

theorem contact {b U:ℝ}(B:0<b)(V:0<U):2*b*rho b U=energy b U:=by
  unfold rho energy
  have H:(gap b U+U)≠0:=by exact ne_of_gt (by linarith [gap_pos B V])
  field_simp [H]
  nlinarith [gap_sq b U]

theorem bulk {b U:ℝ}(B:0<b)(V:0<U):
    b*((rho b U)^2+1)-U*rho b U=energy b U*rho b U:=by
  rw [←contact B V]
  unfold rho
  have H:(gap b U+U)≠0:=by exact ne_of_gt (by linarith [gap_pos B V])
  field_simp [H]
  linear_combination gap_sq b U

theorem abs_steps_pos {j:ℤ}(J:0<j):
    (j+1).natAbs=j.natAbs+1 ∧ (j-1).natAbs+1=j.natAbs:=by
  have A:=Int.natAbs_of_nonneg J.le
  have P:=Int.natAbs_of_nonneg (show 0≤j+1 by omega)
  have M:=Int.natAbs_of_nonneg (show 0≤j-1 by omega)
  omega

theorem abs_steps_neg {j:ℤ}(J:j<0):
    (j+1).natAbs+1=j.natAbs ∧ (j-1).natAbs=j.natAbs+1:=by
  have H:=abs_steps_pos (j:= -j) (by omega)
  have P:-j+1=-(j-1):=by omega
  have M:-j-1=-(j+1):=by omega
  simpa only [P,M,Int.natAbs_neg,and_comm] using H

theorem wave_bulk(r:ℝ)(j:ℤ)(J:j≠0):
    r*(wave r (j+1)+wave r (j-1))=(r^2+1)*wave r j:=by
  unfold wave
  rcases lt_or_gt_of_ne J with H|H
  · obtain ⟨P,M⟩:=abs_steps_neg H
    rw [M,pow_succ,←P,pow_succ]
    ring
  · obtain ⟨P,M⟩:=abs_steps_pos H
    rw [P,pow_succ,←M,pow_succ]
    ring

def bound(b U:ℝ)(j:ℤ):ℂ:=(wave (rho b U) j:ℂ)

theorem actual_eigenwave {b U:ℝ}(B:0<b)(V:0<U)(j:ℤ):
    relCoord (b:ℂ) (U:ℂ) (bound b U) j=(energy b U:ℂ)*bound b U j:=by
  unfold relCoord bound
  by_cases J:j=0
  · subst j
    simp only [wave,Int.natAbs_zero,pow_zero,zero_add,zero_sub,Int.natAbs_neg,Int.natAbs_one,pow_one,
      ite_true,mul_zero,sub_zero,map_one,mul_one]
    exact_mod_cast (show b*(rho b U+rho b U)=energy b U*1 by linarith [contact B V])
  · rw [if_neg J]
    have H:=congrArg Complex.ofReal (wave_bulk (rho b U) j J)
    have C:=congrArg Complex.ofReal (bulk B V)
    push_cast at H C
    have R:(rho b U:ℂ)≠0:=by exact_mod_cast (rho_interval B V).1.ne'
    apply mul_right_cancel₀ R
    linear_combination (b:ℂ)*H+(wave (rho b U) j:ℂ)*C

theorem actual_pair_wave {p t U:ℝ}(B:0<hopping p t)(V:0<U)(x y:ℤ):
    fullCoord (t:ℂ) (U:ℂ) (bloch p (bound (hopping p t) U)) x y=
      (energy (hopping p t) U:ℂ)*bloch p (bound (hopping p t) U) x y:=by
  rw [original_relative,actual_eigenwave B V]
  unfold bloch;ring

theorem actual_nonzero(b U:ℝ):bound b U 0=1:=by simp [bound,wave]

theorem spectral_gap {b U:ℝ}(B:0<b)(V:0<U):
    -U+2*b<energy b U:=by unfold energy;linarith [gap_gt_band B V]

#print axioms actual_pair_wave
#print axioms spectral_gap
end AdS5CFT4.Perturbative.Hubbard

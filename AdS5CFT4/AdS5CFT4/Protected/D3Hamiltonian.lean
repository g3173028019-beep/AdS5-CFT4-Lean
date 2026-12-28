import AdS5CFT4.Protected.D3Induced
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Legendre transform and energy bound of both D3 giants
The term linear in the azimuthal velocity is retained in the canonical momentum;
the velocity-independent WZ term instead shifts the dual giant's Hamiltonian.
Stationarity is tested at *fixed charge*. A positive-radius BPS configuration is
a true global radius minimum of the reduced probe energy, not a claimed stability
theorem for every nonspherical ten-dimensional fluctuation. -/
noncomputable section
namespace AdS5CFT4.Protected.D3
open Real

def genericL (M A B w v ν : ℝ) := -M*sqrt (A-B*ν^2)+w*ν+v
def momentum (M A B w ν : ℝ) := M*B*ν/sqrt (A-B*ν^2)+w
def energy (M A B w v ν : ℝ) := ν*momentum M A B w ν - genericL M A B w v ν

theorem canonical (M A B w v ν : ℝ) (ht : 0 < A-B*ν^2) :
    HasDerivAt (genericL M A B w v) (momentum M A B w ν) ν := by
  have d := (((hasDerivAt_pow 2 ν).const_mul B).const_sub A).sqrt ht.ne'
  have h := (((d.const_mul (-M)).add ((hasDerivAt_id ν).const_mul w)).add_const v)
  change HasDerivAt (genericL M A B w v) _ ν at h
  convert h using 1
  simp [momentum];ring

theorem energy_velocity (M A B w v ν : ℝ) (ht : 0<A-B*ν^2) :
    energy M A B w v ν + v = M*A/sqrt (A-B*ν^2) := by
  have h := Real.sq_sqrt ht.le
  have hn := (Real.sqrt_pos.mpr ht).ne'
  unfold energy momentum genericL
  set Q := sqrt (A-B*ν^2)
  field_simp [hn]
  linear_combination M*h

theorem mass_shell (M A B w v ν : ℝ) (hB : B≠0) (ht : 0<A-B*ν^2) :
    (energy M A B w v ν+v)^2 = A*(M^2+(momentum M A B w ν-w)^2/B) := by
  rw [energy_velocity _ _ _ _ _ _ ht]
  have h := Real.sq_sqrt ht.le
  have hn := (Real.sqrt_pos.mpr ht).ne'
  simp only [momentum,add_sub_cancel_right,div_pow]
  set Q := sqrt (A-B*ν^2)
  field_simp [hn,hB]
  ring_nf
  rw [h]
  ring

def PS (s ν : ℝ) := momentum (volume s) 1 (1-s) (s^2) ν
def ES (s ν : ℝ) := energy (volume s) 1 (1-s) (s^2) 0 ν
def PA (s ν : ℝ) := momentum (volume s) (1+s) 1 0 ν
def EA (s ν : ℝ) := energy (volume s) (1+s) 1 0 (s^2) ν

theorem sphere_canonical (s ν : ℝ) (ht : 0<1-(1-s)*ν^2) :
    HasDerivAt (sphereL s) (PS s ν) ν := by
  rw [show sphereL s = genericL (volume s) 1 (1-s) (s^2) 0 by funext x;simp [sphereL,genericL]]
  exact canonical _ _ _ _ _ _ ht
theorem ads_canonical (s ν : ℝ) (ht : 0<1+s-ν^2) : HasDerivAt (adsL s) (PA s ν) ν := by
  rw [show adsL s = genericL (volume s) (1+s) 1 0 (s^2) by funext x;simp [adsL,genericL]]
  exact canonical _ _ _ _ _ _ (by simpa using ht)

def sphereH (s p : ℝ) := sqrt (p^2+s/(1-s)*(p-s)^2)
def adsH (s p : ℝ) := sqrt ((1+s)*(p^2+s^3))-s^2

theorem sphere_legendre {s ν : ℝ} (h0 : 0<s) (h1 : s<1) (ht : 0<1-(1-s)*ν^2) :
    ES s ν=sphereH s (PS s ν) := by
  have m := mass_shell (volume s) 1 (1-s) (s^2) 0 ν (by linarith) ht
  change (ES s ν + 0)^2 = 1*((volume s)^2+(PS s ν-s^2)^2/(1-s)) at m
  rw [add_zero,one_mul,volume_sq h0.le] at m
  have id (p : ℝ) : s^3+(p-s^2)^2/(1-s)=p^2+s/(1-s)*(p-s)^2 := by
    field_simp [show 1-s≠0 by linarith];ring
  have e := energy_velocity (volume s) 1 (1-s) (s^2) 0 ν ht
  change ES s ν +0 = _ at e
  simp only [add_zero,mul_one] at e
  unfold sphereH
  rw [← id,←m,Real.sqrt_sq (by rw [e];unfold volume;positivity)]

theorem ads_legendre {s ν : ℝ} (h0 : 0<s) (ht : 0<1+s-ν^2) :
    EA s ν=adsH s (PA s ν) := by
  have ht' : 0<1+s-1*ν^2 := by simpa using ht
  have m := mass_shell (volume s) (1+s) 1 0 (s^2) ν one_ne_zero ht'
  change (EA s ν + s^2)^2 = (1+s)*((volume s)^2+(PA s ν-0)^2/1) at m
  rw [sub_zero,div_one,volume_sq h0.le,add_comm (s^3)] at m
  have e := energy_velocity (volume s) (1+s) 1 0 (s^2) ν ht'
  change EA s ν+s^2 = _ at e
  rw [adsH,←m,Real.sqrt_sq (by rw [e];unfold volume;positivity)];ring

theorem sphere_bound {s p : ℝ} (hs : 0<s) (h1 : s<1) (hp : 0≤p) :
    p≤sphereH s p ∧ (sphereH s p=p ↔ p=s) := by
  have h := div_pos hs (sub_pos.mpr h1)
  have hn : 0 ≤ p^2+s/(1-s)*(p-s)^2 := by positivity
  have E := Real.sq_sqrt hn
  have pos := Real.sqrt_nonneg (p^2+s/(1-s)*(p-s)^2)
  unfold sphereH
  constructor
  · nlinarith [mul_nonneg h.le (sq_nonneg (p-s))]
  · constructor
    · intro e; rw [e] at E
      by_contra ne
      have h' := mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
      linarith
    · rintro rfl;simp [Real.sqrt_sq hs.le]

theorem ads_bound {s p : ℝ} (hs : 0<s) (hp : 0≤p) :
    p≤adsH s p ∧ (adsH s p=p ↔ p=s) := by
  have key : (1+s)*(p^2+s^3) - (p+s^2)^2 = s*(p-s)^2 := by ring
  have E := Real.sq_sqrt (show 0≤(1+s)*(p^2+s^3) by positivity)
  have pos := Real.sqrt_nonneg ((1+s)*(p^2+s^3))
  unfold adsH
  constructor
  · nlinarith [mul_nonneg hs.le (sq_nonneg (p-s)),sq_nonneg s]
  · constructor
    · intro e
      have e' : sqrt ((1+s)*(p^2+s^3))=p+s^2 := by linarith
      rw [e'] at E
      by_contra ne
      have h' := mul_pos hs (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
      linarith
    · intro eq;subst p
      rw [show (1+s)*(s^2+s^3)=(s+s^2)^2 by ring,Real.sqrt_sq (by positivity)];ring

/-- At the maximal sphere giant the azimuthal circle collapses, so one must
use the original regular Lagrangian: the canonical momentum and energy are both 1
independently of the redundant angular velocity. -/
theorem maximal (ν : ℝ) : PS 1 ν=1 ∧ ES 1 ν=1 := by
  simp [PS,ES,energy,momentum,genericL,volume]

theorem unit_angular_velocity {s : ℝ} (hs : 0<s) : PS s 1=s ∧ PA s 1=s := by
  have hn := (Real.sqrt_pos.mpr hs).ne'
  simp only [PS,PA,momentum,volume,one_pow,mul_one,sub_sub_cancel,add_sub_cancel_right,add_zero]
  constructor <;> field_simp [hn] <;> ring

end AdS5CFT4.Protected.D3
#print axioms AdS5CFT4.Protected.D3.sphere_legendre
#print axioms AdS5CFT4.Protected.D3.ads_legendre
#print axioms AdS5CFT4.Protected.D3.ads_bound

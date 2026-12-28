import AdS5CFT4.Localization.LatitudePhase
import AdS5CFT4.Localization.LatitudeCylinder
import Mathlib.Analysis.Real.Pi.Bounds
/-! # Uniform L¹ control before exchanging phase variation and momentum
The raw bosonic/fermionic phase traces are not separately integrable in
the UV. At fixed c₀>0 the cancellations give one common integrable bound. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudePhaseBound
open LatitudePhase LatitudeResolvent LatitudeCylinder
private theorem coth_bound {p : ℝ} (h : 0<p) :
    0≤p*coth (π*p) ∧ p*coth (π*p)≤p+1/π := by
  let x:=π*p
  have X : 0<x := mul_pos pi_pos h
  have ex:=exp_pos x;have gt:=Real.one_lt_exp_iff.mpr X
  have e : exp (2*x)=exp x^2 := by rw [two_mul,Real.exp_add,pow_two]
  have P : 0<exp (2*x)-1 := by rw [e];nlinarith [sq_nonneg (exp x-1)]
  have C : coth x=1+2/(exp (2*x)-1) := by
    rw [Real.coth_eq,Real.exp_neg,e];field_simp [ex.ne',show exp x^2-1≠0 by nlinarith [sq_nonneg (exp x-1)]];ring
  change 0≤p*coth x ∧ p*coth x≤p+1/π
  rw [C];constructor
  · positivity
  · have A:=Real.add_one_le_exp (2*x)
    have D : 2*p/(exp (2*x)-1) ≤1/π := (div_le_div_iff₀ P pi_pos).mpr (by dsimp [x] at A ⊢;nlinarith)
    linarith only [D,show p*(1+2/(exp (2*x)-1))=p+2*p/(exp (2*x)-1) by ring]

theorem density_pos {p : ℝ} (hp : 0<p) : 0≤density p := (modes hp).nonneg (fun n ↦by unfold term;positivity)
def major (r p : ℝ) := 16*(1+2/r^2)*den r p + (1/(2*r^2))*density p
theorem major_int {r : ℝ} (hr : 0<r) : IntegrableOn (major r) (Ioi 0) :=
  ((den_int hr).const_mul _).add ((Integrable.of_integral_ne_zero (by rw [residual_energy];norm_num) :
    IntegrableOn density (Ioi 0)).const_mul _)
private theorem den_mono {r s : ℝ} (r0 : 0<r) (le : r≤s) (p : ℝ) : den s p≤den r p :=
  one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_le_sq' (by linarith : -s≤r) le])
private theorem diff {r a b p : ℝ} (hr : 0<r) (ra : r≤a) (ab : a≤b) (bs : b≤2) :
    |den a p-den b p| ≤4*(den r p)^2 := by
  have ha:=hr.trans_le ra;have hb:=ha.trans_le ab
  have D : den a p-den b p=(b^2-a^2)*den a p*den b p := by
    unfold den;field_simp [show p^2+a^2≠0 by positivity,show p^2+b^2≠0 by positivity];ring
  rw [abs_of_nonneg (sub_nonneg.mpr (den_mono ha ab p)),D, pow_two (den r p)]
  have sub : 0≤b^2-a^2 := by nlinarith [sq_le_sq' (by linarith : -b≤a) ab]
  have cb : b^2-a^2≤4 := by nlinarith [sq_le_sq' (by linarith : -(2:ℝ)≤b) bs,sq_nonneg a]
  have R:=den_mono hr ra p;have S:=den_mono hr (ra.trans ab) p
  calc _ ≤ 4*den r p*den r p := by gcongr <;> unfold den <;> positivity
       _ = _ := by ring

theorem norm_le {r s p : ℝ} (hr : 0<r) (rs : r≤s) (s1 : s≤1) (hp : 0<p) : ‖J s p‖≤major r p := by
  have hs:=hr.trans_le rs
  let A:=den (s+1/2) p;let B:=den (s+1) p;let C:=den s p;let D:=den r p
  have A0 : 0≤A := by unfold A den;positivity
  have D0 : 0≤D := by unfold D den;positivity
  have d1 : |A-B|≤4*D^2 := diff hr (by linarith) (by linarith) (by linarith)
  have d2 : |A-C|≤4*D^2 := by rw [abs_sub_comm];exact diff hr rs (by linarith) (by linarith)
  have E0 : 0≤density p :=density_pos hp
  have A1 : A≤1/r^2 := (den_mono hr (by linarith : r≤s+1/2) p).trans
    (one_div_le_one_div_of_le (sq_pos_of_pos hr) (by nlinarith [sq_nonneg p]))
  have CR:=coth_bound hp
  have Q : (p+1/π)*D ≤ 1+2/r^2 := by
    change (p+1/π)*(1/(p^2+r^2)) ≤ _
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have H : 1/π≤1 := (div_le_one pi_pos).mpr (by linarith [Real.pi_gt_three])
    have V : (1+2/r^2)*(p^2+r^2)=p^2+r^2+2+2*p^2/r^2 := by field_simp [hr.ne'];ring
    rw [V];nlinarith [sq_nonneg (p-1/2),sq_nonneg r,show 0≤2*p^2/r^2 by positivity]
  have Id : J s p=p*coth (π*p)*((A-B)+3*(A-C))-(density p/2)*A := by unfold J density A B C;ring
  rw [Id,Real.norm_eq_abs];unfold major
  calc _ ≤ |p*coth (π*p)*((A-B)+3*(A-C))| + |(density p/2)*A| := abs_sub _ _
       _ ≤ (p*coth (π*p))*((4*D^2)+3*(4*D^2))+(density p/2)*(1/r^2) := by
         rw [abs_mul,abs_of_nonneg CR.1,abs_of_nonneg (mul_nonneg (by positivity) A0)]
         apply add_le_add (mul_le_mul_of_nonneg_left _ CR.1) (mul_le_mul_of_nonneg_left A1 (by positivity))
         calc _ ≤ |A-B|+|3*(A-C)| := abs_add_le _ _
              _ ≤ _ := by rw [abs_mul,abs_of_pos (by norm_num : 0<(3:ℝ))];linarith only [d1,d2]
       _ ≤ (p+1/π)*((4*D^2)+3*(4*D^2))+(density p/2)*(1/r^2) := by gcongr;exact CR.2
       _ = (16*((p+1/π)*D))*D+(1/(2*r^2))*density p := by ring
       _ ≤ _ := by change _≤16*(1+2/r^2)*D+_;gcongr
#print axioms norm_le
end AdS5CFT4.Localization.LatitudePhaseBound


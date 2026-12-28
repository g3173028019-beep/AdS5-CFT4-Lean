import AdS5CFT4.Protected.GlobalTwoFormTimeAction
import AdS5CFT4.Protected.GiantWorldvolumeHarmonicNorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual equal-time wedge density of the selected global two-form.
Time slicing leaves the oriented spatial coframe (dρ,θ0,θ1,θ2);
the original radial and angular coefficients give the finite measured
S³ and radial integral. No assumption of canonical sign from a CFT. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open Real Complex MeasureTheory
open AdS5CFT4.Protected.KK.ThreeForm (Slot Coeff)
open scoped Interval ComplexConjugate

def fullSpatialWedge(B C:Coeff):ℂ:=
 conj (B {1,2})*C {3,4}-conj (B {1,3})*C {2,4}+
 conj (B {1,4})*C {2,3}+conj (B {2,3})*C {1,4}-
 conj (B {2,4})*C {1,3}+conj (B {3,4})*C {1,2}

theorem literal_space_wedge(f g h F G H:ℂ):
 fullSpatialWedge (two f g h) (two F G H)=spatialWedge g h G H:=by
 unfold fullSpatialWedge spatialWedge two
 have a:({1,3}:Slot)≠tSlot∧({1,3}:Slot)≠rSlot∧({1,3}:Slot)≠sSlot:=by decide
 have b:({1,4}:Slot)≠tSlot∧({1,4}:Slot)≠rSlot∧({1,4}:Slot)≠sSlot:=by decide
 have c:({2,3}:Slot)≠tSlot∧({2,3}:Slot)≠rSlot∧({2,3}:Slot)≠sSlot:=by decide
 have d:({2,4}:Slot)≠tSlot∧({2,4}:Slot)≠rSlot∧({2,4}:Slot)≠sSlot:=by decide
 have e:({1,2}:Slot)≠tSlot∧({1,2}:Slot)=rSlot:=by decide
 have k:({3,4}:Slot)≠tSlot∧({3,4}:Slot)≠rSlot∧({3,4}:Slot)=sSlot:=by decide
 have rt:rSlot≠tSlot:=by decide
 have st:sSlot≠tSlot:=by decide
 have sr:sSlot≠rSlot:=by decide
 simp [rt,st,sr,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,c.1,c.2.1,c.2.2,d.1,d.2.1,d.2.2,e.1,e.2,k.1,k.2.1,k.2.2]

def smoothG(m:ℕ)(r:ℝ):ℝ:= -Real.sin r*Real.cos r^(m+1)
def wedgeDensity(m:ℕ)(r:ℝ):ℝ:= -2*Real.sin r^3*Real.cos r^(2*m+1)

lemma original_g_read(m:ℕ)(r:ℝ):coeffG m r=(smoothG m r:ℂ):=by
 unfold coeffG hp smoothG bScale
 by_cases A:Real.sin r=0
 · simp [A]
 by_cases B:Real.cos r=0
 · simp [B,pow_succ]
 push_cast
 rw [pow_succ]
 field_simp [show (Real.sin r:ℂ)≠0 by exact_mod_cast A,
   show (Real.cos r:ℂ)≠0 by exact_mod_cast B] <;>ring

theorem measured_spatial_wedge(m:ℕ)(r:ℝ):
 fullSpatialWedge (two (coeffF m r) (coeffG m r) (coeffH m r))
   (two (coeffF m r) (coeffG m r) (coeffH m r))=(wedgeDensity m r:ℂ):=by
 rw [literal_space_wedge,original_g_read,coeffH]
 unfold spatialWedge smoothG hp wedgeDensity
 simp only [Complex.conj_ofReal]
 push_cast
 rw [show 2*m+1=m+(m+1) by omega,pow_add]
 ring

def wedgePrimitive(m:ℕ)(r:ℝ):ℝ:=
 Real.cos r^(2*m+2)/((m:ℝ)+1)-Real.cos r^(2*m+4)/((m:ℝ)+2)

lemma wedge_primitive_deriv(m:ℕ)(r:ℝ):
 HasDerivAt (wedgePrimitive m) (wedgeDensity m r) r:=by
 have D:=(((Real.hasDerivAt_cos r).pow (2*m+2)).div_const ((m:ℝ)+1)).sub
         (((Real.hasDerivAt_cos r).pow (2*m+4)).div_const ((m:ℝ)+2))
 have H:HasDerivAt (wedgePrimitive m) _ r:=D
 convert H using 1
 unfold wedgeDensity
 rw [show 2*m+2-1=2*m+1 by omega,show 2*m+4-1=(2*m+1)+2 by omega,pow_add (Real.cos r) (2*m+1) 2]
 push_cast
 generalize Real.cos r^(2*m+1)=u
 field_simp [show (m:ℝ)+1≠0 by positivity,show (m:ℝ)+2≠0 by positivity]
 rw [pow_succ (Real.sin r) 2,show Real.sin r^2=1-Real.cos r^2 by linarith [Real.sin_sq_add_cos_sq r] ]
 ring

theorem true_radial_wedge_integral(m:ℕ):
 (∫r in (0:ℝ)..(Real.pi/2),wedgeDensity m r)= -1/(((m:ℝ)+1)*((m:ℝ)+2)):=by
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>wedge_primitive_deriv m r)
   (by apply Continuous.intervalIntegrable;unfold wedgeDensity;fun_prop)]
 unfold wedgePrimitive
 simp [Real.cos_pi_div_two,Real.cos_zero,show 2*m+2≠0 by omega,show 2*m+4≠0 by omega]
 field_simp [show (m:ℝ)+1≠0 by positivity,show (m:ℝ)+2≠0 by positivity] <;>ring

open AdS5CFT4.Protected.GiantFluct (S3 s3Area actual_s3_area)
def integratedWedge(m:ℕ):ℝ:=
 ∫r in (0:ℝ)..(Real.pi/2),∫_:S3,wedgeDensity m r ∂s3Area

theorem true_space_wedge_integral(m:ℕ):
 integratedWedge m= -2*Real.pi^2/(((m:ℝ)+1)*((m:ℝ)+2)):=by
 unfold integratedWedge
 simp_rw [integral_const,actual_s3_area,smul_eq_mul,intervalIntegral.integral_const_mul,
   true_radial_wedge_integral]
 ring

#print axioms measured_spatial_wedge
#print axioms true_space_wedge_integral
end AdS5CFT4.Protected.GlobalTwoForm

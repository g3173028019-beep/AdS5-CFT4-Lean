import AdS5CFT4.Localization.DInstantonLaplacian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! # True linking S⁹ flux of the D-instanton
A small coordinate sphere surrounds the localized source. The flux uses
the densitized inverse metric, giving a finite coefficient independent of
the source height. No delta coefficient is put into the differential equation. -/
open Real Filter Matrix Finset MeasureTheory Metric Set
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DInstantonLink
open DInstantonCoordinates DInstantonLaplacian DInstantonFluxJet
abbrev E:=EuclideanSpace ℝ I
abbrev Nine:=sphere (0:E) 1
abbrev surface:Measure Nine:=(MeasureTheory.volume:Measure E).toSphere
def ray (a:X) (r:ℝ) (n:Nine):X:=fun i ↦a i+r*n.val i
def innerT (x:X) (n:Nine):=∑i,w i*x i*n.val i
def normal (a:X) (r:ℝ) (n:Nine):=r^9*∑i,n.val i*current (green a) i (ray a r n)
theorem unit (n:Nine):(∑i,n.val i^2)=1 := by
  rw [←EuclideanSpace.real_norm_sq_eq,mem_sphere_zero_iff_norm.mp n.property,one_pow]
theorem area : surface.real univ=π^5/12 := by
  rw [Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (show Module.finrank ℝ E=2*5 by simp [E,I]) _ _]
  norm_num [E,I,Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^5/120)]
  <;>ring
theorem radius (a:X) (r:ℝ) (n:Nine):q a (ray a r n)=r^2 := by
  simp only [q,form,ray,add_sub_cancel_left,mul_pow,one_mul,←Finset.mul_sum,unit,mul_one]
@[simp] theorem ray0 (a:X) (n:Nine):ray a 0 n=a := by ext i;simp [ray]
theorem normal_regular {a:X} {r:ℝ} (n:Nine) (hr:r≠0) (Hs:s (ray a r n)≠0):
    normal a r n=s a^2*(4*r*innerT (ray a r n) n/(s (ray a r n))^3-8/(s (ray a r n))^2) := by
  let B:=ray a r n
  let u:=s B
  have U:u≠0:=Hs
  have d (i:I):dq a B i=2*r*n.val i:=by dsimp [B,dq,ray];ring
  have H (i:I):n.val i*current (green a) i B=s a^2*(
      (4/(u^3*r^8))*(w i*B i*n.val i)-(8/(u^2*r^9))*n.val i^2) := by
    rw [value Hs (by rw [radius];exact pow_ne_zero 2 hr) i,d];unfold flux
    change n.val i*(s a^2*(2*ds B i/(u^3*(q a B)^4)-4*(2*r*n.val i)/(u^2*(q a B)^5)))=_
    rw [show q a B=r^2 from radius a r n];unfold ds
    field_simp [hr,U] <;>ring
  change r^9*(∑i,n.val i*current (green a) i B)=s a^2*(4*r*innerT B n/u^3-8/u^2)
  simp_rw [H,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,unit]
  unfold innerT;field_simp [hr,U] <;>ring
#print axioms normal_regular
end AdS5CFT4.Localization.DInstantonLink

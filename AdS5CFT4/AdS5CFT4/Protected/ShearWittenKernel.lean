import AdS5CFT4.Protected.ShearChordPlaneMass
import AdS5CFT4.Protected.ShearChordPointSource
import AdS5CFT4.Protected.ShearSourceResolved
/-! # The actual shear exchange vertices and physical two-plane propagator
The propagator's arbitrary point value on the coincident singular diagonal
is represented by zero, not by a finite physical coincident Green value. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearWitten
open Real Filter Set MeasureTheory Contact ShearSlice EinsteinShear
structure Pair where
  a:Plane
  b:Plane
  x:Plane
  nonzero:V a b≠0
namespace Pair
def p (v:Pair):=d2 v.a v.b
def leg (v:Pair) (z:ℝ) (u:Plane):=profile v.p z v.x u
lemma p_pos (v:Pair):0<v.p:=by
  by_contra! H
  have Z:(v.a.1-v.b.1)^2+(v.a.2-v.b.2)^2≤0:=H
  have A:v.a.1=v.b.1:=by nlinarith only [Z,sq_nonneg (v.a.2-v.b.2),sq_nonneg (v.a.1-v.b.1)]
  apply v.nonzero
  change -48*π^2*BF.normC^2*(v.a.1-v.b.1)*(v.a.2-v.b.2)=0;rw [A];ring
lemma leg_pos (v:Pair) {z:ℝ} (hz:0<z) (u:Plane):0 < v.leg z u:=profile_pos v.p_pos.le hz ..
lemma leg_mass (v:Pair) {z:ℝ} (hz:0<z):(∫ u,v.leg z u)=shapeZ v.p z:=total_profile v.a v.b v.x v.nonzero hz
lemma read (v:Pair) {z:ℝ} (hz:0<z) (u:Plane):actual z v.a v.b v.x u=V v.a v.b*v.leg z u:=vertex_shape _ _ _ _ v.nonzero hz
lemma shp (v:Pair) {z:ℝ} (hz:0<z):0 < shapeZ v.p z:=by
  have E:shapeZ v.p z=z*mean 4 v.p (z^2):=by unfold shapeZ mean;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with t;unfold shape factor tag massShift;ring
  rw [E];exact mul_pos hz (mean_pos v.p_pos.le (sq_pos_of_pos hz) _)
lemma leg_L1 (v:Pair) {z:ℝ} (hz:0<z):Integrable (v.leg z):=by apply Integrable.of_integral_ne_zero;rw [leg_mass v hz];exact (v.shp hz).ne'
lemma leg_bound (v:Pair) {z:ℝ} (hz:0<z) (u:Plane):v.leg z u≤(4/(π*z^2))*shapeZ v.p z:=uniform_bound v.p_pos.le hz _ _
lemma leg_meas (v:Pair):Measurable (Function.uncurry v.leg):=by
  have M:Measurable (fun x:ℝ×ℝ=>factor 5 v.p x.1 x.2):=by unfold factor tag massShift;fun_prop
  have C:StronglyMeasurable (mean 5 v.p):=M.stronglyMeasurable.integral_prod_right'
  unfold Function.uncurry leg profile d2;fun_prop (disch:=first| exact C.measurable)
end Pair

def prop (z r:ℝ) (u:Plane):=if (z-r)^2+n2 u=0 then 0 else ShearChord.K z r u.1 u.2
lemma prop_meas:Measurable (fun x:(ℝ×ℝ)×Plane=>prop x.1.1 x.1.2 x.2):=by
  unfold prop
  apply Measurable.ite
  · exact (measurableSet_singleton (0:ℝ)).preimage (show Measurable (fun a:(ℝ×ℝ)×Plane=>(a.1.1-a.1.2)^2+n2 a.2) by unfold n2;fun_prop)
  · exact measurable_const
  · unfold ShearChord.K ShearChord.F ShearChord.d ShearChord.chord;fun_prop
lemma proper {z r:ℝ} (hz:0<z) (hr:0<r) {u:Plane} (U:u≠0):0<prop z r u:=by
  have n:0<n2 u:=by
    by_contra! e;unfold n2 at e
    apply U;ext <;> dsimp <;> nlinarith only [e,sq_nonneg u.1,sq_nonneg u.2]
  have A:0<(z-r)^2+n2 u:=by positivity
  have det:0<(z-r)^2+u.1^2+u.2^2:=by dsimp [n2] at n;nlinarith only [n,sq_nonneg (z-r)]
  rw [prop,if_neg A.ne',ShearChord.K];have C:=ShearChord.Fpos (ShearChord.chord_pos hz hr det);positivity
lemma nonnegative {z r:ℝ} (hz:0<z) (hr:0<r) (u:Plane):0≤prop z r u:=by
  rcases eq_or_ne u 0 with h|h
  · subst u;by_cases e:z=r
    · subst r;simp [prop,n2]
    · have A:0<(z-r)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr e)
      have F:=ShearChord.Fpos (ShearChord.chord_pos (u:=0) (t:=0) hz hr (by simpa using A))
      simp [prop,n2,sub_ne_zero.mpr e,ShearChord.K];positivity
  · exact (proper hz hr h).le
theorem translated_mass {z r:ℝ} (hz:0<z) (hr:0<r) (x:Plane):
    (∫ u:Plane,prop z r (u-x))=green z r:=by
  rw [integral_sub_right_eq_self,←ShearChord.exact_zero_mode hz hr]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:Plane)] with u hu
  unfold prop;split_ifs with A
  · have eh:=proper hz hr hu;rw [prop,if_pos A] at eh;exact False.elim (lt_irrefl 0 eh)
  · rfl
lemma translated_L1 {z r:ℝ} (hz:0<z) (hr:0<r) (x:Plane):Integrable (fun u:Plane=>prop z r (u-x)):=by
  apply Integrable.of_integral_ne_zero;rw [translated_mass hz hr];exact (green_pos hz hr).ne'
end AdS5CFT4.Protected.Witten.ShearWitten
#print axioms AdS5CFT4.Protected.Witten.ShearWitten.translated_mass

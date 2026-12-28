import AdS5CFT4.Protected.BFExchangeBulkGreen
import AdS5CFT4.Protected.BFGreenAngle
import AdS5CFT4.Protected.BFSourceResponse
/-! # Invariant closed form of the same two-vertex BF Green function
No guessed propagator normalization: this simplifies the actual symmetric
angular integral obtained from the normalized six-dimensional Green measure.
Its ordinary boundary trace is the separately log-source-normalized BF leg. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact Four
open scoped Topology

private lemma scale_sqrt {a b:ℝ} (ha:0<a) (hb:0<b) :
    π/b^2*((a/b)^(-(3/2:ℝ))+(a/b)^(-(1/2:ℝ)))=π*(a+b)/(a*b*sqrt (a*b)) := by
  have hm:0<a/b:=div_pos ha hb
  rw [show -(3/2:ℝ)= -(1/2:ℝ)-1 by norm_num,rpow_sub_one hm.ne',rpow_neg hm.le,
    ←sqrt_eq_rpow,sqrt_div ha.le,sqrt_mul ha.le]
  have hb':sqrt b≠0:=(sqrt_pos_of_pos hb).ne'
  have ha':sqrt a≠0:=(sqrt_pos_of_pos ha).ne'
  field_simp [ha.ne',hb.ne',ha',hb'] <;> nlinarith [sq_sqrt hb.le]

theorem angular_explicit {A B:ℝ} (h:0<A-B) (j:0<A+B):
    (∫ θ in Ioo (-π) π,((A-B*cos θ)^2)⁻¹)=2*π*A/((A^2-B^2)*sqrt (A^2-B^2)) := by
  rw [angular_scaled h j,scale_sqrt h j,show (A-B)*(A+B)=A^2-B^2 by ring,
    show A-B+(A+B)=2*A by ring];ring

def E (z r:ℝ) (u v:E4):=r^2+z^2+dist v u^2
def B (z r:ℝ):=2*r*z
def discriminant (z r:ℝ) (u v:E4):=(E z r u v)^2-(B z r)^2

private lemma gaps {z r:ℝ} (hz:0<z) (hr:0<r) {u v:E4} (hd:z≠r ∨ u≠v) :
    0<E z r u v-B z r ∧ 0<E z r u v+B z r := by
  unfold E B
  constructor
  · rcases hd with d|d
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr d),sq_nonneg (dist v u)]
    · nlinarith [sq_nonneg (z-r),sq_pos_of_pos (dist_pos.mpr d.symm)]
  · positivity

theorem green_closed {z r:ℝ} (hz:0<z) (hr:0<r) {u v:E4} (hd:z≠r ∨ u≠v) :
    green z u r v=(z*r)^2*E z r u v/(2*π^2*discriminant z r u v*sqrt (discriminant z r u v)) := by
  obtain ⟨h,j⟩:=gaps hz hr hd
  have eq (θ:ℝ):gap z r u v θ=E z r u v-B z r*cos θ:=by unfold gap E B;ring
  unfold green;simp_rw [eq];rw [angular_explicit h j]
  unfold discriminant;field_simp [pi_ne_zero] <;> ring

private def reduced (z r:ℝ) (u v:E4):=z^2*E z r u v/
      (2*π^2*discriminant z r u v*sqrt (discriminant z r u v))

theorem boundary_leg {z:ℝ} (hz:0<z) (u v:E4) :
    Tendsto (fun r:ℝ=>green z u r v/r^2) (𝓝[>] 0) (𝓝 (BF.propagator z (dist u v^2))) := by
  let A:=z^2+dist v u^2
  have hA:0<A:=by unfold A;positivity
  have G:discriminant z 0 u v=A^2:=by unfold discriminant E B A;ring
  have V:E z 0 u v=A:=by unfold E A;ring
  have hD:discriminant z 0 u v≠0:=by rw [G];positivity
  have hs:sqrt (discriminant z 0 u v)≠0:=by rw [G,sqrt_sq hA.le];exact hA.ne'
  have C1:ContinuousAt (fun r=>z^2*E z r u v) 0:=by unfold E;fun_prop
  have C2:ContinuousAt (fun r=>2*π^2*discriminant z r u v*sqrt (discriminant z r u v)) 0:=by
    unfold discriminant E B;fun_prop
  have C:ContinuousAt (fun r=>reduced z r u v) 0:=C1.div C2
    (mul_ne_zero (mul_ne_zero (by positivity:2*π^2≠0) hD) hs)
  have val:reduced z 0 u v=BF.propagator z (dist u v^2):=by
    unfold reduced BF.propagator;rw [G,V,sqrt_sq hA.le,dist_comm u v]
    change z^2*A/(2*π^2*A^2*A)=z^2/(2*π^2)*A⁻¹^2
    field_simp [hA.ne'] <;> ring
  rw [← val]
  apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (α:=ℝ) (Iio_mem_nhds hz))] with r hr hIZ
  have hr':0<r:=hr
  rw [green_closed hz hr' (Or.inl (ne_of_lt hIZ).symm)]
  unfold reduced;field_simp [hr'.ne'] <;> ring
end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.green_closed
#print axioms AdS5CFT4.Protected.Witten.BFExchange.boundary_leg

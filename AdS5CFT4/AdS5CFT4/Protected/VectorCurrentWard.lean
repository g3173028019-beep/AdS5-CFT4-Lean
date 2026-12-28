import AdS5CFT4.Protected.VectorExchangeBoundary
import AdS5CFT4.Protected.BFCriticalDictionary
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! # The R-current charge read by a physical linking three-sphere
For two source-normalized scalar legs the canonical gauge flux through a
sphere linking one boundary insertion is exactly ± its previously measured
two-point coefficient. This is a Ward test, not a fit of a cubic coupling.
The sphere is the actual Euclidean E⁴ unit sphere with surface area 2π². -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange
open Real MeasureTheory Set Filter Metric
open scoped Topology
abbrev Sphere := sphere (0:E4) 1
abbrev Ω := (volume:Measure E4).toSphere
private def point (a:E4) (r:ℝ) (o:Sphere):=a+r • (o:E4)
private def angle (a b:E4) (o:Sphere):=∑ i:Fin 4,(o:E4) i*(a i-b i)
private lemma norm1 (o:Sphere):‖(o:E4)‖=1:=mem_sphere_zero_iff_norm.mp o.2
private lemma unit (o:Sphere):(∑ i:Fin 4,(o:E4) i^2)=1:=by
  have H:=congrArg (fun t:ℝ=>t^2) (norm1 o)
  rw [EuclideanSpace.real_norm_sq_eq] at H
  simpa using H
private lemma radius (a:E4) {r:ℝ} (hr:0<r) (o:Sphere):dist (point a r o) a=r:=by
  rw [point,dist_eq_norm,add_sub_cancel_left,norm_smul,norm1,Real.norm_of_nonneg hr.le,mul_one]

private lemma qpoint (a b:E4) (r:ℝ) (o:Sphere) : dist (point a r o) b^2 =
    dist a b^2+2*r*angle a b o+r^2 := by
  have E (i:Fin 4): (point a r o i-b i)^2=(a i-b i)^2+2*r*((o:E4) i*(a i-b i))+r^2*(o:E4) i^2 :=by
    simp [point,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum,unit,mul_one];rfl

/-- Outward unit normal in a flat boundary frame and the ordinary r³ Jacobian. -/
def normal (a b:E4) (r:ℝ) (o:Sphere):=r^3*∑ i:Fin 4,(o:E4) i*Bdry3 (point a r o) a b i
private def smoothFlux (a b:E4) (r:ℝ) (o:Sphere):=
  -(dist a b^2+r*angle a b o)/(dist a b^2*(max (dist a b^2/8) (dist (point a r o) b^2))^2)

private lemma reduced {a b:E4} (d:a≠b) {r:ℝ} (hr:0<r) (hi:r<dist a b/2) (o:Sphere):
    normal a b r o=smoothFlux a b r o:=by
  let x:=point a r o
  let p:=dist a b^2
  let L:=dist x b^2
  let m:=angle a b o
  have dm:0<dist a b:=dist_pos.mpr d
  have D:=dist_triangle a x b
  have R:dist x a=r:=radius a hr o
  rw [dist_comm a x,R] at D
  have LB:dist a b/2<dist x b:=by linarith
  have hL:0<L:=by unfold L;exact sq_pos_of_pos (by linarith)
  have hp:0<p:=by unfold p;positivity
  have M:p/8≤L:=by unfold p L;nlinarith [sq_nonneg (dist x b-dist a b/2),mul_nonneg (by linarith : 0≤dist x b-dist a b/2) dm.le]
  have xcoord (i:Fin 4):x i=a i+r*(o:E4) i:=by simp [x,point,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have one (i:Fin 4):(o:E4) i*Bdry3 x a b i=
      (1/(p*r^2*L))*(((r/L-1/r)*(o:E4) i^2)+(1/L)*((o:E4) i*(a i-b i))) :=by
    unfold Bdry3;rw [R,xcoord];change _=1/(dist a b^2*r^2*dist x b^2)*_
    change _=1/(p*r^2*L)*((r/L-1/r)*(o:E4) i^2+1/L*((o:E4) i*(a i-b i)))
    unfold p L;field_simp [hr.ne',dm.ne',(show 0<dist x b by linarith).ne'] <;> ring
  change r^3*(∑ i,(o:E4) i*Bdry3 x a b i)= -(p+r*m)/(p*(max (p/8) L)^2)
  rw [max_eq_right M];simp_rw [one,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,unit]
  change r^3*(1/(p*r^2*L)*((r/L-1/r)*1+1/L*m))=_
  have H:L=p+2*r*m+r^2:=qpoint a b r o
  field_simp [hr.ne',hp.ne',hL.ne'];linear_combination -H

private lemma smooth_cont {a b:E4} (d:a≠b) :
    Continuous (fun T:ℝ×Sphere=>smoothFlux a b T.1 T.2):=by
  have D:0<dist a b^2/8:=by have:=dist_pos.mpr d;positivity
  have M (x:ℝ):max (dist a b^2/8) x≠0:=(D.trans_le (le_max_left ..)).ne'
  unfold smoothFlux point angle
  fun_prop (disch:=first | exact fun x=>mul_ne_zero (pow_ne_zero _ (dist_pos.mpr d).ne') (pow_ne_zero _ (M _)) | positivity)

theorem sphere_area : Ω.real univ=2*π^2:=by
  rw [Measure.toSphere_real_apply_univ,show Module.finrank ℝ E4=4 by simp [E4,E],Contact.ball4_real (0:E4) zero_lt_one]
  norm_num;ring

theorem linking_Ward {a b:E4} (d:a≠b):
    Tendsto (fun r=>BF.normC^2*(∫ o:Sphere,normal a b r o ∂Ω)) (𝓝[>] (0:ℝ))
      (𝓝 (-BF.normC/(dist a b)^4)):=by
  have C:Continuous (fun r=>∫ o:Sphere,smoothFlux a b r o ∂Ω):=by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ:=Ω) (f:=fun r o=>smoothFlux a b r o) (smooth_cont d) (s:=univ) isCompact_univ
  have h:(0:ℝ)<dist a b^2:=sq_pos_of_pos (dist_pos.mpr d)
  have at0 (o:Sphere):smoothFlux a b 0 o= -(dist a b^2)⁻¹^2:=by
    simp only [smoothFlux,point,zero_smul,add_zero,zero_mul]
    rw [max_eq_right (by linarith)];field_simp [h.ne'] <;> ring
  have E:BF.normC^2*(∫ o:Sphere,smoothFlux a b 0 o ∂Ω)= -BF.normC/dist a b^4:=by
    simp_rw [at0];rw [integral_const,sphere_area,smul_eq_mul];unfold BF.normC
    field_simp [pi_ne_zero,(dist_pos.mpr d).ne'] <;> ring
  rw [←E];apply (tendsto_const_nhds.mul (C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (α:=ℝ) (Iio_mem_nhds (half_pos (dist_pos.mpr d))))] with r hr hi
  simp_rw [reduced d hr hi]

theorem flip_current (a b u:E4) (j:Fin 4):Bdry3 u a b j= -Bdry3 u b a j:=by
  unfold Bdry3;rw [dist_comm a b];ring

end AdS5CFT4.Protected.Witten.VectorExchange
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.linking_Ward

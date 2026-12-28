import AdS5CFT4.Localization.DInstantonLaplacian
import AdS5CFT4.Localization.BPSTDictionary
import AdS5CFT4.Moduli.D3Flux
/-! # Actual AdS₅×S⁵ product points in the ten-dimensional chart
The cosine between the point's internal unit vector and the source is
not smeared out. The chart metric pulls back to the product metric for
any tangent on the unit sphere. The full source distance is determined
before the near-boundary expansion is taken. -/
open Real Filter Matrix Finset
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DInstantonProduct
open AdS5CFT4.Protected.Witten AdS5CFT4.Moduli DInstantonCoordinates DInstantonLaplacian
def point (a:E4) (r:ℝ) (v:FiveSphere):X:=Sum.elim (fun i ↦a i) (fun j ↦r*v.val j)
def cosAngle (v u:FiveSphere):=transverseDot v.val u.val
def A (a x:E4) (ρ:ℝ):=dist a x^2+ρ^2
def den (A b z:ℝ):=A-2*b*z+z^2
theorem unit_sq (v:FiveSphere) : (∑j,v.val j^2)=1 := by
  change transverseSq v.val=1;rw [transverseSq_norm,norm_eq_of_mem_sphere v,one_pow]
theorem transverse_size (a:E4) (r:ℝ) (v:FiveSphere):s (point a r v)=r^2 := by
  simp only [s,form,w,point,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,one_mul,Finset.sum_const_zero,
    zero_add,mul_pow,←Finset.mul_sum,unit_sq,mul_one]
theorem source_distance (a x:E4) (ρ z:ℝ) (ν ω:FiveSphere) :
    q (point a ρ ν) (point x z ω)=den (A a x ρ) (ρ*cosAngle ω ν) z := by
  have B:(∑i:Fin 4,(x i-a i)^2)=dist a x^2 := BPSTDictionary.distance a x
  have E (j:Fin 6):(z*ω.val j-ρ*ν.val j)^2=z^2*ω.val j^2+ρ^2*ν.val j^2-(2*z*ρ)*(ω.val j*ν.val j) := by ring
  simp only [q,form,point,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,one_mul,B,E,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.mul_sum,unit_sq,mul_one,den,A,cosAngle,transverseDot];ring
def chartVel (v:E4) (dr r:ℝ) (ω:FiveSphere) (u:D3Transverse):X :=
  Sum.elim (fun i ↦v i) (fun j ↦dr*ω.val j+r*u j)
theorem metric_pullback (a v:E4) {r:ℝ} (hr:r≠0) (dr:ℝ) (ω:FiveSphere) (u:D3Transverse)
    (tangent:transverseDot ω.val u=0) :
    (∑i,∑j,metric (point a r ω) i j*chartVel v dr r ω u i*chartVel v dr r ω u j)=
       ((∑i,v i^2)+dr^2)/r^2+transverseSq u := by
  have E (j:Fin 6):(dr*ω.val j+r*u j)^2=dr^2*(ω.val j)^2+r^2*(u j)^2+(2*dr*r)*(ω.val j*u j) := by ring
  have M (i:I):(∑j,metric (point a r ω) i j*chartVel v dr r ω u i*chartVel v dr r ω u j)=
      (chartVel v dr r ω u i)^2/r^2 := by
    simp [metric,Matrix.diagonal_apply,transverse_size,ite_mul,sq];ring
  simp_rw [M]
  simp only [←Finset.sum_div,Fintype.sum_sum_type,chartVel,Sum.elim_inl,Sum.elim_inr,E,Finset.sum_add_distrib,
    ←Finset.mul_sum,unit_sq,mul_one]
  unfold transverseDot at tangent;unfold transverseSq;rw [tangent];field_simp [hr];ring
theorem chart_green (a x:E4) (ρ z:ℝ) (ν ω:FiveSphere):
    green (point a ρ ν) (point x z ω)=ρ^4*z^4/(den (A a x ρ) (ρ*cosAngle ω ν) z)^4 := by
  rw [green,transverse_size,transverse_size,source_distance];unfold DInstantonFluxJet.f;ring
#print axioms metric_pullback
#print axioms chart_green
end AdS5CFT4.Localization.DInstantonProduct

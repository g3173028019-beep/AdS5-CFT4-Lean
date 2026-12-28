import AdS5CFT4.Gauge.NonAbelianWilsonVariation

/-! Genuine Duhamel insertion of a smooth electric smear: the path
transport on either side of J remains ordered. A true Banach-valued
integral of V J U determines the opposite-direction Wilson line
derivative. No commutative exponential or pointwise delta function
is substituted for it. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonAbelianWilson
open Set Filter MeasureTheory
open scoped Topology Interval
variable {A:Type*}[NormedRing A][NormedAlgebra ℝ A][CompleteSpace A]

def insertion (B J:ℝ→A)(ε s:ℝ):A:=
  ∫t in (0:ℝ)..s,V (shifted B J ε) t*J t*U (shifted B J ε) t

theorem actual_integrated_response {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J)
    {s:ℝ}(hs:0≤s)(ε:ℝ):
    V (shifted B J ε) s*WU B J ε s=insertion B J ε s:=by
  let C:=shifted_cont CB CJ ε
  have D (t:ℝ)(ht:t∈Icc 0 s):HasDerivWithinAt
      (fun t=>V (shifted B J ε) t*WU B J ε t)
      (V (shifted B J ε) t*J t*U (shifted B J ε) t) (Icc 0 s) t:=by
    apply ((actual_reverse C hs ht).mul (actual_U_response CB CJ hs ht ε)).congr_deriv
    noncomm_ring
  have C1:ContinuousOn (fun t=>V (shifted B J ε) t*J t*U (shifted B J ε) t) (Icc 0 s):=
    ((actual_reverse_cont C hs).mul CJ.continuousOn).mul (actual_forward_cont C hs)
  have Ci:IntervalIntegrable (fun t=>V (shifted B J ε) t*J t*U (shifted B J ε) t)
      MeasureTheory.volume 0 s:=by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hs]
  have E:=intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
    (fun t ht=>(D t ht).continuousWithinAt)
    (fun t ht=>(D t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.hasDerivWithinAt)
    Ci
  unfold insertion
  rw [E,(response_initial B J ε).1,mul_zero,sub_zero]

theorem actual_ordered_U_jet {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J)
    {s:ℝ}(hs:0≤s)(ε:ℝ):
    HasDerivAt (fun ε=>U (shifted B J ε) s)
      (U (shifted B J ε) s*insertion B J ε s) ε:=by
  apply (actual_U_parameter CB CJ hs ε).congr_deriv
  rw [←actual_integrated_response CB CJ hs ε,←mul_assoc,
    (actual_inverse (shifted_cont CB CJ ε) hs ⟨hs,le_rfl⟩).2,one_mul]

theorem actual_ordered_V_jet {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J)
    {s:ℝ}(hs:0≤s)(ε:ℝ):
    HasDerivAt (fun ε=>V (shifted B J ε) s)
      (-(insertion B J ε s*V (shifted B J ε) s)) ε:=by
  apply (actual_V_parameter CB CJ hs ε).congr_deriv
  rw [actual_inverse_jet CB CJ hs ε,actual_integrated_response CB CJ hs ε]

theorem physical_electric_insertion {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J)
    {s:ℝ}(hs:0≤s):
    HasDerivAt (fun ε=>V (shifted B J ε) s)
      (-((∫t in (0:ℝ)..s,V B t*J t*U B t)*V B s)) 0:=by
  have h:shifted B J 0=B:=by funext t;simp [shifted]
  simpa only [insertion,h] using actual_ordered_V_jet CB CJ hs 0

#print axioms actual_integrated_response
#print axioms actual_ordered_U_jet
#print axioms physical_electric_insertion
end AdS5CFT4.Gauge.NonAbelianWilson

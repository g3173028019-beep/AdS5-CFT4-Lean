import AdS5CFT4.Gauge.MagneticShearConnection
/-! Reuse the actual previously checked Killing two-form/Einstein
identity, and derive the inverse metric compatibility and connection
trace directly for general symmetric coordinate first jets. These
are metric algebra, not an Einstein equation or gauge-response
condition. This allows a stationary shear with arbitrary radial
background and no assumptions on equal charges. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open AdS5CFT4.Gauge.VectorKomar
open AdS5CFT4.Gauge.MagneticShear.Connection
open scoped BigOperators

theorem connection_trace {ι:Type}[Fintype ι](g:Metric ι)(d:ι→Metric ι)
    (gs:∀i j,g i j=g j i)(ds:∀a i j,d a i j=d a j i)(a:ι):
    tr (levi g d) a=(∑k,∑l,g k l*d a k l)/2:=by
  unfold tr levi
  rw [←Finset.sum_div]
  congr 1
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have E:(∑k,∑l,g k l*d k a l)=(∑k,∑l,g k l*d l k a):=by
    rw [Finset.sum_comm (f:=fun k l=>g k l*d k a l)]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [gs l k,ds l a k]
  rw [E]
  ring

theorem actual_inverse_compatibility {ι:Type}[Fintype ι](g:Metric ι)(d:ι→Metric ι)
    (gs:∀i j,g i j=g j i)(ds:∀a i j,d a i j=d a j i)(a b j:ι):
    dInv g (levi g d) a b j= -(∑k,∑l,g b l*d a k l*g k j):=by
  have A:(∑k,levi g d b a k*g k j)=
    (∑k,∑l,g b l*g k j*(d a k l+d k a l-d l a k))/2:=by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    unfold levi
    rw [div_mul_eq_mul_div,Finset.sum_mul]
    have E:(∑l,g b l*(d a k l+d k a l-d l a k)*g k j)=
      ∑l,g b l*g k j*(d a k l+d k a l-d l a k):=by
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [E]
  have B:(∑k,levi g d j a k*g b k)=
    (∑k,∑l,g b l*g k j*(d a k l+d l a k-d k a l))/2:=by
    have E:(∑k,levi g d j a k*g b k)=
      (∑k,∑l,g j l*g b k*(d a k l+d k a l-d l a k))/2:=by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      unfold levi
      rw [div_mul_eq_mul_div,Finset.sum_mul]
      have R:(∑l,g j l*(d a k l+d k a l-d l a k)*g b k)=
        ∑l,g j l*g b k*(d a k l+d k a l-d l a k):=by
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [R]
    rw [E,Finset.sum_comm (f:=fun k l=>g j l*g b k*(d a k l+d k a l-d l a k))]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [gs j k,ds a l k]
    ring
  unfold dInv
  rw [A,B]
  let U:ι→ι→ℝ:=fun k l=>g b l*g k j*(d a k l+d k a l-d l a k)
  let V:ι→ι→ℝ:=fun k l=>g b l*g k j*(d a k l+d l a k-d k a l)
  have S:(∑k,∑l,(U k l+V k l))=2*(∑k,∑l,g b l*d a k l*g k j):=by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp [U,V]
    ring
  simp only [Finset.sum_add_distrib] at S
  change -((∑k,∑l,U k l)/2)-(∑k,∑l,V k l)/2=_
  linarith
#print axioms connection_trace
#print axioms actual_inverse_compatibility
end AdS5CFT4.Gauge.STUDC

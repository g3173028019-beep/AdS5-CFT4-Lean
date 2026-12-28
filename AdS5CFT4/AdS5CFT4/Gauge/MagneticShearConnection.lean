import AdS5CFT4.Gauge.MagneticShearMetric
/-! # Connection-level Killing identity with no skewness input
For an inverse metric G and the first coordinate derivatives of a symmetric
metric in a translationally invariant fibre y, compute Γ from its definition.
Its raised fibre curl is the actual exterior derivative; the adapted mixed
Ricci divergence identity follows without imposing an Einstein equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Connection
open VectorKomar
variable {ι:Type} [Fintype ι]
def levi (g:Metric ι) (d:ι→Metric ι) (a j k:ι):ℝ:=
  (∑l,g a l*(d j k l+d k j l-d l j k))/2
def exterior (d:ι→Metric ι) (y a b:ι):=d a b y-d b a y
def raised (g:Metric ι) (d:ι→Metric ι) (y a b:ι):=∑k,g a k*∑j,g b j*exterior d y k j
theorem actual_raised (g:Metric ι) (d:ι→Metric ι) (y a b:ι)
    (sym:∀i j k,d i j k=d i k j) (kill:∀j k,d y j k=0):
    -2*mixed g (levi g d) y b a=raised g d y a b:=by
  simp only [mixed,levi,kill,add_zero,raised,exterior]
  have F (j k:ι):d j y k-d k j y= -(d k j y-d j k y):=by rw [sym j y k];ring
  rw [Finset.mul_sum];simp_rw [div_eq_mul_inv]
  calc ∑j,-2*(g b j*((∑k,g a k*(d j y k-d k j y))*(2:ℝ)⁻¹))=
      ∑j,∑k,g a k*(g b j*(d k j y-d j k y)):=by
        apply Finset.sum_congr rfl;intro j _
        simp_rw [show ∀k,g a k*(g b j*(d k j y-d j k y))=(-g b j)*(g a k*(d j y k-d k j y)) by intro k;rw [F j k];ring]
        rw [←Finset.mul_sum];ring
       _ = _ :=by rw [Finset.sum_comm];simp_rw [Finset.mul_sum]

theorem curl_skew (g:Metric ι) (d:ι→Metric ι) (y a b:ι):raised g d y a b= -raised g d y b a:=by
  unfold raised exterior;simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i j=>g a i*(g b j*(d i j y-d j i y)))]
  simp only [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _;ring

theorem from_metric_jets (g:Metric ι) (d:ι→Metric ι) (D:ι→Conn ι) (y b:ι)
    (sym:∀i j k,d i j k=d i k j) (kill:∀j k,d y j k=0):
    divergence g (levi g d) D y b= -2*∑j,g b j*ricci (levi g d) D y j:=by
  apply killing_divergence
  · intro i j k;unfold levi;congr 1;apply Finset.sum_congr rfl;intro l _;rw [sym l j k];ring
  · intro a k;have A:=actual_raised g d y a k sym kill;have B:=actual_raised g d y k a sym kill
    have E:=curl_skew g d y a k;linarith
#print axioms actual_raised
#print axioms from_metric_jets
end AdS5CFT4.Gauge.MagneticShear.Connection

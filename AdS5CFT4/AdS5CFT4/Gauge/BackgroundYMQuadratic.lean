import AdS5CFT4.Gauge.BackgroundYMGauge
/-! Aggregate the unintegrated background gauge-fixed Hessian, including the
actual ordered curvature-square sum and the gauge-fixing square. `Q4` is four
times the physical Euclidean quadratic coefficient with g=1. The operator
on the anti-Hermitian tangent space is −D²−2 ad F. -/
namespace AdS5CFT4.Gauge.Background
variable {R:Type*}[CommRing R]{N:ℕ}
variable (p:Chart R)(B a:Connection N R)
local notation "D" => cov p B
local notation "F" => curv p B

def Q4 : R:=-(∑μ,∑ν,(2*pair (F μ ν) (bracket (a μ) (a ν))+
    pair (linCurv p B a μ ν) (linCurv p B a μ ν)))-2*pair (divergence p B a) (divergence p B a)

theorem pair_sum_left {ι:Type*}[Fintype ι](f:ι→Colour N R)(X:Colour N R):
    pair (∑i,f i) X=∑i,pair (f i) X:=by simp [pair,Finset.sum_mul,Matrix.trace_sum]
theorem pair_sum_right {ι:Type*}[Fintype ι](f:ι→Colour N R)(X:Colour N R):
    pair X (∑i,f i)=∑i,pair X (f i):=by simp [pair,Finset.mul_sum,Matrix.trace_sum]

theorem original_quadratic:
    Q4 p B a= - (2*(∑μ,∑ν,(pair (D μ (a ν)) (D μ (a ν))-pair (D μ (a ν)) (D ν (a μ))+
      pair (D ν (a ν)) (D μ (a μ))+pair (F μ ν) (bracket (a μ) (a ν))))):=by
  let K:=fun μ ν=>pair (D μ (a ν)) (D μ (a ν))
  let C:=fun μ ν=>pair (D μ (a ν)) (D ν (a μ))
  have S:(∑μ,∑ν,K ν μ)=(∑μ,∑ν,K μ ν):=Finset.sum_comm
  have H(μ ν:Space):pair (linCurv p B a μ ν) (linCurv p B a μ ν)=K μ ν-2*C μ ν+K ν μ:=by
    unfold linCurv K C
    rw [pair_sub_right,pair_symm (D μ (a ν)-D ν (a μ)) (D μ (a ν)),
      pair_symm (D μ (a ν)-D ν (a μ)) (D ν (a μ)),pair_sub_right,pair_sub_right,
      pair_symm (D ν (a μ)) (D μ (a ν))]
    ring
  unfold Q4 divergence
  have G:(∑μ,∑ν,pair (D μ (a μ)) (D ν (a ν)))=(∑μ,∑ν,pair (D ν (a ν)) (D μ (a μ))):=Finset.sum_comm
  simp_rw [H,pair_sum_left,pair_sum_right]
  rw [G]
  change -(∑μ,∑ν,(2*pair (F μ ν) (bracket (a μ) (a ν))+(K μ ν-2*C μ ν+K ν μ)))-_ =
    -(2*(∑μ,∑ν,(K μ ν-C μ ν+pair (D ν (a ν)) (D μ (a μ))+pair (F μ ν) (bracket (a μ) (a ν)))))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,S]
  ring

theorem actual_vector_operator:
    Q4 p B a=2*((∑μ,∑ν,pair (a ν) (D μ (D μ (a ν))-2 • bracket (F μ ν) (a μ))) +
      (∑μ,∑ν,divTerm p B a μ ν)):=by
  rw [original_quadratic,←mul_neg]
  simp_rw [←Finset.sum_neg_distrib,local_hessian,Finset.sum_add_distrib]
#print axioms original_quadratic
#print axioms actual_vector_operator
end AdS5CFT4.Gauge.Background

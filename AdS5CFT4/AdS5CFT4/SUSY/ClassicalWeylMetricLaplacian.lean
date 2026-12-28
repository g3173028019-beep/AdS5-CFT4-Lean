import AdS5CFT4.SUSY.ClassicalWeylScalar
/-! Original scalar Laplacian in divergence form with the actual
nonconstant conformal volume and inverse metric coefficients.
Show its equality to the row operator obtained by the genuine
smooth matrix product rule. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open AdS5CFT4.Gauge
variable {N:ℕ}
lemma d_weight(μ ν:Space):continuum.partialD μ (w ν)=0:=by
 by_cases H:ν=0 <;>simp [w,lorentzWeight,H,continuum.one']
lemma d_a2(u:Smooth)(μ:Space):
 continuum.partialD μ ((a u)^2)=2*(a u)^2*v u μ:=by
 rw [pow_two,continuum.leibniz,da]
 ring
def metricLap(u:Smooth)(B:Connection N Smooth)(X:C N):C N:=
 (b u)^4 • ∑μ:Space,cov continuum B μ (((a u)^2*w μ) • cov continuum B μ X)
lemma metricLap_row(u:Smooth)(B:Connection N Smooth)(X:C N)(μ:Space):
 cov continuum B μ (((a u)^2*w μ) • cov continuum B μ X)=
 (a u)^2 • (w μ • cov continuum B μ (cov continuum B μ X)+
  (2:Smooth) • ((w μ*v u μ) • cov continuum B μ X)):=by
 rw [cov_product,continuum.leibniz,d_weight,d_a2,mul_zero,add_zero]
 simp only [smul_add,smul_smul]
 module
theorem actual_metricLap(u:Smooth)(B:Connection N Smooth)(X:C N):
 metricLap u B X=(b u)^2 • (d2 B X+(2:Smooth) • vGrad u B X):=by
 unfold metricLap d2 vGrad
 simp_rw [metricLap_row u B X,←Finset.smul_sum,Finset.sum_add_distrib]
 rw [smul_smul]
 have H:(b u)^4*(a u)^2=(b u)^2:=by
  calc _=(b u)^2*(a u*b u)^2:=by ring
       _=_:=by rw [ab,one_pow,mul_one]
 rw [H,Finset.smul_sum]
def curvatureSixth(u:Smooth):Smooth:= -((b u)^2*(boxU u+qU u))
/-- The actual divergence-form gauge Laplacian plus curvature
mass correction from the original conformal scalar equation. -/
theorem actual_conformal_operator(u:Smooth)(B:Connection N Smooth)(X:C N):
 conformalKG u B X=metricLap u B X-curvatureSixth u • X:=by
 rw [actual_metricLap]
 unfold conformalKG curvatureSixth
 rw [smul_add,smul_smul]
 module
#print axioms actual_metricLap
#print axioms actual_conformal_operator
end AdS5CFT4.SUSY.ClassicalWeyl

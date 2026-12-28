import AdS5CFT4.Localization.MassLocalSigned
/-! # Normalized signed local insertion: exact two mass jets
The covariance comes from differentiating the true normalized integral
itself, not from taking logs of a potentially negative chiral readout.
It holds for arbitrary real signed sources and their polynomial products.
-/
noncomputable section
open Real MeasureTheory Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.MassLocal
open MassHessian MassAction

def expect{N:ℕ}(A:Signed N)(s m:ℝ):ℝ:=V A s m/Z N s m
def expectation0{N:ℕ}(A:Signed N):ℝ:=(∫x,A.f x ∂weylMeasure N)/partition N
def curvatureCov{N:ℕ}(A:Signed N)(s:ℝ):ℝ:=
  (∫x,A.f x*MassAction.insert s x ∂weylMeasure N)/partition N-expectation0 A*response N s

@[simp] theorem expect0{N:ℕ}(A:Signed N)(s:ℝ):expect A s 0=expectation0 A:=by simp [expect,expectation0]

theorem expect_derivative{N:ℕ}(A:Signed N)(s:ℝ){m:ℝ}(H:m∈Ioo (-1:ℝ) 1)(P:Z N s m≠0):
    HasDerivAt (expect A s) (V1 A s m/Z N s m-(V A s m/Z N s m)*(Z1 N s m/Z N s m)) m:=by
  apply ((V_derivative A s H).fun_div (dZ N s H) P).congr_deriv
  field_simp [P]

theorem no_linear_mass{N:ℕ}(A:Signed N)(s:ℝ):HasDerivAt (expect A s) 0 0:=by
  have H:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have P:Z N s 0≠0:=by rw [Z_zero];exact (partition_pos N).ne'
  simpa using expect_derivative A s H P

theorem actual_second_derivative{N:ℕ}(A:Signed N)(s:ℝ):
    HasDerivAt (deriv (expect A s)) (curvatureCov A s) 0:=by
  have H:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have P:Z N s 0≠0:=by rw [Z_zero];exact (partition_pos N).ne'
  have E:= dZ N s H
  have J := V_derivative A s H
  have D:=((V1_derivative_zero A s).fun_div E P).fun_sub
    ((J.fun_div E P).fun_mul ((integral_d1 N s).fun_div E P))
  have Hnear: (deriv (expect A s))=ᶠ[𝓝 0]
    (fun m↦V1 A s m/Z N s m-(V A s m/Z N s m)*(Z1 N s m/Z N s m)):=by
    filter_upwards [Ioo_mem_nhds H.1 H.2,E.continuousAt.eventually_ne P] with m hm Pm
    exact (expect_derivative A s hm Pm).deriv
  apply (D.congr_of_eventuallyEq Hnear).congr_deriv
  unfold curvatureCov expectation0 response
  simp only [V_zero,V1_zero,Z_zero,Z1_zero,zero_mul,mul_zero,zero_sub,sub_zero,zero_div]
  field_simp [(partition_pos N).ne'] <;> ring

theorem actual_second{N:ℕ}(A:Signed N)(s:ℝ):
    deriv (deriv (expect A s)) 0=curvatureCov A s:=(actual_second_derivative A s).deriv

#print axioms no_linear_mass
#print axioms actual_second_derivative
end AdS5CFT4.Localization.MassLocal

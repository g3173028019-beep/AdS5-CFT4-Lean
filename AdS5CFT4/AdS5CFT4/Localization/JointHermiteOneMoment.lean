import AdS5CFT4.Localization.JointHermiteProjection
import AdS5CFT4.Localization.MomentLimit
/-! # True one-body scaled moments of the diagonal projection
Obtain the original Weyl single-trace marginal from the actual
ordered-pair sum and the exact projection exchange marginal.
This also identifies the actual diagonal kernel with every
previously proven Wigner-scaled single-trace moment.
-/
noncomputable section
open Real MeasureTheory Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.JointHermite
open HermiteKernel
def scale(N:ℕ):ℝ:=(sqrt N)⁻¹
def diagMoment(N d:ℕ):ℝ:=
  (∫x:ℝ,(scale N*x)^d*kernel N x x ∂stdGaussian)/N

theorem measured_one_moment(n d:ℕ):
    observed n (fun p:ℝ×ℝ↦(scale (n+2)*p.1)^d)=(n+2:ℝ)*(n+1)*scaledMoment (n+2) d:=by
  let N:=n+2
  let u:=scale N
  let f:=fun p:ℝ×ℝ↦(u*p.1)^d
  have F:jointAdmissible N f:=by simpa [f] using monomial_admissible N d 0 u 0
  have I(j:Fin N):Integrable (fun x:cartan N↦(u*x j)^d) (weylMeasure N):=
    marked_integrable n f F j 0
  change observed n f=_
  unfold observed
  have E(x:cartan N):(∑j:Fin N,∑l:Fin (n+1),f (x j,x (j.succAbove l)))=
      (n+1:ℝ)*∑j:Fin N,(u*x j)^d:=by
    simp [f,←mul_sum]
  change (∫x:cartan N,∑j:Fin N,∑l:Fin (n+1),f (x j,x (j.succAbove l)) ∂weylMeasure N)/partition N=_
  simp_rw [E]
  rw [integral_const_mul,integral_finsetSum _ (fun j _↦I j)]
  unfold scaledMoment
  have h:0<(N:ℝ):=by unfold N;positivity
  have P:0<partition N:=partition_pos _
  rw [show (n+2:ℝ)=(N:ℝ) by simp [N]]
  change (n+1:ℝ)*(∑j:Fin N,∫x:cartan N,(u*x j)^d ∂weylMeasure N)/partition N=
    (N:ℝ)*(n+1)*((∑j:Fin N,∫x:cartan N,(x j/sqrt N)^d ∂weylMeasure N)/(N*partition N))
  simp only [u,scale,inv_mul_eq_div]
  field_simp [h.ne',P.ne']

theorem measured_one_projection(n d:ℕ):
    observed n (fun p:ℝ×ℝ↦(scale (n+2)*p.1)^d)=(n+1:ℝ)*(∫x:ℝ,(scale (n+2)*x)^d*kernel (n+2) x x ∂stdGaussian):=by
  let N:=n+2
  let u:=scale N
  let f:=fun p:ℝ×ℝ↦(u*p.1)^d
  have F:jointAdmissible N f:=by simpa [f] using monomial_admissible N d 0 u 0
  have D:=direct_integrable N f F
  have E:=exchange_integrable N f F
  change observed n f=_
  rw [actual_joint_observed n f F]
  have K(p:ℝ×ℝ):f p*pairKernel N p.1 p.2=f p*directKernel N p-f p*exchangeKernel N p:=by
    unfold pairKernel directKernel exchangeKernel
    ring
  change (∫p:ℝ×ℝ,f p*pairKernel N p.1 p.2 ∂plane)=_
  simp_rw [K]
  rw [integral_sub D E]
  have J:∫p:ℝ×ℝ,f p*directKernel N p ∂plane=
      (∫x:ℝ,(u*x)^d*kernel N x x ∂stdGaussian)*N:=by
    simpa [f,diag_mass] using direct_power N d 0 u 0
  rw [J,show (∫p:ℝ×ℝ,f p*exchangeKernel N p ∂plane)=∫x:ℝ,(u*x)^d*kernel N x x ∂stdGaussian from
    exchange_power_x N d u]
  simp only [N,u,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem diagMoment_exact(n d:ℕ):diagMoment (n+2) d=scaledMoment (n+2) d:=by
  have E:=(measured_one_projection n d).symm.trans (measured_one_moment n d)
  have F:(n+1:ℝ)≠0:=by positivity
  have G:(n+2:ℝ)≠0:=by positivity
  unfold diagMoment
  push_cast
  apply (div_eq_iff G).2
  apply mul_left_cancel₀ F
  linarith only [E]

theorem diagMoment_limit(d:ℕ):
    Tendsto (fun n:ℕ↦diagMoment (n+2) d) atTop (𝓝 (semicircle (fun y↦y^d))) :=by
  have H:=(rankMoment_semicircle d).comp (tendsto_add_atTop_nat 2)
  apply H.congr
  intro n
  exact (diagMoment_exact n d).symm
#print axioms diagMoment_exact
#print axioms diagMoment_limit
end AdS5CFT4.Localization.JointHermite

import AdS5CFT4.Localization.OneBoxWeakMeasured
import AdS5CFT4.Localization.OneBoxWeakIBP
/-! # The exact weak-scale zero-source one-box Hessian
After the residue integration by parts, the second scaling derivative
is proportional to the actual ordered eigenvalue-gap second moment.
This computes the finite-N colour coefficient in the physical Weyl
measure, with the Gaussian and free-center factors independently fixed. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.OneBox

local instance (N:ℕ):IsFiniteMeasure (weylMeasure N):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero:(1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [MassLinear.measure_one]
  exact (partition_pos N).ne'

theorem actual_inner_weak2{N:ℕ}(N2:2≤N)(a:cartan N):
    (∫u:ℝ,weak2 0 (a,u))=MassPairs.pair 2 a/2*(∫u:ℝ,Aweight (N-2) u):=by
  have E(u:ℝ):weak2 0 (a,u)= -(Aweight (N-2) u*
      ((MassPairs.traceX a)^2-∑i:Fin N,(a i)^2)+
      Bweight (N-2) u*(∑i:Fin N,(a i)^2)):=by
    rw [weak2_zero N2]
    unfold Aweight Bweight
    rw [show N-2+1=N-1 by omega]
  simp_rw [E]
  rw [integral_neg,integral_add ((A_integrable _).mul_const _) ((B_integrable _).mul_const _),
    integral_mul_const,integral_mul_const,actual_IBP,MassPairs.pair_two]
  have T:((N-2:ℕ):ℝ)+1=(N:ℝ)-1:=by rw [Nat.cast_sub N2];ring
  rw [T]
  ring

theorem actual_weak2_mean{N:ℕ}(N2:2≤N):
    (deriv (deriv (measured0 N)) 0)/partition N=
      (N:ℝ)*((N:ℝ)^2-1)*(∫u:ℝ,Aweight (N-2) u):=by
  rw [second_measured (by omega:0<N)]
  have H:Integrable (weak2 (N:=N) 0) ((weylMeasure N).prod volume):=
    (major_int (by omega:0<N)).mono' (weak2_cont 0).aestronglyMeasurable
      (Eventually.of_forall fun p↦derivative2_bound p 0 (by norm_num))
  rw [integral_prod _ H]
  simp_rw [actual_inner_weak2 N2]
  rw [integral_mul_const,integral_div]
  have P:=MassPairs.measured_pair_two (by omega:0<N)
  unfold MassPairs.P at P
  rw [show (∫ a:cartan N,MassPairs.pair 2 a ∂weylMeasure N)/2*
      (∫u:ℝ,Aweight (N-2) u)/partition N=
      ((∫ a:cartan N,MassPairs.pair 2 a ∂weylMeasure N)/partition N)*
      (∫u:ℝ,Aweight (N-2) u)/2 by ring,P]
  ring

def weakMass(N:ℕ)(s:ℝ):ℝ:= -(2/Real.pi)*measured0 N s/partition N

theorem weakMass_matches(N:ℕ)(s:ℝ)(S:s≠0):weakMass N s=measuredOneBox N s:=by
  rw [actual_gaussian_one_box N s S]
  unfold weakMass measured0 weak0
  rw [integral_prod _ (joint_integrable N s)]
  change -(2/Real.pi)*(∫a:cartan N,(∫u:ℝ,positiveKernel (scaled s a) u) ∂weylMeasure N)/partition N=_
  -- Fubini on the actual joint kernel
  rw [integral_integral_swap (f:=fun a:cartan N↦fun u:ℝ↦positiveKernel (scaled s a) u)
    (joint_integrable N s),mul_div_assoc,←integral_div]
  simp_rw [determinant_complement]

theorem weakMass_second{N:ℕ}(N2:2≤N):
    deriv (deriv (weakMass N)) 0=-(2/Real.pi)*(N:ℝ)*((N:ℝ)^2-1)*
      (∫u:ℝ,Aweight (N-2) u):=by
  unfold weakMass
  have E:deriv (fun s:ℝ↦ -(2/Real.pi)*measured0 N s/partition N)=
      fun s:ℝ↦ -(2/Real.pi)*deriv (measured0 N) s/partition N:=by
    funext s
    rw [deriv_div_const,deriv_const_mul_field]
  rw [E,deriv_div_const,deriv_const_mul_field,mul_div_assoc,actual_weak2_mean N2]
  ring

#print axioms actual_weak2_mean
#print axioms weakMass_second
end AdS5CFT4.Localization.OneBox

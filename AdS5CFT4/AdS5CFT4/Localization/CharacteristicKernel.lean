import AdS5CFT4.Localization.CharacteristicCollision
import AdS5CFT4.Localization.HermiteKernel
/-! The exact two-probe average is the actual rank-(N+1) vacuum
projection kernel times N!, including coincident sources. This is
a readout of the original Gaussian measurement and the independent
Christoffel--Darboux recurrence, not merely a confluent ratio. -/
noncomputable section
open Matrix Polynomial Finset MeasureTheory Filter Set
open scoped Matrix Topology
namespace AdS5CFT4.Localization.Characteristic
open WilsonMultiplicative HermiteKernel
lemma distinct_pair_kernel(N:ℕ){x y:ℝ}(XY:x≠y):
    pairAverage N x y=(N.factorial:ℝ)*kernel (N+1) x y:=by
  have A:=pair_homogeneous N x y
  have B:=christoffel_darboux N x y
  have C:wedge N x y= -pairNumerator N x y:=by unfold wedge pairNumerator;ring
  rw [C,←A] at B
  field_simp [Nat.factorial_ne_zero] at B
  apply mul_left_cancel₀ (sub_ne_zero.mpr XY)
  nlinarith [B]
lemma kernel_continuous(N:ℕ)(x:ℝ):Continuous (fun y:ℝ↦(N.factorial:ℝ)*kernel (N+1) x y):=by
  unfold kernel basisTerm hfun
  fun_prop
theorem true_pair_kernel(N:ℕ)(x y:ℝ):pairAverage N x y=(N.factorial:ℝ)*kernel (N+1) x y:=by
  rcases eq_or_ne x y with rfl|H
  · have A:Tendsto (pairAverage N x) (𝓝[≠] x) (𝓝 (pairAverage N x x)):=
      (pair_continuous N x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have B:Tendsto (fun y:ℝ↦(N.factorial:ℝ)*kernel (N+1) x y) (𝓝[≠] x)
        (𝓝 ((N.factorial:ℝ)*kernel (N+1) x x)):=
      (kernel_continuous N x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique A
    apply B.congr'
    filter_upwards [self_mem_nhdsWithin] with z Z
    exact (distinct_pair_kernel N (Ne.symm Z)).symm
  · exact distinct_pair_kernel N H
/-- Coinciding pair is strictly positive, bounded below by N!, since
the h_0 orbital contributes exactly one. -/
theorem coincident_positive(N:ℕ)(x:ℝ):
    (N.factorial:ℝ)≤pairAverage N x x:=by
  rw [true_pair_kernel]
  have A:1≤kernel (N+1) x x:=by
    unfold kernel
    have J:basisTerm 0 x x≤∑i∈range (N+1),basisTerm i x x:=
      single_le_sum (f:=fun i↦basisTerm i x x)
        (fun i _↦div_nonneg (mul_self_nonneg (hfun i x)) (by positivity)) (by simp)
    simpa [basisTerm,hfun,hermiteR_zero] using J
  simpa using mul_le_mul_of_nonneg_left A (show (0:ℝ)≤N.factorial by positivity)
#print axioms true_pair_kernel
#print axioms coincident_positive
end AdS5CFT4.Localization.Characteristic

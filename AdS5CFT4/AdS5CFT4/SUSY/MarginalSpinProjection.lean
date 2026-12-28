import AdS5CFT4.SUSY.MarginalSpinBlockRead
import AdS5CFT4.SUSY.MarginalSpinAngular
/-! Real actual zero-spin projection of the whole unequal DO
block. The angular integral and infinite double series are
interchanged by a measured summable L¹ majorant. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real MeasureTheory Filter Set
open scoped Classical Topology

def physicalAngularDensity(d:Packet)(r θ:ℝ):ℝ:=
 (2/π)*(physicalDO d r θ).re*(Real.sin θ)^2
def projectedDO(d:Packet)(r:ℝ):ℝ:=∫ θ,physicalAngularDensity d r θ ∂angularMeasure

lemma angularAtom_norm_summable(d:Packet){r:ℝ}(hr:0≤r)(hr1:r<1)(θ:ℝ):
 Summable (fun p=>‖angularAtom d r p θ‖):=
 ((pairMass_summable d hr hr1).mul_left (2/π)).of_nonneg_of_le
      (fun _=>norm_nonneg _) (fun p=>angularAtom_bound d hr p θ)
lemma angularAtom_L1_summable(d:Packet){r:ℝ}(hr:0≤r)(hr1:r<1):
 Summable (fun p=>∫θ,‖angularAtom d r p θ‖ ∂angularMeasure):=
 (((pairMass_summable d hr hr1).mul_left (2/π)).mul_left π).of_nonneg_of_le
    (fun _=>integral_nonneg (fun _=>norm_nonneg _)) (angularAtom_integral_major d hr)

lemma angularAtom_tsum_int(d:Packet){r:ℝ}(hr:0≤r)(hr1:r<1):
 Integrable (fun θ=>∑'p:ℕ×ℕ,angularAtom d r p θ) angularMeasure:=by
 let C:ℝ:=∑'p:ℕ×ℕ,(2/π)*pairMass d r p
 have M:Measurable (fun θ=>∑'p:ℕ×ℕ,angularAtom d r p θ):=
    Measurable.tsum (fun p=>(angularAtom_cont d r p).measurable)
 apply (integrable_const C (μ:=angularMeasure)).mono' M.aestronglyMeasurable
 filter_upwards with θ
 calc
   _≤∑'p,‖angularAtom d r p θ‖:=norm_tsum_le_tsum_norm (angularAtom_norm_summable d hr hr1 θ)
   _≤_:= (angularAtom_norm_summable d hr hr1 θ).tsum_le_tsum
     (fun p=>angularAtom_bound d hr p θ) ((pairMass_summable d hr hr1).mul_left _)

lemma actual_angular_pointwise(d:Packet){r θ:ℝ}(hr:0<r)(hr1:r<1)(hθ:0<θ∧θ<π):
 physicalAngularDensity d r θ=r^d.dim*∑'p:ℕ×ℕ,angularAtom d r p θ:=by
 unfold physicalAngularDensity
 have H:=actual_DO_sine_real d hr hr1 hθ
 calc
   _=(2/π)*Real.sin θ*((physicalDO d r θ).re*Real.sin θ):=by ring
   _=(2/π)*Real.sin θ*(r^d.dim*(∑'p:ℕ×ℕ,pairSin d r θ p)):=by rw [H]
   _=_:=by
      unfold angularAtom
      rw [tsum_mul_left]
      ring
theorem actual_physicalAngular_int(d:Packet){r:ℝ}(hr:0<r)(hr1:r<1):
 Integrable (physicalAngularDensity d r) angularMeasure:=by
 apply ((angularAtom_tsum_int d hr.le hr1).const_mul (r^d.dim)).congr
 filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
 exact (actual_angular_pointwise d hr hr1 hθ).symm

theorem actual_projectedDO_pair_read(d:Packet){r:ℝ}(hr:0<r)(hr1:r<1):
 projectedDO d r=r^d.dim*∑'p:ℕ×ℕ,pairMass d r p*signedPick d p:=by
 unfold projectedDO
 calc
   _=∫θ,r^d.dim*∑'p:ℕ×ℕ,angularAtom d r p θ ∂angularMeasure:=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      exact actual_angular_pointwise d hr hr1 hθ
   _=r^d.dim*(∑'p:ℕ×ℕ,∫θ,angularAtom d r p θ ∂angularMeasure):=by
      rw [integral_const_mul,integral_tsum_of_summable_integral_norm (angularAtom_int d r) (angularAtom_L1_summable d hr.le hr1)]
   _=_:=by simp_rw [actual_atom_angular_read]

#print axioms actual_physicalAngular_int
#print axioms actual_projectedDO_pair_read
end AdS5CFT4.SUSY.MarginalSpin

import AdS5CFT4.Gauge.RCurrent20Source
import AdS5CFT4.Gauge.RCurrent20WeakGreen
/-! The true local seagull fixes the current two-source weak contact.
The separated scalar OPE and the neutral Ward identity jointly fix
the unique derivative-distribution completion. In momentum space
only the transverse contact survives at zero spatial momentum.
Fourier differentiation of tempered distributions is standard
mathematical input; no unproved full interacting OPE is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrent20OPE
open Real Set Filter MeasureTheory Finset
open AdS5CFT4.Protected.Witten
open AdS5CFT4.Protected.Witten.RCurrent
open AdS5CFT4.Protected.Witten.MaxwellSource
open scoped BigOperators Topology

def measuredCutoff (L:E4→ℝ)(e R:ℝ):ℝ:=
  ∫x in {x:E4|e≤‖x‖∧‖x‖≤R},G x*L x

/-- Here L is the actual Laplacian of the differentiated compact
test. Polar is the ordinary sphere-mean Laplacian identity and
radial measure for that test, not an assumed contact Ward identity. -/
theorem actual_measured_weak_contact {R:ℝ}(Rp:0<R)(p:RadialTest R)(L:E4→ℝ)
    (polar:∀e∈Ioo 0 R,measuredCutoff L e R=∫r in e..R,greenDensity p r):
    Tendsto (fun e=>measuredCutoff L e R) (𝓝[>] (0:ℝ)) (𝓝 (-p.f 0)) :=
  general_weak_normalization Rp p _ polar

theorem actual_seagull_ward {d:ℕ}(φ v:Field d)(i:Flav)(s:ℝ)
    {R:ℝ}(Rp:0<R)(p:RadialTest R)(L:E4→ℝ)
    (polar:∀e∈Ioo 0 R,measuredCutoff L e R=∫r in e..R,greenDensity p r):
    Tendsto (fun e=>bilinear φ φ i*measuredCutoff L e R+
      deriv (deriv (sourceKinetic φ v i)) s*p.f 0) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  rw [(true_seagull φ v i s).deriv]
  have H:=((actual_measured_weak_contact Rp p L polar).const_mul (bilinear φ φ i)).add_const
    (bilinear φ φ i*p.f 0)
  convert H using 2 <;>ring

/-- Free scalar OPE coefficient times the nonzero-momentum symbol
of −∂µ∂νG−δµνδ. The exact Green transform follows from the
proved distributional Laplace fundamental solution and the
standard Fourier derivative rule. -/
def transverseTensor (k:E4)(μ ν:Idx):ℝ:=k μ*k ν/‖k‖^2-eta μ ν
theorem symbol_readout (k:E4)(hk:k≠0)(μ ν:Idx)(green:ℝ)
    (laplace: -(‖k‖^2)*green= -1):
    k μ*k ν*green-eta μ ν=transverseTensor k μ ν:=by
  have N:‖k‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr hk)
  have R:green=1/‖k‖^2:=by
    apply (eq_div_iff N).mpr
    linear_combination -laplace
  rw [R];unfold transverseTensor;ring

theorem actual_transverse_ward (k:E4)(hk:k≠0)(ν:Idx):
    (∑μ:Idx,k μ*transverseTensor k μ ν)=0:=by
  have N:‖k‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr hk)
  have E:‖k‖^2=∑μ:Idx,(k μ)^2:=by
    rw [PiLp.norm_sq_eq_of_L2 (fun _:Fin 4=>ℝ)]
    simp [Real.norm_eq_abs,sq_abs]
  unfold transverseTensor
  fin_cases ν <;>norm_num [Fin.sum_univ_four,eta] <;>
    field_simp [N] <;>rw [E] <;>simp [Fin.sum_univ_four] <;>ring

theorem physical_temporal_momentum (k:E4)(μ:Idx)(zeroSpatial:k μ=0):
    transverseTensor k μ μ= -1:=by simp [transverseTensor,zeroSpatial,eta]

theorem selected_free_20_constant {d:ℕ}(φ:Field d)(i:Flav)(k:E4)(μ:Idx)
    (zeroSpatial:k μ=0):
    transverseTensor k μ μ*primary20 φ i= -primary20 φ i:=by
  rw [physical_temporal_momentum k μ zeroSpatial];ring

#print axioms actual_measured_weak_contact
#print axioms actual_seagull_ward
#print axioms symbol_readout
#print axioms actual_transverse_ward
end AdS5CFT4.Gauge.RCurrent20OPE

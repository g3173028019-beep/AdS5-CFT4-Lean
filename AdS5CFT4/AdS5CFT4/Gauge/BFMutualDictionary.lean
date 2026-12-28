import AdS5CFT4.Gauge.BFMutualTwist
import AdS5CFT4.Gauge.BFMutualMultiplicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
/-! Selected one-loop scalar mutual information for two distant
boundary spheres and their AdS5 hemispheres. Agón–Faulkner
arXiv:1511.07462v3 (3.15)–(3.17), (4.15)–(4.20) provide the
replica contour continuation and leading bilinear OPE/FLM
prescription. We separately verify actual BF Green kernel,
rotated image normalization, midline continuation, real
modular integral, real multiplicity, and full cancellation
of arbitrary probe depths and scalar Green normalization.
No claim of the complete finite-distance quantum MI or
interacting bulk replica analytic continuation. -/
noncomputable section
namespace AdS5CFT4.Gauge.BFMutual
open Real Set Filter MeasureTheory
open AdS4CFT3.DistantDiskFLM
open scoped Topology

def angularGreen(θ:ℂ):ℂ:=((2-2*Complex.cos θ)^2)⁻¹
theorem actual_midline(s:ℝ):
    angularGreen ((π:ℂ)+Complex.I*(s:ℂ))=((1/(2*cosh (s/2))^4:ℝ):ℂ):=by
  have C:Complex.cos ((π:ℂ)+Complex.I*(s:ℂ))= -((cosh s:ℝ):ℂ):=by
    rw [Complex.cos_add,show Complex.I*(s:ℂ)=(s:ℂ)*Complex.I by ring,
      Complex.cos_mul_I,←Complex.ofReal_cosh]
    norm_num
  have H:(2:ℝ)+2*cosh s=(2*cosh (s/2))^2:=by
    have E:=Real.cosh_two_mul (s/2)
    rw [show 2*(s/2)=s by ring] at E
    nlinarith [Real.cosh_sq_sub_sinh_sq (s/2)]
  have Z:2-2*(-((cosh s:ℝ):ℂ))=(( (2*cosh (s/2))^2:ℝ):ℂ):=by
    have J:=congrArg Complex.ofReal H
    push_cast at J
    simpa [sub_neg_eq_add] using J
  unfold angularGreen
  rw [C,Z]
  rw [←Complex.ofReal_pow,←Complex.ofReal_inv]
  congr 1
  ring

def physicalModular(s:ℝ):ℝ:=
  (angularGreen ((π:ℂ)+Complex.I*(s:ℂ))).re^2/(4*cosh (s/2)^2)
theorem actual_modular_kernel(s:ℝ):physicalModular s=kernel 2 s:=by
  rw [physicalModular,actual_midline,Complex.ofReal_re,physical_kernel]
  rw [show -4*(2:ℝ)-2= -((10:ℕ):ℝ) by norm_num,rpow_neg (by positivity),rpow_natCast]
  field_simp [show cosh (s/2)≠0 from (cosh_pos _).ne']
  ring

def physicalExchange(N:ℕ)(r R z Z x:ℝ):ℝ:=
  (N:ℝ)/2*(∫s:ℝ,physicalModular s)*twistFactor 2 c r z*twistFactor 2 c R Z*(physical z Z x)^2
theorem true_scalar_exchange {r R z Z:ℝ}(hr:0<r)(hR:0<R)(hz:0<z)(hZ:0<Z)(N:ℕ):
    Tendsto (fun x=>physicalExchange N r R z Z x/x^8) (𝓝[>] (0:ℝ))
      (𝓝 ((N:ℝ)*(64/315)*(r*R)^4)):=by
  have H:=exchange_limit (d:=2) (c:=c) (show c≠0 by unfold c;positivity)
      hr hR hz hZ dressing_UV.1 dressing_UV.2 N
  rw [m2_minus_two.2,show 2*(2:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast] at H
  change Tendsto (fun x=>exchange N 2 c r R z Z dressing x/x^(4*(2:ℝ))) _ _ at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
  have hp:0<x:=hx
  unfold exchange physicalExchange
  rw [exact_physical_green hz hZ hp]
  simp_rw [actual_modular_kernel]
  norm_num [rpow_natCast]

/-- Scalar contribution from exactly the 20 independent real
quadratic symmetric traceless modes. The physical BF mass of
these modes is established in the selected SL(6) KK spectrum. -/
theorem real_twenty_prime_exchange {r R z Z:ℝ}(hr:0<r)(hR:0<R)(hz:0<z)(hZ:0<Z):
    Tendsto (fun x=>physicalExchange (Module.finrank ℝ TracelessSym) r R z Z x/x^8)
      (𝓝[>] (0:ℝ)) (𝓝 ((256/63)*(r*R)^4)):=by
  rw [actual_real_multiplicity]
  convert true_scalar_exchange hr hR hz hZ 20 using 1
  norm_num
theorem conditioned_FLM {r R z Z:ℝ}(hr:0<r)(hR:0<R)(hz:0<z)(hZ:0<Z){I:ℝ→ℝ}
    (OPE:Tendsto (fun x=>(I x-physicalExchange (Module.finrank ℝ TracelessSym) r R z Z x)/x^8)
      (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto (fun x=>I x/x^8) (𝓝[>] (0:ℝ)) (𝓝 ((256/63)*(r*R)^4)):=by
  have H:=OPE.add (real_twenty_prime_exchange hr hR hz hZ)
  rw [zero_add] at H
  apply H.congr
  intro x
  ring
#print axioms actual_midline
#print axioms true_scalar_exchange
#print axioms real_twenty_prime_exchange
#print axioms conditioned_FLM
end AdS5CFT4.Gauge.BFMutual

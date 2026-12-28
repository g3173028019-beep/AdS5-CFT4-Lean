import AdS5CFT4.Perturbative.FFMinimalColorUV
import AdS5CFT4.Perturbative.FFMinimalScalarGrassmann

/-! Final selected bridge from the actual normalized cut
integrals to the cyclic UV operator. The unlike-flavor
exchange numerator is the measured sin²θ exterior word and
the Parke–Taylor denominator supplies exactly sin²θ; its
weighted integrand is the regular unit bubble cut. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MinimalFF
open Complex Real MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Perturbative MvPolynomial

def exchangeNumerator(θ:ℝ):ℂ:=(Real.sin θ:ℂ)^2

def exchangeCut(θ:ℝ):ℂ:=exchangeNumerator θ/(Real.sin θ:ℂ)^2

theorem actual_exchange_cut_measure:
    (∫θ in (0:ℝ)..Real.pi/2,(polarWeight θ:ℂ)*exchangeCut θ)=1:=by
  have H(θ:ℝ):(polarWeight θ:ℂ)*exchangeCut θ=(polarWeight θ:ℂ):=by
    by_cases S:Real.sin θ=0
    · simp [polarWeight,S]
    · unfold exchangeCut exchangeNumerator
      rw [div_self (pow_ne_zero _ (by exact_mod_cast S)),mul_one]
  simp_rw [H,intervalIntegral.integral_ofReal,polar_normalized]
  norm_num

variable {ι:Type*}[Fintype ι][DecidableEq ι]

def measuredPair(r φ:ℝ)(f g:Bool)(v:Word):Pol ι ℂ:=
  if f=g then 0 else
    C (∫θ in (0:ℝ)..Real.pi/2,(polarWeight θ:ℂ)*directReduced r θ φ)*obs (f::g::v)+
    C (∫θ in (0:ℝ)..Real.pi/2,(polarWeight θ:ℂ)*exchangeCut θ)*obs (g::f::v)

theorem true_cut_pair(r φ:ℝ)(hr:r≠0)(f g:Bool)(v:Word):
    measuredPair (ι:=ι) r φ f g v=bubblePair f g v:=by
  unfold measuredPair bubblePair
  rw [direct_cut_integral r φ hr,actual_exchange_cut_measure]
  split <;>simp <;>ring

theorem direct_logarithmic_pole(r φ Q scheme:ℝ)(hr:r≠0)(hQ:0<Q):
    Tendsto (fun ε:ℝ=>(ε:ℂ)*
      ((∫θ in (0:ℝ)..Real.pi/2,(polarWeight θ:ℂ)*directReduced r θ φ)*
        timelikeBubble Q ε scheme)) (𝓝[>] 0) (𝓝 (-1)):=by
  rw [direct_cut_integral r φ hr]
  exact measured_component_UV Q scheme hQ (-1)

theorem exchange_logarithmic_pole(Q scheme:ℝ)(hQ:0<Q):
    Tendsto (fun ε:ℝ=>(ε:ℂ)*
      ((∫θ in (0:ℝ)..Real.pi/2,(polarWeight θ:ℂ)*exchangeCut θ)*
        timelikeBubble Q ε scheme)) (𝓝[>] 0) (𝓝 1):=by
  rw [actual_exchange_cut_measure]
  exact measured_component_UV Q scheme hQ 1

#print axioms actual_exchange_cut_measure
#print axioms true_cut_pair
#print axioms direct_logarithmic_pole
end AdS5CFT4.Perturbative.MinimalFF

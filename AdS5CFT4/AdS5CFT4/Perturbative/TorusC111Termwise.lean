import AdS5CFT4.Perturbative.TorusC111PairJets
import Mathlib.Analysis.Calculus.SmoothSeries
/-! Differentiation of the genuine infinite momentum graph twice
on each coordinate axis. The common summable majorant is
proved explicitly from the original Green lattice coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open MeasureTheory Filter Set
open scoped Topology UpperHalfPlane

def axisSum0(a:Bool)(z:ℍ)(t:ℝ):ℝ:=∑' p,(pairJet a z p t).value
def axisSum1(a:Bool)(z:ℍ)(t:ℝ):ℝ:=∑' p,(pairJet a z p t).first
def axisSum2(a:Bool)(z:ℍ)(t:ℝ):ℝ:=∑' p,(pairJet a z p t).second

theorem axisDomain_open(a:Bool)(z:ℍ):IsOpen (axisDomain a z):=isOpen_Ioo

theorem axisSum0_jet(a:Bool)(z:ℍ)(t:ℝ)(ht:t∈axisDomain a z):
    HasDerivAt (axisSum0 a z) (axisSum1 a z t) t:=by
  apply hasDerivAt_tsum_of_isPreconnected (g:=fun p t=>(pairJet a z p t).value)
    (g':=fun p t=>(pairJet a z p t).first) (t:=axisDomain a z)
    (y₀:=axisCenter a z) (pairMajor_summable z)
  · exact axisDomain_open a z
  · exact isPreconnected_Ioo
  · intro p s hs;exact (pairJet_valid a z p s hs).1
  · intro p s hs;exact (pairJet_bound a z p s hs).2.1
  · exact axis_center_mem a z
  · exact pairJet_value_summable z a
  · exact ht

theorem axisSum1_jet(a:Bool)(z:ℍ)(t:ℝ)(ht:t∈axisDomain a z):
    HasDerivAt (axisSum1 a z) (axisSum2 a z t) t:=by
  apply hasDerivAt_tsum_of_isPreconnected (g:=fun p t=>(pairJet a z p t).first)
    (g':=fun p t=>(pairJet a z p t).second) (t:=axisDomain a z)
    (y₀:=axisCenter a z) (pairMajor_summable z)
  · exact axisDomain_open a z
  · exact isPreconnected_Ioo
  · intro p s hs;exact (pairJet_valid a z p s hs).2
  · intro p s hs;exact (pairJet_bound a z p s hs).2.2
  · exact axis_center_mem a z
  · exact pairJet_first_summable z a
  · exact ht

theorem axisSum_second(a:Bool)(z:ℍ):
    deriv (deriv (axisSum0 a z)) (axisCenter a z)=axisSum2 a z (axisCenter a z):=by
  have E:deriv (axisSum0 a z)=ᶠ[𝓝 (axisCenter a z)] axisSum1 a z:=by
    filter_upwards [((axisDomain_open a z).mem_nhds (axis_center_mem a z))] with t ht
    exact (axisSum0_jet a z t ht).deriv
  rw [E.deriv_eq]
  exact (axisSum1_jet a z _ (axis_center_mem a z)).deriv

theorem pairJet_second_actual(a:Bool)(z:ℍ)(p:Labels×Labels):
    deriv (deriv fun t=>(pairJet a z p t).value) (axisCenter a z)=
      (pairJet a z p (axisCenter a z)).second:=by
  have E:deriv (fun t=>(pairJet a z p t).value)=ᶠ[𝓝 (axisCenter a z)]
      (fun t=>(pairJet a z p t).first):=by
    filter_upwards [((axisDomain_open a z).mem_nhds (axis_center_mem a z))] with t ht
    exact (pairJet_valid a z p t ht).1.deriv
  rw [E.deriv_eq]
  exact (pairJet_valid a z p _ (axis_center_mem a z)).2.deriv

theorem axisSum_x(z:ℍ):(fun t=>pairGraph t z.im)=axisSum0 false z:=by
  funext t
  unfold pairGraph axisSum0
  exact tsum_congr (fun p=>(pairJet_value false z p t).symm)

theorem axisSum_y(z:ℍ):(fun t=>pairGraph z.re t)=axisSum0 true z:=by
  funext t
  unfold pairGraph axisSum0
  exact tsum_congr (fun p=>(pairJet_value true z p t).symm)

theorem pairJet_x(z:ℍ)(p:Labels×Labels):
    (fun t=>tripleXY p.1 p.2 t z.im)=(fun t=>(pairJet false z p t).value):=
  funext fun t=>(pairJet_value false z p t).symm

theorem pairJet_y(z:ℍ)(p:Labels×Labels):
    (fun t=>tripleXY p.1 p.2 z.re t)=(fun t=>(pairJet true z p t).value):=
  funext fun t=>(pairJet_value true z p t).symm

#print axioms axisSum_second
#print axioms pairJet_second_actual
end AdS5CFT4.Perturbative.Torus

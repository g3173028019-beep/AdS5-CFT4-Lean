import AdS5CFT4.Perturbative.TorusC111AxisJets
import AdS5CFT4.Perturbative.TorusC111JetProduct
/-! Genuine two-coordinate jets of each three-edge summand with
a common summable majorant for both derivatives on the local
coordinate interval. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real Complex Set
open scoped UpperHalfPlane

def axisJet(a:Bool)(z:ℍ)(k:Labels)(t:ℝ):RealJet:=
  ⟨axisCoeff0 a z k t,axisCoeff1 a z k t,axisCoeff2 a z k t⟩

theorem axisJet_valid(a:Bool)(z:ℍ)(k:Labels)(hk:k≠0)(t:ℝ)(ht:t∈axisDomain a z):
    hasRealJet (axisJet a z k) t:=
  ⟨axisCoeff0_jet a z k hk t ht,axisCoeff1_jet a z k hk t ht⟩

theorem axisJet_bound(a:Bool)(z:ℍ)(k:Labels)(hk:k≠0)(t:ℝ)(ht:t∈axisDomain a z):
    jetBound (axisJet a z k t) (coeffMajor z k):=
  axisCoeff_bounds a z k hk t ht

def pairJet(a:Bool)(z:ℍ)(p:Labels×Labels)(t:ℝ):RealJet:=by
  classical
  exact if regularPair p.1 p.2 then
    jetMul (jetMul (axisJet a z p.1 t) (axisJet a z p.2 t))
      (axisJet a z (thirdLabel p.1 p.2) t) else zeroJet

theorem pairJet_valid(a:Bool)(z:ℍ)(p:Labels×Labels)(t:ℝ)(ht:t∈axisDomain a z):
    hasRealJet (pairJet a z p) t:=by
  by_cases R:regularPair p.1 p.2
  · have E:pairJet a z p=(fun t=>jetMul
        (jetMul (axisJet a z p.1 t) (axisJet a z p.2 t))
        (axisJet a z (thirdLabel p.1 p.2) t)):=by
      funext s;simp [pairJet,R]
    rw [E]
    exact jetMul_valid _ _ _ (jetMul_valid _ _ _ (axisJet_valid a z _ R.1 _ ht)
      (axisJet_valid a z _ R.2.1 _ ht)) (axisJet_valid a z _ R.2.2 _ ht)
  · have E:pairJet a z p=(fun _=>zeroJet):=by funext s;simp [pairJet,R]
    rw [E]
    exact ⟨hasDerivAt_const t 0,hasDerivAt_const t 0⟩

def pairMajor(z:ℍ)(p:Labels×Labels):ℝ:=
  16*(localCoeffSize z.im)^3*tripleXY p.1 p.2 z.re z.im

theorem pairMajor_nonneg(z:ℍ)(p:Labels×Labels):0≤pairMajor z p:=by
  unfold pairMajor
  exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (localCoeffSize_nonneg _ z.im_pos) _))
    (closed_trip_nonneg z _ _)

theorem pairMajor_summable(z:ℍ):Summable (pairMajor z):=
  (pairGraph_summable z).mul_left _

theorem pairJet_bound(a:Bool)(z:ℍ)(p:Labels×Labels)(t:ℝ)(ht:t∈axisDomain a z):
    jetBound (pairJet a z p t) (pairMajor z p):=by
  by_cases R:regularPair p.1 p.2
  · let A:=coeffMajor z p.1
    let B:=coeffMajor z p.2
    let C:=coeffMajor z (thirdLabel p.1 p.2)
    have A0:0≤A:=coeffMajor_nonneg z _
    have B0:0≤B:=coeffMajor_nonneg z _
    have C0:0≤C:=coeffMajor_nonneg z _
    have H:=jetMul_bound _ _ A B A0 B0
      (axisJet_bound a z p.1 R.1 t ht) (axisJet_bound a z p.2 R.2.1 t ht)
    have K:=jetMul_bound _ _ (4*A*B) C (by positivity) C0 H
      (axisJet_bound a z (thirdLabel p.1 p.2) R.2.2 t ht)
    have E:pairMajor z p=4*(4*A*B)*C:=by
      unfold pairMajor A B C coeffMajor
      rw [closed_trip_eq]
      ring
    rw [E]
    simpa [pairJet,R] using K
  · have E:pairMajor z p=0:=by simp [pairMajor,tripleXY,R]
    simp [pairJet,R,E,jetBound,zeroJet]

theorem pairJet_value(a:Bool)(z:ℍ)(p:Labels×Labels)(t:ℝ):
    (pairJet a z p t).value=tripleXY p.1 p.2 (axisX a z t) (axisY a z t):=by
  by_cases R:regularPair p.1 p.2 <;>
    simp [pairJet,tripleXY,R,zeroJet,axisJet,axisCoeff0,jetMul]

theorem pairJet_value_summable(z:ℍ)(a:Bool):
    Summable fun p=>(pairJet a z p (axisCenter a z)).value:=by
  apply (pairMajor_summable z).of_norm_bounded
  intro p
  exact (pairJet_bound a z p _ (axis_center_mem a z)).1

theorem pairJet_first_summable(z:ℍ)(a:Bool):
    Summable fun p=>(pairJet a z p (axisCenter a z)).first:=by
  apply (pairMajor_summable z).of_norm_bounded
  intro p
  exact (pairJet_bound a z p _ (axis_center_mem a z)).2.1

theorem pairJet_second_summable(z:ℍ)(a:Bool)(t:ℝ)(ht:t∈axisDomain a z):
    Summable fun p=>(pairJet a z p t).second:=by
  apply (pairMajor_summable z).of_norm_bounded
  intro p
  exact (pairJet_bound a z p t ht).2.2

#print axioms pairJet_valid
#print axioms pairJet_bound
#print axioms pairJet_second_summable
end AdS5CFT4.Perturbative.Torus

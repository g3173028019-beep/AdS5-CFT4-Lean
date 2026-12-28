import AdS5CFT4.Gauge.STULongUVResonanceControls
import AdS5CFT4.Gauge.STULongUVResonanceLeading
import AdS5CFT4.Gauge.STULongUVResonanceExtract
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
def uvMetricResonanceRead(s p:ℂ)(y:ℝ→State15)(src:UVSources)(a:State15)
    (D:ℝ→(State15→L[ℂ]State15))(t:ℝ):ℂ:=
  let S:=uvBasisC s p 1
  let l:=uvBasisInvC s p 1 (uvLogNilC s p src)
  (t^2)⁻¹ • (S (y t)) 4-Real.log t • (S (D 0 a)) 4-((Real.log t)^2/2:ℝ) • (S (D 0 l)) 4
structure UVMetricResonance(Q:Charge)(h:ℝ)(s k:ℂ)(y:ℝ→State15) where
  src : UVSources
  a : State15
  D : ℝ→(State15→L[ℂ]State15)
  finite : ℂ
  δ : ℝ
  C : ℝ
  K : ℝ
  dp : 0<δ
  C0 : 0≤C
  K0 : 0≤K
  sourceLimit : Tendsto (fun t=>uvSourceRead (y t)) (𝓝[>] (0:ℝ)) (𝓝 src)
  operator : ∀t∈Ioo 0 δ,uvRankOperator Q h s k t=uvRankOperator Q h s k 0+t^2 • D t
  coefficientBound : ∀t∈Ioo 0 δ,‖D t-D 0‖≤K*t
  leadingBound : ∀t∈Ioo 0 δ,‖y t-a-Real.log t • uvBasisInvC s (I*k) 1 (uvLogNilC s (I*k) src)‖≤C*sqrt t
  finiteLimit : Tendsto (uvMetricResonanceRead s (I*k) y src a D) (𝓝[>] (0:ℝ)) (𝓝 finite)
theorem actual_uv_metric_resonance{Q:Charge}{h:ℝ}{s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    {y:ℝ→State15}(U:UVResonanceControls Q h s (k:ℂ) y):
    Nonempty (UVMetricResonance Q h s (k:ℂ) y):=by
  let p:=I*(k:ℂ)
  let S:=uvBasisC s p 1
  let z:=fun t=>S (y t)
  let R:=fun t=>S (U.D t (y t))
  let G:=‖S‖*U.K*U.G
  have G0:0≤G:=by unfold G;exact mul_nonneg (mul_nonneg (norm_nonneg S) U.K0) U.G0
  have JZ(t:ℝ)(ht:t∈Ioo 0 U.δ):HasDerivAt z ((t⁻¹:ℝ) • (uvDiag (z t)+uvNil s p (z t))+t • R t) t:=
    actual_uv_resonance_jet Q h hs hk y ht.1 (U.D t) (U.operator t ht) (U.ode t ht)
  have RB(t:ℝ)(ht:t∈Ioo 0 U.δ):‖R t‖≤G/sqrt t:=by
    calc
      _ ≤ ‖S‖*‖U.D t (y t)‖:=S.le_opNorm _
      _ ≤ ‖S‖*(‖U.D t‖*‖y t‖):=mul_le_mul_of_nonneg_left ((U.D t).le_opNorm _) (norm_nonneg S)
      _ ≤ ‖S‖*(U.K*(U.G/sqrt t)):=mul_le_mul_of_nonneg_left
        (mul_le_mul (U.Dnorm t ht) (U.stateBound t ht) (norm_nonneg _) U.K0) (norm_nonneg S)
      _ = _:=by unfold G;ring
  obtain ⟨a,C,C0,AB⟩:=uv_resonance_full_leading s p y z R U.src U.dp U.d1 U.C0 G0
    (fun _=>rfl) JZ U.sourceBound RB
  let l:=uvBasisInvC s p 1 (uvLogNilC s p U.src)
  let f:=fun t:ℝ=>(t^2)⁻¹ • z t 4
  have T(t:ℝ)(ht:t∈Ioo 0 (U.δ/2)):t∈Ioo 0 U.δ:=⟨ht.1,by linarith [ht.2,U.dp]⟩
  have FJ(t:ℝ)(ht:t∈Ioo 0 (U.δ/2)):HasDerivAt f ((t⁻¹:ℝ) • (S (U.D t (y t))) 4) t:=
    uv_resonant_scaled_coord_jet ht.1 (R t 4) (uv_resonant_coordinate_jet s p ht.1 (R t) (JZ t (T t ht)))
  obtain ⟨b,BL⟩:=uv_resonance_finite_extract S U.D y a l f (half_pos U.dp) U.K0 U.G0 C0 FJ
    (fun t ht=>U.stateBound t (T t ht)) (fun t ht=>U.Ddiff t (T t ht)) AB
  exact ⟨⟨U.src,a,U.D,b,U.δ/2,C,U.K,half_pos U.dp,C0,U.K0,U.sourceLimit,
      fun t ht=>U.operator t (T t ht),fun t ht=>U.Ddiff t (T t ht),AB,BL⟩⟩
theorem actual_global_uv_metric_resonance{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(u:ℝ→State15)
    (J:∀r:ℝ,h<r→HasDerivAt u (physSlope Q h qp s (k:ℂ) (r,u r)) r):
    Nonempty (UVMetricResonance Q h s (k:ℂ) (uvPhysicalState u)):=by
  obtain ⟨U⟩:=actual_uv_resonance_controls hp hs hk (one_div_pos.mpr hp) (uvPhysicalState u)
    (actual_global_uv_ode hp qp temp hs hk u J)
  exact actual_uv_metric_resonance hs hk U
#print axioms actual_uv_metric_resonance
#print axioms actual_global_uv_metric_resonance
end AdS5CFT4.Gauge.STULongDual

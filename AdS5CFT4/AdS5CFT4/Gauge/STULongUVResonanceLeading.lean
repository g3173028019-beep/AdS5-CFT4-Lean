import AdS5CFT4.Gauge.STULongUVResonanceEnergy
import AdS5CFT4.Gauge.STULongUVResonanceJet
import AdS5CFT4.Gauge.STULongUVResonanceMasked
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set
theorem uv_resonance_assemble_generic{E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z a l m:E)(t M N:ℝ)(P:‖z-m‖≤N*sqrt t)(Q:‖m-Real.log t • l-a‖≤M*sqrt t):
    ‖z-a-Real.log t • l‖≤(N+M)*sqrt t:=by
  rw [show z-a-Real.log t • l=(z-m)+(m-Real.log t • l-a) by abel]
  exact (norm_add_le _ _).trans ((add_le_add P Q).trans_eq (by ring))
theorem uv_resonance_inverse_generic{E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W:E→L[ℝ]F)(z a l:E)(y:F)(t B:ℝ)(E0:W z=y)
    (P:‖z-a-Real.log t • l‖≤B*sqrt t):
    ‖y-W a-Real.log t • W l‖≤(‖W‖*B)*sqrt t:=by
  have V:y-W a-Real.log t • W l=W (z-a-Real.log t • l):=by rw [map_sub,map_sub,map_smul,E0]
  rw [V]
  exact (W.le_opNorm _).trans ((mul_le_mul_of_nonneg_left P (norm_nonneg W)).trans_eq (by ring))
theorem uv_resonance_full_leading(s p:ℂ)(y z R:ℝ→State15)(src:UVSources)
    {δ K G:ℝ}(dp:0<δ)(d1:δ≤1)(K0:0≤K)(G0:0≤G)
    (ZE:∀t,z t=uvBasisC s p 1 (y t))
    (J:∀t∈Ioo 0 δ,HasDerivAt z ((t⁻¹:ℝ) • (uvDiag (z t)+uvNil s p (z t))+t • R t) t)
    (SB:∀t∈Ioo 0 δ,‖uvSourceRead (y t)-src‖≤K*sqrt t)
    (RB:∀t∈Ioo 0 δ,‖R t‖≤G/sqrt t):
    ∃a:State15,∃C:ℝ,0≤C∧∀t∈Ioo 0 (δ/2),
      ‖y t-a-Real.log t • uvBasisInvC s p 1 (uvLogNilC s p src)‖≤C*sqrt t:=by
  obtain ⟨a,M,M0,HB⟩:=uv_masked_log_finite s p y z R src dp d1 K0 G0 ZE J SB RB
  have X(t:ℝ)(ht:t∈Ioo 0 δ):HasDerivAt (fun r=>z r 4) ((2/t:ℝ) • z t 4+t • R t 4) t:=
    uv_resonant_coordinate_jet s p ht.1 (R t) (J t ht)
  obtain ⟨N,N0,NB⟩:=uv_resonant_coordinate_bound dp G0 X
    (fun t ht=>(norm_le_pi_norm (R t) (4:Fin 15)).trans (RB t ht))
  let I0:=uvBasisInvC s p 1
  let L:=uvLogNilC s p src
  let W:=I0.restrictScalars ℝ
  have Inv(t:ℝ):I0 (z t)=y t:=(congrArg I0 (ZE t)).trans (by change uvBasisInv s p 1 (uvBasis s p 1 (y t))=y t;exact uv_basis_left s p (1:ℂ) one_ne_zero _)
  refine ⟨I0 a,‖W‖*(N+M),by positivity,?_⟩
  intro t ht
  have T:t∈Ioo 0 δ:=⟨ht.1,by linarith [ht.2]⟩
  have P:=uv_resonance_assemble_generic (z t) a L (uvMaskC (z t)) t M N ((uv_mask_missing_bound (z t)).trans (NB t ht)) (HB t T)
  exact uv_resonance_inverse_generic W (z t) a L (y t) t (N+M) (Inv t) P
#print axioms uv_resonance_full_leading
end AdS5CFT4.Gauge.STULongDual

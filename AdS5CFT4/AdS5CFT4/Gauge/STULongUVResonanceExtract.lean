import AdS5CFT4.Gauge.UVIntegrableDerivative
import AdS5CFT4.Gauge.STULongUVResonanceBasis
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Gauge.UVLimit
open scoped Topology
theorem uv_resonance_finite_extract(S:State15→L[ℂ]State15)(D:ℝ→(State15→L[ℂ]State15))
    (y:ℝ→State15)(a l:State15)(f:ℝ→ℂ){δ K G C:ℝ}(dp:0<δ)(K0:0≤K)(G0:0≤G)(C0:0≤C)
    (J:∀t∈Ioo 0 δ,HasDerivAt f ((t⁻¹:ℝ) • (S (D t (y t))) 4) t)
    (YB:∀t∈Ioo 0 δ,‖y t‖≤G/sqrt t)
    (DB:∀t∈Ioo 0 δ,‖D t-D 0‖≤K*t)
    (AB:∀t∈Ioo 0 δ,‖y t-a-Real.log t • l‖≤C*sqrt t):
    ∃b:ℂ,Tendsto (fun t:ℝ=>f t-Real.log t • (S (D 0 a)) 4-((Real.log t)^2/2:ℝ) • (S (D 0 l)) 4)
      (𝓝[>] (0:ℝ)) (𝓝 b):=by
  let α:ℂ:=(S (D 0 a)) 4
  let β:ℂ:=(S (D 0 l)) 4
  let F(t:ℝ):ℂ:=f t-Real.log t • α-((Real.log t)^2/2:ℝ) • β
  let R(t:ℝ):State15:=(D t-D 0) (y t)+D 0 (y t-a-Real.log t • l)
  let df(t:ℝ):ℂ:=(t⁻¹:ℝ) • (S (R t)) 4
  have RE(t:ℝ):(S (R t)) 4=(S (D t (y t))) 4-α-Real.log t • β:=by
    let V:=(D 0).restrictScalars ℝ
    let U:=S.restrictScalars ℝ
    have E:R t=D t (y t)-D 0 a-Real.log t • D 0 l:=by
      change (D t (y t)-V (y t))+V (y t-a-Real.log t • l)=D t (y t)-V a-Real.log t • V l
      rw [map_sub,map_sub,map_smul]
      abel
    rw [E]
    change (U (D t (y t)-D 0 a-Real.log t • D 0 l)) 4=_
    rw [map_sub,map_sub,map_smul]
    rfl
  have FJ(t:ℝ)(ht:t∈Ioo 0 δ):HasDerivAt F (df t) t:=by
    have L:=Real.hasDerivAt_log ht.1.ne'
    have P:HasDerivAt (fun r:ℝ=>(Real.log r)^2/2) (Real.log t/t) t:=by
      convert (L.pow 2).div_const 2 using 1 <;>simp [pow_one] <;>ring
    apply (((J t ht).sub (L.smul_const α)).sub (P.smul_const β)).congr_deriv
    change (t⁻¹:ℝ) • (S (D t (y t))) 4-(t⁻¹:ℝ) • α-(Real.log t/t) • β=_
    unfold df
    rw [RE,smul_sub,smul_sub,smul_smul]
    rw [div_eq_mul_inv,mul_comm (Real.log t) t⁻¹]
  let M:=‖S‖*(K*G+‖D 0‖*C)
  have M0:0≤M:=by unfold M;positivity
  have FB(t:ℝ)(ht:t∈Ioo 0 δ):‖df t‖≤M/sqrt t:=by
    have P:‖(D t-D 0) (y t)‖≤K*G*sqrt t:=by
      calc
        _ ≤ ‖D t-D 0‖*‖y t‖:=(D t-D 0).le_opNorm _
        _ ≤ (K*t)*(G/sqrt t):=mul_le_mul (DB t ht) (YB t ht) (norm_nonneg _) (mul_nonneg K0 ht.1.le)
        _ = _:=by field_simp [(sqrt_pos.mpr ht.1).ne'];rw [sq_sqrt ht.1.le];ring
    have Q:‖D 0 (y t-a-Real.log t • l)‖≤‖D 0‖*C*sqrt t:=by
      calc
        _ ≤ ‖D 0‖*‖y t-a-Real.log t • l‖:=(D 0).le_opNorm _
        _ ≤ ‖D 0‖*(C*sqrt t):=mul_le_mul_of_nonneg_left (AB t ht) (norm_nonneg _)
        _ = _:=by ring
    have B:‖R t‖≤(K*G+‖D 0‖*C)*sqrt t:=
      (norm_add_le _ _).trans ((add_le_add P Q).trans_eq (by ring))
    have H:‖(S (R t)) 4‖≤M*sqrt t:=by
      calc
        _ ≤ ‖S (R t)‖:=norm_le_pi_norm _ _
        _ ≤ ‖S‖*‖R t‖:=S.le_opNorm _
        _ ≤ ‖S‖*((K*G+‖D 0‖*C)*sqrt t):=mul_le_mul_of_nonneg_left B (norm_nonneg _)
        _ = _:=by unfold M;ring
    unfold df
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_left H (inv_pos.mpr ht.1).le).trans_eq
      (by field_simp [ht.1.ne',(sqrt_pos.mpr ht.1).ne'];rw [sq_sqrt ht.1.le];ring)
  obtain ⟨b,T,_⟩:=derivative_endpoint dp M0 FJ FB
  exact ⟨b,T⟩
#print axioms uv_resonance_finite_extract
end AdS5CFT4.Gauge.STULongDual

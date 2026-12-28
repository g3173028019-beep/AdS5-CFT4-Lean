import AdS5CFT4.Gauge.STULongUVSecondBound
import AdS5CFT4.Gauge.STULongUVResonanceBasis
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
theorem uv_resonance_transform_generic{E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S:E→L[ℝ]F)(y:ℝ→E)(t:ℝ)(tp:0<t)(a b:E)
    (J:HasDerivAt y ((t⁻¹:ℝ) • (a+t^2 • b)) t):
    HasDerivAt (fun r=>S (y r)) ((t⁻¹:ℝ) • S a+t • S b) t:=by
  have H:=S.hasFDerivAt.comp_hasDerivAt t J
  apply H.congr_deriv
  rw [map_smul,map_add,map_smul,smul_add,smul_smul]
  rw [show t⁻¹*t^2=t by field_simp [tp.ne'] <;>ring]
theorem actual_uv_resonance_jet(Q:Charge)(h:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    (y:ℝ→State15){t:ℝ}(tp:0<t)(D:State15→L[ℂ]State15)
    (A:uvRankOperator Q h s (k:ℂ) t=uvRankOperator Q h s (k:ℂ) 0+t^2 • D)
    (J:HasDerivAt y ((t⁻¹:ℝ) • uvRankOperator Q h s (k:ℂ) t (y t)) t):
    let p:=I*(k:ℂ)
    let S:=uvBasisC s p 1
    let z:=fun r=>S (y r)
    HasDerivAt z ((t⁻¹:ℝ) • (uvDiag (z t)+uvNil s p (z t))+t • S (D (y t))) t:=by
  dsimp only
  let p:=I*(k:ℂ)
  let S:=uvBasisC s p 1
  let A0:=uvRankOperator Q h s (k:ℂ) 0
  have EA:=congrArg (fun F:State15→L[ℂ]State15=>F (y t)) A
  change uvRankOperator Q h s (k:ℂ) t (y t)=A0 (y t)+t^2 • D (y t) at EA
  have JJ:HasDerivAt y ((t⁻¹:ℝ) • (A0 (y t)+t^2 • D (y t))) t:=J.congr_deriv (congrArg (fun v:State15=>(t⁻¹:ℝ) • v) EA)
  have T:=uv_resonance_transform_generic (S.restrictScalars ℝ) y t tp (A0 (y t)) (D (y t)) JJ
  have H0:S (uvLimitRHS s p (y t))=uvDiag (S (y t))+uvNil s p (S (y t)):=by
    change uvBasis s p 1 (uvLimitRHS s p (y t))=uvDiag (uvBasis s p 1 (y t))+uvNil s p (uvBasis s p 1 (y t))
    simpa only [one_smul] using actual_uv_residue_basis s p (1:ℂ) (y t)
  have E:S (A0 (y t))=uvDiag (S (y t))+uvNil s p (S (y t)):=(congrArg S (actual_uv_operator_zero Q h hs hk (y t))).trans H0
  exact T.congr_deriv (congrArg (fun v:State15=>(t⁻¹:ℝ) • v+t • S (D (y t))) E)
theorem uv_resonant_coordinate_jet(s p:ℂ){z:ℝ→State15}{t:ℝ}(tp:0<t)(R:State15)
    (J:HasDerivAt z ((t⁻¹:ℝ) • (uvDiag (z t)+uvNil s p (z t))+(t:ℝ) • R) t):
    HasDerivAt (fun r=>z r 4) ((2/t:ℝ) • z t 4+(t:ℝ) • R 4) t:=by
  have V:=hasDerivAt_pi.mp J (4:Fin 15)
  apply V.congr_deriv
  simp only [Pi.add_apply,Pi.smul_apply]
  change (t⁻¹:ℝ) • (2*z t 4+0)+(t:ℝ) • R 4=_
  simp only [add_zero]
  norm_num [Complex.real_smul]
  push_cast
  field_simp [ofReal_ne_zero.mpr tp.ne'] <;>ring
theorem uv_resonant_scaled_coord_jet{x:ℝ→ℂ}{t:ℝ}(tp:0<t)(R:ℂ)
    (J:HasDerivAt x ((2/t:ℝ) • x t+(t:ℝ) • R) t):
    HasDerivAt (fun r:ℝ=>(r^2)⁻¹ • x r) ((t⁻¹:ℝ) • R) t:=by
  have D:HasDerivAt (fun r:ℝ=>(r^2)⁻¹) (-(2*t)/(t^2)^2) t:=by
    convert ((hasDerivAt_id' t).pow 2).inv (pow_ne_zero 2 tp.ne') using 1 <;>simp [pow_one] <;>ring
  have V:=D.smul J
  have E:((fun r:ℝ=>(r^2)⁻¹) • x)=(fun r:ℝ=>(r^2)⁻¹ • x r):=by funext r;simp only [Pi.smul_apply']
  rw [E] at V
  apply V.congr_deriv
  norm_num [Complex.real_smul]
  push_cast
  field_simp [ofReal_ne_zero.mpr tp.ne'] <;>ring
#print axioms actual_uv_resonance_jet
#print axioms uv_resonant_coordinate_jet
#print axioms uv_resonant_scaled_coord_jet
end AdS5CFT4.Gauge.STULongDual

import AdS5CFT4.Moduli.TenS5ChiralE6GaugeTensorDynamics
import AdS5CFT4.Moduli.TenS5ChiralE6GaugeTensorFieldRead
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Real ChiralTTGeometry
section Forms
variable {F2 F3 F4:Type*}[AddCommGroup F2][Module ℝ F2][AddCommGroup F3][Module ℝ F3][AddCommGroup F4][Module ℝ F4]
def trueShift(d:Vec)(χ:ℝ)(i:Axis)(F:Idx→F2):F2:=shiftedU (fU d χ i) (cGU d χ i) (F (gaugeOf i)) (F (activeT i))
/-- Genuine BHS Eq4.9/4.10/4.11 original field-strength and tensor
rows, S5 radius one and constant scalar values. At linearized fixed
scalar background the Chern-Simons terms are higher order. Standard
Lorentz exterior d²=0 and *₃*₂=−1 explicit premises. Original
Maxwell scalar-current RHS may be arbitrary: the LHS reduction is
an identity. No other scalar fluctuations or background stationarity
assumed, and no full spectrum of the nonlinear background asserted. -/
theorem actual_original_block_dynamics(d:Vec)(tp:∀i,0<d i)(χ ε:ℝ)(i:Axis)(es:ε^2=1)
 (D2:F2→ₗ[ℝ]F3)(D3:F3→ₗ[ℝ]F4)(Star:F2→ₗ[ℝ]F3)(Back:F3→ₗ[ℝ]F2)(F:Idx→F2)(Bu Bv:F2)
 (dd:∀z,D3 (D2 z)=0)(ss:∀z,Back (Star z)= -z)
 (hG:D2 (F (gaugeOf i))=0)
 (hU:F (activeT i)=activeF ε Bv)(hV:F (passiveT i)=passiveF ε Bu)
 (hBU:D2 Bu=(1/sqrt 10:ℝ)•Star (lowerFields d χ F (activeT i)))
 (hBV:D2 Bv=(1/sqrt 10:ℝ)•Star (lowerFields d χ F (passiveT i))):
 D2 (trueShift d χ i F)=(ε*fV d i)•Star (F (passiveT i))∧
 D2 (F (passiveT i))=(-ε*fU d χ i)•Star (trueShift d χ i F)∧
 D3 (Star (trueShift d χ i F))=0∧
 D3 (Star (lowerFields d χ F (gaugeOf i)))=(1/((pairD d i)^2*cosh χ))•D3 (Star (F (gaugeOf i)))∧
 Back (D2 (Back (D2 (trueShift d χ i F))))= -((tD d i)^2*cosh χ)•trueShift d χ i F∧
 Back (D2 (Back (D2 (F (passiveT i)))))= -((tD d i)^2*cosh χ)•F (passiveT i):=by
 obtain ⟨MG,MU,MV⟩:=actual_MF_block d tp χ i F
 rw [MU,hU] at hBU;rw [MV,hV] at hBV
 obtain ⟨RU,RV⟩:=actual_tensor_raw_rows D2 Star ε (cGU d χ i) (fU d χ i) (fV d i) (F (gaugeOf i)) Bu Bv hBU hBV
 rw [←hU,←hV] at RU RV
 have fn: fU d χ i≠0:=(actual_fu_pos d tp χ i).ne'
 have en:ε≠0:=by intro h;rw [h] at es;norm_num at es
 obtain ⟨A,B⟩:=actual_tensor_shift D2 Star ε (cGU d χ i) (fU d χ i) (fV d i) (F (gaugeOf i)) (F (activeT i)) (F (passiveT i)) fn hG RU RV
 have C:=actual_tensor_coclosed D2 D3 Star ε (fU d χ i) (trueShift d χ i F) (F (passiveT i)) en fn dd B
 obtain ⟨P,Q⟩:=actual_tensor_squared D2 Star Back ε (fU d χ i) (fV d i) (trueShift d χ i F) (F (passiveT i)) es ss A B
 refine ⟨A,B,C,?_,?_,?_⟩
 · rw [MG,actual_Maxwell_shift D3 Star _ _ _ _ _ fn C,actual_gaugeTensor_schur d tp]
 · rw [←actual_tensor_mass_coeff];exact P
 · rw [←actual_tensor_mass_coeff];exact Q
/-- Literal nine mixed Maxwell kinetic rows stay uncoupled from
tensors at fixed scalar values. Scalar-current normalization and
canonical mass parameter are in GaugeHiggs/GaugeTensorMass. -/
theorem actual_original_mixed_Maxwell(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(g:Pair15)(hm:mixed g=true)(D3:F3→ₗ[ℝ]F4)(Star:F2→ₗ[ℝ]F3)(F:Idx→F2):D3 (Star (lowerFields d χ F (.inl g)))=(1/(d (aOf g)*d (bOf g))^2)•D3 (Star (F (.inl g))):=by rw [actual_MF_mixed d tp χ g hm,map_smul,map_smul]
end Forms
#print axioms actual_original_block_dynamics
#print axioms actual_original_mixed_Maxwell
end AdS5CFT4.Moduli.ChiralE6

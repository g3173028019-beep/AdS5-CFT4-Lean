import AdS5CFT4.Moduli.LLMMatrixTraceGenerator
import AdS5CFT4.Moduli.LLMCartanTraceGenerator
/-! The nontrivial lowering generator has a *common* multitrace
representative under the actual matrix and V-weighted Cartan maps.
This uses the HC quadratic identity and the separately measured adjoints
with the real degree-one creation and annihilation correction. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open MvPolynomial Finset Edge
open AdS4CFT3.D4FluxActualSchurQuotient (sea)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open AdS5CFT4.Protected.TraceSplit (tr lap centerDeriv)
def T(N:ℕ)(p:Letters):P N:=sea N*E N p
theorem tadd(N:ℕ)(p q:Letters):T N (p+q)=T N p+T N q:=by simp [T,mul_add]
theorem tsub(N:ℕ)(p q:Letters):T N (p-q)=T N p-T N q:=by simp [T,mul_sub]
theorem tsca(N:ℕ)(c:ℂ)(p:Letters):T N (C c*p)=C c*T N p:=by simp [T,ec];ring
theorem tletter(N:ℕ)(p:Letters)(n:ℕ):T N (p*X n)=monomialTrace N n*T N p:=by simp [T];ring
theorem tunit(N:ℕ):T N 1=sea N:=by simp [T]
theorem mW(N:ℕ)(p:Letters):W (M N p)=M N (J 2 p):=by rw [word_direction,matrix_direction]
theorem mD(N:ℕ)(p:Letters):centerDeriv (M N p)=M N (J 0 p):=by rw [←center_dir,matrix_direction]
theorem tW(N:ℕ)(p:Letters):CartW (T N p)=T N (J 2 p):=lift_cartan_W N p
theorem tD(N:ℕ)(p:Letters):v 0 (T N p)=T N (J 0 p):=lift_cartan_center N p

theorem actual_lowering(N:ℕ)(p:Letters):∃q:Letters,
    Wstar (M N p)=M N q ∧ CartLower (T N p)=T N q:=by
  obtain ⟨s,ms,es⟩:=trace_closure N p
  obtain ⟨r,mr,er⟩:=trace_closure N (J 2 p)
  change L (T N p)=T N s at es
  change L (T N (J 2 p))=T N r at er
  let q:=r-J 2 s-C ((2:ℂ)*N)*J 0 p
  have a:M N q=4*Wstar (M N p):=by
    rw [←true_matrix_lower,mW,mr,ms,mW,mD];simp only [q,map_sub,map_mul,mc,map_ofNat,map_natCast]
  have b:T N q=4*CartLower (T N p):=by
    rw [←true_cartan_lower,tW,er,es,tW,tD];rw [show T N q=T N r-T N (J 2 s)-C ((2:ℂ)*N)*T N (J 0 p) by dsimp only [q];rw [tsub,tsub,tsca]];simp only [map_mul,map_ofNat,map_natCast]
  refine ⟨C (4:ℂ)⁻¹*q,?_,?_⟩
  · rw [map_mul,mc,a,←mul_assoc,show (4:AdS5CFT4.Protected.TraceSplit.P N)=C (4:ℂ) by exact (map_ofNat C 4).symm,←map_mul,inv_mul_cancel₀ (show (4:ℂ)≠0 by norm_num),map_one,one_mul]
  · rw [tsca,b,←mul_assoc,show (4:P N)=C (4:ℂ) by exact (map_ofNat C 4).symm,←map_mul,inv_mul_cancel₀ (show (4:ℂ)≠0 by norm_num),map_one,one_mul]
#print axioms actual_lowering
end AdS5CFT4.Moduli.LLM.Radial

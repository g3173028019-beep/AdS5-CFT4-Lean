import AdS5CFT4.SUSY.PestunRealCKS
import AdS5CFT4.SUSY.PestunSaddleGaussian
/-! Join the proved real source CKS derivative and
off-shell gamma blocks to the actual local Cartan
gaugino transformation. This discharges the earlier
explicit CKS input in rawSaddleQ. The original
selected bosonic locus has F=0, constant Φ0=i a,
all other scalars zero; no claim of completeness over
arbitrary nontrivial gauge configurations. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunLocal
open AdS5CFT4.SUSY.PestunS4 (X4 omega omega_pos)

def orthoDerivative(r:ℝ)(x:X4)(μ:Fin 4):V:=
 (omega r x)⁻¹ • (jet r x north (c0 r) μ+conn r x μ *ᵥ epsWave r x)
theorem actual_ortho_twistor{r:ℝ}(R:0<r)(x:X4)(μ:Fin 4):
 orthoDerivative r x μ=gam (world μ) *ᵥ tildeWave r x:=by
 rw [orthoDerivative,actual_localizing_twistor R x μ,smul_smul,
   inv_mul_cancel₀ (omega_pos r x).ne',one_smul]
def timeBiv(μ:Fin 4):M:=(1/2:ℝ) • (gam (world μ)*(1:M)-(-(1:M))*gam (world μ))
theorem actual_time_biv(μ:Fin 4):timeBiv μ=gam (world μ):=by
 unfold timeBiv
 rw [mul_one,neg_mul,one_mul,sub_neg_eq_add]
 module
def actualQ(r:ℝ)(x:X4)(a:ℝ)(k:Fin 7→ℝ):V:=
 (a/2:ℝ) • (∑μ:Fin 4,timeBiv μ *ᵥ orthoDerivative r x μ)+
 ∑i:Fin 7,k i • nuWave r x i
theorem actual_Q_source_read{r:ℝ}(R:0<r)(x:X4)(a:ℝ)(k:Fin 7→ℝ):
 actualQ r x a k=rawSaddleQ r x a k:=by
 unfold actualQ rawSaddleQ
 simp_rw [actual_time_biv,actual_ortho_twistor R]
theorem actual_original_Q_locus{r:ℝ}(R:0<r)(x:X4)(a:ℝ)(k:Fin 7→ℝ):
 actualQ r x a k=0↔k=targetK r a:=by
 rw [actual_Q_source_read R,actual_Q_zero R]
theorem actual_original_QV{r:ℝ}(R:0<r)(x:X4)(a:ℝ)(k:Fin 7→ℝ):
 actualQ r x a k ⬝ᵥ actualQ r x a k=∑i:Fin 7,(k i-targetK r a i)^2:=by
 rw [actual_Q_source_read R,actual_Q_norm R]
#print axioms actual_Q_source_read
#print axioms actual_original_Q_locus
#print axioms actual_original_QV
end AdS5CFT4.SUSY.PestunLocal

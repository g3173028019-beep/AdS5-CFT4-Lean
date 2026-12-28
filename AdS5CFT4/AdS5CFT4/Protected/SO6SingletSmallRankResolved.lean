import AdS5CFT4.Protected.SO6SingletSmallRankBinding
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Resolve the actual O2×O2 quartic scalar singlet source
on the physical low-rank trace quotient, not its degenerate
4-vector presentation. The historical source is (0,0,−1/6,1). -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank
open Matrix Finset
open scoped Matrix
def source:Fin 4→ℝ:=![0,0,-1/6,1]
def v2:Fin 2→ℝ:=![-1/6,1]
def v3:Fin 3→ℝ:=![0,-1/6,1]
def P2(t:ℝ):ℝ:=(t-16)*(t+3)
def P3(t:ℝ):ℝ:=(3*t^3-59*t^2+196*t+480)/3
def D2(t:ℝ):Mat 2 2:=diagonal (fun _=>t)-h2
def D3(t:ℝ):Mat 3 3:=diagonal (fun _=>t)-h3
def w2(t:ℝ):Fin 2→ℝ:=![37/6-t/6,t-17]
def w3(t:ℝ):Fin 3→ℝ:=![8*t-96,-t^2/6+35*t/18+106/9,t^2-67*t/3+332/3]
def resolve2(t:ℝ):Fin 2→ℝ:=fun i=>w2 t i/P2 t
def resolve3(t:ℝ):Fin 3→ℝ:=fun i=>w3 t i/P3 t
def metric{n:ℕ}(G:Mat n n)(a b:Fin n→ℝ):ℝ:=dotProduct a (G.mulVec b)

theorem actual_sources:R2.mulVec source=v2 ∧ R3.mulVec source=v3:=by
 constructor <;>ext i <;>fin_cases i <;>
  norm_num [R2,R3,source,v2,v3,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

lemma adj2(t:ℝ):D2 t *ᵥ w2 t=P2 t • v2:=by
 ext i;fin_cases i <;>norm_num [D2,h2,w2,P2,v2,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>ring
lemma adj3(t:ℝ):D3 t *ᵥ w3 t=P3 t • v3:=by
 ext i;fin_cases i <;>norm_num [D3,h3,w3,P3,v3,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>ring

theorem actual_resolve2(t:ℝ)(hn:P2 t≠0):D2 t *ᵥ resolve2 t=v2:=by
 have E:resolve2 t=(P2 t)⁻¹•w2 t:=by ext i;simp [resolve2,div_eq_mul_inv,mul_comm]
 rw [E,Matrix.mulVec_smul,adj2,smul_smul,inv_mul_cancel₀ hn,one_smul]
theorem actual_resolve3(t:ℝ)(hn:P3 t≠0):D3 t *ᵥ resolve3 t=v3:=by
 have E:resolve3 t=(P3 t)⁻¹•w3 t:=by ext i;simp [resolve3,div_eq_mul_inv,mul_comm]
 rw [E,Matrix.mulVec_smul,adj3,smul_smul,inv_mul_cancel₀ hn,one_smul]

theorem unique2(t:ℝ)(hn:P2 t≠0)(v:Fin 2→ℝ)(hv:D2 t *ᵥ v=v2):v=resolve2 t:=by
 apply Matrix.mulVec_injective_of_det_ne_zero (M:=D2 t) (by simpa [D2,P2,physical_rank2_characteristic] using hn)
 rw [hv,actual_resolve2 t hn]
theorem unique3(t:ℝ)(hn:P3 t≠0)(v:Fin 3→ℝ)(hv:D3 t *ᵥ v=v3):v=resolve3 t:=by
 apply Matrix.mulVec_injective_of_det_ne_zero (M:=D3 t) (by simpa [D3,P3,physical_rank3_characteristic] using hn)
 rw [hv,actual_resolve3 t hn]

theorem normalized2(t:ℝ)(hn:P2 t≠0):
 metric g2 v2 (resolve2 t)/metric g2 v2 v2=(11*t-167)/(11*P2 t):=by
 norm_num [metric,g2,v2,resolve2,w2,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
 field_simp [hn];ring
theorem normalized3(t:ℝ)(hn:P3 t≠0):
 metric g3 v3 (resolve3 t)/metric g3 v3 v3=
 (39*t^2-803*t+3580)/(39*P3 t):=by
 norm_num [metric,g3,v3,resolve3,w3,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
 field_simp [hn];ring

#print axioms unique2
#print axioms unique3
#print axioms normalized2
#print axioms normalized3
end AdS5CFT4.Protected.SixSinglet.SmallRank

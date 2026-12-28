import AdS5CFT4.Gauge.RNDiracClifford
/-! Explicit actual 4-component helicity blocks at momentum along x3.
Radial, Lorentzian time, and momentum matrices preserve each of the
two subspaces. Their reductions are genuine matrix actions rather
than an imposed two-component model. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Matrix AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.SUSY
abbrev V2:=Fin 2→ℂ
abbrev M2:=Matrix (Fin 2) (Fin 2) ℂ
abbrev V4:=Spin→ℂ
def radial2:M2:=!![1,0;0,-1]
def time2:M2:=!![0,1;-1,0]
def momentum2(s:Fin 2):M2:=if s=0 then !![0,1;1,0] else !![0,-1;-1,0]
def embed(s:Fin 2)(u:V2):V4
 | Sum.inl i=>if i=s then u 0 else 0
 | Sum.inr i=>if i=s then u 1 else 0
def helicity(s:Fin 2):ℝ:=if s=0 then 1 else -1
theorem embed_linear(s:Fin 2)(a b:ℂ)(u w:V2):
    embed s (a • u+b • w)=a • embed s u+b • embed s w:=by
  ext i;rcases i with i|i <;>simp [embed] <;>split_ifs <;>simp
theorem embed_zero(s:Fin 2)(u:V2):embed s u=0↔u=0:=by
  constructor
  · intro H
    ext i;fin_cases i
    · simpa [embed] using congrFun H (Sum.inl s)
    · simpa [embed] using congrFun H (Sum.inr s)
  · rintro rfl;ext i;rcases i with i|i <;>simp [embed]
theorem radial_embed(s:Fin 2)(u:V2):gamma 0*ᵥembed s u=embed s (radial2*ᵥu):=by
  ext i;rcases i with i|i <;>fin_cases i <;>fin_cases s <;>
    norm_num [gamma,gammaScale,Γ,radial,radial2,embed,mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply]
theorem time_embed(s:Fin 2)(u:V2):gamma 4*ᵥembed s u=embed s (time2*ᵥu):=by
  ext i;rcases i with i|i <;>fin_cases i <;>fin_cases s <;>
    norm_num [gamma,gammaScale,Γ,fourth,time2,embed,mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]
theorem momentum_embed(s:Fin 2)(u:V2):gamma 3*ᵥembed s u=embed s (momentum2 s*ᵥu):=by
  ext i;rcases i with i|i <;>fin_cases i <;>fin_cases s <;>
    norm_num [gamma,gammaScale,Γ,off,sig,pauli,momentum2,embed,mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]
theorem pauli_embed(s:Fin 2)(u:V2):(gamma 0*gamma 4)*ᵥembed s u=
    embed s ((radial2*time2)*ᵥu):=by
  rw [←Matrix.mulVec_mulVec,time_embed,radial_embed,Matrix.mulVec_mulVec]
theorem helicity_pm(s:Fin 2):helicity s^2=1:=by fin_cases s <;>norm_num [helicity]
theorem momentum_sign(s:Fin 2):momentum2 s=(helicity s:ℂ) • (radial2*time2):=by
  fin_cases s <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    norm_num [momentum2,helicity,radial2,time2,Matrix.mul_apply,Fin.sum_univ_two]
#print axioms embed_zero
#print axioms radial_embed
#print axioms time_embed
#print axioms momentum_embed
#print axioms pauli_embed
end AdS5CFT4.Gauge.RNDirac

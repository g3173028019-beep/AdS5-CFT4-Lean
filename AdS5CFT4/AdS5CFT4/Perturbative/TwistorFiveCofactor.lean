import AdS5CFT4.Perturbative.MomentumTwistorSuperIncidence
/-! # Actual five-twistor cofactor relation.
Five ordinary momentum twistors in four dimensions have a signed
cofactor relation, including on degenerate configurations. The
associated degree-four odd numerator is a real exterior product,
invariant under the common odd translations χᵢ→χᵢ+Zᵢ·ξ. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Matrix Finset AdS5CFT4.SUSY
def tw4 (z:Z):Fin 4→ℂ:=fun r=>Sum.elim z.1 z.2 (finSumFinEquiv.symm r)
abbrev Five:=Fin 5→Fin 4→ℂ
def fiveMinor (z:Five) (i:Fin 5):Matrix (Fin 4) (Fin 4) ℂ:=fun r j=>z (i.succAbove j) r
def cofactor (z:Five) (i:Fin 5):ℂ:=(-1)^i.val*(fiveMinor z i).det
def dupRow (z:Five) (r:Fin 4):Matrix (Fin 5) (Fin 5) ℂ:=
  fun i j=>Fin.cases (z j r) (z j) i
theorem cofactor_relation_row (z:Five) (r:Fin 4):∑i:Fin 5,cofactor z i*z i r=0:=by
  have H:(dupRow z r).det=0:=det_zero_of_row_eq (i:=0) (j:=r.succ) (Fin.succ_ne_zero r).symm (by funext j;rfl)
  rw [det_succ_row_zero] at H
  calc
    _=∑i:Fin 5,(-1:ℂ)^i.val*(dupRow z r) 0 i*((dupRow z r).submatrix Fin.succ i.succAbove).det:=by
      apply sum_congr rfl
      intro i _
      unfold cofactor
      have E:(dupRow z r).submatrix Fin.succ i.succAbove=fiveMinor z i:=rfl
      rw [E]
      change (-1:ℂ)^i.val*(fiveMinor z i).det*z i r=(-1)^i.val*z i r*(fiveMinor z i).det
      ring
    _=0:=H
section Odd
variable {V:Type*}[AddCommGroup V][Module ℂ V]
def fiveQ (z:Five) (χ:Fin 5→Fin 4→V) (a:Fin 4):V:=∑i:Fin 5,cofactor z i•χ i a
def fiveDelta (z:Five) (χ:Fin 5→Fin 4→V):ExteriorAlgebra ℂ V:=ExteriorAlgebra.ιMulti ℂ 4 (fiveQ z χ)
def fiveDenom (z:Five):ℂ:=∏ i:Fin 5,cofactor z i
def fiveBracket (z:Five) (χ:Fin 5→Fin 4→V):ExteriorAlgebra ℂ V:=(fiveDenom z)⁻¹•fiveDelta z χ
def oddTranslate (z:Five) (χ:Fin 5→Fin 4→V) (ξ:Fin 4→Fin 4→V):Fin 5→Fin 4→V:=
  fun i a=>χ i a+∑r:Fin 4,z i r•ξ r a
theorem actual_fiveQ_translation (z:Five) (χ:Fin 5→Fin 4→V) (ξ:Fin 4→Fin 4→V) (a:Fin 4):
    fiveQ z (oddTranslate z χ ξ) a=fiveQ z χ a:=by
  unfold fiveQ oddTranslate
  simp only [smul_add,smul_sum,smul_smul,sum_add_distrib]
  rw [sum_comm (s:=univ)]
  simp only [←sum_smul,cofactor_relation_row,zero_smul,sum_const_zero,add_zero]
theorem actual_five_odd_translation (z:Five) (χ:Fin 5→Fin 4→V) (ξ:Fin 4→Fin 4→V):
    fiveBracket z (oddTranslate z χ ξ)=fiveBracket z χ:=by
  have H:fiveQ z (oddTranslate z χ ξ)=fiveQ z χ:=funext (actual_fiveQ_translation z χ ξ)
  unfold fiveBracket fiveDelta
  rw [H]
end Odd
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.cofactor_relation_row
#print axioms AdS5CFT4.Perturbative.Twistor.actual_five_odd_translation

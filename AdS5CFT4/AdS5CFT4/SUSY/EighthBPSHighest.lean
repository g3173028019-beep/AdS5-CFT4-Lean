import AdS5CFT4.SUSY.EighthBPSColorGram

/-! The chosen six-letter determinant in three adjacent SU(4)
bivectors e₀∧e_j (j=1,2,3) has highest character g₀₀⁶g₁₁²g₂₂²g₃₃².
This gives [4,0,0], in the orientation of QuarterBPS. Nonzero at
every SU(N), N≥4, via an explicit commuting traceless field. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.EighthBPS

def witness{n:ℕ}(h:3≤n):Config n:=fun i j=>if i=Fin.castLE h j then 1 else 0
lemma witness_sum{n:ℕ}(h:3≤n)(j:Fin 3):(∑i:Fin n,witness h i j)=1:=by
 simp [witness]

theorem witness_gram{n:ℕ}(h:3≤n):
 gram (relativeRows (witness h))=(1:Matrix (Fin 3) (Fin 3) ℂ)+Matrix.of (fun _ _=>1):=by
 ext j k
 unfold gram
 rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
 simp only [Matrix.transpose_apply,relativeRows,Fin.lastCases_castSucc,Fin.lastCases_last,witness_sum,
   neg_mul_neg,one_mul,Matrix.add_apply,Matrix.of_apply]
 have Q:(∑i:Fin n,witness h i j*witness h i k)=if j=k then 1 else 0:=by
  classical
  by_cases E:j=k
  · subst k
    simp only [witness,ite_mul,one_mul,zero_mul]
    simp
  · have H:Fin.castLE h j≠Fin.castLE h k:=fun K=>E (Fin.castLE_injective h K)
    simp [witness,ite_mul,H,E,Ne.symm E]
 rw [Q,Matrix.one_apply]

theorem nonzero_witness{n:ℕ}(h:3≤n):
 sixTrace (relativeRows (witness h))=4:=by
 rw [sixTrace,witness_gram,Matrix.det_fin_three]
 norm_num [Matrix.one_apply,Matrix.of_apply]

abbrev FourField(N:ℕ):Type:=Fin 4→Fin 4→Fin N→ℂ
def source{N:ℕ}(φ:FourField N):Config N:=fun i j=>φ 0 j.succ i
def rotated{N:ℕ}(φ:FourField N)(g:Matrix (Fin 4) (Fin 4) ℂ):FourField N:=
 fun i j k=>∑a:Fin 4,∑b:Fin 4,g a i*g b j*φ a b k
def flavorG(g:Matrix (Fin 4) (Fin 4) ℂ):Matrix (Fin 3) (Fin 3) ℂ:=
 fun i j=>g 0 0*g i.succ j.succ
def topCharacter(g:Matrix (Fin 4) (Fin 4) ℂ):ℂ:=g 0 0^6*g 1 1^2*g 2 2^2*g 3 3^2

theorem actual_rotate{N:ℕ}(φ:FourField N)(g:Matrix (Fin 4) (Fin 4) ℂ)
 (sk:∀k,φ 0 0 k=0)(tri:∀i j:Fin 4,j < i →g i j=0):
 source (rotated φ g)=source φ*flavorG g:=by
 ext k j
 simp only [source,rotated,Matrix.mul_apply,flavorG,Fin.sum_univ_four,Fin.sum_univ_three]
 simp [tri 1 0 (by decide),tri 2 0 (by decide),tri 3 0 (by decide),sk]
 ring

theorem flavor_det(g:Matrix (Fin 4) (Fin 4) ℂ)(tri:∀i j:Fin 4,j < i →g i j=0):
 (flavorG g).det^2=topCharacter g:=by
 rw [Matrix.det_fin_three]
 simp [flavorG,tri 2 1 (by decide),tri 3 1 (by decide),tri 3 2 (by decide)]
 unfold topCharacter
 ring

theorem actual_highest{N:ℕ}(φ:FourField N)(g:Matrix (Fin 4) (Fin 4) ℂ)
 (sk:∀k,φ 0 0 k=0)(tri:∀i j:Fin 4,j < i →g i j=0):
 sixTrace (source (rotated φ g))=topCharacter g*sixTrace (source φ):=by
 rw [actual_rotate φ g sk tri,flavor_action,flavor_det g tri]

theorem dynkin_character {t:ℂ}(hn:t≠0):
 topCharacter (Matrix.diagonal ![t,t⁻¹,1,1])=t^4 ∧
 topCharacter (Matrix.diagonal ![1,t,t⁻¹,1])=1 ∧
 topCharacter (Matrix.diagonal ![1,1,t,t⁻¹])=1:=by
 unfold topCharacter
 constructor
 · simp;field_simp [hn]
 · constructor <;> simp <;> field_simp [hn]

#print axioms nonzero_witness
#print axioms actual_highest
#print axioms dynkin_character
end AdS5CFT4.SUSY.EighthBPS

import AdS5CFT4.Localization.TorusReduction
/-! # Six-dimensional Abelian chiral tensor compactification: actual exterior basis
The four external coordinates have Lorentzian metric (-,+,+,+). The six
two-form coordinates are the ordered wedges 01,02,03,23,13,12. We identify
their actual wedge signs / inverse-metric induced Gram before using the
external Hodge star. See Verlinde hep-th/9506011 §4 for the tensor reduction
and Dolan–Sun arXiv:1411.2563 for the torus/gauge coupling dictionary. -/
open Real Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.TensorTorus
abbrev F2:=Fin 6→ℝ
abbrev X4:=Fin 4→ℝ
abbrev TorusOne:=Fin 2→ℝ

def pairBasis(p:Fin 6):Fin 2→Fin 4:=(![![0,1],![0,2],![0,3],![2,3],![1,3],![1,2]] : Fin 6→Fin 2→Fin 4) p
def etaInv:Matrix (Fin 4) (Fin 4) ℝ:=!![-1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1]
/-- Interior wedge sign is exactly the alternating coordinate word. Repeated
indices give zero; each reversed ordered pair contributes one sign. -/
def wordSign {n:ℕ}(w:Fin n→Fin n):ℤ:=
  if ((univ : Finset (Fin n×Fin n)).filter (fun p↦p.1<p.2 ∧ w p.1=w p.2)).card=0
  then (-1)^((univ : Finset (Fin n×Fin n)).filter (fun p↦p.1<p.2 ∧ w p.2<w p.1)).card
  else 0
def pairSign(p q:Fin 6):ℤ:=wordSign (Fin.append (pairBasis p) (pairBasis q))
def pairGram(p q:Fin 6):ℝ:=(etaInv.submatrix (pairBasis p) (pairBasis q)).det
def wtable:Fin 6→Fin 6→ℤ:=
  ![![0,0,0,1,0,0],![0,0,0,0,-1,0],![0,0,0,0,0,1],
    ![1,0,0,0,0,0],![0,-1,0,0,0,0],![0,0,1,0,0,0]]
set_option maxHeartbeats 500000 in
theorem actual_pair_sign:∀p q,pairSign p q=wtable p q:=by decide
theorem actual_pair_gram(p q:Fin 6):pairGram p q=
    if p=q then (if p.val<3 then -1 else 1) else 0:=by
  rw [pairGram,Matrix.det_fin_two]
  fin_cases p <;> fin_cases q <;> norm_num [etaInv,pairBasis,Matrix.submatrix_apply]
def wedge4(F G:F2):ℝ:=F 0*G 3+F 3*G 0-F 1*G 4-F 4*G 1+F 2*G 5+F 5*G 2
def dot4(F G:F2):ℝ:= -F 0*G 0-F 1*G 1-F 2*G 2+F 3*G 3+F 4*G 4+F 5*G 5
theorem wedge4_actual(F G:F2):
    (∑p:Fin 6,∑q:Fin 6,(pairSign p q:ℝ)*F p*G q)=wedge4 F G:=by
  simp only [actual_pair_sign,wtable,Fin.sum_univ_succ]
  simp [wedge4];ring
theorem dot4_actual(F G:F2):
    (∑p:Fin 6,∑q:Fin 6,pairGram p q*F p*G q)=dot4 F G:=by
  simp only [actual_pair_gram,Fin.sum_univ_succ]
  simp [dot4];ring
def star4(F:F2):F2:=![F 3,-F 4,F 5,-F 0,F 1,-F 2]
theorem star4_actual(F G:F2):wedge4 F (star4 G)=dot4 F G:=by
  simp [wedge4,dot4,star4];ring
theorem star4_sq(F:F2):star4 (star4 F) = -F:=by
  ext i;fin_cases i <;> simp [star4] <;> ring
theorem star4_add(F G:F2):star4 (F+G)=star4 F+star4 G:=by
  ext i;fin_cases i <;> simp [star4] <;> ring
theorem star4_scale(c:ℝ)(F:F2):star4 (c•F)=c•star4 F:=by
  ext i;fin_cases i <;> simp [star4,Pi.smul_apply] <;> ring
theorem wedge4_nondegenerate(G:F2)(H:∀F,wedge4 F G=0):G=0:=by
  have E(j:Fin 6):wedge4 (fun i↦if i=j then 1 else 0) G=0:=H _
  have H0:=E 0
  have H1:=E 1
  have H2:=E 2
  have H3:=E 3
  have H4:=E 4
  have H5:=E 5
  simp [wedge4] at H0 H1 H2 H3 H4 H5
  ext i;fin_cases i <;> simp_all
#print axioms wedge4_actual
#print axioms dot4_actual
#print axioms star4_actual
#print axioms wedge4_nondegenerate
end AdS5CFT4.Localization.TensorTorus

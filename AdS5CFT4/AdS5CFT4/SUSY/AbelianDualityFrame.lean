import AdS5CFT4.SUSY.BoundaryFreeMaxwellStress
/-! Actual Lorentzian U(1) Maxwell two-form, Hodge star and
kinetic/theta contractions in four dimensions. Space-time
signature (-+++), orientation ε0123=1, E_i=F0i and
B_i=εijk Fjk/2, so *F=(B,-E). We keep the exact local classical
duality separate from quantized global flux sectors.
Source Witten hep-th/9505186, Sela arXiv:2401.05032 Eq.(1)-(2)
(Euclidean there); here the equivalent Lorentzian signs are
explicitly checked. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.AbelianDual
open BoundaryFree (eps)
abbrev V:=Fin 3→ℝ
abbrev Ix:=Unit⊕Fin 3
abbrev Form:=Ix→Ix→ℝ
def sig:Ix→ℝ
 | .inl _=> -1
 | .inr _=>1
def fourEps:Ix→Ix→Ix→Ix→ℝ
 | .inl _,.inr i,.inr j,.inr k=>eps i j k
 | .inr i,.inl _,.inr j,.inr k=> -eps i j k
 | .inr i,.inr j,.inl _,.inr k=>eps i j k
 | .inr i,.inr j,.inr k,.inl _=> -eps i j k
 | _,_,_,_=>0
def form(E B:V):Form
 | .inl _,.inl _=>0
 | .inl _,.inr i=>E i
 | .inr i,.inl _=> -E i
 | .inr i,.inr j=>∑k:Fin 3,eps i j k*B k
def starF(F:Form)(i j:Ix):ℝ:=1/2*∑k:Ix,∑l:Ix,fourEps i j k l*sig k*sig l*F k l
theorem actual_star(E B:V):starF (form E B)=form B (-E):=by
 funext i j
 cases i <;>cases j
 · simp [starF,form,fourEps,sig,Fintype.sum_sum_type]
 · rename_i _ j
   fin_cases j <;>simp [starF,form,fourEps,sig,Fintype.sum_sum_type,Fin.sum_univ_three,eps] <;>ring
 · rename_i i _
   fin_cases i <;>simp [starF,form,fourEps,sig,Fintype.sum_sum_type,Fin.sum_univ_three,eps] <;>ring
 · rename_i i j
   fin_cases i <;>fin_cases j <;>simp [starF,form,fourEps,sig,Fintype.sum_sum_type,Fin.sum_univ_three,eps] <;>ring
theorem actual_star_sq(E B:V):starF (starF (form E B))= -(form E B):=by
 rw [actual_star,actual_star]
 funext i j
 cases i <;>cases j <;>simp [form,Finset.sum_neg_distrib]
def dot(E B:V):ℝ:=∑i:Fin 3,E i*B i
def contract(F G:Form):ℝ:=∑i:Ix,∑j:Ix,sig i*sig j*F i j*G i j
theorem actual_contract(E B U W:V):
 contract (form E B) (form U W)=2*(dot B W-dot E U):=by
 simp [contract,form,sig,Fintype.sum_sum_type,Fin.sum_univ_three,eps,dot]
 ring
def maxwellL(x y:ℝ)(E B:V):ℝ:=
 -y/4*contract (form E B) (form E B)+x/4*contract (form E B) (starF (form E B))
theorem actual_L(x y:ℝ)(E B:V):
 maxwellL x y E B=y/2*(dot E E-dot B B)-x*dot E B:=by
 unfold maxwellL
 rw [actual_star,actual_contract,actual_contract]
 simp [dot,Fin.sum_univ_three]
 ring
def dualForm(x y:ℝ)(E B:V):Form:=fun i j=>x*form E B i j+y*starF (form E B) i j
theorem actual_dual_form(x y:ℝ)(E B:V):
 dualForm x y E B=form (fun i=>x*E i+y*B i) (fun i=>x*B i-y*E i):=by
 unfold dualForm
 rw [actual_star]
 funext i j
 cases i <;>cases j <;>simp [form,Fin.sum_univ_three] <;>ring
#print axioms actual_star
#print axioms actual_star_sq
#print axioms actual_contract
#print axioms actual_L
#print axioms actual_dual_form
end AdS5CFT4.SUSY.AbelianDual

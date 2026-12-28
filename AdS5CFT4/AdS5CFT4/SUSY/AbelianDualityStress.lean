import AdS5CFT4.SUSY.AbelianDualityMoebius
/-! Actual Lorentzian stress from the literal two-form and
metric. The theta term is metric-independent. Full stress
is invariant under the computed local electromagnetic
doublet and transformed Im tau, not just the energy. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.AbelianDual
open BoundaryFree (eps)
def met(i j:Ix):ℝ:=if i=j then sig i else 0
def stress(y:ℝ)(E B:V)(i j:Ix):ℝ:=y*((∑k:Ix,sig k*form E B i k*form E B j k)-
 met i j/4*contract (form E B) (form E B))
def poynting(E B:V)(i:Fin 3):ℝ:=∑j:Fin 3,∑k:Fin 3,eps i j k*E j*B k
def stressRead(y:ℝ)(E B:V):Ix→Ix→ℝ
 | .inl _,.inl _=>y/2*(dot E E+dot B B)
 | .inl _,.inr j=>y*poynting E B j
 | .inr i,.inl _=>y*poynting E B i
 | .inr i,.inr j=>y*((if i=j then 1 else 0)/2*(dot E E+dot B B)-E i*E j-B i*B j)
theorem actual_stress(y:ℝ)(E B:V):stress y E B=stressRead y E B:=by
 funext i j
 unfold stress
 rw [actual_contract]
 cases i <;>cases j
 · simp [stressRead,met,form,sig,dot,Fintype.sum_sum_type,Fin.sum_univ_three];ring
 · rename_i _ j
   fin_cases j <;>simp [stressRead,met,form,sig,dot,poynting,Fintype.sum_sum_type,Fin.sum_univ_three,eps] <;>ring <;>simp
 · rename_i i _
   fin_cases i <;>simp [stressRead,met,form,sig,dot,poynting,Fintype.sum_sum_type,Fin.sum_univ_three,eps] <;>ring <;>simp
 · rename_i i j
   fin_cases i <;>fin_cases j <;>simp [stressRead,met,form,sig,dot,Fintype.sum_sum_type,Fin.sum_univ_three,eps] <;>ring <;>simp
lemma transformed_pair_trace(M:SL)(x y:ℝ)(E B:V):
 dot (newE M x y E B) (newE M x y E B)+dot (newB M x y E B) (newB M x y E B)=
 denSq M x y*(dot E E+dot B B):=by
 unfold dot
 rw [←Finset.sum_add_distrib]
 simp_rw [actual_pair_sum]
 rw [←Finset.mul_sum,Finset.sum_add_distrib]
lemma actual_poynting_transform(M:SL)(x y:ℝ)(E B:V)(i:Fin 3):
 poynting (newE M x y E B) (newB M x y E B) i=denSq M x y*poynting E B i:=by
 fin_cases i
 · simp [poynting,eps,Fin.sum_univ_three]
   exact actual_cross_pair M x y E B 1 2
 · simp [poynting,eps,Fin.sum_univ_three]
   linear_combination actual_cross_pair M x y E B 2 0
 · simp [poynting,eps,Fin.sum_univ_three]
   exact actual_cross_pair M x y E B 0 1
theorem actual_T_invariant(M:SL)(x:ℝ){y:ℝ}(h:0<y)(E B:V):
 stress (newY M x y) (newE M x y E B) (newB M x y E B)=stress y E B:=by
 rw [actual_stress,actual_stress]
 funext i j
 have Z:denSq M x y≠0:=(den_pos M x h).ne'
 cases i <;>cases j
 · simp only [stressRead,transformed_pair_trace,newY]
   field_simp [Z] <;>ring
 · simp only [stressRead,actual_poynting_transform,newY]
   field_simp [Z]
 · simp only [stressRead,actual_poynting_transform,newY]
   field_simp [Z]
 · rename_i i j
   simp only [stressRead,transformed_pair_trace]
   have E':newE M x y E B i*newE M x y E B j+newB M x y E B i*newB M x y E B j=
    denSq M x y*(E i*E j+B i*B j):=actual_pair_sum M x y E B i j
   rw [show ∀a b c:ℝ,a-b-c=a-(b+c) by intros;ring,E',newY]
   field_simp [Z] <;>ring
#print axioms actual_stress
#print axioms actual_poynting_transform
#print axioms actual_T_invariant
end AdS5CFT4.SUSY.AbelianDual

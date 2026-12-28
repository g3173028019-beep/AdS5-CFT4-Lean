import AdS5CFT4.SUSY.HooftLineHardColor
/-! Leading Cartan displacement source of a singular
half-BPS magnetic line: actual original Euclidean
Maxwell + scalar stress in trace-orthonormal diagonal
color convention. Vary the regular fluctuation fields
linearly around B_0=b n/(2r²), ∇Φ_0=−B_0. The ordinary
stress flux thus measures both magnetic and scalar forces;
improvement and Gaussian response are handled separately. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.HooftLine
def kr3(i j:Fin 3):ℝ:=if i=j then 1 else 0
def magF(B:Fin 3→ℝ)(i j:Fin 3):ℝ:= -crossMat B i j
def magStress(B:Fin 3→ℝ)(i j:Fin 3):ℝ:=
 (∑k:Fin 3,magF B i k*magF B j k)-
 kr3 i j/4*(∑k:Fin 3,∑l:Fin 3,magF B k l^2)
def scalarStress(S:Fin 3→ℝ)(i j:Fin 3):ℝ:=S i*S j-kr3 i j/2*dot3 S S
theorem actual_mag_stress(B:Fin 3→ℝ)(i j:Fin 3):
 magStress B i j=kr3 i j/2*dot3 B B-B i*B j:=by
 fin_cases i <;>fin_cases j <;>simp [magStress,magF,crossMat,kr3,dot3,Fin.sum_univ_three] <;>ring
def poleB(b r:ℝ)(N:Fin 3→ℝ)(i:Fin 3):ℝ:=b/(2*r^2)*N i
def poleS(b r:ℝ)(N:Fin 3→ℝ)(i:Fin 3):ℝ:= -poleB b r N i
def addField(B U:Fin 3→ℝ)(t:ℝ)(i:Fin 3):ℝ:=B i+t*U i
def magFirst(B U:Fin 3→ℝ)(i j:Fin 3):ℝ:=kr3 i j*dot3 B U-B i*U j-U i*B j
def scalarFirst(S U:Fin 3→ℝ)(i j:Fin 3):ℝ:=S i*U j+U i*S j-kr3 i j*dot3 S U
theorem actual_mag_first(B U:Fin 3→ℝ)(i j:Fin 3):
 HasDerivAt (fun t=>magStress (addField B U t) i j) (magFirst B U i j) 0:=by
 have E:(fun t=>magStress (addField B U t) i j)=
  fun t=>magStress B i j+t*magFirst B U i j+t^2*magStress U i j:=by
  funext t
  simp [actual_mag_stress,magFirst,addField,dot3,Fin.sum_univ_three]
  ring
 rw [E]
 convert (((hasDerivAt_const 0 (magStress B i j)).add
  ((hasDerivAt_id 0).mul_const (magFirst B U i j))).add
  ((hasDerivAt_pow 2 0).mul_const (magStress U i j))) using 1
 · rfl
 · norm_num
theorem actual_scalar_first(S U:Fin 3→ℝ)(i j:Fin 3):
 HasDerivAt (fun t=>scalarStress (addField S U t) i j) (scalarFirst S U i j) 0:=by
 have E:(fun t=>scalarStress (addField S U t) i j)=
  fun t=>scalarStress S i j+t*scalarFirst S U i j+t^2*scalarStress U i j:=by
  funext t
  simp [scalarStress,scalarFirst,addField,dot3,Fin.sum_univ_three];ring
 rw [E]
 convert (((hasDerivAt_const 0 (scalarStress S i j)).add
  ((hasDerivAt_id 0).mul_const (scalarFirst S U i j))).add
  ((hasDerivAt_pow 2 0).mul_const (scalarStress U i j))) using 1
 · rfl
 · norm_num
theorem actual_mag_force(b r:ℝ)(N U:Fin 3→ℝ)(hn:dot3 N N=1)(i:Fin 3):
 (∑j:Fin 3,N j*magFirst (poleB b r N) U i j)= -b/(2*r^2)*U i:=by
 have E:dot3 (poleB b r N) U=b/(2*r^2)*dot3 N U:=by
  unfold dot3 poleB;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
 simp only [magFirst,E,poleB,kr3,mul_sub,Finset.sum_sub_distrib]
 have Q:∑j:Fin 3,N j*((if i=j then (1:ℝ) else 0)*(b/(2*r^2)*dot3 N U))=
  N i*(b/(2*r^2)*dot3 N U):=by
   fin_cases i <;>simp [Fin.sum_univ_three]
 rw [Q]
 unfold dot3 at hn ⊢
 simp only [Finset.mul_sum]
 simp [Fin.sum_univ_three] at hn ⊢
 linear_combination -(b/(2*r^2)*U i)*hn
theorem actual_scalar_force(b r:ℝ)(N U:Fin 3→ℝ)(hn:dot3 N N=1)(i:Fin 3):
 (∑j:Fin 3,N j*scalarFirst (poleS b r N) U i j)= -b/(2*r^2)*U i:=by
 have E:dot3 (poleS b r N) U= -(b/(2*r^2))*dot3 N U:=by
  unfold dot3 poleS poleB;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
 simp only [scalarFirst,E,poleS,poleB,kr3,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
 have Q:∑j:Fin 3,N j*((if i=j then (1:ℝ) else 0)*(-(b/(2*r^2))*dot3 N U))=
  N i*(-(b/(2*r^2))*dot3 N U):=by
   fin_cases i <;>simp [Fin.sum_univ_three]
 rw [Q]
 unfold dot3 at hn ⊢
 simp only [Finset.mul_sum]
 simp [Fin.sum_univ_three] at hn ⊢
 linear_combination -(b/(2*r^2)*U i)*hn
theorem actual_minimal_flux(b r g:ℝ)(hr:r≠0)(N U V:Fin 3→ℝ)(hn:dot3 N N=1)(i:Fin 3):
 (2/g^2)*r^2*((∑j:Fin 3,N j*magFirst (poleB b r N) U i j)+
 (∑j:Fin 3,N j*scalarFirst (poleS b r N) V i j))=
 -b/g^2*(U i+V i):=by
 rw [actual_mag_force _ _ _ _ hn,actual_scalar_force _ _ _ _ hn]
 field_simp [hr] <;>ring
#print axioms actual_mag_stress
#print axioms actual_mag_first
#print axioms actual_scalar_first
#print axioms actual_minimal_flux
end AdS5CFT4.SUSY.HooftLine

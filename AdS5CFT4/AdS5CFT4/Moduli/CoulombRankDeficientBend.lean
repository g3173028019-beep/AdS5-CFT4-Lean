import AdS5CFT4.Moduli.CoulombInfinitesimalMassReadout
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry.Infinitesimal
open StaticForce Finset Matrix
open scoped BigOperators InnerProductSpace

def lineIndex:Fin 3→ℝ:=![-1,0,1]
def bendIndex:Fin 3→ℝ:=![-1/3,2/3,-1/3]
def rankOneVac:Positions 3:=fun a I=>if I=0 then lineIndex a else 0
def transverseBend:Positions 3:=fun a I=>if I=1 then bendIndex a else 0
theorem actual_all_bend_centered(t:ℝ)(I:Fin 6):∑a,shifted rankOneVac transverseBend t a I=0:=by
 rw [Fin.sum_univ_three]
 by_cases h:I=0 <;> by_cases k:I=1 <;>
  norm_num [shifted,rankOneVac,transverseBend,lineIndex,bendIndex,h,k] <;>ring
theorem actual_bend_mass_sq{g:ℝ}(gp:0<g)(t:ℝ)(a b:Fin 3):
 physicalMass g (shifted rankOneVac transverseBend t) a b^2=g^2*((lineIndex b-lineIndex a)^2+t^2*(bendIndex b-bendIndex a)^2):=by
 rw [norm_point_mass gp,mul_pow,EuclideanSpace.real_norm_sq_eq]
 simp [point,scalarCoordinates,shifted,rankOneVac,transverseBend,PiLp.sub_apply,Fin.sum_univ_succ] <;> ring <;> simp
theorem bend_first_order_invisible{g:ℝ}(gp:0<g):stationaryMasses g rankOneVac transverseBend:=by
 intro a b
 rw [(actual_mass_square_jet gp rankOneVac transverseBend a b).deriv]
 have H:inner ℝ (point rankOneVac b-point rankOneVac a) (point transverseBend b-point transverseBend a)=0:=by
  rw [PiLp.inner_apply]
  simp [point,scalarCoordinates,rankOneVac,transverseBend,PiLp.sub_apply,Real.inner_apply,Fin.sum_univ_succ]
 rw [H,mul_zero]
theorem actual_bend_adjacent{g:ℝ}(gp:0<g)(t:ℝ):
 physicalMass g (shifted rankOneVac transverseBend t) 0 1^2=g^2*(1+t^2) ∧
 physicalMass g (shifted rankOneVac transverseBend t) 1 2^2=g^2*(1+t^2) ∧
 physicalMass g (shifted rankOneVac transverseBend t) 0 2^2=4*g^2:=by
 refine ⟨?_,?_,?_⟩ <;> rw [actual_bend_mass_sq gp] <;> norm_num [lineIndex,bendIndex] <;>ring
theorem bend_not_rigid:¬∃(A:D3Transverse→ₗ[ℝ] D3Transverse)(c:D3Transverse),∀i,point transverseBend i=A (point rankOneVac i)+c:=by
 rintro ⟨A,c,J⟩
 have E:point rankOneVac 0+point rankOneVac 2=(2:ℝ) • point rankOneVac 1:=by
  ext I;by_cases h:I=0 <;>simp [point,scalarCoordinates,rankOneVac,lineIndex,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,h]
 have H:point transverseBend 0+point transverseBend 2=(2:ℝ) • point transverseBend 1:=by
  calc
   _=A (point rankOneVac 0+point rankOneVac 2)+(2:ℝ) • c:=by rw [J 0,J 2,map_add,two_smul];abel
   _=A ((2:ℝ) • point rankOneVac 1)+(2:ℝ) • c:=by rw [E]
   _=(2:ℝ) • (A (point rankOneVac 1)+c):=by rw [map_smul,smul_add]
   _=_:=by rw [←J 1]
 have Z:=congrArg (fun z:D3Transverse=>z (1:Fin 6)) H
 norm_num [point,scalarCoordinates,transverseBend,bendIndex,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at Z
def bendMinorIndices:Fin 2→Fin 3:=![1,2]
theorem actual_bend_gram{g:ℝ}(gp:0<g)(t:ℝ):
 (massGram g (shifted rankOneVac transverseBend t) 0).submatrix bendMinorIndices bendMinorIndices=!![1+t^2,2;2,4]:=by
 ext i j;fin_cases i <;>fin_cases j <;>
  simp [massGram,Matrix.submatrix_apply,bendMinorIndices,actual_bend_mass_sq gp,lineIndex,bendIndex] <;>
  field_simp [gp.ne'] <;>ring
theorem actual_bend_determinant{g:ℝ}(gp:0<g)(t:ℝ):
 ((massGram g (shifted rankOneVac transverseBend t) 0).submatrix bendMinorIndices bendMinorIndices).det=4*t^2:=by
 rw [actual_bend_gram gp,Matrix.det_fin_two_of]
 ring
theorem actual_two_directions_after_bend{g t:ℝ}(gp:0<g)(ht:t≠0):
 LinearIndependent ℝ (centered (shifted rankOneVac transverseBend t) 0 ∘ bendMinorIndices):=by
 apply detected_independent gp _ _
 rw [actual_bend_determinant gp]
 positivity
#print axioms bend_first_order_invisible
#print axioms bend_not_rigid
#print axioms actual_bend_determinant
#print axioms actual_two_directions_after_bend
end AdS5CFT4.Moduli.DistanceGeometry.Infinitesimal

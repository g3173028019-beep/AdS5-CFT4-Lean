import AdS5CFT4.Protected.StringPoleFullPhysical
import AdS5CFT4.Protected.StringPoleS8MeasuredGram

/-! Original SO(9) normalized angular partial-wave projections of
the first three massive reduced scalar Virasoro-Shapiro residues.
The tensor t8t8R^4 polarization numerator is stripped, so these
scalar harmonic coefficients are not claimed to determine the
entire closed-string spin/polarization sum. -/
noncomputable section
namespace AdS5CFT4.Protected.StringPole
open MeasureTheory Real Finset
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure)
open scoped Classical

local instance:CompactSpace Sphere8:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:Ambient9) 1)
local instance:IsFiniteMeasure sphere8Measure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure Ambient9).toSphere))

def zonal:Fin 3→ℝ→ℝ:=![p0,p2,p4]
def multiplicity:Fin 3→ℝ:=![1,44,450]

lemma zonal_continuous(j:Fin 3):Continuous (zonal j):=by
 fin_cases j
 · change Continuous p0;unfold p0;fun_prop
 · change Continuous p2;unfold p2;fun_prop
 · change Continuous p4;unfold p4;fun_prop
lemma dimension_pos(j:Fin 3):0<multiplicity j:=by fin_cases j <;>norm_num [multiplicity]

lemma read_swap(u:Ambient9)(f g:ℝ→ℝ):
 meanRead u (fun x=>f x*g x)=meanRead u (fun x=>g x*f x):=by
 congr 1
 funext x;ring

set_option maxHeartbeats 500000 in
theorem orthogonalZonal(u:Ambient9)(hu:‖u‖=1)(i j:Fin 3):
 meanRead u (fun x=>zonal i x*zonal j x)=(if i=j then 1/multiplicity i else 0):=by
 fin_cases i <;>fin_cases j <;>norm_num [zonal,multiplicity]
 · exact gram00 u hu
 · exact gram02 u hu
 · exact gram04 u hu
 · rw [read_swap];exact gram02 u hu
 · exact gram22 u hu
 · exact gram24 u hu
 · rw [read_swap];exact gram04 u hu
 · rw [read_swap];exact gram24 u hu
 · exact gram44 u hu

lemma read_integrable(u:Ambient9)(f:ℝ→ℝ)(H:Continuous f):
 Integrable (fun ω:Sphere8=>f (cosCoord u ω)) sphere8Measure:=by
 apply Continuous.integrable_of_hasCompactSupport (H.comp (coordinate_continuous u))
 exact HasCompactSupport.of_compactSpace _

def expansion(c:Fin 3→ℝ)(x:ℝ):ℝ:=∑j:Fin 3,c j*zonal j x
def projection(u:Ambient9)(f:ℝ→ℝ)(i:Fin 3):ℝ:=
 multiplicity i*meanRead u (fun x=>f x*zonal i x)

theorem real_projection(u:Ambient9)(hu:‖u‖=1)(c:Fin 3→ℝ)(i:Fin 3):
 projection u (expansion c) i=c i:=by
 unfold projection
 have E:(fun x=>expansion c x*zonal i x)=(fun x=>∑j:Fin 3,c j*(zonal j x*zonal i x)):=by
  funext x
  unfold expansion
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  ring
 rw [E]
 have F:meanRead u (fun x=>∑j:Fin 3,c j*(zonal j x*zonal i x))=
   ∑j:Fin 3,c j*meanRead u (fun x=>zonal j x*zonal i x):=by
  unfold meanRead
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,Finset.sum_div,mul_div_assoc]
  · intro j _
    exact (read_integrable u _ ((zonal_continuous j).mul (zonal_continuous i))).const_mul _
 rw [F]
 simp_rw [orthogonalZonal u hu]
 have Q:(∑j:Fin 3,c j*(if j=i then 1/multiplicity j else 0))=c i*(1/multiplicity i):=by simp [mul_ite]
 rw [Q]
 field_simp [(dimension_pos i).ne']

def firstCoeffs:Fin 3→ℝ:=![1,0,0]
def secondCoeffs:Fin 3→ℝ:=![1/36,2/9,0]
def thirdCoeffs:Fin 3→ℝ:=![1/396,7/234,45/572]

theorem actual_first_expansion:angularResidue 0=expansion firstCoeffs:=by
 funext x
 rw [first_angular]
 simp [expansion,firstCoeffs,zonal,p0,p2,p4,Fin.sum_univ_succ]
theorem actual_second_expansion:angularResidue 1=expansion secondCoeffs:=by
 funext x
 rw [second_angular]
 simp [expansion,secondCoeffs,zonal,p0,p2,p4,Fin.sum_univ_succ]
 ring
theorem actual_third_expansion:angularResidue 2=expansion thirdCoeffs:=by
 funext x
 rw [third_angular]
 simp [expansion,thirdCoeffs,zonal,p0,p2,p4,Fin.sum_univ_succ]
 ring

/-- The actual physical scalar partial-wave coefficients; all three
levels are obtained by integrating the analytic residue's polynomial
extension over the measured original S8 geometry. -/
theorem first_three_physical_projections(u:Ambient9)(hu:‖u‖=1)(i:Fin 3):
 projection u (angularResidue 0) i=firstCoeffs i ∧
 projection u (angularResidue 1) i=secondCoeffs i ∧
 projection u (angularResidue 2) i=thirdCoeffs i:=by
 rw [actual_first_expansion,actual_second_expansion,actual_third_expansion]
 exact ⟨real_projection u hu firstCoeffs i,real_projection u hu secondCoeffs i,real_projection u hu thirdCoeffs i⟩

theorem physical_nonnegative(i:Fin 3):
 0≤firstCoeffs i ∧ 0≤secondCoeffs i ∧ 0≤thirdCoeffs i:=by
 fin_cases i <;>norm_num [firstCoeffs,secondCoeffs,thirdCoeffs]

#print axioms orthogonalZonal
#print axioms first_three_physical_projections
#print axioms physical_nonnegative
end AdS5CFT4.Protected.StringPole

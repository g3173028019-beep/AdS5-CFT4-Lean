import AdS5CFT4.Protected.HopfCPSection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The literal round S⁵ point in one Hopf patch is
exp(ψJ)·sectionPoint. Its induced five-dimensional metric,
with the original circle coordinate and actual affine CP²
coordinates, is (dψ+A)^2+g_FS, no metric assigned by matching. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real Finset
open AdS5CFT4.Moduli.EqualR (V dot complexJ dot_comm dot_add dot_addL dot_sub dot_subL dot_scale dot_scaleL J_orthogonal J_skew eta)
open scoped BigOperators

def rotate(ψ:ℝ)(x:V):V:=cos ψ • x+sin ψ • complexJ x
def hopfPoint(ψ:ℝ)(u:U):V:=rotate ψ (sectionPoint u)
def hopfJet(u v:U)(ω:ℝ):V:=sectionJet u v+ω • complexJ (sectionPoint u)
lemma J_add(x y:V):complexJ (x+y)=complexJ x+complexJ y:=by ext i;fin_cases i <;>simp [complexJ,Pi.add_apply] <;> ring
theorem actual_rotate_dot(ψ:ℝ)(x y:V):dot (rotate ψ x) (rotate ψ y)=dot x y:=by
  unfold rotate
  simp only [dot_addL,dot_add,dot_scaleL,dot_scale]
  rw [J_orthogonal,J_skew]
  linear_combination dot x y*(cos_sq_add_sin_sq ψ)
lemma rotate_comp(ψ φ:ℝ)(x:V):rotate ψ (rotate φ x)=rotate (ψ+φ) x:=by
  unfold rotate
  rw [J_add,J_smul,J_smul,AdS5CFT4.Moduli.EqualR.J_square,cos_add,sin_add]
  ext i;simp [Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul];ring
theorem actual_hopf_unit(ψ:ℝ)(u:U):dot (hopfPoint ψ u) (hopfPoint ψ u)=1:=by
  rw [hopfPoint,actual_rotate_dot,actual_unit_section]
lemma at_zero_jet(u v:U)(ω:ℝ)(i:Fin 6):
    HasDerivAt (fun t:ℝ=>hopfPoint (t*ω) (u+t • v) i) (hopfJet u v ω i) 0:=by
  have H:=((hasDerivAt_id (0:ℝ)).mul_const ω)
  have U:=actual_section_jet u v i
  have K:HasDerivAt (fun t:ℝ=>complexJ (sectionPoint (u+t • v)) i) (complexJ (sectionJet u v) i) 0:=by
    fin_cases i <;> simp [complexJ] <;>
      first | exact actual_section_jet u v _ | exact (actual_section_jet u v _).neg
  have P:=(H.cos.mul U).add (H.sin.mul K)
  convert P using 1 <;> simp [hopfPoint,rotate,hopfJet,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  · funext t;simp [Pi.mul_apply,Pi.add_apply,mul_comm t ω]

theorem actual_hopf_jet(ψ:ℝ)(u v:U)(ω:ℝ)(i:Fin 6):
    HasDerivAt (fun t:ℝ=>hopfPoint (ψ+t*ω) (u+t • v) i) (rotate ψ (hopfJet u v ω) i) 0:=by
  have E:(fun t:ℝ=>hopfPoint (ψ+t*ω) (u+t • v) i)=fun t=>rotate ψ (hopfPoint (t*ω) (u+t • v)) i:=by
    funext t;unfold hopfPoint;rw [rotate_comp]
  rw [E]
  have U:=at_zero_jet u v ω i
  have K:HasDerivAt (fun t:ℝ=>complexJ (hopfPoint (t*ω) (u+t • v)) i) (complexJ (hopfJet u v ω) i) 0:=by
    fin_cases i <;> simp [complexJ] <;>
      first | exact at_zero_jet u v ω _ | exact (at_zero_jet u v ω _).neg
  convert (U.const_mul (cos ψ)).add (K.const_mul (sin ψ)) using 1 <;> simp [rotate,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  funext t;rfl

def fs(u v z:U):ℝ:=d4 v z/S u-(d4 u v*d4 u z+d4 (J4 u) v*d4 (J4 u) z)/(S u)^2
lemma fs_horizontal(u v z:U):
    dot (sectionJet u v) (sectionJet u z)-connection u v*connection u z=fs u v z:=by
  rw [section_metric];unfold connection fs
  field_simp [(S_pos u).ne'];ring

theorem actual_hopf_metric(ψ:ℝ)(u v z:U)(ω ν:ℝ):
    dot (rotate ψ (hopfJet u v ω)) (rotate ψ (hopfJet u z ν))=
      fs u v z+(ω+connection u v)*(ν+connection u z):=by
  rw [actual_rotate_dot]
  have H:=section_connection u v
  have K:=section_connection u z
  unfold eta at H K
  unfold hopfJet
  simp only [dot_addL,dot_add,dot_scaleL,dot_scale,dot_comm (sectionJet u v) (complexJ (sectionPoint u)),H,K,J_orthogonal,actual_unit_section]
  linear_combination fs_horizontal u v z

/-- Complex determinant identity gives the base metric a true
positive-definite norm, including the affine origin. -/
def detRe(u v:U):ℝ:=u 0*v 2-u 1*v 3-u 2*v 0+u 3*v 1
def detIm(u v:U):ℝ:=u 0*v 3+u 1*v 2-u 2*v 1-u 3*v 0
lemma complex_lagrange(u v:U):d4 u u*d4 v v-(d4 u v)^2-(d4 (J4 u) v)^2=detRe u v^2+detIm u v^2:=by
  simp [d4,J4,detRe,detIm,Fin.sum_univ_succ];ring
lemma fs_norm(u v:U):fs u v v=(d4 v v+detRe u v^2+detIm u v^2)/(S u)^2:=by
  unfold fs
  field_simp [(S_pos u).ne']
  unfold S
  linear_combination complex_lagrange u v
lemma d4_pos_of_ne(v:U)(hv:v≠0):0<d4 v v:=by
  have H:∃i,v i≠0:=by by_contra! h;exact hv (funext h)
  obtain ⟨i,hi⟩:=H
  unfold d4
  exact lt_of_lt_of_le (mul_self_pos.mpr hi) (single_le_sum (fun j _=>mul_self_nonneg (v j)) (mem_univ i))
theorem actual_fs_positive(u v:U)(hv:v≠0):0<fs u v v:=by
  rw [fs_norm]
  exact div_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (d4_pos_of_ne v hv) (sq_nonneg _)) (sq_nonneg _)) (sq_pos_of_pos (S_pos u))
#print axioms actual_hopf_jet
#print axioms actual_hopf_metric
#print axioms actual_fs_positive
end AdS5CFT4.Protected.HopfT

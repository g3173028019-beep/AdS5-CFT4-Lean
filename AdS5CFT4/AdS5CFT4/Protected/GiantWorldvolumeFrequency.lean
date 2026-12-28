import Mathlib

/-! Exact local eigenvalue equations of the canonically normalized
sphere-giant scalar quadratic action: transverse AdS scalars have
unit mass; the polar/azimuthal pair has 2u v̇. For a true round
S³ harmonic of eigenvalue −l(l+2), derive both branches and prove
there are no other nonnegative real normal frequencies. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Complex Real

def angularEigen(l:ℕ):ℝ:=l*(l+2)
def transverseMode(l:ℕ)(w:ℝ):Prop:=angularEigen l+1-w^2=0

def polarRow(l:ℕ)(w:ℝ)(a b:ℂ):ℂ:=((angularEigen l-w^2:ℝ):ℂ)*a-2*Complex.I*(w:ℂ)*b
def azimuthRow(l:ℕ)(w:ℝ)(a b:ℂ):ℂ:=((angularEigen l-w^2:ℝ):ℂ)*b+2*Complex.I*(w:ℂ)*a

def coupledMode(l:ℕ)(w:ℝ):Prop:=∃a b:ℂ,(a≠0∨b≠0)∧polarRow l w a b=0∧azimuthRow l w a b=0

theorem transverse_frequency(l:ℕ)(w:ℝ)(hw:0≤w):transverseMode l w↔w=l+1:=by
 unfold transverseMode angularEigen
 constructor
 · intro H
   have E:w^2=((l:ℝ)+1)^2:=by linarith
   have F:|w|=|(l:ℝ)+1|:=((sq_eq_sq_iff_abs_eq_abs _ _).mp E)
   simpa [abs_of_nonneg hw,abs_of_nonneg (by positivity:(0:ℝ)≤(l:ℝ)+1)] using F
 · intro H;rw [H];ring

lemma determinant_factor(l:ℕ)(w:ℝ):
 (angularEigen l-w^2)^2-4*w^2=(w^2-(l:ℝ)^2)*(w^2-((l:ℝ)+2)^2):=by unfold angularEigen;ring

lemma positive_root {a w:ℝ}(ha:0≤a)(hw:0≤w)(H:w^2=a^2):w=a:=by
 have E:=(sq_eq_sq_iff_abs_eq_abs _ _).mp H
 simpa [abs_of_nonneg ha,abs_of_nonneg hw] using E

lemma coupled_determinant_zero(l:ℕ)(w:ℝ)(H:coupledMode l w):(angularEigen l-w^2)^2-4*w^2=0:=by
 rcases H with ⟨a,b,hn,h1,h2⟩
 let d:ℂ:=((angularEigen l-w^2:ℝ):ℂ)
 have E1:d*a-2*Complex.I*(w:ℂ)*b=0:=h1
 have E2:d*b+2*Complex.I*(w:ℂ)*a=0:=h2
 have A:(d^2-4*(w:ℂ)^2)*a=0:=by
  linear_combination d*E1+(2*Complex.I*(w:ℂ))*E2-(4*(w:ℂ)^2*a)*Complex.I_sq
 have B:(d^2-4*(w:ℂ)^2)*b=0:=by
  linear_combination d*E2-(2*Complex.I*(w:ℂ))*E1-(4*(w:ℂ)^2*b)*Complex.I_sq
 have E:d^2-4*(w:ℂ)^2=0:=by
  rcases hn with h|h
  · exact (mul_eq_zero.mp A).resolve_right h
  · exact (mul_eq_zero.mp B).resolve_right h
 have K:=congrArg Complex.re E
 have C:d^2-4*(w:ℂ)^2=(((angularEigen l-w^2)^2-4*w^2:ℝ):ℂ):=by unfold d;push_cast;ring
 rw [C,Complex.ofReal_re,Complex.zero_re] at K
 exact K

lemma low_spinning_branch(l:ℕ):coupledMode l l:=by
 refine ⟨1,-Complex.I,Or.inl (by norm_num),?_,?_⟩
 · unfold polarRow angularEigen
   push_cast
   ring_nf
   simp [Complex.I_sq]
 · unfold azimuthRow angularEigen
   push_cast
   ring
lemma high_spinning_branch(l:ℕ):coupledMode l ((l:ℝ)+2):=by
 refine ⟨1,Complex.I,Or.inl (by norm_num),?_,?_⟩
 · unfold polarRow angularEigen
   push_cast
   ring_nf
   simp [Complex.I_sq]
 · unfold azimuthRow angularEigen
   push_cast
   ring

theorem coupled_frequency(l:ℕ)(w:ℝ)(hw:0≤w):coupledMode l w↔w=l∨w=l+2:=by
 constructor
 · intro H
   have E:=coupled_determinant_zero l w H
   rw [determinant_factor] at E
   rcases mul_eq_zero.mp E with A|B
   · exact Or.inl (positive_root (by positivity) hw (sub_eq_zero.mp A))
   · exact Or.inr (positive_root (by positivity) hw (sub_eq_zero.mp B))
 · rintro (rfl|rfl)
   · exact low_spinning_branch l
   · exact high_spinning_branch l

#print axioms transverse_frequency
#print axioms coupled_frequency
end AdS5CFT4.Protected.GiantFluct

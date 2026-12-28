import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
/-! Straight half-BPS line displacement D1 four-point Ward system.
Physical inputs: the three symmetric R structures and the
superconformal Ward differential constraints in arXiv:1806.01862,
Eqs.2.5–2.12, on the regular real patch 0<χ<1. These are
not assumed solutions. Derive the actual derivative coefficient
constraints and subsequently solve them. No full defect QFT or
derivation of quantum Ward identities from the Lagrangian is claimed. -/
noncomputable section
open Real Set
namespace AdS5CFT4.SUSY.DefectLine

def A(c0 c1 c2:ℝ→ℝ)(x z w:ℝ):ℝ:=c0 x+c1 x*(z⁻¹+w⁻¹)+c2 x*(z⁻¹*w⁻¹)
def W1(c0 c1 c2:ℝ→ℝ)(x w:ℝ):ℝ:=
 deriv (fun z=>A c0 c1 c2 x z w) x+(1/2:ℝ)*deriv (fun t=>A c0 c1 c2 t x w) x
def W2(c0 c1 c2:ℝ→ℝ)(x z:ℝ):ℝ:=
 deriv (fun w=>A c0 c1 c2 x z w) x+(1/2:ℝ)*deriv (fun t=>A c0 c1 c2 t z x) x
def p0(c0 c1:ℝ→ℝ)(x:ℝ):ℝ:=x^2*deriv c0 x+x*deriv c1 x-2*c1 x
def p1(c1 c2:ℝ→ℝ)(x:ℝ):ℝ:=x^2*deriv c1 x+x*deriv c2 x-2*c2 x
def WardAt(c0 c1 c2:ℝ→ℝ)(x:ℝ):Prop:=
 (∀ w∈Ioo (0:ℝ) 1,W1 c0 c1 c2 x w=0) ∧
 (∀ z∈Ioo (0:ℝ) 1,W2 c0 c1 c2 x z=0)

lemma symmetric_R(c0 c1 c2:ℝ→ℝ)(x z w:ℝ):A c0 c1 c2 x z w=A c0 c1 c2 x w z:=by unfold A;ring
lemma W2_equals_W1(c0 c1 c2:ℝ→ℝ)(x z:ℝ):W2 c0 c1 c2 x z=W1 c0 c1 c2 x z:=by
 unfold W1 W2
 simp_rw [show (fun w=>A c0 c1 c2 x z w)=(fun w=>A c0 c1 c2 x w z) by funext w;exact symmetric_R ..,
  show (fun t=>A c0 c1 c2 t z x)=(fun t=>A c0 c1 c2 t x z) by funext t;exact symmetric_R ..]

theorem zjet(c0 c1 c2:ℝ→ℝ){x:ℝ}(hx:x≠0)(w:ℝ):
 HasDerivAt (fun z=>A c0 c1 c2 x z w) (-(c1 x+c2 x*w⁻¹)/x^2) x:=by
 have R:HasDerivAt (fun z:ℝ=>z⁻¹) (-1/x^2) x:=by simpa [div_eq_mul_inv] using (hasDerivAt_inv hx)
 have H:=((hasDerivAt_const x (c0 x)).add ((R.add_const w⁻¹).const_mul (c1 x))).add
     ((R.mul_const w⁻¹).const_mul (c2 x))
 convert H using 1
 · funext z;rfl
 · field_simp [hx];ring
theorem xjet(c0 c1 c2:ℝ→ℝ){x:ℝ}(h0:DifferentiableAt ℝ c0 x)(h1:DifferentiableAt ℝ c1 x)
 (h2:DifferentiableAt ℝ c2 x)(z w:ℝ):
 HasDerivAt (fun t=>A c0 c1 c2 t z w)
 (deriv c0 x+deriv c1 x*(z⁻¹+w⁻¹)+deriv c2 x*(z⁻¹*w⁻¹)) x:=
 (h0.hasDerivAt.add (h1.hasDerivAt.mul_const _)).add (h2.hasDerivAt.mul_const _)

theorem ward_coeff_read(c0 c1 c2:ℝ→ℝ){x:ℝ}(hx:x≠0)(h0:DifferentiableAt ℝ c0 x)
 (h1:DifferentiableAt ℝ c1 x)(h2:DifferentiableAt ℝ c2 x)(w:ℝ):
 2*x^2*W1 c0 c1 c2 x w=p0 c0 c1 x+p1 c1 c2 x*w⁻¹:=by
 rw [W1,(zjet c0 c1 c2 hx w).deriv,(xjet c0 c1 c2 h0 h1 h2 x w).deriv]
 unfold p0 p1
 field_simp [hx]
 <;>ring
theorem ward_iff_coeffs(c0 c1 c2:ℝ→ℝ){x:ℝ}(hx:x≠0)(h0:DifferentiableAt ℝ c0 x)
 (h1:DifferentiableAt ℝ c1 x)(h2:DifferentiableAt ℝ c2 x):
 WardAt c0 c1 c2 x↔p0 c0 c1 x=0∧p1 c1 c2 x=0:=by
 constructor
 · intro H
   have E:=ward_coeff_read c0 c1 c2 hx h0 h1 h2 (1/2)
   have F:=ward_coeff_read c0 c1 c2 hx h0 h1 h2 (1/3)
   rw [H.1 (1/2) (by constructor <;>norm_num),mul_zero] at E
   rw [H.1 (1/3) (by constructor <;>norm_num),mul_zero] at F
   norm_num at E F
   constructor <;>linarith
 · rintro ⟨p,q⟩
   have E(w:ℝ):W1 c0 c1 c2 x w=0:=by
    have F:=ward_coeff_read c0 c1 c2 hx h0 h1 h2 w
    rw [p,q,zero_mul,add_zero] at F
    exact (mul_eq_zero.mp F).resolve_left (by positivity)
   exact ⟨fun w _=>E w,fun z _=>by rw [W2_equals_W1];exact E z⟩

#print axioms zjet
#print axioms xjet
#print axioms ward_iff_coeffs
end AdS5CFT4.SUSY.DefectLine

import AdS5CFT4.SUSY.ModularMarginalTransition
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Selected genuine degenerate marginal source packet
at the order-three ST fixed point. Its three unitary
duality phases are 1, ζ, ζ², with ζ the actual modular
tangent derivative. Physical source covariance and
Hermitian source matrices are explicit inputs. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Complex Matrix

def ζ:ℂ:=slope (-1) rho

lemma ζ_re:ζ.re= -1/2:=by rw [ζ,actual_phase_plus];simp [Complex.mul_re,bθ]
lemma ζ_im:ζ.im=Real.sqrt 3/2:=by rw [ζ,actual_phase_plus];simp [Complex.mul_im,bθ]
lemma ζ_im_pos:0<ζ.im:=by rw [ζ_im];positivity
lemma ζ_not_real:ζ≠star ζ:=by
  intro H
  have E:=congrArg Complex.im H
  simp [Complex.star_def] at E
  linarith [ζ_im_pos]
lemma ζ_ne_zero:ζ≠0:=by
  intro H
  have E:=congrArg Complex.re H
  norm_num [ζ_re] at E
lemma ζ_square:ζ^2=star ζ:=by
  apply Complex.ext <;>simp [pow_two,Complex.mul_re,Complex.mul_im,ζ_re,ζ_im,Complex.star_def] <;>
    nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ))]
lemma ζ_mul_star:ζ*star ζ=1:=by
  apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,ζ_re,ζ_im,Complex.star_def] <;>
    nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ))]
lemma ζ_cube:ζ*ζ^2=1:=by rw [ζ_square,ζ_mul_star]

def tripletPhase(i:Fin 3):ℂ:=![1,ζ,ζ^2] i

lemma phase_nonzero(i:Fin 3):tripletPhase i≠0:=by
  fin_cases i <;>simp [tripletPhase,ζ_ne_zero]

lemma source_direction(V:Source (Fin 3))(v:ℂ)(i j:Fin 3):
    V v i j=(v.re:ℂ)*V 1 i j+(v.im:ℂ)*V Complex.I i j:=by
  have J:axis v.re v.im=v:=by apply Complex.ext <;>simp [axis,Complex.mul_re,Complex.mul_im]
  rw [←J,source_axis]
  simp [axis,Complex.mul_re,Complex.mul_im]

lemma allowed_forward(V:Source (Fin 3))(W:Covariant V tripletPhase (-1) rho)
    (i j:Fin 3)(P:tripletPhase i=ζ*tripletPhase j)(v:ℂ):
    V v i j=v*V 1 i j:=by
  have K:=STinv_minus V tripletPhase W i j
  change (tripletPhase i-star ζ*tripletPhase j)*chargedMinus V i j=0 at K
  rw [P,←sub_mul] at K
  have L:chargedMinus V i j=0:=(mul_eq_zero.mp K).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr ζ_not_real) (phase_nonzero j))
  unfold chargedMinus at L
  have J:V Complex.I i j=Complex.I*V 1 i j:=by
    have E:V Complex.I i j*Complex.I^2+Complex.I*V 1 i j=0:=by linear_combination Complex.I*L
    rw [Complex.I_sq] at E
    linear_combination -E
  rw [source_direction,J]
  calc _=((v.re:ℂ)+(v.im:ℂ)*Complex.I)*V 1 i j:=by ring
       _=_:=by rw [Complex.re_add_im]

lemma edge10(V:Source (Fin 3))(W:Covariant V tripletPhase (-1) rho)(v:ℂ):
    V v 1 0=v*V 1 1 0:=allowed_forward V W 1 0 (by simp [tripletPhase]) v
lemma edge21(V:Source (Fin 3))(W:Covariant V tripletPhase (-1) rho)(v:ℂ):
    V v 2 1=v*V 1 2 1:=allowed_forward V W 2 1 (by simp [tripletPhase,pow_two]) v
lemma edge02(V:Source (Fin 3))(W:Covariant V tripletPhase (-1) rho)(v:ℂ):
    V v 0 2=v*V 1 0 2:=allowed_forward V W 0 2 (by simp [tripletPhase,ζ_cube]) v

lemma triplet_diag_zero(V:Source (Fin 3))(W:Covariant V tripletPhase (-1) rho)(v:ℂ)(i:Fin 3):
    V v i i=0:=by
  have H:=STinv_diagonal_zero V tripletPhase W i (phase_nonzero i)
  simp [source_direction,H.1,H.2]

def tripletMatrix(a b c v:ℂ):Matrix (Fin 3) (Fin 3) ℂ:=
  !![0,star (v*a),v*c;v*a,0,star (v*b);star (v*c),v*b,0]

theorem actual_triplet_source(V:Source (Fin 3))(W:Covariant V tripletPhase (-1) rho)
    (H:∀v i j,V v i j=star (V v j i))(v:ℂ):
    V v=tripletMatrix (V 1 1 0) (V 1 2 1) (V 1 0 2) v:=by
  ext i j
  fin_cases i <;>fin_cases j
  · exact triplet_diag_zero V W v 0
  · change V v 0 1=star (v*V 1 1 0)
    rw [H v 0 1,edge10 V W]
  · exact edge02 V W v
  · exact edge10 V W v
  · exact triplet_diag_zero V W v 1
  · change V v 1 2=star (v*V 1 2 1)
    rw [H v 1 2,edge21 V W]
  · change V v 2 0=star (v*V 1 0 2)
    rw [H v 2 0,edge02 V W]
  · exact edge21 V W v
  · exact triplet_diag_zero V W v 2

#print axioms ζ_cube
#print axioms allowed_forward
#print axioms actual_triplet_source
end AdS5CFT4.SUSY.ModularSpectrum

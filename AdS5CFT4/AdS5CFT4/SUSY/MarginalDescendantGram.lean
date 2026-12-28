import AdS5CFT4.SUSY.MarginalDescendantInversion
import AdS5CFT4.SUSY.MarginalDescendantPolynomial
/-! Actual measured two-point radial Gram from finite coordinate
Laplacians at both insertions on the analytically regular inverted
chart. The raw positive descendant norm is proved for every n;
P†=K and the primary normalization are the physical inputs. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real

def invTwo(Δ:ℝ)(w v:Point):ℝ:=crossQuad w v^(-Δ)
def descGram(Δ:ℝ)(n:ℕ):ℝ:=
 lapIter n (fun w:Point=>lapIter n (invTwo Δ w) 0) 0
def descDen(Δ:ℝ)(n:ℕ):ℝ:=(n.factorial:ℝ)*((n+1).factorial:ℝ)*rise Δ n*rise (Δ-1) n

theorem actual_one_leg_Gram(Δ:ℝ)(n:ℕ)(w:Point):
 lapIter n (invTwo Δ w) 0=
 4^n*rise Δ n*rise (Δ-1) n*radPow n w:=by
 have F:invTwo Δ w=kernel 1 (dotSq w) w Δ:=by
   funext v;unfold invTwo;rw [cross_quad_symm]
   rfl
 rw [F,actual_lapIter_kernel (by ring:dotSq w=dotSq w*1) n 0
       (by rw [actual_quad_at_zero];norm_num)]
 unfold lapCoeff kernel radPow
 rw [actual_quad_at_zero,one_rpow,mul_one,mul_pow]
 ring
theorem actual_descGram(Δ:ℝ)(n:ℕ):
 descGram Δ n=16^n*descDen Δ n:=by
 unfold descGram
 rw [show (fun w:Point=>lapIter n (invTwo Δ w) 0)=
    (fun w=>4^n*rise Δ n*rise (Δ-1) n*radPow n w) from funext (actual_one_leg_Gram Δ n)]
 rw [actual_lapIter_const_mul]
 change (4^n*rise Δ n*rise (Δ-1) n)*lapIter n (radPow n) 0=_
 rw [actual_poly_lapIter]
 unfold descDen
 rw [show (16:ℝ)=4*4 by norm_num,mul_pow]
 ring
lemma descDen_pos{Δ:ℝ}(hΔ:1<Δ)(n:ℕ):0<descDen Δ n:=by
 unfold descDen
 exact mul_pos (mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos n)
    (by exact_mod_cast Nat.factorial_pos (n+1))) (rise_pos (by linarith) n))
    (rise_pos (by linarith) n)
theorem actual_descGram_pos{Δ:ℝ}(hΔ:1<Δ)(n:ℕ):0<descGram Δ n:=by
 rw [actual_descGram]
 exact mul_pos (by positivity) (descDen_pos hΔ n)
lemma actual_descNorm{Δ:ℝ}(hΔ:1<Δ)(n:ℕ):
 sqrt (descGram Δ n)=4^n*sqrt (descDen Δ n):=by
 rw [actual_descGram,show (16:ℝ)=4^2 by norm_num,pow_right_comm,
     sqrt_mul (by positivity),sqrt_sq (by positivity)]
#print axioms actual_one_leg_Gram
#print axioms actual_descGram
#print axioms actual_descGram_pos
end AdS5CFT4.SUSY.MarginalDescendant

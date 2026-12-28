import AdS5CFT4.SUSY.MarginalSpinPositive
import AdS5CFT4.SUSY.MarginalDescendantSource
/-! Independent exact overlap check: in exchange spin zero, the
angularly measured DO descendant coefficient equals the previous
literal differentiated two-point and three-point normalized scalar tower.
No adjustment of the measure or coefficient normalization. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open MarginalDescendant

lemma rise_shift_product(a:ℝ)(n:ℕ):
 rise a n*(a+n)=a*rise (a+1) n:=by
 induction n with
 | zero=>simp [rise]
 | succ n ih=>
   rw [rise_succ,rise_succ]
   push_cast
   calc _=(rise a n*(a+n))*(a+1+n):=by ring
        _=_:=by rw [ih];ring

theorem actual_scalar_tower_match(d:Packet)(spin0:d.spin=0)(n:ℕ):
 scalarCoeff d n=MarginalDescendant.spectralWeight d.external d.dim n:=by
 rw [actual_scalar_coeff_positive_factor]
 have H:h d+shiftParam d=threeHalfA d.external d.dim:=by
   unfold h shiftParam threeHalfA;rw [spin0];norm_num;ring
 have G:g d+shiftParam d=threeHalfA d.external d.dim-1:=by
   unfold g shiftParam threeHalfA;rw [spin0];norm_num;ring
 have C:2*h d=d.dim:=by unfold h;rw [spin0];norm_num;ring
 have D:2*g d=d.dim-2:=by unfold g;rw [spin0];norm_num;ring
 unfold positiveFactor direct A B coeff MarginalDescendant.spectralWeight descDen
 rw [spin0]
 simp only [Nat.add_zero,Nat.cast_zero,zero_add,one_mul,add_zero]
 rw [H,G,C,D]
 have E:rise (d.dim-2) n*(d.dim+n-2)=(d.dim-2)*rise (d.dim-1) n:=by
   convert rise_shift_product (d.dim-2) n using 1 <;>ring_nf
 have P:0<d.dim-2:=by linarith [dim_gap d]
 have Q:0<d.dim-1:=by linarith [dim_gap d]
 have R:0<d.dim:=by linarith [dim_gap d]
 have F:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have J:0<d.dim+n-2:=by linarith [dim_gap d,Nat.cast_nonneg (α:=ℝ) n]
 have K:0<(n:ℝ)+1:=by positivity
 rw [Nat.factorial_succ]
 push_cast
 field_simp [P.ne',J.ne',K.ne',F,(rise_pos P n).ne',(rise_pos Q n).ne',(rise_pos R n).ne']
 linear_combination -(rise (threeHalfA d.external d.dim) n^2*rise (threeHalfA d.external d.dim-1) n^2)*E
#print axioms actual_scalar_tower_match
end AdS5CFT4.SUSY.MarginalSpin

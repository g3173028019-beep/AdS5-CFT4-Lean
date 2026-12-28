import AdS5CFT4.SUSY.ChargeGravityCut
import AdS5CFT4.SUSY.ChargePhysicalBlocks

/-! # A strictly positive off-diagonal KK cut at every twist and spin
Apply the explicit maximal-charge SG column to the unitarity sum. At
n>0 its p=n+2 state is genuinely distinct from p=2, so even before
any unknown intermediate channels are projected there is a quantitative
strict lower bound over the square of the diagonal mean. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.SUSY.ChargeEdge
open TwistFour MixedRow BlockJet

def edge (n l:ℕ):ℝ:=(-1:ℝ)^(n+1)*(n+1:ℝ)*(n+2)^2*fac (n+l+3)^2/fac (2*(n+l)+6)

theorem strength_simple (n:ℕ):strength n=(n+2:ℝ)*fac (n+3)/2:=by
  have A:Gamma ((n:ℝ)+4)=fac (n+3):=by convert gf (n+3) using 2 <;>push_cast <;>ring
  have B:Gamma ((n:ℝ)+2)=fac (n+1):=by convert gf (n+1) using 2 <;>push_cast <;>ring
  unfold strength numer;rw [A,B,fs n];field_simp [(fp n).ne'] <;>ring

theorem row_weight (n l:ℕ):
    -((-1:ℝ)^n/fac n)*(strength n/(10*((n:ℝ)+3))*head (n+l))=edge n l:=by
  rw [strength_simple];unfold head edge
  rw [show fac (n+3)=((n:ℝ)+3)*(((n:ℝ)+2)*(((n:ℝ)+1)*fac n)) by
    rw [fs (n+2),fs (n+1),fs n];push_cast;ring,pow_succ]
  field_simp [(fp n).ne',(fp _).ne'] <;>ring

theorem physical_column (n:ℕ){V:ℝ}(v:0<V)(h:V≤1):
    HasSum (fun i:ℕ↦edge n (2*i)*collinear n (2*i) (1-V)) (-(ChargeRows.logRow n n V).re):=by
  have H:=(whole n v h).mul_left (-((-1:ℝ)^n/fac n))
  have K:ChargeRows.C n n=(((-1:ℝ)^n/fac n:ℝ):ℂ):=by simp [ChargeRows.C,fac]
  have P:=ChargeRows.angular n n V;rw [div_self (show numer n≠0 by unfold numer fac;positivity)] at P
  rw [ChargeRows.logRow,K,P];simp only [Complex.ofReal_one,one_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,←neg_mul]
  apply H.congr_fun;intro i;rw [←row_weight];ring

theorem edge_ne (n l:ℕ):edge n l≠0:=by unfold edge fac;apply div_ne_zero <;>first | positivity | push_neg;positivity

def weight (n l p:ℕ)(x:ℝ):=x^2/(2*(gram n l p:ℝ))
theorem w_nonneg (n l p:ℕ)(x:ℝ):0≤weight n l p x:=by
  have G:0<(gram n l p:ℝ):=by exact_mod_cast gram_pos n l p
  exact div_nonneg (sq_nonneg _) (by positivity)

theorem offdiagonal {n:ℕ}(N:0<n)(l:ℕ)(F:ℕ→ℝ)(H:F n=edge n l):
    0<weight n l n (edge n l) ∧
    weight n l 0 (F 0)+weight n l n (edge n l)≤∑r∈range (n+1),weight n l r (F r):=by
  have G:0<(gram n l n:ℝ):=by exact_mod_cast gram_pos n l n
  refine ⟨div_pos (sq_pos_of_ne_zero (edge_ne n l)) (by positivity),?_⟩
  rw [sum_range_succ,H];gcongr
  exact single_le_sum (f:=fun r↦weight n l r (F r)) (fun r _↦w_nonneg ..) (mem_range.mpr N)

#print axioms physical_column
#print axioms offdiagonal
end AdS5CFT4.SUSY.ChargeEdge

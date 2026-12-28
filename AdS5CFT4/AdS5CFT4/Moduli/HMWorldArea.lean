import AdS5CFT4.Moduli.TrailingStringEF
/-! Real Lorentzian half-space entropy on a two-sided homogeneous D3 brane.
There are two independent planar spectator axes. Their Gram determinant
fixes the warp B=r²/L² in the orbit-space action; the square root is a
spacelike one. The EF first integrals below are independent of dimension. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Matrix Finset Real Black Trailing
def orbit(V R:ℝ):Ix→ℝ | .v=>V | .r=>R | .x _=>0
def axis(i:Fin 3):Ix→ℝ | .x j=>if i=j then 1 else 0 | _=>0
def gram(L H r V R:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>
  G L H r (![orbit V R,axis 0,axis 1] i) (![orbit V R,axis 0,axis 1] j)
def normF(F V R:ℝ):ℝ:= -F*V^2+2*V*R
def action(B F V R:ℝ):ℝ:=B*sqrt (normF F V R)
theorem full_gram (L H r V R:ℝ):gram L H r V R=
    diagonal ![normF (lapse L H r) V R,B L r,B L r]:=by
  ext i j;fin_cases i <;>fin_cases j <;> simp [gram,G,sum5,metric,orbit,axis,B,normF,Fin.sum_univ_succ,Matrix.diagonal] <;> ring
theorem measured_area {L r:ℝ}(hL:0<L)(hr:0<r)(H V R:ℝ):
    sqrt (gram L H r V R).det=action (B L r) (lapse L H r) V R:=by
  rw [full_gram,det_diagonal];simp only [Fin.prod_univ_succ,Finset.prod_empty,Fin.prod_univ_zero,mul_one]
  change sqrt (normF (lapse L H r) V R*(B L r*B L r))=_
  rw [←sq,sqrt_mul' _ (sq_nonneg _),sqrt_sq (by unfold B;positivity)];unfold action;ring
def pClock(B F V R:ℝ):ℝ:=B*(R-F*V)/sqrt (normF F V R)
def pRadius(B F V R:ℝ):ℝ:=B*V/sqrt (normF F V R)
theorem canonical {B F V R:ℝ}(h:0<normF F V R):
    HasDerivAt (fun w=>action B F w R) (pClock B F V R) V ∧
    HasDerivAt (action B F V) (pRadius B F V R) R:=by
  constructor
  · have n:=(((hasDerivAt_id V).pow 2).const_mul (-F)).add (((hasDerivAt_id V).const_mul 2).mul_const R)
    apply ((n.sqrt h.ne').const_mul B).congr_deriv;dsimp [pClock,normF];ring
  · have n:=((hasDerivAt_id R).const_mul (2*V)).const_add (-F*V^2)
    apply ((n.sqrt h.ne').const_mul B).congr_deriv;dsimp [pRadius,normF];ring
/-- In oriented proper optical length, P_clock=e and the signed radial
velocity S/B² satisfies S²=e²+B²F, including at the *true* horizon F=0. -/
theorem oriented_branch {B F e S:ℝ}(hb:0<B)(den:0<S+e)(E:S^2=e^2+B^2*F):
    normF F (1/(S+e)) (S/B^2)=1/B^2 ∧ action B F (1/(S+e)) (S/B^2)=1 ∧
    pClock B F (1/(S+e)) (S/B^2)=e ∧ pRadius B F (1/(S+e)) (S/B^2)=B^2/(S+e):=by
  have n:normF F (1/(S+e)) (S/B^2)=1/B^2:=by unfold normF;field_simp [hb.ne',den.ne'];linear_combination E
  have rt:sqrt (1/B^2)=1/B:=by rw [sqrt_div (by norm_num),sqrt_one,sqrt_sq hb.le]
  refine ⟨n,?_,?_,?_⟩ <;> simp only [action,pClock,pRadius,n,rt] <;> field_simp [hb.ne',den.ne'] <;> first | solve | ring | linear_combination E
theorem radial_equation {B F V R:ℝ}(hb:0<B)(h:0<normF F V R):
    (pClock B F V R)^2+B^2*F=B^2*R^2/normF F V R:=by
  unfold pClock;rw [div_pow,sq_sqrt h.le];field_simp [h.ne'];unfold normF;ring
#print axioms measured_area
#print axioms canonical
#print axioms oriented_branch
end AdS5CFT4.Moduli.HM

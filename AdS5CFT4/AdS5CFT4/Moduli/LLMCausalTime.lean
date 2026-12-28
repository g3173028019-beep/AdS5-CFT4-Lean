import AdS5CFT4.Moduli.LLMCausalWarpBound
/-! Geometric causality on the open positive-height patch. The
Cartesian shift has a strict norm bound, so the actual clock
covector is timelike and any future causal tangent advances time.
The angular kinetic parts supplied by round-sphere tangent vectors
are nonnegative. Nothing about y=0 extensions is presumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Causal
open Real Matrix Set MeasureTheory
open scoped Matrix
open HalfPlane (fieldX fieldY)

abbrev CartMat:=Matrix (Fin 4) (Fin 4) ℝ

def cartMetric(A X Y:ℝ):CartMat:= !![
  -A,-A*X,-A*Y,0;
  -A*X,A⁻¹-A*X^2,-A*X*Y,0;
  -A*Y,-A*X*Y,A⁻¹-A*Y^2,0;
  0,0,0,A⁻¹]

def cartInverse(A X Y:ℝ):CartMat:= !![
  -A⁻¹+A*(X^2+Y^2),-A*X,-A*Y,0;
  -A*X,A,0,0;
  -A*Y,0,A,0;
  0,0,0,A]

theorem actual_cart_inverse {A:ℝ}(An:A≠0)(X Y:ℝ):
    cartMetric A X Y*cartInverse A X Y=1:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [cartMetric,cartInverse,Matrix.mul_apply,Fin.sum_univ_four] <;>
    field_simp [An] <;>ring

theorem physical_time_covector {D:Set ℂ}(dm:MeasurableSet D)(dp:0<volume D)(df:volume D≠⊤)
    (w:ℂ){y:ℝ}(yp:0<y):
    cartInverse (hInv y (zfield D w y)) (fieldX D w y) (fieldY D w y) 0 0<0:=by
  obtain ⟨l,u⟩:=strict_warp_range dm dp df w yp
  have ap:0<hInv y (zfield D w y):=(Wave.physical_warp_pos yp l u).1
  have H:=true_connection_strict dm dp df w yp
  have J:=mul_lt_mul_of_pos_left H ap
  change -(hInv y (zfield D w y))⁻¹+hInv y (zfield D w y)*(fieldX D w y^2+fieldY D w y^2)<0
  have E:hInv y (zfield D w y)*((hInv y (zfield D w y))⁻¹)^2=(hInv y (zfield D w y))⁻¹:=by
    field_simp [ap.ne']
  rw [E] at J
  linarith

def shifted(A X Y dt dx dy dh angle:ℝ):ℝ:=
  -A*(dt+X*dx+Y*dy)^2+(dx^2+dy^2+dh^2)/A+angle

theorem actual_cart_norm(A X Y dt dx dy dh:ℝ):
    (![dt,dx,dy,dh] : Fin 4→ℝ) ⬝ᵥ (cartMetric A X Y *ᵥ ![dt,dx,dy,dh])=
      shifted A X Y dt dx dy dh 0:=by
  simp [cartMetric,shifted,dotProduct,Matrix.mulVec,Fin.sum_univ_four,div_eq_mul_inv]
  ring

theorem future_causal_clock {A X Y dt dx dy dh angle:ℝ}(ap:0<A)
    (bound:X^2+Y^2<(A⁻¹)^2)(ha:0≤angle)
    (future:0<dt+X*dx+Y*dy)(causal:shifted A X Y dt dx dy dh angle≤0):
    0<dt:=by
  let s:=dt+X*dx+Y*dy
  let b:=X*dx+Y*dy
  have sp:0<s:=future
  have H:(X*dx+Y*dy)^2≤(X^2+Y^2)*(dx^2+dy^2):=by nlinarith [sq_nonneg (X*dy-Y*dx)]
  by_contra hn
  have dt0:dt≤0:=not_lt.mp hn
  have sb:s≤b:=by unfold s b;linarith
  have bp:0<b:=sp.trans_le sb
  have p:0<dx^2+dy^2:=by
    by_contra hh
    have x:dx=0:=by nlinarith [sq_nonneg dy]
    have y:dy=0:=by nlinarith [sq_nonneg dx]
    simp [b,x,y] at bp
  have K:s^2<(A⁻¹)^2*(dx^2+dy^2):=
    ((sq_le_sq₀ sp.le bp.le).mpr sb).trans_lt (H.trans_lt (mul_lt_mul_of_pos_right bound p))
  have E:A^2*s^2<dx^2+dy^2:=by
    have J:=mul_lt_mul_of_pos_left K (sq_pos_of_pos ap)
    have M:A^2*((A⁻¹)^2*(dx^2+dy^2))=dx^2+dy^2:=by field_simp [ap.ne']
    rw [M] at J
    exact J
  unfold shifted at causal
  have T:=mul_nonpos_of_nonneg_of_nonpos ap.le causal
  have F:A*(-A*(dt+X*dx+Y*dy)^2+(dx^2+dy^2+dh^2)/A+angle)=
      -A^2*s^2+(dx^2+dy^2+dh^2)+A*angle:=by unfold s;field_simp [ap.ne']
  rw [F] at T
  nlinarith [sq_nonneg dh,mul_nonneg ap.le ha]

theorem physical_future_causal_clock {D:Set ℂ}(dm:MeasurableSet D)(dp:0<volume D)(df:volume D≠⊤)
    (w:ℂ){y:ℝ}(yp:0<y)(dt dx dy dh angle:ℝ)(ha:0≤angle)
    (future:0<dt+fieldX D w y*dx+fieldY D w y*dy)
    (causal:shifted (hInv y (zfield D w y)) (fieldX D w y) (fieldY D w y) dt dx dy dh angle≤0):
    0<dt:=by
  obtain ⟨l,u⟩:=strict_warp_range dm dp df w yp
  exact future_causal_clock (Wave.physical_warp_pos yp l u).1
    (true_connection_strict dm dp df w yp) ha future causal

#print axioms actual_cart_inverse
#print axioms physical_time_covector
#print axioms actual_cart_norm
#print axioms physical_future_causal_clock
end AdS5CFT4.Moduli.LLM.Causal

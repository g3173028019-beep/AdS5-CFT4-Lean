import AdS5CFT4.Gauge.KKNonAbelianGeometry
/-! Actual ambient coordinate derivatives of the horizontal lifts
on R5×R6, restricted to the invariant unit sphere. Their genuine
vector-field bracket measures minus the full non-Abelian SO(6)
curvature acting on the internal coordinate. The sign follows
from the vector-field bracket (not an assigned Lie algebra sign).
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

def xShift(x:Base)(μ:X)(t:ℝ):Base:=fun ν=>x ν+if ν=μ then t else 0
def yShift(y:Vec)(a:I)(t:ℝ):Vec:=fun b=>y b+if b=a then t else 0
def liftV(B:Base→Conn)(x:Base)(y:Vec)(μ:X)(i:I):ℝ:=-action (B x μ) y i
def xJet(B:Base→Conn)(D:X→Conn)(x:Base):Prop:=
    ∀μ ν i j,HasDerivAt (fun t=>B (xShift x μ t) ν i j) (D μ ν i j) 0

theorem actual_lift_x_jet {B:Base→Conn}{D:X→Conn}{x:Base}(j:xJet B D x)(y:Vec)(μ ν:X)(i:I):
    HasDerivAt (fun t=>liftV B (xShift x μ t) y ν i) (-action (D μ ν) y i) 0:=by
  unfold liftV action Matrix.mulVec dotProduct
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>(j μ ν i a).mul_const (y a))).neg

theorem actual_lift_y_jet(B:Base→Conn)(x:Base)(y:Vec)(μ:X)(a i:I):
    HasDerivAt (fun t=>liftV B x (yShift y a t) μ i) (-B x μ i a) 0:=by
  unfold liftV action Matrix.mulVec dotProduct yShift
  have H(b:I):HasDerivAt (fun t:ℝ=>y b+if b=a then t else 0) (if b=a then 1 else 0) 0:=by
    by_cases hb:b=a
    · simp [hb]; exact (hasDerivAt_id' (0:ℝ)).const_add _
    · simp [hb]; exact hasDerivAt_const _ _
  have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun b _=>(H b).const_mul (B x μ i b))
  apply J.neg.congr_deriv
  simp

/-- True horizontal bracket [∂μ+liftVμ,∂ν+liftVν].
All entries are ordinary derivatives of the original lifts, not
formal curvature placeholders. The base bracket is zero. -/
def liftedBracket(B:Base→Conn)(x:Base)(y:Vec)(μ ν:X)(i:I):ℝ:=
    deriv (fun t=>liftV B (xShift x μ t) y ν i) 0-
    deriv (fun t=>liftV B (xShift x ν t) y μ i) 0+
    ∑a:I,(liftV B x y μ a*deriv (fun t=>liftV B x (yShift y a t) ν i) 0-
      liftV B x y ν a*deriv (fun t=>liftV B x (yShift y a t) μ i) 0)

def curvature(B:Conn)(D:X→Conn)(μ ν:X):Mat:=D μ ν-D ν μ+B μ*B ν-B ν*B μ
theorem action_mul(A B:Mat)(y:Vec):action (A*B) y=action A (action B y):=by
  unfold action
  exact (Matrix.mulVec_mulVec y A B).symm
theorem action_sub(A B:Mat)(y:Vec):action (A-B) y=action A y-action B y:=by
  unfold action
  exact Matrix.sub_mulVec _ _ _
theorem action_add(A B:Mat)(y:Vec):action (A+B) y=action A y+action B y:=by
  unfold action
  exact Matrix.add_mulVec _ _ _

theorem actual_nonabelian_bracket {B:Base→Conn}{D:X→Conn}{x:Base}(j:xJet B D x)(y:Vec)(μ ν:X)(i:I):
    liftedBracket B x y μ ν i= -action (curvature (B x) D μ ν) y i:=by
  unfold liftedBracket
  rw [(actual_lift_x_jet j y μ ν i).deriv,(actual_lift_x_jet j y ν μ i).deriv]
  simp_rw [(actual_lift_y_jet B x y ν _ i).deriv,(actual_lift_y_jet B x y μ _ i).deriv]
  unfold curvature
  simp only [action_add,action_sub,action_mul,Pi.add_apply,Pi.sub_apply,liftV]
  have E:(∑a:I,(-action (B x μ) y a*(-B x ν i a)-(-action (B x ν) y a)*(-B x μ i a)))=
      action (B x ν) (action (B x μ) y) i-action (B x μ) (action (B x ν) y) i:=by
    unfold action Matrix.mulVec dotProduct
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [E]
  ring

theorem curvature_skew(B:Conn)(D:X→Conn)(hb:∀μ,skew (B μ))(hd:∀μ ν,skew (D μ ν))(μ ν:X):
    skew (curvature B D μ ν):=by
  intro i j
  have E:(B μ*B ν) i j=(B ν*B μ) j i:=by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [hb μ i a,hb ν a j]
    ring
  have F:(B ν*B μ) i j=(B μ*B ν) j i:=by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [hb ν i a,hb μ a j]
    ring
  unfold curvature
  simp only [Matrix.add_apply,Matrix.sub_apply]
  rw [E,F,hd μ ν i j,hd ν μ i j]
  ring

theorem actual_vertical_tangent {B:Base→Conn}{D:X→Conn}{x:Base}(j:xJet B D x)(y:Vec)
    (hb:∀μ,skew (B x μ))(hd:∀μ ν,skew (D μ ν))(μ ν:X):
    tangent y (liftedBracket B x y μ ν):=by
  have E:liftedBracket B x y μ ν= -action (curvature (B x) D μ ν) y:=by
    funext i;exact actual_nonabelian_bracket j y μ ν i
  rw [E]
  exact neg_tangent (generator_tangent _ (curvature_skew (B x) D hb hd μ ν) y)
#print axioms actual_lift_x_jet
#print axioms actual_lift_y_jet
#print axioms actual_nonabelian_bracket
#print axioms actual_vertical_tangent
end AdS5CFT4.Gauge.KKNonAbelian

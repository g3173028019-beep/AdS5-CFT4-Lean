import AdS5CFT4.Gauge.KKNonAbelianBracket
/-! Genuine fibre-metric invariance along the actual horizontal
lifts with arbitrary smooth vertical fields. It supplies the
totally geodesic fibre condition in O'Neill's submersion formulas.
Both horizontal derivatives and horizontal–vertical brackets
are ordinary coordinate derivs of the original fields. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

theorem xShift_zero(x:Base)(μ:X):xShift x μ 0=x:=by funext i;simp [xShift]
theorem yShift_zero(y:Vec)(a:I):yShift y a 0=y:=by funext i;simp [yShift]

abbrev VField:=Base→Vec→Vec
def fieldDiff(U:VField)(x:Base)(y:Vec):Prop:=
    (∀μ i,DifferentiableAt ℝ (fun t=>U (xShift x μ t) y i) 0) ∧
    (∀a i,DifferentiableAt ℝ (fun t=>U x (yShift y a t) i) 0)

def Hscalar(B:Base→Conn)(f:Base→Vec→ℝ)(x:Base)(y:Vec)(μ:X):ℝ:=
    deriv (fun t=>f (xShift x μ t) y) 0+
    ∑a:I,liftV B x y μ a*deriv (fun t=>f x (yShift y a t)) 0

def Hfield(B:Base→Conn)(U:VField)(x:Base)(y:Vec)(μ:X):Vec:=
    fun i=>Hscalar B (fun x y=>U x y i) x y μ

def HVBracket(B:Base→Conn)(U:VField)(x:Base)(y:Vec)(μ:X):Vec:=
    fun i=>Hfield B U x y μ i-∑a:I,U x y a*deriv (fun t=>liftV B x (yShift y a t) μ i) 0

theorem actual_HVBracket(B:Base→Conn)(U:VField)(x:Base)(y:Vec)(μ:X):
    HVBracket B U x y μ=Hfield B U x y μ+action (B x μ) (U x y):=by
  funext i
  unfold HVBracket
  simp_rw [(actual_lift_y_jet B x y μ _ i).deriv]
  simp only [Pi.add_apply]
  have E:(∑a:I,U x y a*(-B x μ i a))= -action (B x μ) (U x y) i:=by
    unfold action Matrix.mulVec dotProduct
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [E,sub_neg_eq_add]

theorem actual_H_product(B:Base→Conn)(U V:VField)(x:Base)(y:Vec)(μ:X)
    (hu:fieldDiff U x y)(hv:fieldDiff V x y):
    Hscalar B (fun x y=>dot (U x y) (V x y)) x y μ=
      dot (Hfield B U x y μ) (V x y)+dot (U x y) (Hfield B V x y μ):=by
  have A:HasDerivAt (fun t=>dot (U (xShift x μ t) y) (V (xShift x μ t) y))
      (∑i:I,(deriv (fun t=>U (xShift x μ t) y i) 0*V x y i+
        U x y i*deriv (fun t=>V (xShift x μ t) y i) 0)) 0:=by
    unfold dot
    have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>
        (hu.1 μ i).hasDerivAt.fun_mul (hv.1 μ i).hasDerivAt)
    simpa only [xShift_zero] using J
  have C (a:I):HasDerivAt (fun t=>dot (U x (yShift y a t)) (V x (yShift y a t)))
      (∑i:I,(deriv (fun t=>U x (yShift y a t) i) 0*V x y i+
        U x y i*deriv (fun t=>V x (yShift y a t) i) 0)) 0:=by
    unfold dot
    have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>
        (hu.2 a i).hasDerivAt.fun_mul (hv.2 a i).hasDerivAt)
    simpa only [yShift_zero] using J
  unfold Hscalar
  rw [A.deriv]
  simp_rw [(C _).deriv]
  unfold dot Hfield Hscalar
  simp only [Finset.sum_add_distrib,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun a i=>liftV B x y μ a*
      (deriv (fun t=>U x (yShift y a t) i) 0*V x y i)),
    Finset.sum_comm (f:=fun a i=>liftV B x y μ a*
      (U x y i*deriv (fun t=>V x (yShift y a t) i) 0))]
  simp only [mul_left_comm,mul_assoc,mul_comm]
  ring

/-- Horizontal–vertical metric Lie derivative exactly zero.
This is the fibre isometry, not a field equation. -/
theorem actual_fibre_isometry(B:Base→Conn)(U V:VField)(x:Base)(y:Vec)(μ:X)
    (hu:fieldDiff U x y)(hv:fieldDiff V x y)(h:skew (B x μ)):
    Hscalar B (fun x y=>dot (U x y) (V x y)) x y μ-
      dot (HVBracket B U x y μ) (V x y)-dot (U x y) (HVBracket B V x y μ)=0:=by
  rw [actual_H_product B U V x y μ hu hv,actual_HVBracket,actual_HVBracket]
  have S:=skew_pair (B x μ) h (U x y) (V x y)
  unfold dot at *
  simp only [Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  linarith

/-- The actual Koszul vertical–vertical/horizontal numerator:
horizontal derivatives of the vertical metric and the two
actual HV bracket terms. Its vanishing gives totally geodesic
fibres for the torsion-free metric-compatible connection. -/
def secondFundamentalKoszul(B:Base→Conn)(L:ℝ)(U V:VField)(x:Base)(y:Vec)(μ:X):ℝ:=
    L^2*(-Hscalar B (fun x y=>dot (U x y) (V x y)) x y μ+
      dot (HVBracket B U x y μ) (V x y)+dot (U x y) (HVBracket B V x y μ))
theorem actual_totally_geodesic_koszul(B:Base→Conn)(L:ℝ)(U V:VField)(x:Base)(y:Vec)(μ:X)
    (hu:fieldDiff U x y)(hv:fieldDiff V x y)(h:skew (B x μ)):
    secondFundamentalKoszul B L U V x y μ=0:=by
  have J:=actual_fibre_isometry B U V x y μ hu hv h
  unfold secondFundamentalKoszul
  have K:-Hscalar B (fun x y=>dot (U x y) (V x y)) x y μ+
      dot (HVBracket B U x y μ) (V x y)+dot (U x y) (HVBracket B V x y μ)=0:=by linarith
  rw [K,mul_zero]
#print axioms actual_HVBracket
#print axioms actual_H_product
#print axioms actual_fibre_isometry
#print axioms actual_totally_geodesic_koszul
end AdS5CFT4.Gauge.KKNonAbelian

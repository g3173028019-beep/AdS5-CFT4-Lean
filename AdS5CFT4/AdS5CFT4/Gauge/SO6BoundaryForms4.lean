import AdS5CFT4.Gauge.SO6CSCurvature
/-! Actual ordered matrix-valued exterior products on any four
distinct coordinates of the original chiral 5d connection chart.
The boundary is the four tangential coordinates. Unlike an
abstract associative algebra of forms, these are literal
coordinate sums with the correct 1+2, 2+2, 1+3 shuffles.
We directly reuse the original CS connection and curvature jets. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS.Boundary4
open AdS5CFT4.Gauge.SO6CS Matrix
open scoped BigOperators
abbrev Four:=Ix→Ix→Ix→Ix→Mat

def w11(A B:One):Two:=fun i j=>A i*B j-A j*B i
def w12(A:One)(B:Two):Three:=fun i j k=>A i*B j k-A j*B i k+A k*B i j
def w21(B:Two)(A:One):Three:=fun i j k=>B i j*A k-B i k*A j+B j k*A i
def w13(A:One)(C:Three):Four:=fun i j k l=>A i*C j k l-A j*C i k l+A k*C i j l-A l*C i j k
def w31(C:Three)(A:One):Four:=fun i j k l=>C i j k*A l-C i j l*A k+C i k l*A j-C j k l*A i
def w22(P Q:Two):Four:=fun i j k l=>
    P i j*Q k l-P i k*Q j l+P i l*Q j k+P j k*Q i l-P j l*Q i k+P k l*Q i j
def da(P:Two):Two:=fun i j=>P i j-P j i
def dda(Q:Three):Ix→Two:=fun a i j=>Q a i j-Q a j i
def exterior2(D:Ix→Two):Three:=fun i j k=>D i j k-D j i k+D k i j
def exterior3(D:Ix→Three):Four:=fun i j k l=>D i j k l-D j i k l+D k i j l-D l i j k
def a2(A:One):Two:=w11 A A
def a3(A:One):Three:=w12 A (a2 A)

theorem curvature_wedge(A:One)(P:Two)(i j:Ix):
    F A P i j=da P i j+a2 A i j:=rfl

theorem assoc_112(A B:One)(C:Two)(i j k l:Ix):
    w13 A (w12 B C) i j k l=w22 (w11 A B) C i j k l:=by
  unfold w13 w12 w22 w11
  noncomm_ring
theorem assoc_121(A:One)(B:Two)(C:One)(i j k l:Ix):
    w13 A (w21 B C) i j k l=w31 (w12 A B) C i j k l:=by
  unfold w13 w21 w31 w12
  noncomm_ring
theorem assoc_211(A:Two)(B C:One)(i j k l:Ix):
    w31 (w21 A B) C i j k l=w22 A (w11 B C) i j k l:=by
  unfold w31 w21 w22 w11
  noncomm_ring
private theorem cube_assoc_ring {R:Type*}[Ring R](a b c:R):
    (a*b-b*a)*c-(a*c-c*a)*b+(b*c-c*b)*a=
      a*(b*c-c*b)-b*(a*c-c*a)+c*(a*b-b*a):=by noncomm_ring
theorem assoc_cube(A:One)(i j k:Ix):w21 (a2 A) A i j k=a3 A i j k:=by
  exact cube_assoc_ring (A i) (A j) (A k)
theorem trace_switch(A:One)(C:Three)(i j k l:Ix):
    (w31 C A i j k l).trace= -(w13 A C i j k l).trace:=by
  unfold w31 w13
  simp only [Matrix.trace_add,Matrix.trace_sub]
  rw [Matrix.trace_mul_comm (C i j k),Matrix.trace_mul_comm (C i j l),
    Matrix.trace_mul_comm (C i k l),Matrix.trace_mul_comm (C j k l)]
  ring

def jet11(A B:One)(P R:Two)(a:Ix):Two:=fun i j=>w11 (P a) B i j+w11 A (R a) i j
def jet12(A:One)(B:Two)(P:Two)(R:Ix→Two)(a:Ix):Three:=fun i j k=>
    w12 (P a) B i j k+w12 A (R a) i j k
def jet21(B:Two)(A:One)(R:Ix→Two)(P:Two)(a:Ix):Three:=fun i j k=>
    w21 (R a) A i j k+w21 B (P a) i j k

theorem actual_jet11 {A B:ℝ→One}{P R:Two}{t:ℝ}{a:Ix}
    (hA:∀i,Jet (fun z=>A z i) (P a i) t)(hB:∀i,Jet (fun z=>B z i) (R a i) t)
    (i j:Ix):Jet (fun z=>w11 (A z) (B z) i j) (jet11 (A t) (B t) P R a i j) t:=by
  have J:=jet_sub (jet_mul (hA i) (hB j)) (jet_mul (hA j) (hB i))
  unfold jet11 w11 at *
  convert J using 1 <;> abel

theorem actual_jet12 {A:ℝ→One}{B:ℝ→Two}{P:Two}{R:Ix→Two}{t:ℝ}{a:Ix}
    (hA:∀i,Jet (fun z=>A z i) (P a i) t)(hB:∀i j,Jet (fun z=>B z i j) (R a i j) t)
    (i j k:Ix):Jet (fun z=>w12 (A z) (B z) i j k) (jet12 (A t) (B t) P R a i j k) t:=by
  have J:=jet_add (jet_sub (jet_mul (hA i) (hB j k)) (jet_mul (hA j) (hB i k))) (jet_mul (hA k) (hB i j))
  unfold jet12 w12 at *
  convert J using 1 <;> abel

theorem actual_jet21 {B:ℝ→Two}{A:ℝ→One}{R:Ix→Two}{P:Two}{t:ℝ}{a:Ix}
    (hB:∀i j,Jet (fun z=>B z i j) (R a i j) t)(hA:∀i,Jet (fun z=>A z i) (P a i) t)
    (i j k:Ix):Jet (fun z=>w21 (B z) (A z) i j k) (jet21 (B t) (A t) R P a i j k) t:=by
  have J:=jet_add (jet_sub (jet_mul (hB i j) (hA k)) (jet_mul (hB i k) (hA j))) (jet_mul (hB j k) (hA i))
  unfold jet21 w21 at *
  convert J using 1 <;> abel

theorem exterior_da_zero(Q:Three)(sym:∀i j k,Q i j k=Q j i k)(i j k:Ix):
    exterior2 (dda Q) i j k=0:=by
  unfold exterior2 dda
  rw [sym j i k,sym k i j,sym k j i]
  noncomm_ring

theorem exterior_leibniz11(A B:One)(P R:Two)(i j k:Ix):
    exterior2 (jet11 A B P R) i j k=w21 (da P) B i j k-w12 A (da R) i j k:=by
  unfold exterior2 jet11 w11 w21 w12 da
  noncomm_ring

theorem exterior_leibniz12(A:One)(B:Two)(P:Two)(R:Ix→Two)(i j k l:Ix):
    exterior3 (jet12 A B P R) i j k l=w22 (da P) B i j k l-w13 A (exterior2 R) i j k l:=by
  unfold exterior3 jet12 w12 w22 w13 exterior2 da
  noncomm_ring

theorem exterior_leibniz21(B:Two)(A:One)(R:Ix→Two)(P:Two)(i j k l:Ix):
    exterior3 (jet21 B A R P) i j k l=w31 (exterior2 R) A i j k l+w22 B (da P) i j k l:=by
  unfold exterior3 jet21 w21 w31 w22 exterior2 da
  noncomm_ring

theorem ordinary_curvature_bianchi(A:One)(P:Two)(Q:Three)(sym:∀i j k,Q i j k=Q j i k)(i j k:Ix):
    exterior2 (dF A P Q) i j k=w21 (F A P) A i j k-w12 A (F A P) i j k:=by
  have D:=actual_Bianchi A P Q sym i j k
  have E:dF A P Q j k i= -dF A P Q j i k:=by unfold dF comm;noncomm_ring
  rw [DF,DF,DF,E,F_skew A P i k] at D
  unfold exterior2 w21 w12 comm at *
  simp only [mul_neg,neg_mul] at D
  apply sub_eq_zero.mp
  calc _=dF A P Q i j k+(A i*F A P j k-F A P j k*A i)+
      (-dF A P Q j i k+(- (A j*F A P i k)- - (F A P i k*A j)))+
      (dF A P Q k i j+(A k*F A P i j-F A P i j*A k)):=by abel
    _=0:=D
#print axioms assoc_112
#print axioms trace_switch
#print axioms actual_jet12
#print axioms exterior_leibniz12
#print axioms ordinary_curvature_bianchi
end AdS5CFT4.Gauge.SO6CS.Boundary4

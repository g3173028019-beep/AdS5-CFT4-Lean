import AdS5CFT4.Gauge.SO6CSBoundary
/-! True five-form Chern–Simons local variation in the chiral fundamental:
 Ω₅ = Tr(A dA dA + 3/2 A³ dA + 3/5 A⁵).
Noncommuting products, actual exterior orientation, and the exact
four-form boundary term; the overall IIB flux/anomaly normalization
is distinguished from this differential polynomial. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix
open scoped BigOperators

def U(A:One)(P:Two)(i j:Ix):Mat:=P i j+A i*A j
theorem curvature_U(A:One)(P:Two)(i j:Ix):F A P i j=U A P i j-U A P j i:=by
  unfold F U comm;noncomm_ring

theorem w122_addL(B:One)(P R Q:Two):
    w122 B (fun i j=>P i j+R i j) Q=w122 B P Q+w122 B R Q:=by
  unfold w122
  simp only [Matrix.mul_add,Matrix.add_mul,trAlt_add]
theorem w122_addR(B:One)(P Q R:Two):
    w122 B P (fun i j=>Q i j+R i j)=w122 B P Q+w122 B P R:=by
  unfold w122
  simp only [Matrix.mul_add,trAlt_add]
theorem w122_subL(B:One)(P R Q:Two):
    w122 B (fun i j=>P i j-R i j) Q=w122 B P Q-w122 B R Q:=by
  unfold w122
  simp only [Matrix.mul_sub,Matrix.sub_mul,trAlt_sub]
theorem w122_subR(B:One)(P Q R:Two):
    w122 B P (fun i j=>Q i j-R i j)=w122 B P Q-w122 B P R:=by
  unfold w122
  simp only [Matrix.mul_sub,trAlt_sub]
theorem w122_flipL(B:One)(P Q:Two):
    w122 B (fun i j=>P j i) Q= -w122 B P Q:=by
  unfold w122
  apply trAlt_swap _ _ 1 2 (by decide)
  intro σ
  simp only [Equiv.Perm.mul_apply]
  rfl
theorem w122_flipR(B:One)(P Q:Two):
    w122 B P (fun i j=>Q j i)= -w122 B P Q:=by
  unfold w122
  apply trAlt_swap _ _ 3 4 (by decide)
  intro σ
  simp only [Equiv.Perm.mul_apply]
  rfl

theorem actual_curvature_word(A B:One)(P:Two):
    w122 B (F A P) (F A P)/4=
      w122 B P P+w1112 B A A P+w1211 B P A A+w5 B A A A A:=by
  have C:F A P=(fun i j=>U A P i j-U A P j i):=by funext i j;exact curvature_U A P i j
  rw [C,w122_subL B (U A P) (fun i j=>U A P j i) _,w122_flipL B (U A P) _,
    w122_subR B (U A P) (U A P) (fun i j=>U A P j i),w122_flipR B (U A P) (U A P)]
  unfold U
  rw [w122_addL,w122_addR,w122_addR]
  have E:w122 B (fun i j=>A i*A j) P=w1112 B A A P:=by
    unfold w122 w1112
    apply congrArg trAlt
    funext σ
    simp only [Matrix.mul_assoc]
  have H:w122 B P (fun i j=>A i*A j)=w1211 B P A A:=by
    unfold w122 w1211
    apply congrArg trAlt
    funext σ
    simp only [Matrix.mul_assoc]
  have I:w122 B (fun i j=>A i*A j) (fun i j=>A i*A j)=w5 B A A A A:=by
    unfold w122 w5
    apply congrArg trAlt
    funext σ
    simp only [Matrix.mul_assoc]
  rw [E,H,I]
  generalize w122 B P P=a
  generalize w1112 B A A P=b
  generalize w1211 B P A A=c
  generalize w5 B A A A A=d
  ring

def csDensity(A:One)(P:Two):ℂ:=
  w122 A P P+(3/2:ℂ)*w1112 A A A P+(3/5:ℂ)*w5 A A A A A
def deltaCS(A B:One)(P R:Two):ℂ:=
  w122 B P P+w122 A R P+w122 A P R
  +(3/2:ℂ)*(w1112 B A A P+w1112 A B A P+w1112 A A B P+w1112 A A A R)
  +(3/5:ℂ)*(w5 B A A A A+w5 A B A A A+w5 A A B A A+w5 A A A B A+w5 A A A A B)

theorem actual_CS_boundary(A B:One)(P R:Two)(Q:Three)
    (sym:∀i j k,Q i j k=Q j i k):
    deltaCS A B P R+dTheta A B P R Q=3*(w122 B (F A P) (F A P)/4):=by
  unfold deltaCS dTheta
  rw [dThetaOne_exact A B P R Q sym,dThetaTwo_exact A B P R Q sym,dThetaThree_exact]
  rw [w212_cycle P B P,w221_cycle P P B,w2111_move P A A B,w1211_move A P A B,
    w1121_move A A P B,w1112_move A B A P,w1112_move2 A A B P]
  have C1:w5 A A A A B=w5 B A A A A:=w5_cycle A A A A B
  have C2:w5 A A A B A=w5 B A A A A:=(w5_cycle A A A B A).trans C1
  have C3:w5 A A B A A=w5 B A A A A:=(w5_cycle A A B A A).trans C2
  have C4:w5 A B A A A=w5 B A A A A:=(w5_cycle A B A A A).trans C3
  rw [C1,C2,C3,C4,actual_curvature_word]
  ring

theorem jet_trace {A:ℝ→Mat}{dA:Mat}{t:ℝ}(h:Jet A dA t):
    HasDerivAt (fun s=>(A s).trace) dA.trace t:=by
  unfold Matrix.trace Matrix.diag
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>h i i)
theorem jet_trAlt {A:ℝ→Perm→Mat}{dA:Perm→Mat}{t:ℝ}
    (h:∀σ,Jet (fun s=>A s σ) (dA σ) t):
    HasDerivAt (fun s=>trAlt (A s)) (trAlt dA) t:=by
  unfold trAlt alt
  simp only [smul_eq_mul]
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun σ _=>(jet_trace (h σ)).const_mul (eps σ))

theorem w122_jet {A:ℝ→One}{P:ℝ→Two}{B:One}{R:Two}{t:ℝ}
    (hA:∀i,Jet (fun s=>A s i) (B i) t)
    (hP:∀i j,Jet (fun s=>P s i j) (R i j) t):
    HasDerivAt (fun s=>w122 (A s) (P s) (P s))
      (w122 B (P t) (P t)+w122 (A t) R (P t)+w122 (A t) (P t) R) t:=by
  unfold w122
  apply (jet_trAlt (fun σ=>jet_mul (jet_mul (hA (σ 0)) (hP (σ 1) (σ 2))) (hP (σ 3) (σ 4)))).congr_deriv
  simp only [Matrix.add_mul,trAlt_add]

theorem w1112_jet {A:ℝ→One}{P:ℝ→Two}{B:One}{R:Two}{t:ℝ}
    (hA:∀i,Jet (fun s=>A s i) (B i) t)
    (hP:∀i j,Jet (fun s=>P s i j) (R i j) t):
    HasDerivAt (fun s=>w1112 (A s) (A s) (A s) (P s))
      (w1112 B (A t) (A t) (P t)+w1112 (A t) B (A t) (P t)+
       w1112 (A t) (A t) B (P t)+w1112 (A t) (A t) (A t) R) t:=by
  unfold w1112
  apply (jet_trAlt (fun σ=>jet_mul (jet_mul (jet_mul (hA (σ 0)) (hA (σ 1))) (hA (σ 2))) (hP (σ 3) (σ 4)))).congr_deriv
  simp only [Matrix.add_mul,trAlt_add]

theorem w5_jet {A:ℝ→One}{B:One}{t:ℝ}
    (hA:∀i,Jet (fun s=>A s i) (B i) t):
    HasDerivAt (fun s=>w5 (A s) (A s) (A s) (A s) (A s))
      (w5 B (A t) (A t) (A t) (A t)+w5 (A t) B (A t) (A t) (A t)+
       w5 (A t) (A t) B (A t) (A t)+w5 (A t) (A t) (A t) B (A t)+
       w5 (A t) (A t) (A t) (A t) B) t:=by
  unfold w5
  apply (jet_trAlt (fun σ=>jet_mul (jet_mul (jet_mul (jet_mul (hA (σ 0)) (hA (σ 1))) (hA (σ 2))) (hA (σ 3))) (hA (σ 4)))).congr_deriv
  simp only [Matrix.add_mul,trAlt_add]

/-- Independent genuine derivative in variation parameter. The equality
has the full original derivative-of-connection variation R and the
boundary four-form dΘ, not only the bulk equations. -/
theorem true_CS_variation {A:ℝ→One}{P:ℝ→Two}{B:One}{R:Two}{t:ℝ}
    (hA:∀i,Jet (fun s=>A s i) (B i) t)
    (hP:∀i j,Jet (fun s=>P s i j) (R i j) t)
    (Q:Three)(sym:∀i j k,Q i j k=Q j i k):
    HasDerivAt (fun s=>csDensity (A s) (P s))
      (3*(w122 B (F (A t) (P t)) (F (A t) (P t))/4)-dTheta (A t) B (P t) R Q) t:=by
  have D:HasDerivAt (fun s=>csDensity (A s) (P s)) (deltaCS (A t) B (P t) R) t:=by
    unfold csDensity deltaCS
    exact ((w122_jet hA hP).add ((w1112_jet hA hP).const_mul (3/2:ℂ))).add ((w5_jet hA).const_mul (3/5:ℂ))
  apply D.congr_deriv
  linear_combination actual_CS_boundary (A t) B (P t) R Q sym
#print axioms actual_curvature_word
#print axioms actual_CS_boundary
#print axioms true_CS_variation
end AdS5CFT4.Gauge.SO6CS

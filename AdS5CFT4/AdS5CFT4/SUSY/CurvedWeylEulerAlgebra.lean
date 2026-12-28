import AdS5CFT4.SUSY.CurvedWeylEulerCross
/-! Exact nonflat Euler-density increment in a signed normal
frame. The independently measured flat contribution is retained;
the arbitrary curved mixed term is computed without assuming
vanishing Weyl curvature or an Einstein background. -/
noncomputable section
open Matrix BigOperators Finset Real
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton
local notation "M" => Matrix Ix Ix ℝ
def Euler(R:R4):ℝ:=inn4 R R-4*inn2 (Matrix.of (ric4 R)) (Matrix.of (ric4 R))+(box (Matrix.of (ric4 R)))^2
lemma inn2_expand(A B:M):inn2 (A+B) (A+B)=inn2 A A+inn2 B B+2*inn2 A B:=by
 unfold inn2
 simp only [Finset.mul_sum,←Finset.sum_add_distrib]
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _
 simp only [Matrix.add_apply]
 ring
lemma inn4_expand(R S:R4):
 inn4 (fun k i a b=>R k i a b+S k i a b) (fun k i a b=>R k i a b+S k i a b)=
 inn4 R R+inn4 S S+2*inn4 R S:=by
 unfold inn4
 simp only [Finset.mul_sum,←Finset.sum_add_distrib]
 apply sum_congr rfl;intro k _
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro a _
 apply sum_congr rfl;intro b _
 ring
lemma box_add(A B:M):box (A+B)=box A+box B:=by
 simp [box,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
lemma ricS_trace(P:M):box (RicS P)=6*box P:=by
 unfold box RicS
 simp [box,flat,δ,sign,Fin.sum_univ_succ]
 ring
lemma inn_metric(A:M):inn2 A η=box A:=by
 unfold inn2 box
 apply sum_congr rfl
 intro i _
 rw [sum_eq_single i]
 · simp [η]
   linear_combination (sign i*A i i)*sign_sq i
 · intro j _ h;simp [η,Ne.symm h]
 · simp
lemma inn2_ricS(A P:M):inn2 A (RicS P)=2*inn2 A P+box A*box P:=by
 rw [←inn_metric A]
 unfold inn2 RicS
 simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _
 rw [flat_eq]
 ring
def EinsteinHess(Ric H:M):ℝ:=inn2 Ric H-box Ric*box H/2
theorem exact_Euler_increment(R:R4)(P:M)
 (h1:∀k i a b,R k i a b= -R i k a b)(h2:∀k i a b,R k i a b= -R k i b a):
 Euler (fun k i a b=>R k i a b+WedgeS P k i a b)=
 Euler R+Euler (WedgeS P)-8*EinsteinHess (ric4 R) P:=by
 have A:Matrix.of (ric4 (WedgeS P))=RicS P:=by apply Matrix.ext;exact actual_ric_wedge P
 have H:Matrix.of (ric4 (fun k i a b=>R k i a b+WedgeS P k i a b))=Matrix.of (ric4 R)+RicS P:=by
  apply Matrix.ext
  intro i j
  rw [←A]
  exact congrFun (congrFun (actual_ric_add R (WedgeS P)) i) j
 have X:inn4 R (WedgeS P)=4*inn2 (Matrix.of (ric4 R)) P:=actual_cross_wedge R P h1 h2
 change Euler _=Euler R+Euler (WedgeS P)-8*EinsteinHess (Matrix.of (ric4 R)) P
 unfold Euler
 rw [inn4_expand,H,A,inn2_expand,box_add,X,inn2_ricS (Matrix.of (ric4 R)) P,ricS_trace]
 unfold EinsteinHess
 ring
lemma norm2(A:M):inn2 A A=flatRicNorm A:=by simp [inn2,flatRicNorm,pow_two,mul_assoc]
lemma norm_wedge(P:M):inn4 (WedgeS P) (WedgeS P)=wedgeNorm P:=by simp [inn4,wedgeNorm,pow_two,mul_assoc]
/-- The pure increment is the already verified actual flat
Euler readout, so no flat curvature proof is repeated. -/
theorem pure_increment(u:Scalar4)(x:Vec):Euler (WedgeS (schouten u x))=eulerFlatDensity u x:=by
 have A:Matrix.of (ric4 (WedgeS (schouten u x)))=RicS (schouten u x):=by apply Matrix.ext;exact actual_ric_wedge _
 unfold Euler
 rw [norm_wedge,A,norm2,ricS_trace,true_wedge_norm_identity _ (schouten_sym u x)]
 unfold eulerFlatDensity
 rw [show (2/3:ℝ)*exp (4*u.field x)*(actualR u x)^2=
  (2/3)*(exp (4*u.field x)*(actualR u x)^2) by ring,actual_weighted_scalar,actual_weighted_Ric]
 simp_rw [actual_RicS]
 rw [schouten_trace]
 unfold flatRicNorm
 ring
theorem curved_Euler_increment(R:R4)(u:Scalar4)(x:Vec)
 (h1:∀k i a b,R k i a b= -R i k a b)(h2:∀k i a b,R k i a b= -R k i b a):
 Euler (fun k i a b=>R k i a b+WedgeS (schouten u x) k i a b)=
 Euler R+eulerFlatDensity u x-8*EinsteinHess (ric4 R) (schouten u x):=by
 rw [exact_Euler_increment R _ h1 h2,pure_increment]
#print axioms exact_Euler_increment
#print axioms pure_increment
#print axioms curved_Euler_increment
end AdS5CFT4.SUSY.CurvedWeyl

import AdS5CFT4.Localization.JointHermiteTripleKernel
import AdS5CFT4.Localization.JointHermiteProjection
/-! Three independent circular Wilson sources on the original
Hermitian Gaussian. Actual tilted orbital L¹ is sufficient for
all distinct marked and coincident insertions, even for arbitrary
real signed sources. No fictitious compact eigenvalue support. -/
noncomputable section
open Real MeasureTheory Finset
namespace AdS5CFT4.Localization.WilsonTriple
open JointHermite JointHermite3 HermiteKernel

def e(t x:ℝ):ℝ:=exp (t*x)
def b(t u:ℝ)(p:ℝ×ℝ):ℝ:=e t p.1*e u p.2
def c(t u v:ℝ)(p:tripleR):ℝ:=e t p.1.1*e u p.1.2*e v p.2
def slot{N:ℕ}(t:ℝ)(a d:Fin N)(x:ℝ):ℝ:=e t x*JointHermite.orbital a x*JointHermite.orbital d x

theorem orbital_tilt{N:ℕ}(t:ℝ)(a d:Fin N):
    Integrable (fun x:ℝ↦e t x*orbitalPair a d x) stdGaussian:=by
  have H:=integrable_gaussianPoly (orbitalPoly a d) t
  apply H.congr
  filter_upwards with x
  unfold e
  rw [orbitalPoly_eval]
  ring

theorem slot_int{N:ℕ}(t:ℝ)(a d:Fin N):Integrable (slot t a d) stdGaussian:=by
  have A:0<(a.val.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
  have D:0<(d.val.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
  apply ((orbital_tilt t a d).const_mul (sqrt (a.val.factorial:ℝ)/sqrt (d.val.factorial:ℝ))).congr
  filter_upwards with x
  unfold slot JointHermite.orbital orbitalPair
  have Q:=sq_sqrt A.le
  field_simp [(sqrt_pos.2 A).ne',(sqrt_pos.2 D).ne',A.ne'] <;> first | linear_combination (e t x*WilsonMultiplicative.hfun a.val x*WilsonMultiplicative.hfun d.val x)*Q | linear_combination -(e t x*WilsonMultiplicative.hfun a.val x*WilsonMultiplicative.hfun d.val x)*Q

theorem b_admissible(N:ℕ)(t u:ℝ):jointAdmissible N (b t u):=by
  intro a d q r
  apply ((orbital_tilt t a d).mul_prod (orbital_tilt u q r)).congr
  filter_upwards with p
  unfold b
  ring
theorem c_admissible(N:ℕ)(t u v:ℝ):tripleAdmissible N (c t u v):=by
  intro a d
  apply (((orbital_tilt t (a 0) (d 0)).mul_prod (orbital_tilt u (a 1) (d 1))).mul_prod
    (orbital_tilt v (a 2) (d 2))).congr
  filter_upwards with p
  unfold c testProd coords
  rw [Fin.prod_univ_three]
  change (e t p.1.1*orbitalPair (a 0) (d 0) p.1.1)*(e u p.1.2*orbitalPair (a 1) (d 1) p.1.2)*
    (e v p.2*orbitalPair (a 2) (d 2) p.2)=e t p.1.1*e u p.1.2*e v p.2*
    (orbitalPair (a 0) (d 0) p.1.1*orbitalPair (a 1) (d 1) p.1.2*orbitalPair (a 2) (d 2) p.2)
  ring

def rawTrace(N:ℕ)(t:ℝ)(x:cartan N):ℝ:=∑i:Fin N,e t (x i)
def avg(N:ℕ)(f:cartan N→ℝ):ℝ:=(∫x,f x ∂weylMeasure N)/partition N
def mean(N:ℕ)(t:ℝ):ℝ:=avg N (rawTrace N t)
def mixed2(N:ℕ)(t u:ℝ):ℝ:=avg N (fun x↦rawTrace N t x*rawTrace N u x)
def mixed3(N:ℕ)(t u v:ℝ):ℝ:=avg N (fun x↦rawTrace N t x*rawTrace N u x*rawTrace N v x)

theorem one_coordinate_int(n:ℕ)(t:ℝ)(i:Fin (n+2)):
    Integrable (fun x:cartan (n+2)↦e t (x i)) (weylMeasure (n+2)):=by
  simpa [b,e] using marked_integrable n _ (b_admissible _ t 0) i 0
theorem trace_int(n:ℕ)(t:ℝ):Integrable (rawTrace (n+2) t) (weylMeasure (n+2)):=
  integrable_finsetSum _ (fun i _↦one_coordinate_int n t i)

theorem two_marks_int(n:ℕ)(t u:ℝ):
    Integrable (fun x:cartan (n+2)↦∑i:Fin (n+2),∑j:Fin (n+1),b t u (x i,x (i.succAbove j))) (weylMeasure (n+2)):=
  integrable_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦marked_integrable n _ (b_admissible _ t u) i j))
theorem three_marks_int(n:ℕ)(t u v:ℝ):
    Integrable (fun x:cartan (n+3)↦∑i:Fin (n+3),∑j:Fin (n+2),∑k:Fin (n+1),c t u v (marked i j k x)) (weylMeasure (n+3)):=
  integrable_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦integrable_finsetSum _
    (fun k _↦marked_int3 n _ (c_admissible _ t u v) i j k)))
#print axioms c_admissible
#print axioms three_marks_int
end AdS5CFT4.Localization.WilsonTriple

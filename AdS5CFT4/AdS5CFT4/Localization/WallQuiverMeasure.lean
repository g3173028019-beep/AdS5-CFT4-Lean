import AdS5CFT4.Localization.WallHyper
import AdS5CFT4.Localization.WallAndreief
/-! # The actual T[SU(N)] matrix integral along U(1)…U(n−1)
Use uncentered masses to perform the recursion. Its overall U(1)
contact phase is explicitly removed on the traceless physical space.
Weyl factors, FI plane waves, and every bifundamental/flavour factor
are separate here, before using a Cauchy identity. -/
open Real MeasureTheory Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.WallQuiver
open WallHyper
def tail {n:ℕ}(x:E (n+1)):E n:=fun i ↦x i.succ
def plane {n:ℕ}(p:ℝ)(x:E n):ℂ:=∏i,phase p (x i)
def A {n:ℕ}(m e:E n):Matrix (Fin n) (Fin n) ℂ:=.of fun i j ↦phase (e j) (m i)
def inner {n:ℕ}(m:E (n+1))(p:ℝ)(f:E n→ℂ)(x:E n):=
  (Δ x:ℂ)^2*(hypers x m:ℂ)*plane (-p) x*f x
def Z:(n:ℕ)→E n→E n→ℂ
|0,_,_=>1
|n+1,m,e=>plane (e 0) m/(n.factorial:ℂ)*∫x:E n,inner m (e 0) (fun x ↦Z n x (tail e)) x
def h (n:ℕ):=n.choose 2
def B {n:ℕ}(e:E n):ℂ:=Complex.I^(h n)*(Δ e:ℂ)
theorem plane_eq {n:ℕ}(p:ℝ)(x:E n):plane p x=phase p (∑i,x i):=by
  unfold plane phase AdS4CFT3.Oscillatory.char
  rw [←Complex.exp_sum];congr 1;push_cast;rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
theorem phase_factor {n:ℕ}(m e:E n)(b:ℝ):
    (A m e).det=plane b m*(A m (fun i ↦e i-b)).det:=by
  unfold plane
  rw [←Matrix.det_mul_column (fun i ↦phase b (m i))]
  congr 1;ext i j;change phase (e j) (m i)=phase b (m i)*phase (e j-b) (m i)
  rw [←phase_add];ring_nf
theorem extras {n:ℕ}(x:E n)(m:E (n+1)):hypers x m=(∏i,c (x i-m 0))*hypers x (tail m):=by
  simp [hypers,tail,Fin.prod_univ_succ,Finset.prod_mul_distrib]
def f {n:ℕ}(e:E n)(p m₀:ℝ):WallAndreief.Orbit n:=fun j x ↦phase (e j-p) x*(c (x-m₀):ℂ)
def g {n:ℕ}(m:E n):WallAndreief.Orbit n:=fun j x ↦(c (x-m j):ℂ)
theorem Sf {n:ℕ}(x e:E n)(p m₀:ℝ):
    WallAndreief.S (f e p m₀) x=(∏i,(c (x i-m₀):ℂ))*plane (-p) x*(A x e).det:=by
  have X (i j:Fin n): f e p m₀ j (x i) = ((c (x i-m₀):ℂ)*phase (-p) (x i))*(A x e i j):=by
    unfold f;simp only [A,Matrix.of_apply,sub_eq_add_neg,phase_add];ring
  unfold WallAndreief.S;simp_rw [X]
  rw [Matrix.det_mul_column,Finset.prod_mul_distrib];rfl
theorem Sg {n:ℕ}(x m:E n):
    WallAndreief.S (g m) x=(Δ x:ℂ)*(Δ m:ℂ)*(hypers x m:ℂ):=by
  have C:=congrArg (fun r:ℝ ↦(r:ℂ)) (hyperbolic x m)
  rw [Complex.ofReal_mul,Complex.ofReal_mul] at C
  refine Eq.trans ?_ C;symm
  exact (Complex.ofRealHom.map_det (Matrix.of fun i j ↦c (x i-m j)))
theorem join {n:ℕ}(m e:E (n+1))(t:E n→ℂ)(x:E n)
    (T:B (tail e)*(Δ x:ℂ)*t x=(A x (tail e)).det):
    B (tail e)*(Δ (tail m):ℂ)*inner m (e 0) t x=
    WallAndreief.S (f (tail e) (e 0) (m 0)) x*WallAndreief.S (g (tail m)) x:=by
  rw [Sf,Sg,←T];unfold inner
  rw [extras,Complex.ofReal_mul,Complex.ofReal_prod];ring
#print axioms join
end AdS5CFT4.Localization.WallQuiver

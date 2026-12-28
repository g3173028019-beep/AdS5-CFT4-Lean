import AdS5CFT4.Perturbative.CuspNormalBundle

/-! # Differentiating the actual deformed product embedding

All two AdS transverse and five sphere fields, as well as the interior
timelike field, may vary independently along either worldsheet coordinate.
The following moving-frame derivative is checked in each ambient component. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Q
open Real Penrose CircularString AdS5CFT4.Moduli
set_option linter.unusedSimpArgs false

def read6 (x : Amb) : V 6 :=Fin.cons x.P (Fin.cons x.Q x.X)

theorem moving_frame {S Y P N : ℝ→ℝ} {H : ℝ→V 2} {s y p n : ℝ} {x : ℝ} (h : V 2)
    (s' : HasDerivAt S s x) (y' : HasDerivAt Y y x) (p' : HasDerivAt P p x) (n' : HasDerivAt N n x)
    (h' : ∀i,HasDerivAt (fun u=>H u i) (h i) x) (i : Fin 6) :
    HasDerivAt (fun u=>read6 (basis (S u) (Y u) (P u) (N u) 0 0 (H u)) i)
      (read6 (basis (S x) (Y x) p n ((P x+N x)*s) ((P x-N x)*y) h) i) x :=by
  have A:=((s'.neg.exp.const_mul rad).mul (p'.add n'))
  have B:=((s'.exp.const_mul rad).mul (p'.add n'))
  have C:=(((p'.sub n').mul y'.cosh).const_mul rad)
  have D:=(((p'.sub n').mul y'.sinh).const_mul rad)
  fin_cases i
  · convert A using 1
    · funext u;simp [basis,read6]
    · simp [basis,read6,rad_pos.ne'];ring
  · convert B using 1
    · funext u;simp [basis,read6]
    · simp [basis,read6,rad_pos.ne'];ring
  · convert C using 1
    · funext u;simp [basis,read6]
    · simp [basis,read6,rad_pos.ne'];ring
  · convert D using 1
    · funext u;simp [basis,read6]
    · simp [basis,read6,rad_pos.ne'];ring
  · exact h' 0
  · exact h' 1

structure Data where
  f : ℝ
  h : V 2
  w : V 5
structure Dir where
  s : ℝ
  y : ℝ
  f : ℝ
  h : V 2
  w : V 5

def root (d : Data) (t : ℝ) := K t d.f (dot d.h d.h)
def cap (d : Data) (t : ℝ) := L t (dot d.w d.w)
def kNum (d : Data) (a : Dir) :=dot d.h a.h-d.f*a.f
def lNum (d : Data) (a : Dir) := -dot d.w a.w
def tangent (s y t : ℝ) (d : Data) (a : Dir) :=
  basis s y (t^2*kNum d a/root d t) (t*a.f) ((root d t+t*d.f)*a.s) ((root d t-t*d.f)*a.y) (scale t a.h)
def sphereTan (t : ℝ) (d : Data) (a : Dir) : V 6 :=Fin.cons (t^2*lNum d a/cap d t) (scale t a.w)

theorem embedding_deriv (S Y : ℝ→ℝ) (F : ℝ→Data) (t x : ℝ) (a : Dir)
   (s' : HasDerivAt S a.s x) (y' : HasDerivAt Y a.y x) (f' : HasDerivAt (fun u=>(F u).f) a.f x)
   (h' : ∀i,HasDerivAt (fun u=>(F u).h i) (a.h i) x) (w' : ∀i,HasDerivAt (fun u=>(F u).w i) (a.w i) x)
   (kr : 0<1+t^2*(dot (F x).h (F x).h-(F x).f^2)) (lc : 0<1-t^2*dot (F x).w (F x).w) :
   (∀i,HasDerivAt (fun u=>read6 (point (S u) (Y u) t (F u).f (F u).h) i)
     (read6 (tangent (S x) (Y x) t (F x) a) i) x) ∧
   (∀i,HasDerivAt (fun u=>sphere t (F u).w i) (sphereTan t (F x) a i) x) :=by
  obtain ⟨kp,lp⟩:=chart_jets a.h a.w f' h' w' kr lc
  constructor
  · intro i
    exact moving_frame (scale t a.h) s' y' kp (f'.const_mul t) (fun j=>(h' j).const_mul t) i
  · intro i;refine Fin.cases ?_ (fun j=>?_) i
    · convert lp using 1
      · rfl
      · change t^2*(-dot (F x).w a.w)/_= -(t^2*dot (F x).w a.w)/_
        unfold cap;ring
    · exact (w' j).const_mul t

end AdS5CFT4.Perturbative.NullCusp.Q
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.embedding_deriv

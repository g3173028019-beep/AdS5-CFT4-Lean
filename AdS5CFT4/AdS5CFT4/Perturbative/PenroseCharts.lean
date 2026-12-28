import AdS5CFT4.Perturbative.PenroseMetric
import AdS5CFT4.Moduli.D3Throat

/-! # One ambient AdS hyperboloid, not an assumed equality of two charts

The ambient two time directions are split as null coordinates P,Q and
the time coordinate of the flat Minkowski four-vector. The same quadric
carries the D3 throat's Poincaré metric and the global metric used for
the BMN null orbit. We restrict chart inversion to the actual patch P>0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Penrose
open AdS5CFT4.Moduli
open scoped BigOperators
set_option linter.unusedSimpArgs false

def mix (a b : ℝ) (u v : Four) : Four := fun i => a*u i+b*v i

theorem eta_mix (a b c d : ℝ) (u v w s : Four) :
    minkowski4 (mix a b u v) (mix c d w s) =
    a*c*minkowski4 u w+a*d*minkowski4 u s+b*c*minkowski4 v w+b*d*minkowski4 v s := by
  simp only [mix,minkowski4,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem eta_symm (u v : Four) : minkowski4 u v = minkowski4 v u := by
  unfold minkowski4
  apply Finset.sum_congr rfl
  intro i _
  ring

@[ext] structure Amb where
  P : ℝ
  Q : ℝ
  X : Four

def amb (a b : Amb) : ℝ := -(a.P*b.Q+a.Q*b.P)/2+minkowski4 a.X b.X

def poinc (z : ℝ) (x : Four) : Amb :=
  ⟨1/z,z+minkowski4 x x/z,mix (1/z) 0 x x⟩

def pvel (z : ℝ) (x : Four) (h : ℝ) (v : Four) : Amb :=
  ⟨-h/z^2,h+2*minkowski4 x v/z-minkowski4 x x*h/z^2,mix (1/z) (-h/z^2) v x⟩

theorem poinc_quadric {z : ℝ} (hz : z≠0) (x : Four) : amb (poinc z x) (poinc z x) = -1 := by
  simp only [amb,poinc,eta_mix]
  field_simp
  ring

theorem poinc_metric {z : ℝ} (hz : z≠0) (x : Four) (h k : ℝ) (v w : Four) :
    amb (pvel z x h v) (pvel z x k w) = (minkowski4 v w+h*k)/z^2 := by
  simp only [amb,pvel,eta_mix,eta_symm v x]
  field_simp
  ring

def backZ (u : Amb) := 1/u.P
def backX (u : Amb) := mix (backZ u) 0 u.X u.X
def backDZ (u a : Amb) := -a.P/u.P^2
def backDX (u a : Amb) := mix (backZ u) (backDZ u a) a.X u.X

theorem point_back {u : Amb} (hp : 0<u.P) (hu : amb u u = -1) :
    poinc (backZ u) (backX u) = u := by
  have hn := hp.ne'
  have hq : u.P*u.Q=1+minkowski4 u.X u.X := by unfold amb at hu; linarith [mul_comm u.Q u.P]
  apply Amb.ext
  · simp [poinc,backZ]
  · simp only [poinc,backZ,backX,eta_mix]
    field_simp
    linear_combination -hq
  · funext i; simp [poinc,backZ,backX,mix,hn]

theorem vel_back {u a : Amb} (hp : 0<u.P) (hu : amb u u = -1) (ha : amb u a=0) :
    pvel (backZ u) (backX u) (backDZ u a) (backDX u a) = a := by
  have hn := hp.ne'
  have hq : u.P*u.Q=1+minkowski4 u.X u.X := by unfold amb at hu; linarith [mul_comm u.Q u.P]
  have hd : u.P*a.Q+u.Q*a.P=2*minkowski4 u.X a.X := by unfold amb at ha; linarith
  apply Amb.ext
  · simp [pvel,backZ,backDZ,hn]
  · simp only [pvel,backZ,backX,backDZ,backDX,eta_mix]
    field_simp
    linear_combination a.P * hq - u.P * hd
  · funext i
    simp only [pvel,backX,backZ,backDZ,backDX,mix]
    field_simp
    ring

/-- An intrinsic comparison for *arbitrary* genuine hyperboloid tangent vectors,
not only selected coordinate directions. The inverse chart is explicit. -/
theorem poincare_pullback {u a b : Amb} (hp : 0<u.P) (hu : amb u u= -1)
    (ha : amb u a=0) (hb : amb u b=0) :
    amb a b = (minkowski4 (backDX u a) (backDX u b)+backDZ u a*backDZ u b)/(backZ u)^2 := by
  have h := poinc_metric (show backZ u ≠ 0 by dsimp [backZ]; positivity) (backX u) (backDZ u a) (backDZ u b) (backDX u a) (backDX u b)
  rwa [vel_back hp hu ha,vel_back hp hu hb] at h

end AdS5CFT4.Perturbative.Penrose
#print axioms AdS5CFT4.Perturbative.Penrose.poincare_pullback

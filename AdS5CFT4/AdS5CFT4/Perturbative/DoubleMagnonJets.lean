import AdS5CFT4.Perturbative.DoubleMagnonAlgebra

/-! # Actual second derivatives of Cartesian two-magnon coordinates

Real scalar two-jets compose the hyperbolic variables and rotating
linear probes. Each generated analytic jet certifies ordinary first
and second derivatives, not just formal symbolic variation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Double
open Real
set_option linter.unusedSimpArgs false
@[ext] structure J where
  val : ℝ
  d : ℝ
  dd : ℝ
def konst (a : ℝ) : J:=⟨a,0,0⟩
def plus (q r : J) : J:=⟨q.val+r.val,q.d+r.d,q.dd+r.dd⟩
def times (q r : J) : J:=⟨q.val*r.val,q.d*r.val+q.val*r.d,q.dd*r.val+2*q.d*r.d+q.val*r.dd⟩
def jquot (q r : J) : J:=⟨q.val/r.val,(q.d*r.val-q.val*r.d)/r.val^2,
  ((q.dd*r.val-q.val*r.dd)*r.val-2*(q.d*r.val-q.val*r.d)*r.d)/r.val^3⟩
def Good (f : ℝ→J) :=∀u, HasDerivAt (fun t=>(f t).val) (f u).d u ∧ HasDerivAt (fun t=>(f t).d) (f u).dd u

theorem good_const (a : ℝ) : Good (fun _=>konst a):=fun t=>⟨hasDerivAt_const t a,hasDerivAt_const t 0⟩
theorem good_add {f g : ℝ→J} (F : Good f) (G : Good g) : Good (fun t=>plus (f t) (g t)):=
  fun t=>⟨(F t).1.add (G t).1,(F t).2.add (G t).2⟩
theorem good_mul {f g : ℝ→J} (F : Good f) (G : Good g) : Good (fun t=>times (f t) (g t)):=by
  intro t;refine ⟨(F t).1.mul (G t).1,?_⟩
  apply (((F t).2.mul (G t).1).add ((F t).1.mul (G t).2)).congr_deriv;unfold times;ring
theorem good_div {f g : ℝ→J} (F : Good f) (G : Good g) (N : ∀t,(g t).val≠0) :
    Good (fun t=>jquot (f t) (g t)):=by
  intro t;refine ⟨(F t).1.div (G t).1 (N t),?_⟩
  apply ((((F t).2.mul (G t).1).sub ((F t).1.mul (G t).2)).div ((G t).1.pow 2) (pow_ne_zero 2 (N t))).congr_deriv
  dsimp [jquot];field_simp [N t];ring

def jc (k t : ℝ) : J:=⟨cosh (k*t),k*sinh (k*t),k^2*cosh (k*t)⟩
def js (k t : ℝ) : J:=⟨sinh (k*t),k*cosh (k*t),k^2*sinh (k*t)⟩
theorem good_c (k : ℝ) : Good (jc k):=by
  intro t
  have L:=(hasDerivAt_id t).const_mul k
  refine ⟨?_,?_⟩
  · exact ((hasDerivAt_cosh _).comp t L).congr_deriv (by simp [jc];ring)
  · exact ((((hasDerivAt_sinh _).comp t L).const_mul k)).congr_deriv (by simp [jc];ring)
theorem good_s (k : ℝ) : Good (js k):=by
  intro t
  have L:=(hasDerivAt_id t).const_mul k
  refine ⟨?_,?_⟩
  · exact ((hasDerivAt_sinh _).comp t L).congr_deriv (by simp [js];ring)
  · exact ((((hasDerivAt_cosh _).comp t L).const_mul k)).congr_deriv (by simp [js];ring)

def ja (a b k t : ℝ) : J:=⟨A a b (k*t),k*B a b (k*t),-k^2*A a b (k*t)⟩
def jb (a b k t : ℝ) : J:=⟨B a b (k*t),-k*A a b (k*t),-k^2*B a b (k*t)⟩
theorem good_a (a b k : ℝ) : Good (ja a b k):=by
  intro t
  have L:=(hasDerivAt_id t).const_mul k
  refine ⟨?_,?_⟩
  · exact ((A_jet a b _).comp t L).congr_deriv (by dsimp [ja];ring)
  · exact ((((B_jet a b _).comp t L).const_mul k)).congr_deriv (by dsimp [ja];ring)
theorem good_b (a b k : ℝ) : Good (jb a b k):=by
  intro t
  have L:=(hasDerivAt_id t).const_mul k
  refine ⟨?_,?_⟩
  · exact ((B_jet a b _).comp t L).congr_deriv (by dsimp [jb];ring)
  · exact ((((A_jet a b _).comp t L).const_mul (-k))).congr_deriv (by dsimp [jb];ring)

def jden (v : ℝ) (y m : J) :=plus (times (konst (v^2)) (times y y)) (times m m)
def jnum (s v d : ℝ) (x y m h P Q : J) : J:=
  let den:=jden v y m
  plus (plus (times P (plus (times (konst (-1)) den) (times (konst (2*s^2)) (times m m))))
             (times Q (times (konst (2*v*s)) (times m h)))) (times (konst (-2*v*s*d)) (times x m))

theorem good_den (v : ℝ) {y m : ℝ→J} (Y : Good y) (M : Good m) :
    Good (fun t=>jden v (y t) (m t)):=good_add (good_mul (good_const _) (good_mul Y Y)) (good_mul M M)
theorem good_num (s v d : ℝ) {x y m h p q : ℝ→J}
    (X : Good x) (Y : Good y) (M : Good m) (H : Good h) (P : Good p) (Q : Good q) :
    Good (fun t=>jnum s v d (x t) (y t) (m t) (h t) (p t) (q t)):=by
  unfold jnum;apply good_add
  · apply good_add;apply good_mul P;exact good_add (good_mul (good_const _) (good_den _ Y M)) (good_mul (good_const _) (good_mul M M))
    exact good_mul Q (good_mul (good_const _) (good_mul M H))
  · exact good_mul (good_const _) (good_mul X M)

def tjet (s v a b d U T : ℝ) :=
  jquot (jnum s v d (konst (sinh U)) (konst (cosh U)) (js v T) (jc v T) (ja a b s T) (jb a b s T))
    (jden v (konst (cosh U)) (js v T))
def xjet2 (s v a b d T U : ℝ) :=
  jquot (jnum s v d (js 1 U) (jc 1 U) (konst (sinh (v*T))) (konst (cosh (v*T)))
    (konst (A a b (s*T))) (konst (B a b (s*T)))) (jden v (jc 1 U) (konst (sinh (v*T))))

theorem denominator {v : ℝ} (V : 0<v) (U T : ℝ) : 0<D v (cosh U) (sinh (v*T)):=by unfold D;positivity
theorem tgood {v : ℝ} (V : 0<v) (s a b d U : ℝ) : Good (tjet s v a b d U):=by
  apply good_div (good_num _ _ _ (good_const _) (good_const _) (good_s _) (good_c _) (good_a a b s) (good_b a b s))
    (good_den _ (good_const _) (good_s _))
  intro t;change v^2*(cosh U*cosh U)+sinh (v*t)*sinh (v*t)≠0
  simpa only [D,sq] using (denominator V U t).ne'
theorem xgood {v : ℝ} (V : 0<v) (s a b d T : ℝ) : Good (xjet2 s v a b d T):=by
  apply good_div (good_num _ _ _ (good_s _) (good_c _) (good_const _) (good_const _) (good_const _) (good_const _))
    (good_den _ (good_c _) (good_const _))
  intro u;change v^2*(cosh (1*u)*cosh (1*u))+sinh (v*T)*sinh (v*T)≠0
  simpa only [D,sq,one_mul] using (denominator V u T).ne'

end AdS5CFT4.Perturbative.GiantMagnon.Double
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.tgood
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.xgood

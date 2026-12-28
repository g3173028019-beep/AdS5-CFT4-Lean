import AdS5CFT4.Localization.UnequalDefectChannels
/-! Actual directional jets of each strong-coupling channel. Keeping
the common radial invariants explicit allows the Ward identity to be
tested on the literal analytic functions, not on fitted coefficient data. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.UnequalDefect

def n0(r:ℝ):ℝ:= -r^2*(1+4*r+r^2)
def v0(r d:ℝ):ℝ:=2*d*(1+r)^4
def n0d(r b:ℝ):ℝ:= -(2*r*b)*(1+4*r+r^2)-r^2*(4*b+2*r*b)
def v0d(r d b e:ℝ):ℝ:=2*e*(1+r)^4+2*d*(4*(1+r)^3*b)
def qjet(n d b e:ℝ):ℝ:=(b*d-n*e)/d^2
def f0d(r d b e:ℝ):ℝ:=qjet (n0 r) (v0 r d) (n0d r b) (v0d r d b e)

def n11(r:ℝ):ℝ:=3*r^2
def v11(r d:ℝ):ℝ:=d*(1+r)^2
def n11d(r b:ℝ):ℝ:=6*r*b
def v11d(r d b e:ℝ):ℝ:=e*(1+r)^2+d*(2*(1+r)*b)
def n12(r:ℝ):ℝ:=r*(3*r^2+2*r+3)
def v12(r:ℝ):ℝ:=4*(1+r)^4
def n12d(r b:ℝ):ℝ:=b*(3*r^2+2*r+3)+r*(6*r*b+2*b)
def v12d(r b:ℝ):ℝ:=16*(1+r)^3*b
def f1d(r d b e:ℝ):ℝ:=
  qjet (n11 r) (v11 r d) (n11d r b) (v11d r d b e)+
  qjet (n12 r) (v12 r) (n12d r b) (v12d r b)

def n2(r l:ℝ):ℝ:=r*(l-3*r^2-4*r-3)
def n2d(r l b k:ℝ):ℝ:= b*(l-3*r^2-4*r-3)+r*(k-6*r*b-4*b)
def f2d(r l b k:ℝ):ℝ:=qjet (n2 r l) (v12 r) (n2d r l b k) (v12d r b)

def ns(a:ℝ):ℝ:= -(1-a)^2
def nsd(a b:ℝ):ℝ:=2*(1-a)*b
def sigd(a b:ℝ):ℝ:=qjet (ns a) (2*a) (nsd a b) (2*b)

lemma pow2jet {f:ℝ→ℝ}{x b:ℝ}(F:HasDerivAt f b x):
    HasDerivAt (fun h ↦ (f h)^2) (2*(f x)*b) x := by
  convert F.pow 2 using 1 <;> ring
lemma pow4jet {f:ℝ→ℝ}{x b:ℝ}(F:HasDerivAt f b x):
    HasDerivAt (fun h ↦ (f h)^4) (4*(f x)^3*b) x := by
  convert F.pow 4 using 1 <;> ring
lemma cjet (x c:ℝ):HasDerivAt (fun _:ℝ ↦ c) 0 x:=hasDerivAt_const _ _

theorem f0_jet {r d:ℝ→ℝ}{x b e:ℝ}(R:HasDerivAt r b x)(D:HasDerivAt d e x)
    (U:1+r x≠0)(H:d x≠0):
    HasDerivAt (fun h ↦ f0 (r h) (d h)) (f0d (r x) (d x) b e) x := by
  have RP:HasDerivAt (fun h ↦ 1+r h) b x:=R.const_add 1
  have N:HasDerivAt (fun h ↦ n0 (r h)) (n0d (r x) b) x := by
    have J:=((pow2jet R).neg).mul (((cjet x 1).add (R.const_mul 4)).add (pow2jet R))
    convert J using 1
    · funext h;unfold n0;simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply] <;> ring
    · unfold n0d;(try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,zero_add,add_zero]) <;> ring
  have V:HasDerivAt (fun h ↦ v0 (r h) (d h)) (v0d (r x) (d x) b e) x := by
    have J:=(D.const_mul 2).mul (pow4jet RP)
    convert J using 1
    · rfl
    · unfold v0d;(try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,zero_add,add_zero]) <;> ring
  have Z:v0 (r x) (d x)≠0:=mul_ne_zero (mul_ne_zero (by norm_num) H) (pow_ne_zero _ U)
  exact N.div V Z

theorem f1_jet {r d:ℝ→ℝ}{x b e:ℝ}(R:HasDerivAt r b x)(D:HasDerivAt d e x)
    (U:1+r x≠0)(H:d x≠0):
    HasDerivAt (fun h ↦ f1 (r h) (d h)) (f1d (r x) (d x) b e) x := by
  have RP:HasDerivAt (fun h ↦ 1+r h) b x:=R.const_add 1
  have N:HasDerivAt (fun h ↦ n11 (r h)) (n11d (r x) b) x:=by
    convert (pow2jet R).const_mul 3 using 1
    · rfl
    · unfold n11d;(try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,zero_add,add_zero]) <;> ring
  have V:HasDerivAt (fun h ↦ v11 (r h) (d h)) (v11d (r x) (d x) b e) x :=
    D.mul (pow2jet RP)
  have K:HasDerivAt (fun h ↦ n12 (r h)) (n12d (r x) b) x:=by
    have J:=R.mul ((((pow2jet R).const_mul 3).add (R.const_mul 2)).add (cjet x 3))
    convert J using 1
    · rfl
    · unfold n12d;(try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,zero_add,add_zero]) <;> ring
  have L:HasDerivAt (fun h ↦ v12 (r h)) (v12d (r x) b) x:=by
    convert (pow4jet RP).const_mul 4 using 1
    · rfl
    · unfold v12d;(try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,zero_add,add_zero]) <;> ring
  have Z:v11 (r x) (d x)≠0:=mul_ne_zero H (pow_ne_zero _ U)
  have Y:v12 (r x)≠0:=mul_ne_zero (by norm_num) (pow_ne_zero _ U)
  exact (N.div V Z).add (K.div L Y)

theorem f2_jet {r l:ℝ→ℝ}{x b k:ℝ}(R:HasDerivAt r b x)(L:HasDerivAt l k x)
    (U:1+r x≠0):
    HasDerivAt (fun h ↦ f2 (r h) (l h)) (f2d (r x) (l x) b k) x := by
  have RP:HasDerivAt (fun h ↦ 1+r h) b x:=R.const_add 1
  have N:HasDerivAt (fun h ↦ n2 (r h) (l h)) (n2d (r x) (l x) b k) x:=by
    have J:=R.mul (((L.sub ((pow2jet R).const_mul 3)).sub (R.const_mul 4)).sub (cjet x 3))
    convert J using 1
    · rfl
    · unfold n2d;(try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,zero_add,add_zero]) <;> ring
  have V:HasDerivAt (fun h ↦ v12 (r h)) (v12d (r x) b) x:=by
    convert (pow4jet RP).const_mul 4 using 1
    · rfl
    · unfold v12d;(try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,zero_add,add_zero]) <;> ring
  have Z:v12 (r x)≠0:=mul_ne_zero (by norm_num) (pow_ne_zero _ U)
  convert (cjet x (-(11/32))).add (N.div V Z) using 1
  · rfl
  · simp only [f2d,qjet,zero_add]

theorem sig_jet {a:ℝ→ℝ}{x b:ℝ}(A:HasDerivAt a b x)(H:a x≠0):
    HasDerivAt (fun h ↦ sig (a h)) (sigd (a x) b) x:=by
  have N:HasDerivAt (fun h ↦ ns (a h)) (nsd (a x) b) x:=by
    convert (pow2jet ((cjet x 1).sub A)).neg using 1
    · rfl
    · unfold nsd;(try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,zero_add,add_zero]) <;> ring
  exact N.div (A.const_mul 2) (mul_ne_zero (by norm_num) H)

#print axioms f0_jet
#print axioms f1_jet
#print axioms f2_jet
#print axioms sig_jet
end AdS5CFT4.Localization.UnequalDefect

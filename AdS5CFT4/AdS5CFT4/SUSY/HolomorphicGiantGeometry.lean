import AdS5CFT4.SUSY.HolomorphicGiantSinglet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Regular local holomorphic D3 giant geometry. Use actual
orthonormal real adapted frame n,Jn,m,Jm,w,Jw in C³. The
complex normal line to the surface is span(n,Jn); m,w span the
complex tangent, and the unit radial point x=c n+s m.
The regularity condition s>0 is precisely nonvanishing radial
projection onto the tangent. This is a local frame input,
not global existence of a regular holomorphic intersection.
Uniform Hopf phase flow has true derivative Jx; the bivalent
projection subtracts its tangential s Jm motion, leaving physical
normal speed |c|. The chosen spatial orientation is Jm,w,−Jw,
consistent with the outward complex-adapted frame. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.HolomorphicGiant
open SphereSpin

def fullFrame(n m w:SV):Fin 6→SV:=![n,Jv n,m,Jv m,w,Jv w]
structure Adapted where
 n:SV
 m:SV
 w:SV
 gram:∀i j:Fin 6,SphereSpin.inner (fullFrame n m w i) (fullFrame n m w j)=if i=j then 1 else 0
 reality:∀i j:Fin 6,(fullFrame n m w i j).im=0
lemma pair_unit(F:Adapted)(i:Fin 6):SphereSpin.inner (fullFrame F.n F.m F.w i) (fullFrame F.n F.m F.w i)=1:=by rw [F.gram,if_pos rfl]
lemma pair_ortho(F:Adapted)(i j:Fin 6)(h:i≠j):SphereSpin.inner (fullFrame F.n F.m F.w i) (fullFrame F.n F.m F.w j)=0:=by rw [F.gram,if_neg h]
def x(F:Adapted)(c s:ℝ):SV:=scalarPos c s F.n F.m
def P(F:Adapted):SV:=Jv F.n
def U(F:Adapted):SV:=Jv F.m
def V(F:Adapted):SV:=F.w
def W(F:Adapted):SV:= -(Jv F.w)
def actualPlane(F:Adapted):GiantPlane where
 n:=F.n
 p:=P F
 m:=F.m
 hn:=pair_unit F 0
 hp:=pair_unit F 1
 hm:=pair_unit F 2
 hnp:=pair_ortho F 0 1 (by decide)
 hnm:=pair_ortho F 0 2 (by decide)
 hpm:=pair_ortho F 1 2 (by decide)

lemma complex_structure_linear(a b:ℂ)(u v:SV):
 Jv (a • u+b • v)=a • Jv u+b • Jv v:=by
 ext i; fin_cases i<;>simp [Jv,Pi.smul_apply,Pi.add_apply,smul_eq_mul]<;>ring
lemma complex_structure_sq(v:SV):Jv (Jv v)= -v:=by
 ext i;fin_cases i<;>simp [Jv,Pi.neg_apply]
lemma x_unit(F:Adapted)(c s:ℝ)(h:c^2+s^2=1):SphereSpin.inner (x F c s) (x F c s)=1:=
 position_unit c s F.n F.m h (pair_unit F 0) (pair_unit F 2) (pair_ortho F 0 2 (by decide))
lemma xJ(F:Adapted)(c s:ℝ):Jv (x F c s)=(c:ℂ) • P F+(s:ℂ) • U F:=by
 exact complex_structure_linear _ _ _ _
def flow(y:SV)(t:ℝ):SV:=cos t • y+sin t • Jv y
lemma flow_jet(y:SV)(t:ℝ):HasDerivAt (flow y) (-sin t • y+cos t • Jv y) t:=by
 exact ((hasDerivAt_cos t).smul_const y).add ((hasDerivAt_sin t).smul_const (Jv y))
lemma flow_velocity(y:SV)(t:ℝ):Jv (flow y t)= -sin t • y+cos t • Jv y:=by
 unfold flow
 change Jv ((↑(Real.cos t):ℂ) • y+(↑(Real.sin t):ℂ) • Jv y)=
  (-(↑(Real.sin t):ℂ)) • y+(↑(Real.cos t):ℂ) • Jv y
 rw [complex_structure_linear,complex_structure_sq]
 module
lemma inner_neg_left(a b:SV):SphereSpin.inner (-a) b= -(SphereSpin.inner a b):=by
 rw [←neg_one_smul ℂ a,inn_smul_left,neg_one_mul]
lemma inner_neg_right(a b:SV):SphereSpin.inner a (-b)= -(SphereSpin.inner a b):=by
 rw [←neg_one_smul ℂ b,inn_smul,neg_one_mul]
lemma xP(F:Adapted)(c s:ℝ):SphereSpin.inner (x F c s) (P F)=0:=by
 unfold x scalarPos
 rw [inn_add_left,inn_smul_left,inn_smul_left,(show SphereSpin.inner F.n (P F)=0 from pair_ortho F 0 1 (by decide)),(show SphereSpin.inner F.m (P F)=0 from pair_ortho F 2 1 (by decide))]
 ring
lemma xU(F:Adapted)(c s:ℝ):SphereSpin.inner (x F c s) (U F)=0:=by
 unfold x scalarPos
 rw [inn_add_left,inn_smul_left,inn_smul_left,(show SphereSpin.inner F.n (U F)=0 from pair_ortho F 0 3 (by decide)),(show SphereSpin.inner F.m (U F)=0 from pair_ortho F 2 3 (by decide))]
 ring
lemma xV(F:Adapted)(c s:ℝ):SphereSpin.inner (x F c s) (V F)=0:=by
 unfold x scalarPos
 rw [inn_add_left,inn_smul_left,inn_smul_left,(show SphereSpin.inner F.n (V F)=0 from pair_ortho F 0 4 (by decide)),(show SphereSpin.inner F.m (V F)=0 from pair_ortho F 2 4 (by decide))]
 ring
lemma xW(F:Adapted)(c s:ℝ):SphereSpin.inner (x F c s) (W F)=0:=by
 unfold x scalarPos W
 rw [inner_neg_right,inn_add_left,inn_smul_left,inn_smul_left,(show SphereSpin.inner F.n (Jv F.w)=0 from pair_ortho F 0 5 (by decide)),(show SphereSpin.inner F.m (Jv F.w)=0 from pair_ortho F 2 5 (by decide))]
 ring
lemma U_unit(F:Adapted):SphereSpin.inner (U F) (U F)=1:=(show SphereSpin.inner (U F) (U F)=1 from pair_unit F 3)
lemma V_unit(F:Adapted):SphereSpin.inner (V F) (V F)=1:=(show SphereSpin.inner (V F) (V F)=1 from pair_unit F 4)
lemma W_unit(F:Adapted):SphereSpin.inner (W F) (W F)=1:=by
 unfold W;rw [inner_neg_left,inner_neg_right,(show SphereSpin.inner (Jv F.w) (Jv F.w)=1 from pair_unit F 5),neg_neg]
lemma physical_normal(F:Adapted)(c s:ℝ):
 Jv (x F c s)-(s:ℂ) • U F=(c:ℂ) • P F:=by rw [xJ];abel
lemma normal_transverse(F:Adapted)(c:ℝ):
 SphereSpin.inner ((c:ℂ) • P F) (U F)=0 ∧
 SphereSpin.inner ((c:ℂ) • P F) (V F)=0 ∧
 SphereSpin.inner ((c:ℂ) • P F) (W F)=0:=by
 constructor
 · rw [inn_smul_left,(show SphereSpin.inner (P F) (U F)=0 from pair_ortho F 1 3 (by decide)),mul_zero]
 constructor
 · rw [inn_smul_left,(show SphereSpin.inner (P F) (V F)=0 from pair_ortho F 1 4 (by decide)),mul_zero]
 · unfold W;rw [inner_neg_right,inn_smul_left,(show SphereSpin.inner (P F) (Jv F.w)=0 from pair_ortho F 1 5 (by decide)),mul_zero,neg_zero]
theorem true_normal_speed(F:Adapted)(c s:ℝ):
 SphereSpin.inner (Jv (x F c s)-(s:ℂ) • U F) (Jv (x F c s)-(s:ℂ) • U F)=(c:ℂ)^2:=by
 rw [physical_normal,inn_smul_left,inn_smul,(show SphereSpin.inner (P F) (P F)=1 from pair_unit F 1),mul_one,pow_two]
lemma tangent_gram(F:Adapted):
 SphereSpin.inner (U F) (V F)=0 ∧ SphereSpin.inner (U F) (W F)=0 ∧ SphereSpin.inner (V F) (W F)=0:=by
 refine ⟨(show SphereSpin.inner (U F) (V F)=0 from pair_ortho F 3 4 (by decide)),?_,?_⟩
 · unfold W;rw [inner_neg_right,(show SphereSpin.inner (U F) (Jv F.w)=0 from pair_ortho F 3 5 (by decide)),neg_zero]
 · unfold W;rw [inner_neg_right,(show SphereSpin.inner (V F) (Jv F.w)=0 from pair_ortho F 4 5 (by decide)),neg_zero]
/-- Finite matrix pullback in true local adapted tangent frame,
after the tangential worldvolume shift has been removed. -/
def localGram(L c:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=Matrix.diagonal ![-1+c^2,L^2,L^2,L^2]
theorem local_det(L c s:ℝ)(h:c^2+s^2=1):(localGram L c).det= -(L^6*s^2):=by
 rw [localGram,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ]
 linear_combination L^6*h
theorem local_sqrt {L c s:ℝ}(Lp:0<L)(sp:0<s)(h:c^2+s^2=1):sqrt (-(localGram L c).det)=L^3*s:=by
 rw [local_det L c s h,neg_neg,show L^6*s^2=(L^3*s)^2 by ring,Real.sqrt_sq (by positivity)]
theorem reuse_κ_metric{L c s:ℝ}(sp:0<s):
 giantMetric (L/s) c s=localGram L c:=by
 rw [giantMetric,div_mul_cancel₀ _ sp.ne'];rfl
#print axioms flow_jet
#print axioms true_normal_speed
#print axioms local_sqrt
#print axioms reuse_κ_metric
end AdS5CFT4.SUSY.IIBSpin.HolomorphicGiant

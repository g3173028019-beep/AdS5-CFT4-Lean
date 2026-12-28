import AdS5CFT4.Moduli.D3Throat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Einstein-frame D3 Maxwell vertex of a canonically normalized
ten-dimensional dilaton. The on-shell two-gluon amplitude comes from
the actual Lorentz contraction of two different linearized field
strengths; longitudinal polarizations give zero. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb
open Finset Real
open scoped BigOperators
abbrev Vec:=Fin 4→ℝ
abbrev Space:=Fin 3→ℝ
def sign (i:Fin 4):ℝ:=if i=0 then -1 else 1
def dot (p q:Vec):ℝ:=∑i,sign i*p i*q i
def sd (v w:Space):ℝ:=∑i,v i*w i
def twoform (p e:Vec)(i j:Fin 4):ℝ:=p i*e j-p j*e i
def pairF (p e q a:Vec):ℝ:=∑i,∑j,sign i*sign j*twoform p e i j*twoform q a i j
def vertex (g:ℝ)(p e q a:Vec):ℝ:=g/2*pairF p e q a

theorem contract (p e q a:Vec):
    pairF p e q a=2*(dot p q*dot e a-dot p a*dot e q) :=by
  have splitSum (f b:Fin 4→ℝ):(∑i,f i)*(∑j,b j)=∑i,∑j,f i*b j:=by rw [Finset.sum_mul];simp only [Finset.mul_sum]
  have c1:(∑i,∑j,(sign j*p j*q j)*(sign i*e i*a i))=dot p q*dot e a :=by rw [sum_comm];unfold dot;rw [splitSum]
  have c2:(∑i,∑j,(sign j*p j*a j)*(sign i*e i*q i))=dot p a*dot e q :=by rw [sum_comm];unfold dot;rw [splitSum]
  unfold pairF; simp only [dot,splitSum,Finset.sum_sub_distrib] at c1 c2 ⊢
  conv_lhs => arg 2; intro i;arg 2;intro j;rw [twoform,twoform]
  have t(i j:Fin 4):sign i*sign j*(p i*e j-p j*e i)*(q i*a j-q j*a i)=
      ((sign i*p i*q i)*(sign j*e j*a j)+(sign j*p j*q j)*(sign i*e i*a i))-
      ((sign i*p i*a i)*(sign j*e j*q j)+(sign j*p j*a j)*(sign i*e i*q i)):=by ring
  simp only [t,sum_add_distrib,sum_sub_distrib,c1,c2];ring

theorem ward (p e q a:Vec)(c g:ℝ):vertex g p (e+c • p) q a=vertex g p e q a :=by
  have f(i j:Fin 4):twoform p (e+c • p) i j=twoform p e i j:=by simp [twoform];ring
  simp [vertex,pairF,f]

def momentum (v:Space)(E:ℝ) :Vec:=Fin.cons E (E • v)
def polarization (v:Space):Vec:=Fin.cons 0 v
theorem dot_split (x y:ℝ)(u v:Space):dot (Fin.cons x u) (Fin.cons y v)= -x*y+sd u v :=by
  rw [dot,Fin.sum_univ_succ];simp [sign,sd]
theorem space_scale(a b:ℝ)(v w:Space):sd (a • v) (b • w)=a*b*sd v w :=by
  simp only [sd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _;ring
theorem space_comm(v w:Space):sd v w=sd w v:=by simp [sd,mul_comm]

theorem cm_vertex (g ω:ℝ)(v u w:Space)(unit:sd v v=1)(hu:sd v u=0)(hw:sd v w=0):
    vertex g (momentum v (ω/2)) (polarization u) (momentum (-v) (ω/2)) (polarization w)=
      -g*ω^2/2*sd u w :=by
  have neg:(ω/2:ℝ) • (-v)=(-(ω/2)) • v:=by simp
  have u1(u:Space):(1:ℝ) • u=u:=one_smul _ _
  have a (t:ℝ)(v u:Space):sd (t • v) u=t*sd v u:=by simpa only [one_smul,mul_one] using space_scale t 1 v u
  have b (t:ℝ)(v u:Space):sd v (t • u)=t*sd v u:=by simpa only [one_smul,one_mul] using space_scale 1 t v u
  rw [vertex,contract];simp only [momentum,polarization,dot_split,neg,space_scale,a,b,unit,hw,space_comm u v,hu]
  ring

def maxwellPrefactor (κ φ:ℝ):ℝ:= -Real.exp (-(Real.sqrt 2*κ)*φ)/4
theorem canonical_vertex (κ:ℝ):HasDerivAt (maxwellPrefactor κ) (Real.sqrt 2*κ/4) 0 :=by
  have d:=((((hasDerivAt_id (0:ℝ)).const_mul (-(Real.sqrt 2*κ))).exp).neg.div_const 4)
  change HasDerivAt (fun φ:ℝ↦ -Real.exp (-(Real.sqrt 2*κ)*φ)/4) _ 0
  simpa using d

#print axioms cm_vertex
#print axioms canonical_vertex
end AdS5CFT4.Moduli.Absorb

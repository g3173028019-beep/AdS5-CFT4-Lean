import AdS5CFT4.SUSY.PPWaveDynamicClifford
/-! Genuine free dynamical light-cone supercurrents of the
Metsaev–Tseytlin quadratic GS theory, Eqs(2.41),(2.42).
After stripping their common 2/√p⁺, conservation follows
from actual boson and two-chirality massive fermion EOM.
Use an arbitrary real module of fermionic coefficients,
including the odd subspace of a real Grassmann algebra;
the calculation does not commute products of odd fields.
c just rescales ∂σ (c=1 in their worldsheet convention). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PPWaveDynamical
open PestunLocal (I8 S16)
set_option backward.isDefEq.respectTransparency false
abbrev X8:=I8→ℝ
abbrev M8:=Matrix I8 I8 ℝ
def gBar(i:I8):M8:=fun a b=>g i (true,a) (false,b)
def slash(x:X8):M8:=∑i,x i • gBar i
lemma slash_add(x y:X8):slash (x+y)=slash x+slash y:=by
 simp only [slash,Pi.add_apply,add_smul,Finset.sum_add_distrib]
lemma slash_sub(x y:X8):slash (x-y)=slash x-slash y:=by
 simp only [slash,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
lemma slash_scale(a:ℝ)(x:X8):slash (a • x)=a • slash x:=by
 simp only [slash,Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]
section
variable {E:Type*}[AddCommGroup E][Module ℝ E]
local notation "Ferm" => (I8→E)
def act(A:M8)(v:Ferm):Ferm:=fun i=>∑j,A i j • v j
lemma act_addL(A B:M8)(v:Ferm):act (A+B) v=act A v+act B v:=by
 funext i;simp [act,Matrix.add_apply,add_smul,Finset.sum_add_distrib]
lemma act_subL(A B:M8)(v:Ferm):act (A-B) v=act A v-act B v:=by
 funext i;simp [act,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]
lemma act_addR(A:M8)(u v:Ferm):act A (u+v)=act A u+act A v:=by
 funext i;simp [act,smul_add,Finset.sum_add_distrib]
lemma act_subR(A:M8)(u v:Ferm):act A (u-v)=act A u-act A v:=by
 funext i;simp [act,smul_sub,Finset.sum_sub_distrib]
lemma act_scaleL(a:ℝ)(A:M8)(v:Ferm):act (a • A) v=a • act A v:=by
 funext i;simp [act,Matrix.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]
lemma act_scaleR(a:ℝ)(A:M8)(v:Ferm):act A (a • v)=a • act A v:=by
 funext i;simp only [act,Pi.smul_apply,smul_smul,Finset.smul_sum,mul_comm]
lemma act_negR(A:M8)(v:Ferm):act A (-v)= -act A v:=by
 funext i;simp [act,smul_neg,Finset.sum_neg_distrib]
lemma act_mul(A B:M8)(v:Ferm):act (A*B) v=act A (act B v):=by
 funext i
 simp only [act,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
 rw [Finset.sum_comm]
lemma act_one(v:Ferm):act (1:M8) v=v:=by
 funext i
 simp [act,Matrix.one_apply,ite_smul,Finset.sum_ite_eq]
lemma Pi_act_sq(v:Ferm):act PiCh (act PiCh v)=v:=by rw [←act_mul,PiCh_square,act_one]
def current1(c m:ℝ)(x p dx:X8)(u v:Ferm):Ferm:=
 act (slash (p-c • dx)) u-m • act (slash x) (act PiCh v)
def current2(c m:ℝ)(x p dx:X8)(u v:Ferm):Ferm:=
 act (slash (p+c • dx)) v+m • act (slash x) (act PiCh u)
def flux1(c m:ℝ)(x p dx:X8)(u v:Ferm):Ferm:=
 act (slash (p-c • dx)) u+m • act (slash x) (act PiCh v)
def flux2(c m:ℝ)(x p dx:X8)(u v:Ferm):Ferm:=
 act (slash (p+c • dx)) v-m • act (slash x) (act PiCh u)
def bosTime(c m:ℝ)(x ddx:X8):X8:=c^2 • ddx-m^2 • x
def spinTime1(c m:ℝ)(dxu:Ferm)(v:Ferm):Ferm:=
 -c • dxu+m • act PiCh v
def spinTime2(c m:ℝ)(u dxv:Ferm):Ferm:=
 c • dxv-m • act PiCh u
def dtime1(c m:ℝ)(x p dx dp ddx:X8)(u v du dv:Ferm):Ferm:=
 act (slash (bosTime c m x ddx-c • dp)) u+
 act (slash (p-c • dx)) (spinTime1 c m du v)-
 m • (act (slash p) (act PiCh v)+act (slash x) (act PiCh (spinTime2 c m u dv)))
def dtime2(c m:ℝ)(x p dx dp ddx:X8)(u v du dv:Ferm):Ferm:=
 act (slash (bosTime c m x ddx+c • dp)) v+
 act (slash (p+c • dx)) (spinTime2 c m u dv)+
 m • (act (slash p) (act PiCh u)+act (slash x) (act PiCh (spinTime1 c m du v)))
def dsigmaFlux1(c m:ℝ)(x p dx dp ddx:X8)(u v du dv:Ferm):Ferm:=
 act (slash (dp-c • ddx)) u+act (slash (p-c • dx)) du+
 m • (act (slash dx) (act PiCh v)+act (slash x) (act PiCh dv))
def dsigmaFlux2(c m:ℝ)(x p dx dp ddx:X8)(u v du dv:Ferm):Ferm:=
 act (slash (dp+c • ddx)) v+act (slash (p+c • dx)) dv-
 m • (act (slash dx) (act PiCh u)+act (slash x) (act PiCh du))
theorem continuity1(c m:ℝ)(x p dx dp ddx:X8)(u v du dv:Ferm):
 dtime1 c m x p dx dp ddx u v du dv= -c • dsigmaFlux1 c m x p dx dp ddx u v du dv:=by
 simp only [dtime1,dsigmaFlux1,bosTime,spinTime1,spinTime2,slash_sub,slash_scale,
   act_addL,act_subL,act_scaleL,act_addR,act_subR,act_scaleR,Pi_act_sq]
 module
theorem continuity2(c m:ℝ)(x p dx dp ddx:X8)(u v du dv:Ferm):
 dtime2 c m x p dx dp ddx u v du dv= c • dsigmaFlux2 c m x p dx dp ddx u v du dv:=by
 simp only [dtime2,dsigmaFlux2,bosTime,spinTime1,spinTime2,slash_add,slash_sub,slash_scale,
   act_addL,act_subL,act_scaleL,act_addR,act_subR,act_scaleR,Pi_act_sq]
 module
end
#print axioms Pi_act_sq
#print axioms continuity1
#print axioms continuity2
end AdS5CFT4.SUSY.PPWaveDynamical

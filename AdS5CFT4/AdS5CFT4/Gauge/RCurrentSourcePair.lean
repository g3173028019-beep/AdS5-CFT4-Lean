import AdS5CFT4.Gauge.RCurrentDistribution
import AdS5CFT4.Gauge.RCurrentContactTensor
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
/-! # Physical testing and smearing of the current contact
Use genuine smooth compactly supported sources in four-dimensional flat
space. The convolution of the reflected first source with the second is a
genuine test whose coordinate derivatives are computed under the integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDistribution
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.MaxwellSource Real MeasureTheory
open scoped ContDiff Convolution

structure Test where
  val:E4→ℝ
  smooth:ContDiff ℝ ∞ val
  compact:HasCompactSupport val

def Test.dp (g:Test) (i:Idx):Test:=
  ⟨D i g.val,(g.smooth.fderiv_right (by simp)).clm_apply contDiff_const,g.compact.fderiv_apply ℝ _⟩
def Test.add (f g:Test):Test:=⟨f.val+g.val,f.smooth.add g.smooth,f.compact.add g.compact⟩
def Test.sub (f g:Test):Test:=⟨f.val-g.val,f.smooth.sub g.smooth,f.compact.sub g.compact⟩
def Test.scale (f:Test) (t:ℝ):Test:=
  ⟨(fun x=>t*f.val x),contDiff_const.mul f.smooth,f.compact.mul_left (f:=fun _=>t)⟩
def Test.lap (f:Test):Test:=
  ((((f.dp 0).dp 0).add ((f.dp 1).dp 1)).add ((f.dp 2).dp 2)).add ((f.dp 3).dp 3)
def Test.trans (f:Test) (i j:Idx):Test:=((f.lap).scale (eta i j)).sub ((f.dp i).dp j)
theorem trans_val (f:Test) (i j:Idx):(f.trans i j).val=transverse i j f.val:=by
  funext x;simp [transverse,Test.trans,Test.lap,Test.add,Test.dp,Test.sub,Test.scale,Fin.sum_univ_four]

/-- Distributional current at cutoff radius a. Two coordinate derivatives
act on the test with positive sign. -/
def JJ (C a:ℝ) (i j:Idx) (f:Test):=C/12*extension a (f.trans i j).val
theorem JJ_shift (C:ℝ) {a b:ℝ} (ha:0<a) (h:a≤b) (i j:Idx) (f:Test):
    JJ C a i j f-JJ C b i j f=π^2*C/6*log (b/a)*transverse i j f.val 0:=by
  rw [JJ,JJ,←mul_sub,contact_shift ha h (f.trans i j).compact ((f.trans i j).smooth.of_le (by simp)),trans_val];ring

def reflect (f:Test):Test:=
  ⟨(fun x=>f.val (-x)),f.smooth.comp contDiff_neg,f.compact.comp_homeomorph (Homeomorph.neg E4)⟩
abbrev times:ℝ→L[ℝ]ℝ→L[ℝ]ℝ:=ContinuousLinearMap.mul ℝ ℝ
def corr (f g:Test):Test where
  val:=convolution (reflect f).val g.val times volume
  smooth:=g.compact.contDiff_convolution_right times (reflect f).smooth.continuous.locallyIntegrable g.smooth
  compact:=(reflect f).compact.convolution times g.compact
def pair (f g:Test):ℝ:=∫x:E4,f.val x*g.val x

theorem corrD (f g:Test) (i:Idx):D i (corr f g).val=(corr f (g.dp i)).val:=by
  funext x
  have loc:LocallyIntegrable (reflect f).val volume:=(reflect f).smooth.continuous.locallyIntegrable
  have fd:=g.compact.hasFDerivAt_convolution_right times loc
    (g.smooth.of_le (by simp)) x
  unfold D;change fderiv ℝ (convolution _ _ _ _) x (axis i)=_
  rw [fd.fderiv]
  unfold convolution
  have L:=(g.compact.fderiv ℝ).convolutionExists_right (times.precompR E4)
    loc (g.smooth.continuous_fderiv (by simp)) x
  rw [ContinuousLinearMap.integral_apply L];rfl

theorem corr_zero (f g:Test):(corr f g).val 0=pair f g:=by
  change (∫x:E4,f.val (-x)*g.val (0-x))=∫x:E4,f.val x*g.val x
  simp only [zero_sub];exact integral_neg_eq_self (fun x=>f.val x*g.val x) volume

theorem pair_L1 (f g:Test):Integrable (fun x=>f.val x*g.val x):=
  (f.smooth.continuous.mul g.smooth.continuous).integrable_of_hasCompactSupport f.compact.mul_right

theorem parts (f g:Test) (i:Idx):pair f (g.dp i)= -pair (f.dp i) g:=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (pair_L1 (f.dp i) g) (pair_L1 f (g.dp i))
    (pair_L1 f g) (fun x _=>f.smooth.differentiable (by simp) x) (fun x _=>g.smooth.differentiable (by simp) x)
#print axioms JJ_shift
#print axioms corrD
#print axioms parts
end AdS5CFT4.Gauge.RDistribution

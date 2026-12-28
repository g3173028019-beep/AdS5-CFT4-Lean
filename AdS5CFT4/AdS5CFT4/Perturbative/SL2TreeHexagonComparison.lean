import AdS5CFT4.Perturbative.SL2FiniteGPhysicalGaudin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Independent weak tree-level check of the noncompact sign and
source norm (BKV arXiv:1505.06745 Eq.31–33, Table 46). We do NOT
derive this L=2 state by the small-momentum long-chain chart.
At tree level h=d/(d−i), residue measure=1 are the source leading
coefficients (physical bootstrap input). The actual rapidity phase
counts, exact cyclic state, determinant and partition are measured. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2TreeHexagon
open Real Complex MagnonRep BetheFiniteG
open scoped Topology

def pTree(u:ℝ):ℝ:=2*arctan (1/(2*u))
def deltaTree(z:ℝ×ℝ):ℝ:=2*arctan (1/(z.1-z.2))
def counts(L:ℕ)(z:ℝ×ℝ):ℝ×ℝ:=((L:ℝ)*pTree z.1+deltaTree z,(L:ℝ)*pTree z.2-deltaTree z)
def hTree(u v:ℝ):ℂ:=((u-v:ℝ):ℂ)/(((u-v:ℝ):ℂ)-I)
def markerTree(u:ℝ):ℂ:=((u:ℂ)+I/2)/((u:ℂ)-I/2)
def scatterTree(u v:ℝ):ℂ:=hTree u v/hTree v u
def partitionTree(u:ℝ)(l:ℕ):ℂ:=2*hTree u (-u)-markerTree (-u)^l-scatterTree u (-u)*markerTree u^l

theorem phase_marker(u:ℝ)(U:u≠0):phase (pTree u)=markerTree u:=by
  have N:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr U
  have D:(u:ℂ)-I/2≠0:=by intro E;have H:=congrArg Complex.im E;simp at H
  have E:1-I*((1/(2*u):ℝ):ℂ)≠0:=by intro E;have H:=congrArg Complex.re E;simp at H
  unfold pTree markerTree
  rw [physical_rational_phase]
  push_cast
  field_simp [N,D,E] <;>ring

theorem inverse_angle_deriv (x:ℝ)(N:x≠0):
    HasDerivAt (fun t:ℝ=>2*arctan (1/t)) (-2/(1+x^2)) x:=by
  have A:HasDerivAt (fun t:ℝ=>1/t) (-((x^2)⁻¹)) x:=by
    simpa only [one_div] using hasDerivAt_inv N
  have B:HasDerivAt (fun t:ℝ=>2*arctan (1/t)) (2*((1+(1/x)^2)⁻¹*(-((x^2)⁻¹)))) x:=
    by simpa only [Function.comp_def,one_div] using ((Real.hasDerivAt_arctan (1/x)).comp x A).const_mul 2
  have E:2*((1+(1/x)^2)⁻¹*(-((x^2)⁻¹)))= -2/(1+x^2):=by
    field_simp [N] <;>ring
  rw [E] at B
  exact B

theorem pTree_deriv(u:ℝ)(U:u≠0):HasDerivAt pTree (-4/(1+4*u^2)) u:=by
  have A:HasDerivAt (fun t:ℝ=>2*t) 2 u:=by simpa only [mul_one,id_eq] using (hasDerivAt_id u).const_mul 2
  have B:HasDerivAt pTree ((-2/(1+(2*u)^2))*2) u:=
    (inverse_angle_deriv (2*u) (mul_ne_zero (by norm_num) U)).comp u A
  have E:(-2/(1+(2*u)^2))*2= -4/(1+4*u^2):=by rw [show (2*u)^2=4*u^2 by ring];ring
  rw [E] at B
  exact B

theorem deltaTree_deriv (z:ℝ×ℝ)(N:z.1-z.2≠0):
    HasFDerivAt deltaTree
      ((-2/(1+(z.1-z.2)^2)) • (ContinuousLinearMap.fst ℝ ℝ ℝ-ContinuousLinearMap.snd ℝ ℝ ℝ)) z:=by
  let D:=ContinuousLinearMap.fst ℝ ℝ ℝ-ContinuousLinearMap.snd ℝ ℝ ℝ
  have A:HasFDerivAt (fun z:ℝ×ℝ=>z.1-z.2) D z:=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=z)).sub ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=z))
  have C:=inverse_angle_deriv _ N
  have F:=C.hasFDerivAt.comp z A
  have E:(ContinuousLinearMap.toSpanSingleton ℝ (-2/(1+(z.1-z.2)^2))) ∘SL D=
      (-2/(1+(z.1-z.2)^2)) • D:=by
    apply ContinuousLinearMap.ext; intro t
    simp [mul_comm]
  rw [E] at F
  exact F

theorem tree_gaudin (L:ℕ)(u:ℝ)(U:u≠0):
    (jacobianMatrix (fderiv ℝ (counts L) (u,-u))).det=
      (4/(1+4*u^2))^2*(L:ℝ)*((L:ℝ)+1):=by
  let z:ℝ×ℝ:=(u,-u)
  let a:ℝ:= -4/(1+4*u^2)
  let b:ℝ:= -2/(1+(u- -u)^2)
  have A:HasFDerivAt (fun x:ℝ×ℝ=>pTree x.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) z:=by
    have F:=(pTree_deriv u U).hasFDerivAt.comp z ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=z))
    have E:ContinuousLinearMap.toSpanSingleton ℝ a ∘SL ContinuousLinearMap.fst ℝ ℝ ℝ =
      a • ContinuousLinearMap.fst ℝ ℝ ℝ:=by
      apply ContinuousLinearMap.ext; intro t; simp [mul_comm]
    change HasFDerivAt _ (ContinuousLinearMap.toSpanSingleton ℝ a ∘SL ContinuousLinearMap.fst ℝ ℝ ℝ) z at F
    rw [E] at F
    exact F
  have B:HasFDerivAt (fun x:ℝ×ℝ=>pTree x.2) (a • ContinuousLinearMap.snd ℝ ℝ ℝ) z:=by
    have F:=(pTree_deriv (-u) (neg_ne_zero.mpr U)).hasFDerivAt.comp z ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=z))
    rw [neg_sq] at F
    have E:ContinuousLinearMap.toSpanSingleton ℝ a ∘SL ContinuousLinearMap.snd ℝ ℝ ℝ=
      a • ContinuousLinearMap.snd ℝ ℝ ℝ:=by
      apply ContinuousLinearMap.ext; intro t; simp [mul_comm]
    change HasFDerivAt _ (ContinuousLinearMap.toSpanSingleton ℝ a ∘SL ContinuousLinearMap.snd ℝ ℝ ℝ) z at F
    rw [E] at F
    exact F
  have C:HasFDerivAt deltaTree (b • (ContinuousLinearMap.fst ℝ ℝ ℝ-ContinuousLinearMap.snd ℝ ℝ ℝ)) z:=
    deltaTree_deriv z (by change u- -u≠0; intro H;apply U;linarith)
  have D:HasFDerivAt (counts L) _ z:=((A.const_mul (L:ℝ)).add C).prodMk ((B.const_mul (L:ℝ)).sub C)
  change (jacobianMatrix (fderiv ℝ (counts L) z)).det=_
  rw [D.fderiv]
  have E:b=a/2:=by
    unfold b a
    rw [show (u- -u)^2=4*u^2 by ring]
    ring
  simp [jacobianMatrix,Matrix.det_fin_two,E]
  have F:4/(1+4*u^2)= -a:=by unfold a;ring
  rw [F]
  ring

def u0:ℝ:=Real.sqrt 3/6

theorem u0sq:u0^2=1/12:=by unfold u0;rw [div_pow,Real.sq_sqrt (by norm_num)];norm_num
theorem u0pos:0<u0:=by unfold u0;positivity

theorem konishi_tree_det:(jacobianMatrix (fderiv ℝ (counts 2) (u0,-u0))).det=54:=by
  rw [tree_gaudin _ _ u0pos.ne',u0sq]
  norm_num

#print axioms tree_gaudin
#print axioms konishi_tree_det
end AdS5CFT4.Perturbative.SL2TreeHexagon

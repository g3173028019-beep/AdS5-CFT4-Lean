import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

/-! Exact infinitesimal Penrose–Brown–Henneaux (PBH) vector
from genuine Fefferman–Graham gauge preservation. The metric
is locally G=L²/z²(dz²+g_ij(z,x)dx^idx^j). No Einstein equation
is assumed. Local surface coordinates are four real coordinates;
σ arbitrary with actual directional derivatives. Tangential ξ is
the actual radial integral of z g^{-1} ∂σ, not an assigned series. -/
noncomputable section
namespace AdS5CFT4.Protected.PBH
open Real Matrix Finset Set Filter
open scoped BigOperators Topology
abbrev B:=Fin 4
abbrev X:=B→ℝ
abbrev M:=Matrix B B ℝ
abbrev I:=Unit⊕B
abbrev radial:I:=.inl ()
abbrev tang(i:B):I:=.inr i

def shift(x:X)(i:B)(t:ℝ):X:=fun j=>x j+if j=i then t else 0
def Dx(f:X→ℝ)(x:X)(i:B):ℝ:=deriv (fun t=>f (shift x i t)) 0
structure LocalFG where
  g:ℝ→X→M
  inv:ℝ→X→M
  symmetric:∀z x i j,g z x i j=g z x j i
  inverse:∀z x,g z x*inv z x=1
  inverse_symmetric:∀z x i j,inv z x i j=inv z x j i
  inverse_radial_cont:∀x i j,Continuous (fun z=>inv z x i j)
  radial_diff:∀z x i j,DifferentiableAt ℝ (fun t=>g t x i j) z
  spatial_diff:∀z x i j k,DifferentiableAt ℝ (fun t=>g z (shift x k t) i j) 0
  sigma:X→ℝ
  sigma_diff:∀x i,DifferentiableAt ℝ (fun t=>sigma (shift x i t)) 0

def grad(D:LocalFG)(z:ℝ)(x:X)(i:B):ℝ:=∑j:B,D.inv z x i j*Dx D.sigma x j
def XiR(D:LocalFG)(z:ℝ)(x:X):ℝ:= -z*D.sigma x
def XiT(D:LocalFG)(z:ℝ)(x:X)(i:B):ℝ:=∫r in (0:ℝ)..z,r*grad D r x i
def xi(D:LocalFG)(z:ℝ)(x:X)(i:I):ℝ:=match i with
  | .inl _=>XiR D z x
  | .inr j=>XiT D z x j
lemma grad_cont(D:LocalFG)(x:X)(i:B):Continuous (fun z=>grad D z x i):=by
  unfold grad
  exact continuous_finsetSum _ (fun j _=>(D.inverse_radial_cont x i j).mul continuous_const)
lemma XiT_radial_jet(D:LocalFG)(z:ℝ)(x:X)(i:B):
    HasDerivAt (fun r=>XiT D r x i) (z*grad D z x i) z:=by
  have C:Continuous (fun r:ℝ=>r*grad D r x i):=continuous_id.mul (grad_cont D x i)
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 z)
    C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
lemma XiR_radial_jet(D:LocalFG)(z:ℝ)(x:X):HasDerivAt (fun r=>XiR D r x) (-D.sigma x) z:=by
  unfold XiR
  convert ((hasDerivAt_id z).mul_const (D.sigma x)).neg using 1
  · funext t;simp [Pi.neg_apply] <;> ring
  · ring
lemma XiR_spatial_jet(D:LocalFG)(z:ℝ)(x:X)(i:B):
    HasDerivAt (fun t=>XiR D z (shift x i t)) (-z*Dx D.sigma x i) 0:=by
  unfold XiR Dx
  exact (D.sigma_diff x i).hasDerivAt.const_mul (-z)
lemma XiT_zero(D:LocalFG)(x:X)(i:B):XiT D 0 x i=0:=by simp [XiT]
lemma grad_lower(D:LocalFG)(z:ℝ)(x:X)(i:B):
    (∑j:B,D.g z x i j*grad D z x j)=Dx D.sigma x i:=by
  unfold grad
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _=(∑k:B,(∑j:B,D.g z x i j*D.inv z x j k)*Dx D.sigma x k):=by
      apply sum_congr rfl;intro k _;rw [Finset.sum_mul];apply sum_congr rfl;intro j _;ring
    _=∑k:B,(D.g z x*D.inv z x) i k*Dx D.sigma x k:=rfl
    _=_:=by rw [D.inverse];simp [Matrix.one_apply]

def warp(L z:ℝ):ℝ:=(L/z)^2
def bulkMetric(D:LocalFG)(L z:ℝ)(x:X)(i j:I):ℝ:=match i,j with
  | .inl _,.inl _=>warp L z
  | .inr m,.inr n=>warp L z*D.g z x m n
  | _,_=>0
def coordPartial(f:ℝ→X→ℝ)(z:ℝ)(x:X)(i:I):ℝ:=match i with
  | .inl _=>deriv (fun r=>f r x) z
  | .inr k=>Dx (f z) x k
def Lie(D:LocalFG)(L z:ℝ)(x:X)(i j:I):ℝ:=∑k:I,(
    xi D z x k*coordPartial (fun r y=>bulkMetric D L r y i j) z x k+
    bulkMetric D L z x k j*coordPartial (fun r y=>xi D r y k) z x i+
    bulkMetric D L z x i k*coordPartial (fun r y=>xi D r y k) z x j)
lemma warp_jet(L z:ℝ)(hz:0<z):HasDerivAt (warp L) (-2*L^2/z^3) z:=by
  have H:HasDerivAt (fun r:ℝ=>L/r) (-L/z^2) z:=by
    convert (hasDerivAt_const z L).fun_div (hasDerivAt_id z) hz.ne' using 1 <;>simp
  convert H.pow 2 using 1
  · rfl
  · norm_num;field_simp [hz.ne'] <;> ring

theorem actual_FG_zz(D:LocalFG)(L z:ℝ)(hz:0<z)(x:X):Lie D L z x radial radial=0:=by
  unfold Lie
  simp [Fintype.sum_sum_type,bulkMetric,xi,coordPartial,radial,tang,Dx,(warp_jet L z hz).deriv,(XiR_radial_jet D z x).deriv]
  unfold XiR warp;field_simp [hz.ne'];ring

theorem actual_FG_zi(D:LocalFG)(L z:ℝ)(hz:0<z)(x:X)(i:B):Lie D L z x radial (tang i)=0:=by
  unfold Lie
  simp [Fintype.sum_sum_type,bulkMetric,xi,coordPartial,radial,tang,Dx,(XiR_spatial_jet D z x i).deriv,(XiT_radial_jet D z x _).deriv]
  have H:(∑j:B,warp L z*D.g z x j i*(z*grad D z x j))=warp L z*z*Dx D.sigma x i:=by
    rw [←grad_lower D z x i,Finset.mul_sum]
    apply sum_congr rfl;intro j _;rw [D.symmetric z x j i];ring
  rw [H];unfold Dx;ring
#print axioms XiT_radial_jet
#print axioms actual_FG_zz
#print axioms actual_FG_zi
end AdS5CFT4.Protected.PBH

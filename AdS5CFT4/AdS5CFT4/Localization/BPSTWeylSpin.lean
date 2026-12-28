import AdS5CFT4.Localization.BPSTConnection
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # The instanton supercurrent shape is an actual spin/color contraction
Euclidean Weyl matrices (iσ₁,iσ₂,iσ₃,1) give self-dual σ_{μν}.
Supply the broken-supersymmetry variation λᵃ=(Fᵃσ/2)ζ; calculate
tr[(Fσ)λ] instead of assuming the radial profile of the operator. -/
open Matrix Complex
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.BPSTWeylSpin
open BPSTConnection
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def sig : Fin 4→M := ![!![0,I;I,0],!![0,1;-1,0],!![I,0;0,-I],1]
def bar (i:Fin 4) : M := if i=3 then 1 else -(sig i)
theorem bar_adj (i:Fin 4) : bar i=(sig i)ᴴ := by
  ext j k;fin_cases i <;>fin_cases j <;>fin_cases k <;>norm_num [bar,sig,Matrix.conjTranspose_apply,Matrix.one_apply]
def gen (i j:Fin 4) : M := (1/4:ℂ) • (sig i*bar j-sig j*bar i)
def etaSpin (a:Fin 3) := ∑i:Fin 4,∑j:Fin 4,((eta a i j:ℝ):ℂ) • gen i j
theorem represented (a:Fin 3) : etaSpin a=(2:ℂ) • sig a.castSucc := by
  ext k l;fin_cases a <;>fin_cases k <;>fin_cases l <;>
    norm_num [etaSpin,BPSTConnection.eta,AdS4CFT3.OneLoop.Frame.eps,Fin.ofNat,gen,sig,bar,Fin.sum_univ_four,Fin.sum_univ_two,
      Matrix.mul_apply,Matrix.smul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Complex.I_mul_I,Fin.succ,Matrix.vecMul,dotProduct] <;>ring_nf <;>norm_num [Complex.I_sq]
theorem quaternion_sq (a:Fin 3) : sig a.castSucc*sig a.castSucc= -1 := by
  ext k l;fin_cases a <;>fin_cases k <;>fin_cases l <;>norm_num [sig,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
def slash (q:X) : M := ∑i:Fin 4,(q i:ℂ) • sig i
theorem det (q:X) : (slash q).det = (n2 q:ℂ) := by
  simp [slash,n2,Fin.sum_univ_four,sig,Matrix.det_fin_two,Matrix.one_apply,Matrix.smul_apply]
  push_cast;ring_nf;norm_num [Complex.I_sq];ring
def form (r:ℝ) (q:X) (a:Fin 3) : M := ∑i:Fin 4,∑j:Fin 4,(F r q a i j:ℂ) • gen i j
theorem form_eq {r:ℝ} (h:0<r) (q:X) (a:Fin 3) :
    form r q a=((-4*r^2/(D r q)^2:ℝ):ℂ) • (2:ℂ) • sig a.castSucc := by
  rw [←represented];unfold form etaSpin
  simp only [curvature h,Complex.ofReal_mul,mul_smul,Finset.smul_sum]
def current (r:ℝ) (q:X) : M := (-(1/4):ℂ) • ∑a:Fin 3,form r q a*form r q a
theorem true_current {r:ℝ} (h:0<r) (q:X) :
    current r q=((48*r^4/(D r q)^4:ℝ):ℂ) • (1:M) := by
  unfold current;simp only [form_eq h,Matrix.smul_mul,Matrix.mul_smul,quaternion_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  ext i j;by_cases e:i=j <;>simp [e,Matrix.smul_apply,Matrix.one_apply,Matrix.ofNat_apply] <;>push_cast <;>ring
#print axioms represented
#print axioms true_current
end AdS5CFT4.Localization.BPSTWeylSpin


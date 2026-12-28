import AdS5CFT4.Gauge.IIBLinearConnection
import Mathlib.LinearAlgebra.Matrix.Block
/-! Actual block metric depending on one spacelike normal
coordinate, with arbitrary 9d symmetric slice metric (kept
generic in dimension). This selected local kinetic geometry
comes from the true component derivatives, not a round
O'Neill submersion assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open AdS5CFT4.Gauge.IIBLinear
open scoped BigOperators Matrix
variable {κ:Type*}[Fintype κ][DecidableEq κ]
abbrev NIdx(κ:Type*):=Fin 1⊕κ
abbrev NMat(κ:Type*):=Matrix (NIdx κ) (NIdx κ) ℝ
abbrev SMat(κ:Type*):=Matrix κ κ ℝ
def nr:NIdx κ:=.inl 0
def normalCell(a:ℝ):Matrix (Fin 1) (Fin 1) ℝ:=Matrix.of (fun _ _=>a)
def normalBlock(a:ℝ)(H:SMat κ):NMat κ:=Matrix.fromBlocks (normalCell a) 0 0 H
def normalProfile(a ad:ℝ)(H Hd:SMat κ)(x:Coord (NIdx κ)):NMat κ:=
    normalBlock (a+x nr*ad) (H+x nr•Hd)
def normalFirst(ad:ℝ)(Hd:SMat κ)(i:NIdx κ):NMat κ:=
    match i with
    | .inl _=>normalBlock ad Hd
    | .inr _=>0

theorem actual_normal_metric_value(a ad:ℝ)(H Hd:SMat κ):
    normalProfile a ad H Hd 0=normalBlock a H:=by simp [normalProfile]

theorem actual_normal_metric_first(a ad:ℝ)(H Hd:SMat κ):
    metricPart (normalProfile a ad H Hd) 0=normalFirst ad Hd:=by
  funext k
  ext i j
  cases k with
  | inl k =>
    have hk:k=(0:Fin 1):=Subsingleton.elim _ _
    subst k
    cases i <;> cases j <;>
      simp [metricPart,normalProfile,normalBlock,normalCell,Matrix.fromBlocks,normalFirst,shift,nr,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul,deriv_const_add,deriv_mul_const]
  | inr k =>
    cases i <;> cases j <;>
      simp [metricPart,normalProfile,normalBlock,normalCell,Matrix.fromBlocks,normalFirst,shift,nr,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul]

theorem actual_normal_block_inverse {a:ℝ}(ha:a≠0)(H:SMat κ)(hH:H.det≠0):
    (normalBlock a H)⁻¹=normalBlock a⁻¹ H⁻¹:=by
  apply Matrix.inv_eq_right_inv
  have E:normalCell a*normalCell a⁻¹=1:=by
    ext i j
    have hi:i=(0:Fin 1):=Subsingleton.elim _ _
    have hj:j=(0:Fin 1):=Subsingleton.elim _ _
    subst i;subst j
    simp [normalCell,Matrix.mul_apply,mul_inv_cancel₀ ha,Matrix.one_apply]
  unfold normalBlock
  rw [Matrix.fromBlocks_multiply,E,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH)]
  simp [Matrix.fromBlocks_one]

def normalConnection(a ad:ℝ)(H Hd:SMat κ):NIdx κ→NIdx κ→NIdx κ→ℝ:=
  actualGamma (normalProfile a ad H Hd) 0

theorem actual_normal_connection(a ad:ℝ)(H Hd:SMat κ)(k i j:NIdx κ):
    normalConnection a ad H Hd k i j=gamma (normalBlock a H) (normalFirst ad Hd) k i j:=by
  unfold normalConnection actualGamma
  rw [actual_normal_metric_value,actual_normal_metric_first]

theorem actual_normal_christoffel {a:ℝ}(ha:a≠0)(ad:ℝ)(H Hd:SMat κ)(hH:H.det≠0)
    (hd:Hdᵀ=Hd)(k i j:NIdx κ):
    normalConnection a ad H Hd k i j=
      match k,i,j with
      | .inl _,.inl _,.inl _=>ad/(2*a)
      | .inl _,.inr μ,.inr ν=> -Hd μ ν/(2*a)
      | .inr μ,.inl _,.inr ν=>(H⁻¹*Hd) μ ν/2
      | .inr μ,.inr ν,.inl _=>(H⁻¹*Hd) μ ν/2
      | _,_,_=>0:=by
  rw [actual_normal_connection]
  unfold gamma low
  rw [actual_normal_block_inverse ha H hH]
  cases k <;> cases i <;> cases j <;>
    simp [normalBlock,normalCell,Matrix.fromBlocks,normalFirst,Fintype.sum_sum_type,Matrix.mul_apply,Finset.sum_div,Finset.mul_sum] <;>
    ring

def normalExtrinsic(a ad:ℝ)(H Hd:SMat κ):SMat κ:=
    fun i j=> -sqrt a*normalConnection a ad H Hd nr (.inr i) (.inr j)

theorem actual_normal_extrinsic {a:ℝ}(ha:0<a)(ad:ℝ)(H Hd:SMat κ)(hH:H.det≠0)(hd:Hdᵀ=Hd)
    (i j:κ):normalExtrinsic a ad H Hd i j=Hd i j/(2*sqrt a):=by
  unfold normalExtrinsic
  rw [actual_normal_christoffel ha.ne' ad H Hd hH hd]
  change -sqrt a*(-Hd i j/(2*a))=Hd i j/(2*sqrt a)
  field_simp [ha.ne',sqrt_ne_zero'.mpr ha]
  rw [sq_sqrt ha.le]
  ring
#print axioms actual_normal_metric_first
#print axioms actual_normal_christoffel
#print axioms actual_normal_extrinsic
end AdS5CFT4.Gauge.KKNonAbelian

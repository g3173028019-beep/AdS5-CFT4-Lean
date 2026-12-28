import AdS5CFT4.Moduli.D3ShellStringGeometry

/-! The true time-symmetric eight-dimensional RT area in the original
ten-dimensional Einstein-frame D3 metric (constant dilaton). A
translation-invariant strip in x1, extending along x2,x3, wraps the
entire S5. The regular radial graph parameter is r and x1=x(r).
Per coordinate transverse area and unit S5 volume. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Strip
open Real Matrix
open scoped BigOperators
open AdS5CFT4.Moduli.Absorb

def jet (v:ℝ):Matrix (Fin 10) (Fin 8) ℝ :=
  fun i j ↦ if i.val=j.val+2 then 1 else if i.val=1 ∧ j.val=2 then v else 0
def gram (H r v:ℝ):Matrix (Fin 8) (Fin 8) ℝ :=
  (jet v).transpose * radialMetric H r * jet v
def gramDiag (H r v:ℝ)(j:Fin 8):ℝ:=
  if j.val<2 then (sqrt H)⁻¹ else
  if j.val=2 then sqrt H+(sqrt H)⁻¹*v^2 else sqrt H*r^2

set_option maxHeartbeats 500000 in
theorem actual_gram (H r v:ℝ):
    gram H r v=diagonal (gramDiag H r v):=by
  ext i j
  simp only [gram,radialMetric,Matrix.mul_diagonal,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ,jet,diagEntry,gramDiag] <;> ring

def area (H r v:ℝ):ℝ:=r^5*sqrt H*sqrt (H+v^2)

theorem area_det {H r:ℝ}(Hp:0<H)(rp:0<r)(v:ℝ):
    (gram H r v).det=(area H r v)^2:=by
  rw [actual_gram,det_diagonal]
  simp [Fin.prod_univ_succ,gramDiag]
  have E:(area H r v)^2=r^10*H*(H+v^2):=by
    unfold area
    simp only [mul_pow,sq_sqrt Hp.le,sq_sqrt (by positivity : 0≤H+v^2)]
    ring
  rw [E]
  calc
    _ = r^10 * (sqrt H)^2 * ((sqrt H)^2+v^2) := by
      field_simp [(sqrt_pos.2 Hp).ne'] <;>ring
    _ = _ := by rw [sq_sqrt Hp.le]

theorem actual_area {H r:ℝ}(Hp:0<H)(rp:0<r)(v:ℝ):
    sqrt (gram H r v).det=area H r v:=by
  rw [area_det Hp rp,sqrt_sq (by unfold area;positivity)]

def weight (Q R r:ℝ):ℝ:=r^5*sqrt (radialWarp Q R r)
def density (Q R r v:ℝ):ℝ:=area (radialWarp Q R r) r v

theorem original_density {Q R r:ℝ}(qp:0<Q)(rp:0<r)(v:ℝ):
    sqrt (gram (radialWarp Q R r) r v).det=density Q R r v:=
  actual_area (String.warp_pos_r qp rp) rp v

theorem weight_formula {Q R r:ℝ}(qp:0<Q)(rp:0<r):
    weight Q R r=r^5*sqrt Q/(max R r)^2:=by
  unfold weight radialWarp
  rw [sqrt_div qp.le,show max R r ^4=(max R r^2)^2 by ring,
    sqrt_sq (sq_nonneg _),mul_div_assoc]

theorem weight_pos {Q R r:ℝ}(qp:0<Q)(rp:0<r):0<weight Q R r:=
  mul_pos (pow_pos rp _) (sqrt_pos.2 (String.warp_pos_r qp rp))

def moment (Q R r v:ℝ):ℝ:=weight Q R r*v/sqrt (radialWarp Q R r+v^2)

theorem velocity_jet {Q R r:ℝ}(qp:0<Q)(rp:0<r)(v:ℝ):
    HasDerivAt (density Q R r) (moment Q R r v) v:=by
  have A:0<radialWarp Q R r+v^2:=by linarith [String.warp_pos_r (R:=R) qp rp,sq_nonneg v]
  have J:HasDerivAt (fun x:ℝ=>radialWarp Q R r+x^2) (2*v) v:=by
    simpa using (((hasDerivAt_id v).pow 2).const_add (radialWarp Q R r))
  have h:HasDerivAt (fun x:ℝ=>sqrt (radialWarp Q R r+x^2)) (2*v/(2*sqrt (radialWarp Q R r+v^2))) v:=by
    convert J.sqrt A.ne' using 1 <;>ring
  apply ((h.const_mul (weight Q R r))).congr_deriv
  unfold moment
  field_simp [(sqrt_pos.2 A).ne'] <;>ring

#print axioms actual_gram
#print axioms actual_area
#print axioms velocity_jet
end AdS5CFT4.Moduli.UniformShell.Strip

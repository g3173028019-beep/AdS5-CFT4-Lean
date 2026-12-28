import AdS5CFT4.Moduli.D3BIonFluxDictionary
import Mathlib.LinearAlgebra.Matrix.Reindex
/-! A transverse scalar Y orthogonal to the static scalar spike
on the actual flat string-frame dyonic D3 BIon. The BPS background
is p²=b²+d², electric entry e=d, as follows from the already
checked charge Legendre/calibration. Its rank-one induced metric
perturbation is the genuine DBI one, with arbitrary four-component
gradient. The WZ theta term is unchanged by this scalar perturbation.
-/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.Transverse
open Matrix Real Filter
open scoped Matrix BigOperators Topology
abbrev Ix:=Fin 2⊕Fin 2
abbrev Tang:=Ix→ℝ
abbrev Mat:=Matrix Ix Ix ℝ

def bpsBase(p b d:ℝ):Mat:=radialMatrix 1 p b d
def magFactor(b:ℝ):ℝ:=1+b^2
def inverseNumerator(p b d:ℝ):Mat:=fromBlocks !![-(1+p^2),d;-d,1] 0 0 !![1,-b;b,1]
def bpsInv(p b d:ℝ):Mat:=(magFactor b)⁻¹ • inverseNumerator p b d

theorem magFactor_pos(b:ℝ):0<magFactor b:=by unfold magFactor;positivity

theorem actual_bps_det {p b d:ℝ}(bps:p^2=b^2+d^2):-(bpsBase p b d).det=(magFactor b)^2:=by
  rw [bpsBase,actual_radial_det (by norm_num:0<(1:ℝ))]
  norm_num [electricRad,spatial,magnetic,magFactor]
  rw [bps];ring

theorem actual_bps_inverse {p b d:ℝ}(bps:p^2=b^2+d^2):(bpsBase p b d)⁻¹=bpsInv p b d:=by
  apply Matrix.inv_eq_right_inv
  apply Matrix.ext;intro i j
  cases i <;>cases j <;>rename_i i j <;>fin_cases i <;>fin_cases j <;>
    norm_num [bpsBase,bpsInv,inverseNumerator,radialMatrix,magFactor,Matrix.fromBlocks,Matrix.mul_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Fintype.sum_sum_type,Fin.sum_univ_two] <;>
    field_simp [(magFactor_pos b).ne',show 1+b^2≠0 by positivity] <;>
    try ring
  all_goals rw [bps] <;>ring

/-- This numerator uses the actual symmetric part of the inverse
original induced metric-plus-field matrix. -/
def quad(p:ℝ)(w:Tang):ℝ:=-(1+p^2)*(w (.inl 0))^2+(w (.inl 1))^2+(w (.inr 0))^2+(w (.inr 1))^2

theorem actual_inverse_form(p b d:ℝ)(w:Tang):
    (∑i:Ix,∑j:Ix,w i*bpsInv p b d i j*w j)=quad p w/magFactor b:=by
  norm_num [bpsInv,inverseNumerator,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.fromBlocks,
    Matrix.smul_apply,smul_eq_mul,quad,magFactor]
  ring

def transverseMatrix(p b d ε:ℝ)(w:Tang):Mat:=bpsBase p b d+ε^2 • Matrix.vecMulVec w w

def flatFrame:Ix≃Fin 4:=finSumFinEquiv
theorem flat0:flatFrame.symm 0=.inl 0:=by decide
theorem flat1:flatFrame.symm 1=.inl 1:=by decide
theorem flat2:flatFrame.symm 2=.inr 0:=by decide
theorem flat3:flatFrame.symm 3=.inr 1:=by decide

def flatMatrix(p b d ε:ℝ)(u:Fin 4→ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  !![-1,d,0,0;-d,1+p^2,0,0;0,0,1,b;0,0,-b,1]+ε^2 • Matrix.vecMulVec u u

theorem actual_flat_entries(p b d ε:ℝ)(w:Tang):
    reindex flatFrame flatFrame (transverseMatrix p b d ε w)=flatMatrix p b d ε (w∘flatFrame.symm):=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [Matrix.reindex_apply,Matrix.submatrix_apply,transverseMatrix,bpsBase,radialMatrix,flatMatrix,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.fromBlocks,Function.comp_def,
      flat0,flat1,flat2,flat3]

set_option maxHeartbeats 500000 in
theorem flat_rank_one {p b d:ℝ}(bps:p^2=b^2+d^2)(ε:ℝ)(u:Fin 4→ℝ):
    -(flatMatrix p b d ε u).det=(1+b^2)^2+ε^2*(1+b^2)*(-(1+p^2)*(u 0)^2+(u 1)^2+(u 2)^2+(u 3)^2):=by
  rw [flatMatrix,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  rw [bps]
  ring

theorem exact_rank_one {p b d:ℝ}(bps:p^2=b^2+d^2)(ε:ℝ)(w:Tang):
    -(transverseMatrix p b d ε w).det=(magFactor b)^2*(1+ε^2*quad p w/magFactor b):=by
  rw [←Matrix.det_reindex_self flatFrame (transverseMatrix p b d ε w),actual_flat_entries,flat_rank_one bps]
  simp only [Function.comp_apply,flat0,flat1,flat2,flat3,quad,magFactor]
  field_simp [show 1+b^2≠0 by positivity] <;>ring

def transverseLag(T p b d ε:ℝ)(w:Tang):ℝ:=T*(1-sqrt (-(transverseMatrix p b d ε w).det))

theorem true_transverse_quadratic {p b d:ℝ}(bps:p^2=b^2+d^2)(T:ℝ)(w:Tang):
    Tendsto (fun ε:ℝ=>(transverseLag T p b d ε w-transverseLag T p b d 0 w)/ε^2)
      (𝓝[≠]0) (𝓝 (-T*quad p w/2)):=by
  let R:=fun ε:ℝ=>1+ε^2*quad p w/magFactor b
  have C:Continuous R:=by dsimp [R];fun_prop
  have R0:R 0=1:=by simp [R]
  let g:=fun ε:ℝ=> -T*quad p w/(sqrt (R ε)+1)
  have G:Continuous g:=continuous_const.div (C.sqrt.add continuous_const) (fun x=>(add_pos_of_nonneg_of_pos (sqrt_nonneg (R x)) zero_lt_one).ne')
  have g0:g 0= -T*quad p w/2:=by simp [g,R0] <;>ring
  rw [←g0]
  refine G.continuousAt.continuousWithinAt.tendsto.congr' ?_
  have near:∀ᶠ ε in 𝓝[≠](0:ℝ),0<R ε:=
    nhdsWithin_le_nhds (C.continuousAt.tendsto.eventually (lt_mem_nhds (show 0<R 0 by rw [R0];positivity)))
  filter_upwards [near,self_mem_nhdsWithin] with ε hp hn
  unfold transverseLag
  rw [exact_rank_one bps,exact_rank_one bps]
  change g ε=(T*(1-sqrt ((magFactor b)^2*R ε))-T*(1-sqrt ((magFactor b)^2*R 0)))/ε^2
  rw [sqrt_mul (sq_nonneg (magFactor b)),sqrt_mul (sq_nonneg (magFactor b)),sqrt_sq (magFactor_pos b).le,R0,sqrt_one]
  have S:(1-sqrt (R ε))*(sqrt (R ε)+1)= -(ε^2*quad p w/magFactor b):=by
    have ss:=sq_sqrt hp.le
    unfold R at ss
    nlinarith only [ss]
  have den:0<sqrt (R ε)+1:=by positivity
  have E:(1-sqrt (R ε))= -(ε^2*quad p w/magFactor b)/(sqrt (R ε)+1):=(eq_div_iff den.ne').mpr S
  have H:T*(1-magFactor b*sqrt (R ε))-T*(1-magFactor b*1)=T*magFactor b*(1-sqrt (R ε)):=by ring
  rw [H,E]
  unfold g
  field_simp [den.ne',(magFactor_pos b).ne',(show ε≠0 from hn)] <;>ring
#print axioms actual_bps_inverse
#print axioms exact_rank_one
#print axioms true_transverse_quadratic
end AdS5CFT4.Moduli.D3BIon.Transverse

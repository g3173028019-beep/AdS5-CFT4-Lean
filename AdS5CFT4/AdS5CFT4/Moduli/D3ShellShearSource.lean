import AdS5CFT4.Moduli.D3ShellShearIsrael
import AdS5CFT4.Moduli.D3ShellChargeJump
/-! The pure-tension source is not imposed arbitrarily during the
selected shear. The static embedded D3 determinant, even after an
arbitrary additional relative metric variation, is exactly the
same as in the undeformed background: the shear is volume-preserving
and does not move the branes or the angular measure. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Israel
open Real Matrix MeasureTheory
open scoped Matrix BigOperators

def shearWorld0(H R ε f:ℝ):WorldMat:=(shearInduced H R ε f).submatrix Sum.inl Sum.inl
def shearVarWorld(H R ε f:ℝ)(B:Mat)(s:ℝ):WorldMat:=
  (shearInduced H R ε f*(1+s • B)).submatrix Sum.inl Sum.inl

theorem shear_world_pullback(H R ε f s:ℝ)(B:Mat):
    shearVarWorld H R ε f B s=shearWorld0 H R ε f*(1+s • worldB B):=by
  ext i j
  simp [shearVarWorld,shearWorld0,shearInduced,Matrix.diagonal_mul,rows,polRow,worldB,
    Matrix.one_apply,Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_sum_type,ite_mul]

theorem shear_det_preserved(H R ε f:ℝ):
    (shearWorld0 H R ε f).det=(world0 H).det:=by
  have D:shearWorld0 H R ε f=diagonal (fun i=>sign i*parallel H*exp (2*ε*pol i*f)):=by
    ext i j
    by_cases e:i=j <;>simp [shearWorld0,shearInduced,rows,polRow,Matrix.diagonal_apply,e]
  rw [D,world0,varyWorld,Matrix.det_diagonal,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ,pol,sign]
  have E:exp (2*ε*f)*exp (-(2*ε*f))=1:=by
    rw [←exp_add,add_neg_cancel,exp_zero]
  left
  calc
    _= (parallel H)^3*(exp (2*ε*f)*exp (-(2*ε*f))):=by ring
    _=_:=by rw [E,mul_one]

theorem shear_arbitrary_variation_det(H R ε f s:ℝ)(B:Mat):
    (shearVarWorld H R ε f B s).det=(varWorld H R B s).det:=by
  rw [shear_world_pullback,original_world_pullback,Matrix.det_mul,Matrix.det_mul,shear_det_preserved]

def shearMatrixSmear(T H R ε f:ℝ)(N:ℕ)(B:Mat)(s:ℝ):ℝ:=
  ∫ _:FiveSphere,(N:ℝ)/Real.pi^3*(-T*sqrt (-(shearVarWorld H R ε f B s).det)) ∂sphereMeasure

theorem shear_source_stress {H R:ℝ}(hp:0<H)(rp:0<R)(T ε f:ℝ)(N:ℕ)(B:Mat):
    HasDerivAt (shearMatrixSmear T H R ε f N B)
      (Real.pi^3*shellDensity H R/2*(sourceStress T H R N*B).trace) 0:=by
  have E:shearMatrixSmear T H R ε f N B=matrixSmear T H R N B:=by
    funext s
    unfold shearMatrixSmear matrixSmear matrixDBI
    rw [shear_arbitrary_variation_det]
  rw [E]
  exact full_measured_stress_pair hp rp T N B

theorem actual_sheared_source_match {h Q R gs α G:ℝ}(hn:0≤h)(qp:0<Q)(rp:0<R)
    (gsp:0<gs)(ap:0<α)(N:ℕ)(qrel:Q=4*Real.pi*gs*N*α^2)
    (iib:16*Real.pi*G=(2*Real.pi)^7*gs^2*α^4)
    (fo fi:ℝ→ℝ){ε do_ di:ℝ}(en:ε≠0)(ho:HasDerivAt fo do_ R)(hi:HasDerivAt fi di R):
    shearJunction h Q R fo fi ε=
      -(8*Real.pi*G) • sourceStress (AdS5CFT4.Moduli.Probe4.tension3 gs α) (shellValue h Q R) R N↔do_=di:=by
  rw [←normalized_israel hn qp rp gsp ap N qrel iib]
  exact actual_shear_match_iff (shell_value_pos hn qp rp) rp fo fi en ho hi

#print axioms shear_det_preserved
#print axioms shear_arbitrary_variation_det
#print axioms shear_source_stress
#print axioms actual_sheared_source_match
end AdS5CFT4.Moduli.UniformShell.Israel

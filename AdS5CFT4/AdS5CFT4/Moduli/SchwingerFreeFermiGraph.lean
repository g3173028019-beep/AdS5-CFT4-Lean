import AdS5CFT4.Moduli.SchwingerFreeFermiGeometry
import AdS5CFT4.Moduli.D3DoubleSpin
/-! Exact induced normal-graph disk Gram and continuous quadratic
excess after subtracting the unperturbed area density. The angular
jet is written as sinh(u) Q, allowing any regular direction with
bounded Q at the polar origin. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerFree
open Real Matrix
open AdS5CFT4.Moduli.Schwinger (shc shc_zero shc_cont sinh_of_shc)
open scoped BigOperators

def fermiMatrix(L e u:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  Matrix.diagonal ![L^2,L^2*cosh e^2,L^2*B e u^2]
def graphTangents(p q:ℝ):Matrix (Fin 2) (Fin 3) ℝ:=!![p,1,0;q,0,1]
def graphGram(L e u p q:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  graphTangents p q*fermiMatrix L e u*(graphTangents p q)ᵀ

theorem actual_graph_gram(L e u p q:ℝ):
    graphGram L e u p q=L^2 • !![cosh e^2+p^2,p*q;p*q,B e u^2+q^2]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [graphGram,graphTangents,fermiMatrix,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,Fin.sum_univ_succ]
    <;>ring

def areaDensity(e u p Q:ℝ):ℝ:=
  cosh e^2*sinh u*sqrt (1+(p^2+Q^2)/(cosh e)^2)

theorem actual_graph_area(L e u p Q:ℝ)(up:0≤u):
    sqrt (graphGram L e u p (sinh u*Q)).det=L^2*areaDensity e u p Q:=by
  rw [actual_graph_gram,Matrix.det_smul,Matrix.det_fin_two]
  norm_num
  have H:(cosh e^2+p^2)*(B e u^2+(sinh u*Q)^2)-(p*(sinh u*Q))*(p*(sinh u*Q))=
    (cosh e^2*sinh u)^2*(1+(p^2+Q^2)/cosh e^2):=by
      unfold B
      field_simp [(cosh_pos e).ne'];ring
  rw [H,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity),
    sqrt_mul (sq_nonneg _),sqrt_sq (by positivity [sinh_nonneg_iff.mpr up])]
  unfold areaDensity
  ring

def excess(e u F P Q:ℝ):ℝ:=sinh u*
  (F^2*shc (e*F)^2+(P^2+Q^2)/(sqrt (1+e^2*(P^2+Q^2)/cosh (e*F)^2)+1))

theorem actual_quadratic_excess {e:ℝ}(he:e≠0)(u F P Q:ℝ):
    (areaDensity (e*F) u (e*P) (e*Q)-sinh u)/e^2=excess e u F P Q:=by
  let C:=cosh (e*F)
  let S:=sqrt (1+e^2*(P^2+Q^2)/C^2)
  have Cp:0<C:=cosh_pos _
  have Sp:0<S:=sqrt_pos.mpr (by dsimp [C];positivity)
  have SS:S^2=1+e^2*(P^2+Q^2)/C^2:=sq_sqrt (by positivity)
  have E:S-1=e^2*(P^2+Q^2)/C^2/(S+1):=by
    apply (eq_div_iff (by positivity:S+1≠0)).mpr
    nlinarith
  have J:C^2-1=e^2*F^2*shc (e*F)^2:=by
    dsimp [C]
    rw [cosh_sq,sinh_of_shc]
    ring
  have K:areaDensity (e*F) u (e*P) (e*Q)=C^2*sinh u*S:=by
    unfold areaDensity S C
    congr 2
    ring
  rw [K]
  unfold excess
  change (C^2*sinh u*S-sinh u)/e^2=
    sinh u*(F^2*shc (e*F)^2+(P^2+Q^2)/(S+1))
  calc
    _=sinh u*((C^2-1)+C^2*(S-1))/e^2:=by ring
    _=_:=by rw [J,E];field_simp [he,Cp.ne',Sp.ne',show S+1≠0 by positivity] <;>ring

theorem exact_hessian_density(u F P Q:ℝ):
    2*excess 0 u F P Q=sinh u*(P^2+Q^2+2*F^2):=by
  unfold excess
  norm_num [shc_zero]
  ring

theorem excess_continuous:
    Continuous (fun v:ℝ×ℝ×ℝ×ℝ×ℝ=>excess v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2):=by
  have C:Continuous (fun v:ℝ×ℝ×ℝ×ℝ×ℝ=>shc (v.1*v.2.2.1)):=shc_cont.comp (by fun_prop)
  unfold excess
  apply Continuous.mul (by fun_prop)
  apply Continuous.add
  · exact (by fun_prop:Continuous (fun v:ℝ×ℝ×ℝ×ℝ×ℝ=>v.2.2.1^2)).mul (C.pow 2)
  · have N:Continuous (fun v:ℝ×ℝ×ℝ×ℝ×ℝ=>v.2.2.2.1^2+v.2.2.2.2^2):=by fun_prop
    have H:Continuous (fun v:ℝ×ℝ×ℝ×ℝ×ℝ=>1+v.1^2*(v.2.2.2.1^2+v.2.2.2.2^2)/cosh (v.1*v.2.2.1)^2):=by
      apply Continuous.const_add
      exact (by fun_prop:Continuous (fun v:ℝ×ℝ×ℝ×ℝ×ℝ=>v.1^2*(v.2.2.2.1^2+v.2.2.2.2^2))).div (by fun_prop) (fun v=>by positivity)
    exact N.div (H.sqrt.add_const 1) (fun v=>ne_of_gt (add_pos_of_nonneg_of_pos (sqrt_nonneg _) zero_lt_one))

#print axioms actual_graph_gram
#print axioms actual_graph_area
#print axioms actual_quadratic_excess
#print axioms exact_hessian_density
#print axioms excess_continuous
end AdS5CFT4.Moduli.SchwingerFree

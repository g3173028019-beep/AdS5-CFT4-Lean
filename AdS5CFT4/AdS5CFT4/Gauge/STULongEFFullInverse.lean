import AdS5CFT4.Gauge.STULongEFJets
/-! Actual full EF inverse variation as −g⁻¹hg⁻¹.
The inverse identity is differentiated; both unperturbed
matrix products are exact even at f=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Matrix Filter Finset
open scoped BigOperators Topology
def efVar(R c f:ℝ)(h:Mat):Mat:=
  fun i j=> -∑p:N,∑q:N,efInv R c f i p*h p q*efInv R c f q j
theorem ef_inverse_left{R c:ℝ}(rp:0<R)(cp:0<c)(f:ℝ):
    efInv R c f*efBase R c f=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [efInv,efBase,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_three] <;>
    field_simp [rp.ne',cp.ne'] <;>ring
theorem ef_full_inverse_jet{R c:ℝ}(hr:0<R)(hc:0<c)(f:ℝ)(h:Mat)(I:ℝ→Mat)(ID:Mat)
    (I0:∀i j,I 0 i j=efInv R c f i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,efGpath R c f h ε i k*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    ID=efVar R c f h:=by
  have D (i j:N):(∑k:N,(h i k*efInv R c f k j+efBase R c f i k*ID k j))=0:=by
    have E (k:N):HasDerivAt (fun ε=>efGpath R c f h ε i k*I ε k j)
        (h i k*efInv R c f k j+efBase R c f i k*ID k j) 0:=by
      apply ((((hasDerivAt_id' (0:ℝ)).mul_const (h i k)).const_add (efBase R c f i k)).mul (IJ k j)).congr_deriv
      simp [I0] <;>ring
    have S:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>E k)
    exact S.unique ((hasDerivAt_const 0 (δ i j)).congr_of_eventuallyEq (inv i j))
  funext i j
  let z0:ℝ:=∑q:N,h 0 q*efInv R c f q j
  let z1:ℝ:=∑q:N,h 1 q*efInv R c f q j
  let z2:ℝ:=∑q:N,h 2 q*efInv R c f q j
  have A:=D 0 j
  have B:=D 1 j
  have C:=D 2 j
  rw [sum_add_distrib] at A B C
  change z0+(∑k:N,efBase R c f 0 k*ID k j)=0 at A
  change z1+(∑k:N,efBase R c f 1 k*ID k j)=0 at B
  change z2+(∑k:N,efBase R c f 2 k*ID k j)=0 at C
  norm_num [efBase,Fin.sum_univ_three] at A B C
  have X:ID 0 j= -z1/(R^4*c):=by
    field_simp [hr.ne',hc.ne']
    linear_combination B
  have Y:ID 1 j= -z0/(R^4*c)-f*z1/(R^4*c^2):=by
    rw [X] at A
    field_simp [hr.ne',hc.ne'] at A ⊢
    linear_combination A
  have Z:ID 2 j= -z2/R^6:=by field_simp [hr.ne'];linear_combination C
  fin_cases i
  · change ID 0 j=efVar R c f h 0 j
    rw [X]
    unfold efVar z1
    simp only [Fin.sum_univ_three]
    norm_num [efInv]
    ring
  · change ID 1 j=efVar R c f h 1 j
    rw [Y]
    unfold efVar z0 z1
    simp only [Fin.sum_univ_three]
    norm_num [efInv]
    ring
  · change ID 2 j=efVar R c f h 2 j
    rw [Z]
    unfold efVar z2
    simp only [Fin.sum_univ_three]
    norm_num [efInv]
    ring
theorem ef_var_r_column(R c f:ℝ)(h:Mat):
    efVar R c f h 0 1= -invK R c*(invK R c*h 1 0+invF R c f*h 1 1)∧
    efVar R c f h 1 1= -(invK R c^2*h 0 0+invK R c*invF R c f*(h 0 1+h 1 0)+invF R c f^2*h 1 1)∧
    efVar R c f h 2 1= -invZ R*(invK R c*h 2 0+invF R c f*h 2 1):=by
  norm_num [efVar,efInv,Fin.sum_univ_three,invK,invF,invZ]
  refine ⟨?_,?_,?_⟩ <;>ring
#print axioms ef_full_inverse_jet
#print axioms ef_var_r_column
end AdS5CFT4.Gauge.STULongDual

import AdS5CFT4.Gauge.STULongPhysicalBackground
import AdS5CFT4.Gauge.STULongStaticMetric
/-! True ingoing EF metric determinant and inverse-column jets
with completely arbitrary real smooth metric perturbation
h_ab. Unlike the static gauge, no f^{-1} appears, so this gives
a regular local horizon current readout. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Matrix Filter Finset
open scoped BigOperators Topology
def invK(R c:ℝ):ℝ:=1/(R^4*c)
def invF(R c f:ℝ):ℝ:=f/(R^4*c^2)
def invZ(R:ℝ):ℝ:=1/R^6
def efGpath(R c f:ℝ)(h:Mat)(ε:ℝ):Matrix N N ℝ:=fun i j=>efBase R c f i j+ε*h i j
def efTrace(R c f:ℝ)(h:Mat):ℝ:=invK R c*(h 0 1+h 1 0)+invF R c f*h 1 1+invZ R*h 2 2
def pathDet(R c f:ℝ)(h:Mat)(ε:ℝ):ℝ:=Matrix.det (efGpath R c f h ε)
def pathVolume(R c f:ℝ)(h:Mat)(ε:ℝ):ℝ:=sqrt (-pathDet R c f h ε)
theorem ef_path0(R c f:ℝ)(h:Mat):efGpath R c f h 0=efBase R c f:=by
  ext i j;simp [efGpath]
theorem actual_ef_det_jet{R c:ℝ}(hr:0<R)(hc:0<c)(f:ℝ)(h:Mat):
    HasDerivAt (pathDet R c f h) (-R^14*c^2*efTrace R c f h) 0:=by
  have E (i j:N):HasDerivAt (fun ε=>efGpath R c f h ε i j) (h i j) 0:=by
    unfold efGpath
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (h i j)).const_add (efBase R c f i j)
  have T (i j k:N):HasDerivAt (fun ε=>efGpath R c f h ε 0 i*efGpath R c f h ε 1 j*efGpath R c f h ε 2 k)
      ((h 0 i*efBase R c f 1 j+efBase R c f 0 i*h 1 j)*efBase R c f 2 k+
        efBase R c f 0 i*efBase R c f 1 j*h 2 k) 0:=by
    apply (((E 0 i).mul (E 1 j)).mul (E 2 k)).congr_deriv
    simp only [Pi.mul_apply,ef_path0]
  unfold pathDet
  simp only [Matrix.det_fin_three]
  apply ((((((T 0 1 2).sub (T 0 2 1)).sub (T 1 0 2)).add (T 1 2 0)).add (T 2 0 1)).sub (T 2 1 0)).congr_deriv
  norm_num [efBase,efTrace,invK,invF,invZ]
  field_simp [hr.ne',hc.ne'] <;>ring
theorem ef_vol0{R c:ℝ}(hr:0<R)(hc:0<c)(f:ℝ)(h:Mat):pathVolume R c f h 0=baseVolume R c:=by
  unfold pathVolume pathDet;rw [ef_path0,actual_base_volume hr hc f]
theorem actual_ef_vol_jet{R c:ℝ}(hr:0<R)(hc:0<c)(f:ℝ)(h:Mat):
    HasDerivAt (pathVolume R c f h) (baseVolume R c*efTrace R c f h/2) 0:=by
  have P:0< -pathDet R c f h 0:=by unfold pathDet;rw [ef_path0,ef_det,show -(-R^14*c^2)=R^14*c^2 by ring];positivity
  unfold pathVolume
  apply (((actual_ef_det_jet hr hc f h).neg.sqrt P.ne').congr_deriv)
  have E:sqrt (-pathDet R c f h 0)=baseVolume R c:=ef_vol0 hr hc f h
  simp only [Pi.neg_apply]
  rw [E]
  unfold baseVolume
  field_simp [hr.ne',hc.ne'] <;>ring
-- Genuine inverse derivative from ordinary inverse matrix identity,
-- retaining all metric perturbation components in the z column.
theorem ef_inverse_z_jet{R c:ℝ}(hr:0<R)(hc:0<c)(f:ℝ)(h:Mat)(I:ℝ→Mat)(ID:Mat)
    (I0:∀i j,I 0 i j=efInv R c f i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,efGpath R c f h ε i k*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    ID 0 2= -invK R c*invZ R*h 1 2∧
    ID 1 2= -invZ R*(invK R c*h 0 2+invF R c f*h 1 2)∧
    ID 2 2= -(invZ R)^2*h 2 2:=by
  have D (i:N): (∑k:N,(h i k*efInv R c f k 2+efBase R c f i k*ID k 2))=0:=by
    have E (k:N):HasDerivAt (fun ε=>efGpath R c f h ε i k*I ε k 2)
        (h i k*efInv R c f k 2+efBase R c f i k*ID k 2) 0:=by
      apply ((((hasDerivAt_id' (0:ℝ)).mul_const (h i k)).const_add (efBase R c f i k)).mul (IJ k 2)).congr_deriv
      simp [I0] <;>ring
    have S:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>E k)
    exact S.unique ((hasDerivAt_const 0 (δ i 2)).congr_of_eventuallyEq (inv i 2))
  have A:=D 0;have B:=D 1;have C:=D 2
  norm_num [Fin.sum_univ_three,efBase,efInv] at A B C
  unfold invK invF invZ
  have E:ID 0 2= -(1/(R^4*c))*(1/R^6)*h 1 2:=by
    field_simp [hr.ne',hc.ne'] at B ⊢
    linear_combination B
  refine ⟨E,?_,?_⟩
  · rw [E] at A
    field_simp [hr.ne',hc.ne'] at A ⊢
    linear_combination A
  · field_simp [hr.ne',hc.ne'] at C ⊢
    linear_combination C
#print axioms actual_ef_det_jet
#print axioms actual_ef_vol_jet
#print axioms ef_inverse_z_jet
end AdS5CFT4.Gauge.STULongDual

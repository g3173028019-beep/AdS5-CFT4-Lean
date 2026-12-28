import AdS5CFT4.Gauge.STULongStaticJets
import AdS5CFT4.Gauge.STULongEFFullInverse
/-! Actual EF breathing/Cartan scalar kinetic current around a
nonconstant radial background. Its metric-source term uses the
true inverse r-column (not the electric axion z-column). The
volume division is also truly varied in the scalar Laplacian. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Matrix Finset Filter
open scoped BigOperators Topology
def efScalarCur(R c f:ℝ)(h:Mat)(I:ℝ→Mat)(b:ℝ)(v:V)(ε:ℝ)(a:N):ℝ:=
  pathVolume R c f h ε*∑j:N,I ε a j*(b*er j+ε*v j)
def efScalarJet(R c f:ℝ)(h:Mat)(ID:Mat)(b:ℝ)(v:V)(a:N):ℝ:=
  baseVolume R c*((∑j:N,efInv R c f a j*v j)+b*ID a 1+b*efInv R c f a 1*efTrace R c f h/2)
theorem actual_ef_scalar_jet{R c:ℝ}(hr:0<R)(hc:0<c)(f:ℝ)(h:Mat)(I:ℝ→Mat)(ID:Mat)(b:ℝ)(v:V)(a:N)
    (I0:∀i j,I 0 i j=efInv R c f i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0):
    HasDerivAt (fun ε=>efScalarCur R c f h I b v ε a) (efScalarJet R c f h ID b v a) 0:=by
  have J (j:N):HasDerivAt (fun ε=>I ε a j*(b*er j+ε*v j))
       (ID a j*b*er j+efInv R c f a j*v j) 0:=by
    apply ((IJ a j).mul (((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (b*er j))).congr_deriv
    simp [I0] <;>ring
  have E:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>J j)
  unfold efScalarCur efScalarJet
  apply ((actual_ef_vol_jet hr hc f h).mul E).congr_deriv
  norm_num [ef_vol0 hr hc f h,I0,er,Fin.sum_univ_three]
  ring
def efScalarSv(R c f b:ℝ)(h:Mat):ℝ:=
  baseVolume R c*b*(-invK R c*(invK R c*h 1 0+invF R c f*h 1 1)+
    invK R c*efTrace R c f h/2)
def efScalarSr(R c f b:ℝ)(h:Mat):ℝ:=
  baseVolume R c*b*(-(invK R c^2*h 0 0+invK R c*invF R c f*(h 0 1+h 1 0)+invF R c f^2*h 1 1)+
    invF R c f*efTrace R c f h/2)
def efScalarSz(R c f b:ℝ)(h:Mat):ℝ:=
  -baseVolume R c*b*invZ R*(invK R c*h 2 0+invF R c f*h 2 1)
theorem true_ef_scalar_currents{R c:ℝ}(hr:0<R)(hc:0<c)(f:ℝ)(h:Mat)(I:ℝ→Mat)(ID:Mat)(b:ℝ)(v:V)
    (I0:∀i j,I 0 i j=efInv R c f i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,efGpath R c f h ε i k*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    HasDerivAt (fun ε=>efScalarCur R c f h I b v ε 0) (baseVolume R c*invK R c*v 1+efScalarSv R c f b h) 0∧
    HasDerivAt (fun ε=>efScalarCur R c f h I b v ε 1) (baseVolume R c*(invK R c*v 0+invF R c f*v 1)+efScalarSr R c f b h) 0∧
    HasDerivAt (fun ε=>efScalarCur R c f h I b v ε 2) (baseVolume R c*invZ R*v 2+efScalarSz R c f b h) 0:=by
  have E:=ef_full_inverse_jet hr hc f h I ID I0 IJ inv
  have D:=ef_var_r_column R c f h
  refine ⟨?_,?_,?_⟩
  · apply (actual_ef_scalar_jet hr hc f h I ID b v 0 I0 IJ).congr_deriv
    unfold efScalarJet efScalarSv
    rw [E,D.1];norm_num [efInv,invK,invF,invZ,Fin.sum_univ_three] <;>ring <;>simp
  · apply (actual_ef_scalar_jet hr hc f h I ID b v 1 I0 IJ).congr_deriv
    unfold efScalarJet efScalarSr
    rw [E,D.2.1];norm_num [efInv,invK,invF,invZ,Fin.sum_univ_three] <;>ring <;>simp
  · apply (actual_ef_scalar_jet hr hc f h I ID b v 2 I0 IJ).congr_deriv
    unfold efScalarJet efScalarSz
    rw [E,D.2.2];norm_num [efInv,invK,invF,invZ,Fin.sum_univ_three] <;>ring <;>simp
theorem ef_laplacian_jet{R c:ℝ}(hr:0<R)(hc:0<c)(f:ℝ)(h:Mat)(D:ℝ→ℝ)(d0 d1:ℝ)
    (D0:D 0=d0)(DJ:HasDerivAt D d1 0):
    HasDerivAt (fun ε=>D ε/pathVolume R c f h ε)
      ((d1-d0*efTrace R c f h/2)/baseVolume R c) 0:=by
  have V:0<baseVolume R c:=by unfold baseVolume;positivity
  apply ((DJ.div (actual_ef_vol_jet hr hc f h) (by rw [ef_vol0 hr hc f h];exact V.ne'))).congr_deriv
  rw [D0,ef_vol0 hr hc f h]
  field_simp [V.ne'] <;>ring
#print axioms actual_ef_scalar_jet
#print axioms true_ef_scalar_currents
#print axioms ef_laplacian_jet
end AdS5CFT4.Gauge.STULongDual

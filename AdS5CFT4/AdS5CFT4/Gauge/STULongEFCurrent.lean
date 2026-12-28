import AdS5CFT4.Gauge.STULongEFJets
/-! The *original dual axion current* in an arbitrary regular EF
metric perturbation, with the actual volume/inverse derivatives.
The source is its physical metric, scalar and axion derivative,
not a horizon-fitted effective coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset Filter
open scoped BigOperators Topology
def efCurrent(R c f:ℝ)(h:Mat)(I:ℝ→Mat)(B x q dB dx:ℝ)(θ:V)(ε:ℝ)(a:N):ℝ:=
  pathVolume R c f h ε*Y (B+ε*dB) (x+ε*dx)*
    ∑j:N,I ε a j*(q*eZ j+ε*θ j)
def efDil(R c f:ℝ)(h:Mat)(dB dx:ℝ):ℝ:=efTrace R c f h/2-4*dB+2*dx
def efCurJet(R c f:ℝ)(h:Mat)(ID:Mat)(B x q dB dx:ℝ)(θ:V)(a:N):ℝ:=
  baseVolume R c*Y B x*((∑j:N,efInv R c f a j*θ j)+q*ID a 2+
    q*efInv R c f a 2*efDil R c f h dB dx)
theorem actual_ef_current_jet{R c:ℝ}(hr:0<R)(hc:0<c)(f:ℝ)(h:Mat)(I:ℝ→Mat)(ID:Mat)
    (B x q dB dx:ℝ)(θ:V)(a:N)
    (I0:∀i j,I 0 i j=efInv R c f i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0):
    HasDerivAt (fun ε=>efCurrent R c f h I B x q dB dx θ ε a)
      (efCurJet R c f h ID B x q dB dx θ a) 0:=by
  have E (j:N):HasDerivAt (fun ε=>I ε a j*(q*eZ j+ε*θ j))
       (ID a j*(q*eZ j)+efInv R c f a j*θ j) 0:=by
    apply ((IJ a j).mul (((hasDerivAt_id' (0:ℝ)).mul_const (θ j)).const_add (q*eZ j))).congr_deriv
    simp [I0] <;>ring
  have F:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>E j)
  unfold efCurrent efCurJet
  apply ((((actual_ef_vol_jet hr hc f h).mul (Yvar B x dB dx)).mul F)).congr_deriv
  norm_num [ef_vol0 hr hc f h,I0,eZ,Fin.sum_univ_three,efDil]
  ring
theorem true_ef_currents{R c:ℝ}(hr:0<R)(hc:0<c)(f:ℝ)(h:Mat)(I:ℝ→Mat)(ID:Mat)
    (B x q dB dx:ℝ)(θ:V)
    (I0:∀i j,I 0 i j=efInv R c f i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,efGpath R c f h ε i k*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    let J:=baseVolume R c*Y B x
    HasDerivAt (fun ε=>efCurrent R c f h I B x q dB dx θ ε 0)
      (J*(invK R c*θ 1-q*invK R c*invZ R*h 1 2)) 0∧
    HasDerivAt (fun ε=>efCurrent R c f h I B x q dB dx θ ε 1)
      (J*(invK R c*θ 0+invF R c f*θ 1-q*invZ R*(invK R c*h 0 2+invF R c f*h 1 2))) 0∧
    HasDerivAt (fun ε=>efCurrent R c f h I B x q dB dx θ ε 2)
      (J*invZ R*(θ 2+q*(efDil R c f h dB dx-invZ R*h 2 2))) 0:=by
  have E:=ef_inverse_z_jet hr hc f h I ID I0 IJ inv
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply (actual_ef_current_jet hr hc f h I ID B x q dB dx θ 0 I0 IJ).congr_deriv
    unfold efCurJet;rw [E.1];norm_num [efInv,invK,invF,invZ,Fin.sum_univ_three] <;>ring <;>simp
  · apply (actual_ef_current_jet hr hc f h I ID B x q dB dx θ 1 I0 IJ).congr_deriv
    unfold efCurJet;rw [E.2.1];norm_num [efInv,invK,invF,invZ,Fin.sum_univ_three] <;>ring <;>simp
  · apply (actual_ef_current_jet hr hc f h I ID B x q dB dx θ 2 I0 IJ).congr_deriv
    unfold efCurJet;rw [E.2.2];norm_num [efInv,invK,invF,invZ,Fin.sum_univ_three] <;>ring <;>simp
#print axioms actual_ef_current_jet
#print axioms true_ef_currents
end AdS5CFT4.Gauge.STULongDual

import AdS5CFT4.Gauge.STULongEFFullInverse
/-! Full physical perturbative scalar source in regular
ingoing coordinates. Axion background gradient is spatial,
so only the actual zz inverse variation enters its norm;
the B,x forces remain the same covariant scalar quantities. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset Filter
open scoped BigOperators Topology
def normEF(I:ℝ→Mat)(q:ℝ)(v:V)(ε:ℝ):ℝ:=
  ∑i:N,∑j:N,I ε i j*(q*eZ i+ε*v i)*(q*eZ j+ε*v j)
theorem normEF_zero(R c f q:ℝ)(v:V)(I:ℝ→Mat)(I0:∀i j,I 0 i j=efInv R c f i j):
    normEF I q v 0=invZ R*q^2:=by
  norm_num [normEF,I0,efInv,eZ,invZ,Fin.sum_univ_three] <;>ring
theorem actual_EF_norm_jet{R c:ℝ}(hr:0<R)(hc:0<c)(f q:ℝ)(h:Mat)(v:V)(I:ℝ→Mat)(ID:Mat)
    (I0:∀i j,I 0 i j=efInv R c f i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,efGpath R c f h ε i k*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    HasDerivAt (normEF I q v) (2*q*invZ R*v 2-q^2*(invZ R)^2*h 2 2) 0:=by
  have J (i:N):HasDerivAt (fun ε:ℝ=>q*eZ i+ε*v i) (v i) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (q*eZ i)
  have D (i j:N):HasDerivAt (fun ε=>I ε i j*(q*eZ i+ε*v i)*(q*eZ j+ε*v j))
      ((ID i j*(q*eZ i)+efInv R c f i j*v i)*(q*eZ j)+efInv R c f i j*(q*eZ i)*v j) 0:=by
    apply (((IJ i j).mul (J i)).mul (J j)).congr_deriv
    simp [I0] <;>ring
  have E (i:N):HasDerivAt (fun ε=>∑j:N,I ε i j*(q*eZ i+ε*v i)*(q*eZ j+ε*v j))
      (∑j:N,((ID i j*(q*eZ i)+efInv R c f i j*v i)*(q*eZ j)+efInv R c f i j*(q*eZ i)*v j)) 0:=
    HasDerivAt.fun_sum (fun j _=>D i j)
  unfold normEF
  apply (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>E i)).congr_deriv
  have Z:=(ef_inverse_z_jet hr hc f h I ID I0 IJ inv).2.2
  norm_num [Fin.sum_univ_three,eZ,efInv,invZ] at Z ⊢
  rw [Z];ring
theorem actual_EF_cartan_force{R c:ℝ}(hr:0<R)(hc:0<c)(f q L B x dB dx:ℝ)(h:Mat)(v:V)(I:ℝ→Mat)(ID:Mat)
    (I0:∀i j,I 0 i j=efInv R c f i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,efGpath R c f h ε i k*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    HasDerivAt (fun ε=>Y (B+ε*dB) (x+ε*dx)*normEF I q v ε+U L (B+ε*dB) (x+ε*dx))
      (Y B x*invZ R*(2*q*v 2+q^2*(-4*dB+2*dx-invZ R*h 2 2))+U L B x*(-4*dB-dx)) 0:=by
  apply (((Yvar B x dB dx).mul (actual_EF_norm_jet hr hc f q h v I ID I0 IJ inv)).add
    (Uvar L B x dB dx)).congr_deriv
  rw [normEF_zero R c f q v I I0]
  simp <;>ring
#print axioms actual_EF_norm_jet
#print axioms actual_EF_cartan_force
end AdS5CFT4.Gauge.STULongDual

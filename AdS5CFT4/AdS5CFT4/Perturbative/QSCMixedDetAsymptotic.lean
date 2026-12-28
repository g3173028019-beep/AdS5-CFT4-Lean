import AdS5CFT4.Perturbative.QSCPhysicalChargeReadout
import AdS5CFT4.Perturbative.QSCOmegaChargeQuantization

/-! Actual leading exponent balance of the mixed Q matrix.
The S^5 and AdS charge sums coincide (=2, source
1504.06640v3 Eqs.2.2–3), so the determinant of the actual
power-normalized Q matrix is exactly its original determinant.
No per-entry asymptotic determinant scale is guessed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
open AdS5CFT4.Perturbative.QSC.Omega (hatCharges)
set_option backward.isDefEq.respectTransparency false

def tildeCharges(j1 j2 j3:ℂ):Vec4:=
  ![(j1+j2-j3+2)/2,(j1-j2+j3)/2,(-j1+j2+j3+2)/2,(-j1-j2-j3)/2]

theorem tilde_charge_sum(j1 j2 j3:ℂ):∑a:Fin 4,tildeCharges j1 j2 j3 a=2:=by
  simp [tildeCharges,Fin.sum_univ_four]
  ring

theorem hat_charge_sum(d s1 s2:ℂ):∑i:Fin 4,hatCharges d s1 s2 i=2:=by
  simp [hatCharges,Fin.sum_univ_four]
  ring

def powerNormalized(m h:Vec4)(Q:Mat4)(z:ℂ):Mat4:=fun a i=>Q a i/z^(h i-m a)

theorem physical_power_factor(m h:Vec4)(Q:Mat4)(z:ℂ)(Z:z≠0):
    Q=diagonal (fun a=>z^(-m a))*powerNormalized m h Q z*diagonal (fun i=>z^(h i)):=by
  ext a i
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  unfold powerNormalized
  have E:z^(-m a)*z^(h i)=z^(h i-m a):=by
    rw [←cpow_add _ _ Z]
    congr 1
    ring
  have N:z^(h i-m a)≠0:=cpow_ne_zero_iff.mpr (Or.inl Z)
  calc
    _=Q a i*(z^(-m a)*z^(h i))/z^(h i-m a):=by
      rw [E,mul_div_cancel_right₀ _ N]
    _=_:=by ring

theorem power_product(z:ℂ)(Z:z≠0)(s:Vec4):
    (∏a:Fin 4,z^(s a))=z^(∑a:Fin 4,s a):=by
  rw [Fin.prod_univ_four,Fin.sum_univ_four,cpow_add _ _ Z,cpow_add _ _ Z,cpow_add _ _ Z]

theorem determinant_power_normalized(m h:Vec4)(Q:Mat4)(z:ℂ)(Z:z≠0)
    (S:(∑a:Fin 4,m a)=∑i:Fin 4,h i):
    det Q=det (powerNormalized m h Q z):=by
  conv_lhs=>rw [physical_power_factor m h Q z Z,det_mul,det_mul,det_diagonal,det_diagonal,
    power_product z Z,power_product z Z,Finset.sum_neg_distrib]
  calc
    _=det (powerNormalized m h Q z)*(z^(-(∑a:Fin 4,m a))*z^(∑i:Fin 4,h i)):=by ring
    _=_:=by rw [←cpow_add _ _ Z,S,neg_add_cancel,cpow_zero,mul_one]

theorem physical_determinant_normalized(j1 j2 j3 d s1 s2:ℂ)(Q:Mat4)(z:ℂ)(Z:z≠0):
    det Q=det (powerNormalized (tildeCharges j1 j2 j3) (hatCharges d s1 s2) Q z):=
  determinant_power_normalized _ _ Q z Z (by rw [tilde_charge_sum,hat_charge_sum])

#print axioms determinant_power_normalized
#print axioms physical_determinant_normalized
end AdS5CFT4.Perturbative.QSC.MixedQ

import AdS5CFT4.Perturbative.DualSuperInversion
/-! # Open θ chain in the original, unquotiented Grassmann generator space.
The closed bosonic polygon is unchanged. The θ endpoint mismatch is now
the actual supermomentum linear form, not zero by declaration. Under
inversion the total transformed supermomentum is exactly the left
action of x₀⁻¹ on this original mismatch. This is the appropriate input
for transforming the actual degree-eight exterior factor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual
open Matrix Finset AdS5CFT4.SUSY
def openEta {n:ℕ} (N:0<n) (i:ℕ) (a:Fin 4):Ward.LegVector n:=
    if H:i<n then eta ⟨i,H⟩ a else eta ⟨0,N⟩ a
theorem openEta_read {n:ℕ} (N:0<n) (i:Fin n) (a:Fin 4):openEta N i a=eta i a:=by simp [openEta,i.isLt]
def openTheta {n:ℕ} (N:0<n) (u:Fin n→Weyl) (base:Fin 2→Fin 4→Ward.LegVector n)
    (i:ℕ) (α:Fin 2) (a:Fin 4):Ward.LegVector n:=
    base α a-∑ j∈range i,extend N u j α•openEta N j a
theorem open_theta_edge {n:ℕ} (N:0<n) (u:Fin n→Weyl) (base:Fin 2→Fin 4→Ward.LegVector n)
    (i:ℕ) (α:Fin 2) (a:Fin 4):
    openTheta N u base i α a-openTheta N u base (i+1) α a=
      extend N u i α•openEta N i a:=by
  unfold openTheta
  rw [sum_range_succ]
  abel
theorem open_theta_mismatch {n:ℕ} (N:0<n) (u:Fin n→Weyl) (base:Fin 2→Fin 4→Ward.LegVector n)
    (α:Fin 2) (a:Fin 4):
    openTheta N u base 0 α a-openTheta N u base n α a=Ward.qVector u α a:=by
  unfold openTheta
  rw [sum_range_zero,sub_zero,←Fin.sum_univ_eq_sum_range (fun j=>extend N u j α•openEta N j a) n]
  simp only [extend_read,openEta_read,eta_wave_sum]
  abel
def openQPrime {n:ℕ} (N:0<n) (u v:Fin n→Weyl) (base:Mat)
    (P:∀α d,Ward.totalP u v α d=0) (θ₀:Fin 2→Fin 4→Ward.LegVector n)
    (H:∀i≤n,((fromWard N u v base P).x i).det≠0) (α:Fin 2) (a:Fin 4):Ward.LegVector n:=
    let p:=fromWard N u v base P
    ∑ i∈range n,(inversePolygon p H).u i α•etaInv p
      (fun j β=>openTheta N u θ₀ j β a) (fun j=>openEta N j a) i
theorem total_prime_mismatch {n:ℕ} (N:0<n) (u v:Fin n→Weyl) (base:Mat)
    (P:∀α d,Ward.totalP u v α d=0) (θ₀:Fin 2→Fin 4→Ward.LegVector n)
    (H:∀i≤n,((fromWard N u v base P).x i).det≠0) (α:Fin 2) (a:Fin 4):
    openQPrime N u v base P θ₀ H α a=act base⁻¹ (fun β=>Ward.qVector u β a) α:=by
  let p:=fromWard N u v base P
  let θ:ℕ→Fin 2→Ward.LegVector n:=fun j β=>openTheta N u θ₀ j β a
  let η:=fun j=>openEta N j a
  let f:=fun j=>thetaInv p θ j α
  have E (i:ℕ) (I:i<n):f i-f (i+1)=(inversePolygon p H).u i α•etaInv p θ η i:=by
    have h:=inverse_super_edge p θ η H i I (by funext β;exact open_theta_edge N u θ₀ i β a)
    exact congrFun h α
  have F:openQPrime N u v base P θ₀ H α a=f 0-f n:=by
    rw [←sum_range_sub' f n]
    unfold openQPrime
    dsimp only
    apply sum_congr rfl;intro i I;exact (E i (mem_range.mp I)).symm
  rw [F]
  unfold f thetaInv
  rw [p.closed]
  change (act (p.x 0)⁻¹ (θ 0)-act (p.x 0)⁻¹ (θ n)) α=_
  rw [←act_sub_vector]
  have Q:θ 0-θ n=fun β=>Ward.qVector u β a:=by funext β;exact open_theta_mismatch N u θ₀ β a
  rw [Q]
  change act (vertices base (extend N u) (extend N v) 0)⁻¹ _ α=_
  rw [vertex_zero]
end AdS5CFT4.Perturbative.Dual
#print axioms AdS5CFT4.Perturbative.Dual.total_prime_mismatch

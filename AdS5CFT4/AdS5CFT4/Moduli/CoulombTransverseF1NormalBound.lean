import AdS5CFT4.Moduli.CoulombTransverseF1Tip
/-! Actual local Lorentzian shape-speed restriction near a finite
D3 source. No straightness assumption: v and d are the time and
strand tangent jets at a regular point in static gauge. The
normal part is invariant under adding arbitrary strand velocity,
so this is not an artificial restriction on its parameterization. -/
noncomputable section
namespace AdS5CFT4.Moduli.TransverseF1
open Real Set

theorem tangent_reparam_invariance(v d:D3Transverse)(dn:d≠0)(c:ℝ):
    perp (v+c • d) d=perp v d:=by
  unfold perp
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have E:(inner ℝ v d+c*‖d‖^2)/‖d‖^2=inner ℝ v d/‖d‖^2+c:=by
    field_simp [(norm_pos_iff.mpr dn).ne']
  rw [E,add_smul]
  abel

theorem actual_source_normal_speed {N:ℕ}(Np:0<N){h:ℝ}(h0:0≤h)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(Qp:∀j,0<Q j)
    (y v d:D3Transverse)(dn:d≠0)(reg:y∉range P)(i:Fin N)
    (lor:0< -(gram (multiWarp h P Q y) v d).det):
    ‖perp v d‖<‖y-P i‖^2/sqrt (Q i):=by
  have dp:0<‖y-P i‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun e=>reg ⟨i,e.symm⟩))
  have Hp:=multiWarp_positive Np h0 P Q Qp y reg
  have A:multiWarp h P Q y*‖perp v d‖^2<1:=(regular_lorentz_iff Hp v d dn).mp lor
  have Z:= (mul_le_mul_of_nonneg_right (UniformShell.true_source_lower h0 P Q Qp y i) (sq_nonneg ‖perp v d‖)).trans_lt A
  rw [div_mul_eq_mul_div,div_lt_one (pow_pos dp _)] at Z
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow,←pow_mul,sq_sqrt (Qp i).le]
  apply (lt_div_iff₀ (Qp i)).mpr
  rwa [mul_comm]

theorem single_throat_speed_iff {Q r:ℝ}(Qp:0<Q)(rp:0<r)(v d:D3Transverse)(dn:d≠0):
    0< -(gram (Q/r^4) v d).det ↔ ‖perp v d‖<r^2/sqrt Q:=by
  rw [regular_lorentz_iff (by positivity) v d dn,div_mul_eq_mul_div,div_lt_one (by positivity),
    ←sq_lt_sq₀ (norm_nonneg _) (by positivity),div_pow,←pow_mul,sq_sqrt Qp.le,
    lt_div_iff₀ Qp,mul_comm]

theorem real_shape_jet_normal_speed {N:ℕ}(Np:0<N){h:ℝ}(h0:0≤h)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(Qp:∀j,0<Q j)(Y:ℝ→ℝ→D3Transverse)
    {t s:ℝ}{v d:D3Transverse}(V:HasDerivAt (fun a=>Y a s) v t)(D:HasDerivAt (Y t) d s)
    (dn:d≠0)(reg:Y t s∉range P)(i:Fin N)
    (lor:0< -(gram (multiWarp h P Q (Y t s)) (deriv (fun a=>Y a s) t) (deriv (Y t) s)).det):
    ‖perp (deriv (fun a=>Y a s) t) (deriv (Y t) s)‖<‖Y t s-P i‖^2/sqrt (Q i):=by
  rw [V.deriv,D.deriv] at lor ⊢
  exact actual_source_normal_speed Np h0 P Q Qp _ v d dn reg i lor

#print axioms tangent_reparam_invariance
#print axioms actual_source_normal_speed
#print axioms single_throat_speed_iff
#print axioms real_shape_jet_normal_speed
end AdS5CFT4.Moduli.TransverseF1

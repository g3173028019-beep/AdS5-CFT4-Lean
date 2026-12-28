import AdS5CFT4.Perturbative.QSCKonishiNonintegerSeeds
import AdS5CFT4.Perturbative.QSCKonishiSeedDefectBound

/-! Choose the inverse-rapidity seed order adaptively
to the actual physical charge growth rather than
fixing a weak-coupling window. If all four physical
diagonal powers cost at most |z|^q and k=3q+4, the
true normalized defect gains |z|^(-2q-9), enough for
both ordered convergence and correctly normalized
asymptotics at arbitrarily large noninteger Δ. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
open scoped Matrix.Norms.Operator

def adaptiveOrder(q:ℕ):ℕ:=3*q+4
def ChargeCap(d:ℝ)(q:ℕ):Prop:=4≤q ∧ d/2+1≤(q:ℝ)

theorem chargeCap_exists(d:ℝ):∃q:ℕ,ChargeCap d q:=by
  obtain ⟨n,N⟩:=exists_nat_gt (d/2+1)
  exact ⟨max 4 n,le_max_left _ _,N.le.trans (by exact_mod_cast (le_max_right 4 n))⟩

theorem powerDiag_growth_nat(z:ℂ)(s:Vec4)(q:ℕ)(Z:1≤‖z‖)
    (K:∀a,(s a).im=0)(T:∀a,(s a).re≤(q:ℝ)):
    ‖powerDiag z s‖≤‖z‖^q:=by
  have N:z≠0:=by intro J;rw [J,norm_zero] at Z;linarith
  unfold powerDiag
  rw [linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  rw [norm_cpow_of_ne_zero N,K a,mul_zero,Real.exp_zero,div_one,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le Z (T a)

theorem kin_adaptive_diag(z:ℂ)(d:ℝ)(q:ℕ)(D:4<d)(Q:ChargeCap d q)(Z:1≤‖z‖):
    ‖powerDiag z kinM‖≤‖z‖^q ∧ ‖powerDiag z (fun a=> -kinM a)‖≤‖z‖^q ∧
      ‖powerDiag z (kinH d)‖≤‖z‖^q ∧ ‖powerDiag z (fun i=> -kinH d i)‖≤‖z‖^q:=by
  have Q0:(4:ℝ)≤(q:ℝ):=by exact_mod_cast Q.1
  have Qnat:4≤q:=Q.1
  have Q1:d/2+1≤(q:ℝ):=Q.2
  refine ⟨powerDiag_growth_nat z _ q Z kinM_im ?_,
    powerDiag_growth_nat z _ q Z (fun a=>by simp [kinM_im a]) ?_,
    powerDiag_growth_nat z _ q Z (kinH_real d) ?_,
    powerDiag_growth_nat z _ q Z (fun a=>by simp [kinH_real d a]) ?_⟩
  all_goals intro a; fin_cases a <;>norm_num [kinH,kinM,Complex.div_re,Complex.add_re,Complex.sub_re] <;> first | linarith | omega

theorem full_seed_inverse_adaptive {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(z:ℂ)(q:ℕ)
    (D:4<d)(Q:ChargeCap d q)(Z:1≤‖z‖)(N:det (S.matrix z⁻¹)≠0)(C:ℝ)
    (B:‖(S.matrix z⁻¹)⁻¹‖≤C):
    ‖(S.full z)⁻¹‖≤C*‖z‖^(2*q):=by
  have Z0:z≠0:=by intro J;rw [J,norm_zero] at Z;linarith
  have C0:0≤C:=(norm_nonneg _).trans B
  obtain ⟨M,_,_,H⟩:=kin_adaptive_diag z d q D Q Z
  rw [full_seed_inverse_factor S z Z0 N]
  calc
    _≤‖powerDiag z (fun a=> -kinH d a)‖*‖(S.matrix z⁻¹)⁻¹‖*‖powerDiag z kinM‖:=physical_norm_mul3 _ _ _
    _≤‖z‖^q*C*‖z‖^q:=by
      exact mul_le_mul (mul_le_mul H B (norm_nonneg _) (by positivity)) M (norm_nonneg _) (by positivity)
    _=_:=by rw [two_mul,pow_add];ring

theorem raw_adaptive_defect {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(u:ℂ)(HU:High B.radius u):
    ‖S.full (u-I/2)-U (physicalPChart p u) (physicalRChart r u)*S.full (u+I/2)‖≤B.cap/‖u‖^(4*q+9):=by
  have U0:‖u‖≠0:=by linarith [high_norm _ _ HU]
  have C0:0≤B.cap:=by linarith [B.cap_one]
  have Ui:1/2<u.im:=by linarith [HU.1]
  obtain ⟨_,A,C,_⟩:=kin_adaptive_diag u d q D Q (high_norm _ _ HU)
  rw [S.physical_defect_factor u Ui (N u⁻¹)]
  calc
    _≤‖powerDiag u (fun a=> -kinM a)‖*‖u⁻¹^(2*adaptiveOrder q+1) • S.correctedResidual u⁻¹‖*‖powerDiag u (kinH d)‖:=
      physical_norm_mul3 _ _ _
    _≤‖u‖^q*((‖u‖^(2*adaptiveOrder q+1))⁻¹*B.cap)*‖u‖^q:=by
      rw [norm_smul,norm_pow,norm_inv,inv_pow]
      exact mul_le_mul
        (mul_le_mul A (mul_le_mul_of_nonneg_left (B.remBound _ (high_reciprocal _ B.radius_pos _ HU)) (by positivity))
          (by positivity) (by positivity)) C (by positivity) (by positivity)
    _=_:=by
      rw [show 2*adaptiveOrder q+1=q+q+(4*q+9) by unfold adaptiveOrder;omega,pow_add,pow_add]
      field_simp <;>ring

theorem adaptive_defect_bound {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    ‖normalizedDefect (physicalPChart p) (physicalRChart r) S.full z‖≤B.cap^2/‖z‖^(2*q+9):=by
  let u:=z+I/2
  have Eq:u=z+((1/2:ℝ):ℂ)*I:=by unfold u;push_cast;ring
  have V:High B.radius u:=by rw [Eq];exact high_up _ _ Z _ (by norm_num)
  have ZU:‖z‖≤‖u‖:=by rw [Eq];exact upper_up_norm z (by linarith [Z.1]) _ (by norm_num)
  have C0:0≤B.cap:=by linarith [B.cap_one]
  have Z0:0<‖z‖:=by linarith [high_norm _ _ Z]
  have Eqm:u-I/2=z:=by unfold u;ring
  have Eqp:u+I/2=z+I:=by unfold u;ring
  have H:=raw_adaptive_defect S B D Q N u V
  rw [Eqm,Eqp] at H
  have H0:det (S.full z)≠0:=high_full_seed_det S B z Z
  rw [actual_seed_defect_identity S z H0,norm_neg]
  have J:=full_seed_inverse_adaptive S z q D Q (high_norm _ _ Z)
    (B.invBound _ (high_reciprocal _ B.radius_pos _ Z)).1 B.cap
    (B.invBound _ (high_reciprocal _ B.radius_pos _ Z)).2
  calc
    _≤‖(S.full z)⁻¹‖*‖S.full z-U (physicalPChart p u) (physicalRChart r u)*S.full (z+I)‖:=norm_mul_le _ _
    _≤(B.cap*‖z‖^(2*q))*(B.cap/‖u‖^(4*q+9)):=mul_le_mul J H (norm_nonneg _) (by positivity)
    _≤(B.cap*‖z‖^(2*q))*(B.cap/‖z‖^(4*q+9)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left C0 (by positivity) (pow_le_pow_left₀ (norm_nonneg _) ZU _)
    _=_:=by
      rw [show 4*q+9=2*q+(2*q+9) by omega,pow_add]
      field_simp <;>ring

#print axioms adaptive_defect_bound
end AdS5CFT4.Perturbative.QSC.MixedQ

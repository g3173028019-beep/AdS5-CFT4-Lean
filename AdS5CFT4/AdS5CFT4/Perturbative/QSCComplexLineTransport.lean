import AdS5CFT4.Perturbative.QSCComplexLineLimit

/-! Verify that the entire parameter response is
the genuine normalized physical mixed-Q solution:
the literal finite seed transfer limit has the
actual QQ update and the correct nonzero physical
determinant at every regular upper rapidity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter Set Metric
open scoped Matrix.Norms.Operator Topology

theorem ComplexLineSeeds.limitAt {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(u:ℂ):
    Tendsto (fun n=>ComplexLineSeeds.finite S z n u) atTop (𝓝 (ComplexLineSeeds.limit S z u)):=
  (ComplexLineSeeds.uniformDisk S z Z ‖u‖).tendsto_at (by simp [mem_closedBall,dist_eq_norm])

theorem ComplexLineSeeds.finite_step {T:LaurentLine}{k:ℕ}(S:ComplexLineSeeds T k)(z u:ℂ)(n:ℕ):
    ComplexLineSeeds.finite S z (n+1) u=
      zTransfer (T.P u) (T.R u) z*ComplexLineSeeds.finite S (z+I) n u:=by
  unfold ComplexLineSeeds.finite
  rw [zChain_first,rising_succ,rising_translate,Matrix.mul_assoc,rising_succ]

theorem ComplexLineSeeds.limitTransport {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(u:ℂ):
    ComplexLineSeeds.limit S z u=zTransfer (T.P u) (T.R u) z*ComplexLineSeeds.limit S (z+I) u:=by
  have Z1:0<(z+I).im:=by simp [Complex.add_im];linarith
  have H: Tendsto (fun n:ℕ=>ComplexLineSeeds.finite S z (n+1) u) atTop
      (𝓝 (ComplexLineSeeds.limit S z u)):=(ComplexLineSeeds.limitAt S z Z u).comp (tendsto_add_atTop_nat 1)
  have J:= (ComplexLineSeeds.limitAt S (z+I) Z1 u).const_mul (zTransfer (T.P u) (T.R u) z)
  exact tendsto_nhds_unique H (J.congr (fun n=>(ComplexLineSeeds.finite_step S z u n).symm))

theorem ComplexLineSeeds.limitDet {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(u:ℂ):
    det (ComplexLineSeeds.limit S z u)=det (kinLeading (kinInputA T.d) T.d):=by
  let C:=ComplexLineSeeds.at S u
  have E0:∀w, T.R u w⬝ᵥT.P u w=0:=fun w=>chiAction_null _
  have D(n:ℕ):det (ComplexLineSeeds.finite S z n u)=det (C.matrix (rising z n)⁻¹):=by
    unfold ComplexLineSeeds.finite
    rw [det_mul,actual_zChain_det _ _ _ (fun n=>E0 _),one_mul]
    have W:0<(rising z n).im:=by rw [rising_im];positivity
    exact C.full_det _ (upper_nonzero _ W)
  have F:Tendsto (fun n=>det (ComplexLineSeeds.finite S z n u)) atTop
      (𝓝 (det (ComplexLineSeeds.limit S z u))):=
    (show Continuous (fun M:Mat4=>det M) from continuous_id.matrix_det).continuousAt.tendsto.comp
      (ComplexLineSeeds.limitAt S z Z u)
  have A:Tendsto (fun n:ℕ=>(rising z n)⁻¹) atTop (𝓝 0):=by
    have H:Tendsto (fun n:ℕ=>(z.im+(n:ℝ))) atTop atTop:=tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have V:Tendsto (fun n:ℕ=>‖rising z n‖) atTop atTop:=
      tendsto_atTop_mono (fun n=>by rw [←rising_im]; exact (le_abs_self _).trans (abs_im_le_norm _)) H
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    exact tendsto_inv_atTop_zero.comp V
  have J:= (show Continuous (fun M:Mat4=>det M) from continuous_id.matrix_det).continuousAt.tendsto.comp
    (C.matrix_continuousAt.tendsto.comp A)
  rw [C.leading,T.pLeading] at J
  exact tendsto_nhds_unique F (J.congr (fun n=>(D n).symm))

theorem ComplexLineSeeds.limitNonzero {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(u:ℂ):
    det (ComplexLineSeeds.limit S z u)≠0:=by
  rw [ComplexLineSeeds.limitDet S z Z u]
  exact kin_leading_det _ _ T.d T.dLow T.dHigh (kinInputA_products T.d)

#print axioms ComplexLineSeeds.limitTransport
#print axioms ComplexLineSeeds.limitNonzero
end AdS5CFT4.Perturbative.QSC.MixedQ

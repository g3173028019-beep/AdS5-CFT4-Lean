import AdS5CFT4.Perturbative.QSCOmegaPhasePhysical
import AdS5CFT4.Perturbative.QSCAlphaPhase

/-! Genuine analytic normalized Konishi real-source cut. Both
bank Q functions obey the reflected same-bank phase of the
actual original mixed gauge after symplectic normalization.
Its measured asymptotic moment has an anti-linear reality
condition with the essential minus sign from the I/2 measure. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open scoped ComplexConjugate Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

theorem analyticBank_flip(g:ℝ)(f:Fin 4→ℂ→ℂ)(R:LaurentReality kinRealitySign f)(b:Bool)(t:ℝ):
    analyticBankP g f b (-t)=(fun a=>rowFlip kinRealitySign a*conj (analyticBankP g f b t a)):=by
  funext a
  change laurentAtRoot f (bankRoot g b (-t)) a=
    rowFlip kinRealitySign a*conj (laurentAtRoot f (bankRoot g b t) a)
  rw [actual_bank_flip,laurent_root_flip _ _ kinRealitySigns.1 R]

theorem normalized_downQ_reflect(r:Vec4)(Q:Mat4)(d:ℝ)(i:Fin 4):
    downQ (fun a=>rowFlip kinRealitySign a*conj (r a))
      (diagonal (rowFlip kinRealitySign)*conjMat Q*diagonal (pairedColumnFlip d)) i=
      pairedColumnFlip d i*conj (downQ r Q i):=by
  unfold downQ
  simp only [Pi.neg_apply,vecMul,dotProduct,map_neg,map_sum,map_mul,mul_diagonal,diagonal_mul,conjMat]
  have J(a:Fin 4):
      rowFlip kinRealitySign a*conj (r a)*(rowFlip kinRealitySign a*conj (Q a i)*pairedColumnFlip d i)=
        pairedColumnFlip d i*(conj (r a)*conj (Q a i)):=by
    calc
      _=(rowFlip kinRealitySign a*rowFlip kinRealitySign a)*
        (pairedColumnFlip d i*(conj (r a)*conj (Q a i))):=by ring
      _=_:=by rw [rowFlip_square kinRealitySign kinRealitySigns.1,one_mul]
  simp_rw [J]
  rw [←Finset.mul_sum]
  ring

theorem normalized_real_cut(g d:ℝ)(f:Fin 4→ℂ→ℂ)(T:NormalizedPhysicalTrial g d f)
    (R:LaurentReality kinRealitySign f)
    (M:∀z,0<z.im→T.mixed.Q (upperFlip z)=
      diagonal (rowFlip kinRealitySign)*conjMat (T.mixed.Q z)*diagonal (pairedColumnFlip d))
    (b:Bool)(t:ℝ)(i:Fin 4):
    analyticCutQRaw g f T.mixed.Q b (-t) i=
      pairedColumnFlip d i*conj (analyticCutQRaw g f T.mixed.Q b t i):=by
  unfold analyticCutQRaw
  rw [analyticBank_flip g f R b t,chi_conj_reality kinRealitySign kinRealitySigns]
  have H:upperFlip ((t:ℂ)+I/2)=((-t:ℝ):ℂ)+I/2:=by
    rw [upperFlip_half];simp [upperFlip]
  rw [←H,M _ (by norm_num [Complex.add_im,Complex.div_im])]
  exact normalized_downQ_reflect _ _ d i

theorem omega_moment_reflected(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(s:Vec4)
    (Q:∀t i,q (-t) i=s i*conj (q t i))(J:∀t i,qt (-t) i=s i*conj (qt t i))(i j:Fin 4):
    Omega.momentMatrix g q qt i j= -s i*s j*conj (Omega.momentMatrix g q qt i j):=by
  unfold Omega.momentMatrix Omega.sourceMoment
  have K:Omega.rapiditySegment g=AdS5CFT4.Perturbative.QSC.Gluing.cutInterval g:=rfl
  rw [K]
  conv_lhs=>rw [←cut_integral_reflect g G (Omega.cutWedge q qt i j)]
  have E(t:ℝ):Omega.cutWedge q qt i j (-t)=s i*s j*conj (Omega.cutWedge q qt i j t):=by
    unfold Omega.cutWedge
    rw [Q,J,Q,J,map_sub,map_mul,map_mul]
    ring
  simp_rw [E]
  rw [integral_const_mul,integral_conj,map_mul,show conj (I/2)= -I/2 by simp [div_eq_mul_inv,conj_two_actual]]
  ring

theorem normalized_real_moment(g d:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(T:NormalizedPhysicalTrial g d f)
    (R:LaurentReality kinRealitySign f)
    (M:∀z,0<z.im→T.mixed.Q (upperFlip z)=
      diagonal (rowFlip kinRealitySign)*conjMat (T.mixed.Q z)*diagonal (pairedColumnFlip d))
    (i j:Fin 4):
    let J:=Omega.momentMatrix g (analyticCutQRaw g f T.mixed.Q false)
      (analyticCutQRaw g f T.mixed.Q true)
    J i j= -pairedColumnFlip d i*pairedColumnFlip d j*conj (J i j):=
  omega_moment_reflected g G _ _ _ (normalized_real_cut g d f T R M false)
    (normalized_real_cut g d f T R M true) i j

#print axioms normalized_real_cut
#print axioms normalized_real_moment
end AdS5CFT4.Perturbative.QSC.MixedQ

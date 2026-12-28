import AdS5CFT4.Perturbative.QSCKonishiTrueCutQ

/-! True asymptotic Q_i of the constructed finite-g
trial, not just the mixed matrix. The leading R
contraction of every actual eigenvector equals 1,
so every physical down-index Q_i has normalized limit
−1 on every sufficiently high vertical ray. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter BigOperators
open scoped Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem projectedQ_normalized(d:ℝ)(R r:ℂ→Vec4)(q:ℂ→Mat4)
    (u:ℂ)(U:0<u.im)(A:R u=physicalRChart r u)(i:Fin 4):
    physicalQ R q u i/u^(kinH d i-1)=
      -(∑a:Fin 4,r u⁻¹ a*((1+(I/2)*u⁻¹)^(kinH d i-kinM a))*
        powerNormalized kinM (kinH d) (q (u+I/2)) (u+I/2) a i):=by
  have U0:u≠0:=upper_nonzero u U
  have Z:0<(u+I/2).im:=by simp [Complex.add_im];linarith
  have Z0:(u+I/2)≠0:=upper_nonzero _ Z
  unfold physicalQ upper
  rw [A]
  unfold physicalRChart
  simp only [Pi.neg_apply,vecMul,dotProduct,neg_div,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have H:q (u+I/2) a i=(u+I/2)^(kinH d i-kinM a)*
      powerNormalized kinM (kinH d) (q (u+I/2)) (u+I/2) a i:=by
    unfold powerNormalized
    exact (mul_div_cancel₀ _ (cpow_ne_zero_iff.mpr (Or.inl Z0))).symm
  rw [H,upper_shift_power u (I/2) _ U Z]
  have E:u^(kinM a-1)*u^(kinH d i-kinM a)=u^(kinH d i-1):=by
    rw [←cpow_add _ _ U0]
    congr 1
    ring
  field_simp [cpow_ne_zero_iff.mpr (Or.inl U0)]
  rw [←E]
  ring

theorem rising_half(z:ℂ)(n:ℕ):rising z n+I/2=rising (z+I/2) n:=by unfold rising;ring

theorem projectedQ_leading(d:ℝ)(D:4<d)(E:d<5)(R r:ℂ→Vec4)(q:ℂ→Mat4)(p0:Vec4)
    (B0:∀a,AnalyticAt ℂ (fun w=>r w a) 0)(P:∀a,p0 a*r 0 a=kinProducts d a)
    (z:ℂ)(Z:1<z.im)(A:∀n,R (rising z n)=physicalRChart r (rising z n))
    (B:Tendsto (fun n:ℕ=>powerNormalized kinM (kinH d) (q (rising (z+I/2) n)) (rising (z+I/2) n))
      atTop (𝓝 (kinLeading p0 d)))(i:Fin 4):
    Tendsto (fun n:ℕ=>physicalQ R q (rising z n) i/(rising z n)^(kinH d i-1))
      atTop (𝓝 (-1)):=by
  have W:=vertical_inverse_tendsto z 1 (show High 1 z from ⟨Z,by simpa using Z⟩)
  have J(a:Fin 4):Tendsto (fun n:ℕ=>powerNormalized kinM (kinH d)
      (q (rising z n+I/2)) (rising z n+I/2) a i) atTop (𝓝 (kinLeading p0 d a i)):=by
    have C:Continuous (fun M:Mat4=>M a i):=by fun_prop
    simpa only [Function.comp_def,rising_half] using C.continuousAt.tendsto.comp B
  have R0(a:Fin 4):Tendsto (fun n:ℕ=>r (rising z n)⁻¹ a) atTop
      (𝓝 (r 0 a)):= (B0 a).continuousAt.tendsto.comp W
  have M(a:Fin 4):Tendsto (fun n:ℕ=>(1+(I/2)*(rising z n)⁻¹)^(kinH d i-kinM a)) atTop (𝓝 1):=by
    have C:ContinuousAt (fun w:ℂ=>(1+(I/2)*w)^(kinH d i-kinM a)) 0:=
      (shifted_power_hasDeriv _ _).continuousAt
    simpa [Function.comp_def] using C.tendsto.comp W
  have V(a:Fin 4):Tendsto (fun n:ℕ=>r (rising z n)⁻¹ a*((1+(I/2)*(rising z n)⁻¹)^(kinH d i-kinM a))*
        powerNormalized kinM (kinH d) (q (rising z n+I/2)) (rising z n+I/2) a i)
      atTop (𝓝 (r 0 a*kinLeading p0 d a i)):=by
    simpa only [mul_one] using ((R0 a).mul (M a)).mul (J a)
  let L:=fun n:ℕ=> -(∑a:Fin 4,r (rising z n)⁻¹ a*((1+(I/2)*(rising z n)⁻¹)^(kinH d i-kinM a))*
        powerNormalized kinM (kinH d) (q (rising z n+I/2)) (rising z n+I/2) a i)
  have H:Tendsto L atTop (𝓝 (-(∑a:Fin 4,r 0 a*kinLeading p0 d a i))):=by
    unfold L
    simp only [Fin.sum_univ_four]
    exact ((((V 0).add (V 1)).add (V 2)).add (V 3)).neg
  rw [kin_leading_pair _ _ d D E P i] at H
  apply H.congr
  intro n
  have U:0<(rising z n).im:=by
    rw [rising_im]
    have V:0≤(n:ℝ):=by positivity
    linarith
  exact (projectedQ_normalized d R r q _ U (A n) i).symm

theorem trialQ_physical_definition {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c):
    physicalTrialQ T=physicalQ T.data.R T.mixed.Q:=by
  funext u
  have H:=congrFun T.actualR u
  change downQ (chiAction (laurentP g (trialLaurent g d c) u)) (T.mixed.Q (u+I/2))=
    downQ (T.data.R u) (T.mixed.Q (u+I/2))
  rw [H]

theorem actual_trialQ_leading {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)
    (D:4<d)(E:d<5)(z:ℂ)(Z:1<z.im)(A:Above T.data.asymHeight z)
    (B:Above T.mixed.asymHeight (z+I/2))(i:Fin 4):
    Tendsto (fun n:ℕ=>physicalTrialQ T (rising z n) i/(rising z n)^(kinH d i-1))
      atTop (𝓝 (-1)):=by
  rw [trialQ_physical_definition T]
  exact projectedQ_leading d D E T.data.R T.data.reducedR T.mixed.Q (T.data.reducedP 0)
    T.data.evenR.2 T.data.leadingProducts z Z (fun n=>T.data.asymR _ (above_rising _ _ A n))
    (T.mixed.commonLeading _ B) i

#print axioms projectedQ_normalized
#print axioms actual_trialQ_leading
end AdS5CFT4.Perturbative.QSC.MixedQ

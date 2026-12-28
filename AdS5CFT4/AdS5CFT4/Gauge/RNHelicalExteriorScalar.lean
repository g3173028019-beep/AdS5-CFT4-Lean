import AdS5CFT4.Gauge.RNHelicalExteriorPositive
/-! Actual weighted radial energy of the two diagonalized normal
curl amplitudes. The u² field shape is the normalizable UV branch
of NOP Eq.(4.19). Reuse the genuine positive-work theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelicalExterior
open Real Complex Filter Set KIAll.General
open scoped Topology ComplexConjugate
abbrev UP:=KIAll.UP
def P(q k:ℝ)(hk:k≠0):KICharged.Parameters:=
  KICharged.actualParams (k^2) (q^2) (sq_pos_of_ne_zero hk) (sq_nonneg q)
theorem charge_id(q k:ℝ)(hk:k≠0):KICharged.A (P q k hk)=q^2:=
  KICharged.actual_A (sq_pos_of_ne_zero hk) (sq_nonneg q)
theorem lapse_id(q k:ℝ)(hk:k≠0)(u:ℝ):KICharged.black (P q k hk) u=B q u:=
  KICharged.actual_horizon_normalized (sq_pos_of_ne_zero hk) (sq_nonneg q) u
theorem Bpos(q k:ℝ)(hk:k≠0)(hA:q^2<2){u:ℝ}(hu:u∈exterior):0<B q u:=by
  rw [←lapse_id q k hk]
  exact KICharged.black_pos _ (by rwa [charge_id]) hu
def aw(q u:ℝ):ℝ:=1/(B q u*u^3)
def bw(q u:ℝ):ℝ:=u^3/B q u
def cw(k c u:ℝ):ℝ:=u^3*(k^2+u^2*c)
def canon(q:ℝ)(U DU:ℝ→ℂ)(u:ℝ):UP:=(U u,(B q u*u^3:ℝ)*DU u)
theorem actual_canonical(q k c:ℝ)(hk:k≠0)(hA:q^2<2){s:ℂ}{U DU:ℝ→ℂ}
    (J:∀u∈exterior,HasDerivAt U (DU u) u)
    (F:∀u∈exterior,DifferentiableAt ℝ DU u)
    (E:∀u∈exterior,diagonal q k c u s (U u) (DU u) (deriv DU u)=0):
    Solves (aw q) (bw q) (cw k c) s (canon q U DU):=by
  intro u hu
  have N: (B q u:ℂ)≠0:=ofReal_ne_zero.mpr (Bpos q k hk hA hu).ne'
  have U0:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.1.ne'
  have D1:HasDerivAt U ((aw q u:ℝ)*(canon q U DU u).2) u:=by
    apply (J u hu).congr_deriv
    unfold aw canon;push_cast;field_simp [N,U0]
  have D2:HasDerivAt (fun t=>(B q t*t^3:ℝ)*DU t)
      (((bw q u:ℝ)*s^2+(cw k c u:ℝ))*U u) u:=by
    apply (((Bjet q u).fun_mul (hasDerivAt_pow 3 u)).ofReal_comp.fun_mul
      (F u hu).hasDerivAt).congr_deriv
    have R:=E u hu
    unfold diagonal base at R
    unfold bw cw
    push_cast at *
    norm_num at *
    field_simp [N,U0] at R ⊢
    linear_combination R
  exact D1.prodMk D2
theorem actual_work_UV(q k:ℝ)(hk:k≠0){U DU:ℝ→ℂ}{V0:ℂ}
    (F:Tendsto U (𝓝[>] 0) (𝓝 V0))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)^3*DU u) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun u=>KIAll.workC (canon q U DU u)) (𝓝[>] 0) (𝓝 0):=by
  have H:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:=KICharged.black_limit (P q k hk) H
  simp only [lapse_id] at C
  have J:Tendsto (fun u=>(canon q U DU u).2) (𝓝[>] 0) (𝓝 0):=by
    simpa [canon,mul_assoc] using C.mul D
  have G:=Complex.continuous_conj.continuousAt.tendsto.comp F
  simpa [Function.comp_def,KIAll.workC,canon] using G.mul J
theorem actual_work_IR(q k:ℝ)(hk:k≠0)(hA:q^2<2){s:ℂ}(hs:0<s.re)
    {U DU:ℝ→ℂ}{Qh Dh:ℂ}
    (Q:Tendsto (KICharged.EFfield (P q k hk) s U) (𝓝[<] 1) (𝓝 Qh))
    (D:Tendsto (KICharged.EFderiv (P q k hk) s U DU) (𝓝[<] 1) (𝓝 Dh)):
    Tendsto (fun u=>KIAll.workC (canon q U DU u)) (𝓝[<] 1) (𝓝 0):=by
  let PP:=P q k hk
  have hP:KICharged.A PP<2:=by unfold PP;rwa [charge_id]
  have C:=KICharged.clock_decay PP hP hs
  have H:Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have L:=KICharged.black_limit PP H
  rw [KICharged.black_one] at L
  simp only [ofReal_zero] at L
  have V:Tendsto (fun u:ℝ=>(u:ℂ)^3) (𝓝[<] 1) (𝓝 1):=by
    have U:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[<] 1) (𝓝 1):=by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp H
    simpa using U.pow 3
  have U0:Tendsto U (𝓝[<] 1) (𝓝 0):=by
    have T:=C.mul Q
    simp only [zero_mul] at T
    apply T.congr
    intro u
    unfold KICharged.EFfield
    rw [←mul_assoc,KICharged.clock_inverse,one_mul]
  have X:Tendsto (fun u=>KICharged.clock PP (-s) u*((u:ℂ)^3*
        ((KICharged.black PP u:ℂ)*KICharged.EFderiv PP s U DU u-s*KICharged.EFfield PP s U u)))
      (𝓝[<] 1) (𝓝 0):=by
    simpa only [zero_mul] using C.mul (V.mul ((L.mul D).sub (Q.const_mul s)))
  have J:Tendsto (fun u=>(canon q U DU u).2) (𝓝[<] 1) (𝓝 0):=by
    apply X.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))]
      with u hx hu
    have E:((KICharged.black PP u:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (KICharged.black_pos PP hP ⟨hu,hx⟩).ne'
    have row:(KICharged.black PP u:ℂ)*KICharged.EFderiv PP s U DU u-
        s*KICharged.EFfield PP s U u=
        KICharged.clock PP s u*((KICharged.black PP u:ℂ)*DU u):=by
      unfold KICharged.EFderiv KICharged.EFfield
      field_simp [E];ring
    rw [row]
    unfold canon
    push_cast
    rw [show KICharged.black PP u=B q u from lapse_id q k hk u]
    have C0:=KICharged.clock_inverse PP s u
    linear_combination (u:ℂ)^3*(B q u:ℂ)*DU u*C0
  have G:Tendsto (fun u=>conj (U u)) (𝓝[<] 1) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp U0
  simpa [KIAll.workC,canon] using G.mul J
theorem diagonal_no_growth(q k c:ℝ)(hk:k≠0)(hA:q^2<2){s:ℂ}(hs:0<s.re)
    {U DU:ℝ→ℂ}{V0 Qh Dh:ℂ}
    (J:∀u∈exterior,HasDerivAt U (DU u) u)
    (F:∀u∈exterior,DifferentiableAt ℝ DU u)
    (E:∀u∈exterior,diagonal q k c u s (U u) (DU u) (deriv DU u)=0)
    (Pos:∀u∈exterior,0<k^2+u^2*c)
    (UV:Tendsto U (𝓝[>] 0) (𝓝 V0))
    (UVd:Tendsto (fun u:ℝ=>(u:ℂ)^3*DU u) (𝓝[>] 0) (𝓝 0))
    (IR:Tendsto (KICharged.EFfield (P q k hk) s U) (𝓝[<] 1) (𝓝 Qh))
    (IRd:Tendsto (KICharged.EFderiv (P q k hk) s U DU) (𝓝[<] 1) (𝓝 Dh)):
    ∀u∈exterior,U u=0:=by
  have N:=no_growth hs (actual_canonical q k c hk hA J F E)
    (fun u hu=>one_div_pos.mpr (mul_pos (Bpos q k hk hA hu) (pow_pos hu.1 _)))
    (fun u hu=>div_pos (pow_pos hu.1 _) (Bpos q k hk hA hu))
    (fun u hu=>(mul_pos (pow_pos hu.1 _) (Pos u hu)).le)
    (actual_work_UV q k hk UV UVd) (actual_work_IR q k hk hA hs IR IRd)
  intro u hu
  exact congrArg Prod.fst (N u hu)
#print axioms actual_canonical
#print axioms actual_work_IR
#print axioms diagonal_no_growth
end AdS5CFT4.Gauge.RNHelicalExterior

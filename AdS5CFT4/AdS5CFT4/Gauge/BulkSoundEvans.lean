import AdS5CFT4.Gauge.BulkSoundResolvent

/-! # Regularity and leading derivatives of the genuine scalar Evans moment

Both independent frequency and speed variables enter the complex Banach
resolvent holomorphically. In particular the UV solvability moment is
not a phenomenological hydrodynamic polynomial. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Real Set Filter MeasureTheory
open ShearVolterra (Seg clip)
open scoped Topology ContDiff
private instance : IsBoundedSMul ℂ EndS := IsBoundedSMul.of_norm_smul_le
  (fun c X=>ContinuousLinearMap.opNorm_smul_le c X)
abbrev sm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : Params) (K : Params→F) :=
  ContDiffAt ℂ ω K p

private theorem den_sm (z : Params) : sm z (fun p=>den p.2) := by unfold sm den alpha con;fun_prop
private theorem inv_sm {z : Params} (h : IsUnit (den z.2)) : sm z (fun p=>invDen p.2) :=
  (analyticAt_inverse (𝕜:=ℂ) h.unit).contDiffAt.comp z (den_sm z)
theorem weights {z : Params} (h : IsUnit (den z.2)) :
    sm z (fun p=>w1 p.2) ∧ sm z (fun p=>w2 p.2) ∧ sm z (fun p=>w3 p.2) := by
  have ih : ContDiffAt ℂ ω (fun p : Params=>invDen p.2) z := inv_sm h
  unfold sm w1 w2 w3 rMap con;constructor;fun_prop
  constructor <;> fun_prop
theorem op_regular {z : Params} (h : IsUnit (den z.2)) :
    sm z (fun p=>vFun p.2 p.1) ∧ sm z (fun p=>project p.2) ∧ sm z (fun p=>iter p.2 p.1) := by
  obtain ⟨h1,h2,h3⟩:=weights h
  have a:=den_sm z
  unfold sm at h1 h2 h3 a ⊢
  have v : ContDiffAt ℂ ω (fun p : Params=>vFun p.2 p.1) z := by unfold vFun lead alpha;fun_prop
  have b : ContDiffAt ℂ ω (fun p : Params=>bFun p.2 p.1) z := by unfold bFun;fun_prop
  have j : ContDiffAt ℂ ω (fun p : Params=>project p.2) z := by unfold project;fun_prop
  exact ⟨v,j,by unfold iter;fun_prop⟩
set_option maxHeartbeats 700000 in
theorem good_near {z : Params} (hz : good z.2 z.1) : ∀ᶠ p : Params in 𝓝 z,good p.2 p.1 := by
  have r := (op_regular hz.1).2.2
  have i : ContDiffAt ℂ ω (fun p : Params=>(1:EndS)-iter p.2 p.1) z := contDiffAt_const.sub r
  exact ((den_sm z).continuousAt.tendsto.eventually ((Units.isOpen (R:=S)).mem_nhds (show den z.2∈{x:S|IsUnit x} from hz.1))).and
    (i.continuousAt.tendsto.eventually ((Units.isOpen (R:=EndS)).mem_nhds (show (1:EndS)-iter z.2 z.1∈{x:EndS|IsUnit x} from hz.2)))

theorem actual_regular {z : Params} (hz : good z.2 z.1) :
    sm z (fun p=>solveD p.2 p.1) ∧ sm z (fun p=>profile p.2 p.1) ∧
    sm z (fun p=>h1 p.2 p.1) ∧ sm z (fun p=>h2 p.2 p.1) ∧ sm z (fun p=>h3 p.2 p.1) := by
  obtain ⟨v,j,r⟩:=op_regular hz.1
  obtain ⟨a,b,c⟩:=weights hz.1
  unfold sm at v j r a b c ⊢
  have k : ContDiffAt ℂ ω (fun p : Params=>(1:EndS)-iter p.2 p.1) z := contDiffAt_const.sub r
  have iu : IsUnit ((1:EndS)-iter z.2 z.1) := hz.2
  have iv0 : ContDiffAt ℂ ω (@Ring.inverse EndS _) (↑iu.unit:EndS) := (analyticAt_inverse (A:=EndS) (𝕜:=ℂ) iu.unit).contDiffAt
  rw [iu.unit_spec] at iv0
  have iv := iv0.comp z k
  have d : ContDiffAt ℂ ω (fun p : Params=>solveD p.2 p.1) z := iv.clm_apply (j.clm_apply v)
  have y : ContDiffAt ℂ ω (fun p : Params=>profile p.2 p.1) z := by unfold profile;fun_prop
  refine ⟨d,y,?_,?_,?_⟩ <;> simp only [h1,h2,h3] <;> fun_prop

theorem center_moment {c : ℂ} (hs : c^2=1/3) : h1 c 0= -1/8 := by
  rw [h1,(center_actual hs).2.1,mul_one,moment_integral]
  let W:=fun t : ℝ=>(t:ℂ)^2-2
  let P:=fun t : ℝ=>(-1/2:ℂ)*(W t)⁻¹-(1/2:ℂ)*(W t)⁻¹^2
  have bn (t : ℝ) (h : t∈Icc (0:ℝ) 1) : W t≠0 := by
    unfold W;exact_mod_cast (show t^2-2≠0 by nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)])
  have eqw (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : extn (w1 c) t=(t:ℂ)*(W t)⁻¹^3 := by
    let x : Seg:=⟨t,ht⟩
    rw [show t=(x:ℝ) by rfl,ext_val];change (t:ℂ)*(invDen c x)^3=_
    rw [iv_val (sound_good hs).1];unfold W g;change _*((3*c^2+(t:ℂ)^2-3)⁻¹)^3=_
    rw [hs];dsimp [x];ring_nf
  have der (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      HasDerivAt P ((t:ℂ)^2*extn (w1 c) t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have wd : HasDerivAt W (2*(t:ℂ)) t := by
      have o : HasDerivAt (fun v : ℝ=>(v:ℂ)) (1:ℂ) t := (hasDerivAt_id' t).ofReal_comp
      convert ((o.pow 2).sub_const 2) using 1 <;> first | rfl | ring
    have vi:=wd.inv (bn t ht)
    convert (vi.const_mul (-1/2:ℂ)).sub ((vi.pow 2).const_mul (1/2:ℂ)) using 1 <;> try rfl
    rw [eqw t ht]
    change (t:ℂ)^2*((t:ℂ)*(W t)⁻¹^3)=(-1/2:ℂ)*(-(2*t)/(W t)^2)-(1/2:ℂ)*(2*(W t)⁻¹^1*(-(2*t)/(W t)^2))
    generalize he : W t=v at *
    have nz : v≠0 := he ▸ bn t ht
    field_simp [nz];rw [←he];unfold W;ring
  have i : IntervalIntegrable (fun t : ℝ=>(t:ℂ)^2*extn (w1 c) t) volume 0 1 :=
    ((Complex.continuous_ofReal.pow 2).mul (ext_cont _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der i];norm_num [P,W]

#print axioms actual_regular
#print axioms center_moment
end AdS5CFT4.Gauge.BulkSound

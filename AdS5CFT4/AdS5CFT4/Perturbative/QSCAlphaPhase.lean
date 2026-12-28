import AdS5CFT4.Perturbative.QSCKonishiCutReality
import AdS5CFT4.Perturbative.QSCParameterCutIntegral
import AdS5CFT4.Perturbative.QSCGluingActualPacket

/-! For the genuine continuum least-squares objective on
a symmetric cut, the reflection phases fix the common
optimal complex constant even away from a zero of the
loss: α=exp(iπΔ/2) times a real number. This is a
reduction of one real nonlinear fit parameter, not an
assumption that the fit succeeds. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter Set MeasureTheory
open AdS5CFT4.Perturbative.QSC.Gluing
open scoped ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

theorem cut_integral_reflect(g:ℝ)(G:0<g)(F:ℝ→ℂ):
    (∫ t in cutInterval g,F (-t))=∫t in cutInterval g,F t:=by
  unfold cutInterval
  have L:-2*g≤2*g:=by linarith
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le L,←intervalIntegral.integral_of_le L,
    intervalIntegral.integral_comp_neg]
  congr 1 <;>ring

theorem overlap_reflect_phase(g:ℝ)(G:0<g)(b f:ℝ→ℂ)(a c:ℂ)
    (B:∀t,b (-t)=c*conj (b t))(F:∀t,f (-t)=a*conj (f t)):
    overlap g b f=(a*conj c)*conj (overlap g b f):=by
  unfold overlap
  conv_lhs =>rw [←cut_integral_reflect g G (fun t=>conj (b t)*f t)]
  change (∫ t in cutInterval g,conj (b (-t))*f (-t))=_
  simp_rw [B,F,map_mul,conj_conj]
  have J(t:ℝ):conj c*b t*(a*conj (f t))=(a*conj c)*conj (conj (b t)*f t):=by simp;ring
  simp_rw [J]
  rw [integral_const_mul,integral_conj]

theorem phase_conj_inv(e:ℂ)(R:conj e=e):conj (physPhase e)=(physPhase e)⁻¹:=by
  unfold physPhase
  rw [←Complex.exp_conj,map_mul,map_mul,conj_ofReal,conj_I,R,←Complex.exp_neg]
  congr 1
  ring

theorem physPhase_ne(e:ℂ):physPhase e≠0:=Complex.exp_ne_zero _

theorem physPhase_unit(e:ℂ)(R:conj e=e):physPhase e*conj (physPhase e)=1:=by
  rw [phase_conj_inv _ R,mul_inv_cancel₀ (physPhase_ne e)]

theorem col_phase_product(d:ℝ):colFlip d 0*conj (colFlip d 2)=(physPhase ((d:ℂ)/2))^2:=by
  change (-physPhase ((d:ℂ)/2))*conj (-physPhase (-(d:ℂ)/2))=_
  have A:conj (-(d:ℂ)/2)=-(d:ℂ)/2:=by simp [div_eq_mul_inv,conj_two_actual]
  rw [map_neg,phase_conj_inv _ A,neg_mul_neg]
  have J:physPhase (-(d:ℂ)/2)=(physPhase ((d:ℂ)/2))⁻¹:=by
    unfold physPhase
    rw [←Complex.exp_neg]
    congr 1;ring
  rw [J,inv_inv,pow_two]

theorem complex_phase_real(α p:ℂ)(P:p*conj p=1)(H:α=p^2*conj α):
    ∃β:ℝ,α=p*(β:ℂ):=by
  let b:=conj p*α
  have B:conj b=b:=by
    have H0:=congrArg (fun x=>conj p*x) H
    change b=conj p*(p^2*conj α) at H0
    calc
      conj b=p*conj α:=by unfold b;rw [map_mul,conj_conj]
      _=(p*conj p)*(p*conj α):=by rw [P,one_mul]
      _=conj p*(p^2*conj α):=by ring
      _=b:=H0.symm
  have E:b=(b.re:ℂ):=by
    apply Complex.ext
    · simp
    · have J:=congrArg Complex.im B
      simp at J
      simp
      linarith
  refine ⟨b.re,?_⟩
  rw [←E]
  unfold b
  rw [←mul_assoc,P,one_mul]

theorem optimal_phase_from_profiles(g d:ℝ)(G:0<g)(A:CutGluePacket g)
    (F1:∀t,A.f1 (-t)=colFlip d 0*conj (A.f1 t))
    (F2:∀t,A.f2 (-t)=colFlip d 0*conj (A.f2 t))
    (B1:∀t,A.b1 (-t)=colFlip d 2*conj (A.b1 t))
    (B2:∀t,A.b2 (-t)=colFlip d 2*conj (A.b2 t)):
    ∃β:ℝ,A.alpha=physPhase ((d:ℂ)/2)*(β:ℂ):=by
  let k:=colFlip d 0*conj (colFlip d 2)
  let b1:=overlap g A.b1 A.f1
  let b2:=overlap g A.b2 A.f2
  let p:=physPhase ((d:ℂ)/2)
  have K:k=p^2:=col_phase_product d
  have U:b1=k*conj b1:=overlap_reflect_phase _ G _ _ _ _ B1 F1
  have V:b2=k*conj b2:=overlap_reflect_phase _ G _ _ _ _ B2 F2
  have H:gluingB g A.f1 A.b1 A.f2 A.b2=p^2*conj (gluingB g A.f1 A.b1 A.f2 A.b2):=by
    change b1+b2=p^2*conj (b1+b2)
    rw [←K,map_add,mul_add,←U,←V]
  have A0:A.alpha=p^2*conj A.alpha:=by
    unfold CutGluePacket.alpha optimalAlpha
    simp only [div_eq_mul_inv,map_mul,map_inv₀,conj_ofReal]
    calc
      _=(p^2*conj (gluingB g A.f1 A.b1 A.f2 A.b2))*(↑(gluingC g A.b1 A.b2):ℂ)⁻¹:=by rw [←H]
      _=_:=by ring
  have R:conj ((d:ℂ)/2)=(d:ℂ)/2:=by simp [div_eq_mul_inv,conj_two_actual]
  exact complex_phase_real A.alpha p (physPhase_unit _ R) A0

#print axioms overlap_reflect_phase
#print axioms optimal_phase_from_profiles
end AdS5CFT4.Perturbative.QSC.MixedQ

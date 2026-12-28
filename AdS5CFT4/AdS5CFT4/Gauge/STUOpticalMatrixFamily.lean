import AdS5CFT4.Gauge.STUOpticalMatrixOriginal
/-! Actual source-normalized analytic family on the full compact
exterior. Its horizon transfer tends to the exact independently
verified static STU transfer, removing the former BVP matching
assumption in the small-frequency absorption calculation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Complex Real Filter Set Matrix
open ShearVolterra (Seg)
open BulkSound (extn ext_val ext_cont)
open scoped Topology
def Smap(P:Params):Volterra.MS:=fun i j=>⟨fun u=>(S P (u:ℝ) i j:ℂ),
  continuous_ofReal.comp ((Scont P i j).comp continuous_subtypeVal)⟩
def seed(P:Params)(s:ℂ)(a:CV):CV:=Ring.inverse (Volterra.source (input P) s) a
def profile(P:Params)(s:ℂ)(a:CV):BV:=
  Volterra.act (Smap P) (Volterra.normalized (input P) s a)
theorem value_profile(P:Params)(s:ℂ)(a:CV)(u:Seg)(i:I):
    profile P s a i u=rawA P s (seed P s a) u i:=by
  unfold profile rawA cs cmat Matrix.mulVec dotProduct Wv
  rw [Volterra.act_apply]
  apply Finset.sum_congr rfl
  intro j _
  change (S P u i j:ℂ)*_=(S P u i j:ℂ)*_
  change (S P u i j:ℂ)*Volterra.family (input P) s (seed P s a) j u=_
  rw [←valueY]
theorem normalized_source(P:Params){s:ℂ}(H:IsUnit (Volterra.source (input P) s))(a:CV)(i:I):
    profile P s a i VectorShear.zero=a i:=by
  have E:=congrArg (fun v:CV=>v i) (Volterra.source_exact (input P) H a)
  rw [Volterra.read_apply] at E
  unfold profile
  rw [Volterra.act_apply]
  have X(j:I):Smap P i j VectorShear.zero=if i=j then 1 else 0:=by
    change (S P 0 i j:ℂ)=_
    rw [S_zero P];by_cases H:i=j <;> simp [Matrix.one_apply,H]
  simp only [X]
  simp [E]
theorem physical_convergence(P:Params)(a:CV):
    Tendsto (fun s=>profile P s a) (𝓝 0)
      (𝓝 (Volterra.act (Smap P) (Volterra.constV a))):=
  (Volterra.act (Smap P)).continuous.continuousAt.tendsto.comp (Volterra.convergence (input P) a)
theorem horizon_convergence(P:Params)(a:CV)(i:I):
    Tendsto (fun s=>profile P s a i VectorShear.one) (𝓝 0)
      (𝓝 ((cmat (S P 1)*ᵥa) i)):=by
  have E:Continuous (fun X:BV=>X i VectorShear.one):=
    (ContinuousMap.evalCLM ℂ VectorShear.one).continuous.comp (continuous_apply i)
  have L:=E.continuousAt.tendsto.comp (physical_convergence P a)
  simpa [Function.comp_def,Volterra.act_apply,Volterra.constant_apply,Smap,VectorShear.one,
    cmat,Matrix.mulVec,dotProduct] using L
theorem near_physical_family(P:Params):
    ∀ᶠ s:ℂ in 𝓝 0,Volterra.good (input P) s∧IsUnit (Volterra.source (input P) s):=
  (Volterra.near_zero (input P)).and (Volterra.near_unit_source (input P))
def actualMode(P:Params){s:ℂ}(hs:Volterra.good (input P) s)(a:CV):STURCurrentMode.EFMode P.Q P.h s where
  a:=rawA P s (seed P s a)
  da:=rawD P s (seed P s a)
  aj:=fun u hu i=>rawAjet P s (seed P s a) u i
  pj:=by
    intro u hu i
    let hseed:=seed P s a
    have J:=rawJjet P hs hseed hu i
    have E:(fun t=>STURCurrentMode.efMomentum P.Q P.h s (rawA P s hseed) (rawD P s hseed) t i)
        =ᶠ[𝓝 u](fun t=>rawJ P s hseed t i):=by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
      have L:=congrArg (fun X:CVector=>X i) (rawJ_identity P hs hseed ht)
      unfold STURCurrentMode.efMomentum at *
      unfold Kmat alphamat at L
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal] at L
      simpa [mul_assoc] using L.symm
    apply (J.congr_of_eventuallyEq E).congr_deriv
    unfold massmat alphamat STURCurrentMode.overlapC
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal]
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,b,mass,hseed]
    ring
theorem rawA_cont(P:Params)(s:ℂ)(a:CV)(i:I):Continuous (fun u=>rawA P s a u i):=
  continuous_iff_continuousAt.mpr (fun u=>(rawAjet P s a u i).continuousAt)
theorem rawD_cont(P:Params)(s:ℂ)(a:CV)(i:I):Continuous (fun u=>rawD P s a u i):=by
  have Yc(j:I):Continuous (fun u=>Wv P s a u j):=
    continuous_iff_continuousAt.mpr (fun u=>(Wvjet P s a u j).continuousAt)
  unfold rawD
  simp only [Pi.add_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  unfold cs cd cmat Wd
  exact ((((continuous_ofReal.comp (SDcont P i 0)).mul (Yc 0)).add
      ((continuous_ofReal.comp (SDcont P i 1)).mul (Yc 1))).add
      ((continuous_ofReal.comp (SDcont P i 2)).mul (Yc 2))).add
    ((((continuous_ofReal.comp (Scont P i 0)).mul (ext_cont _)).add
      ((continuous_ofReal.comp (Scont P i 1)).mul (ext_cont _))).add
      ((continuous_ofReal.comp (Scont P i 2)).mul (ext_cont _)))
theorem actual_source(P:Params){s:ℂ}(H:IsUnit (Volterra.source (input P) s))(a:CV)(i:I):
    rawA P s (seed P s a) 0 i=a i:=by
  change rawA P s (seed P s a) VectorShear.zero i=a i
  rw [←value_profile P s a VectorShear.zero i,normalized_source P H a i]
theorem actual_ingress(P:Params){s:ℂ}(hs:Volterra.good (input P) s)
    (H:IsUnit (Volterra.source (input P) s))(a:CV):
    ∃m:STURCurrentMode.EFMode P.Q P.h s,
      (∀i,m.a 0 i=a i)∧(∀i,Continuous (fun u=>m.a u i))∧
      (∀i,Continuous (fun u=>m.da u i))∧
      ∀i,m.a 1 i=profile P s a i VectorShear.one:=by
  refine ⟨actualMode P hs a,actual_source P H a,rawA_cont P s _,rawD_cont P s _,?_⟩
  intro i;exact (value_profile P s a VectorShear.one i).symm
#print axioms actual_ingress
#print axioms near_physical_family
#print axioms horizon_convergence
#print axioms actualMode
end AdS5CFT4.Gauge.STUOptical

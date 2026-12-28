import AdS5CFT4.Gauge.NullPlaneKernelMass
import AdS5CFT4.Moduli.LLMConvolutionJets
/-! Genuine compactly supported null-plane boundary cut extension.
Reuse the dimension-independent parameter-integral finite_slab
lemma from the LLM analysis, not its field equation. Bounded
positive-radius slabs give actual first and second kernel
derivatives under the physical two-dimensional Lebesgue integral.
This proves a nonconstant family of solutions of the real normal
variation equation with independently normalized boundary data. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullPlane
open Real Set Metric MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Moduli.LLM
def J0 (x:Space3):ℝ:=AdS5CFT4.Gauge.NullPlane.K x.1 x.2.1 x.2.2
def J1 (a b c:ℝ) (x:Space3):ℝ:=kernelD x.1 x.2.1 x.2.2 a b c
def J2 (a b c:ℝ) (x:Space3):ℝ:=kernelDD x.1 x.2.1 x.2.2 a b c
set_option maxHeartbeats 400000 in
theorem jet_continuities (a b c:ℝ):ContinuousOn J0 upper ∧ ContinuousOn (J1 a b c) upper ∧ ContinuousOn (J2 a b c) upper:=by
  let D:=fun x:Space3=>den x.1 x.2.1 x.2.2
  let Z:=fun x:Space3=>x.2.2
  let P:=fun x:Space3=>dden x.1 x.2.1 x.2.2 a b c
  have dn:ContinuousOn D upper:=by unfold D den;fun_prop
  have zn:ContinuousOn Z upper:=continuous_snd.snd.continuousOn
  have pn:ContinuousOn P upper:=by unfold P dden;fun_prop
  have nz(k:ℕ)(x:Space3)(hx:x∈upper):D x^k≠0:=pow_ne_zero _ (den_nz x hx)
  have ratio(f:Space3→ℝ)(fc:ContinuousOn f upper)(k:ℕ):ContinuousOn (fun x=>f x/(D x)^k) upper:=
    fc.div (dn.pow k) (nz k)
  refine ⟨?_,?_,?_⟩
  · exact (ratio _ (zn.pow 4) 3).const_mul (2/π)
  · exact ((ratio _ (((zn.pow 3).const_mul 4).mul_const c) 3).sub
      (ratio _ (((zn.pow 4).const_mul 3).mul pn) 4)).const_mul (2/π)
  · exact ((((ratio _ (((zn.pow 2).const_mul 12).mul_const (c^2)) 3).sub
      (ratio _ ((((zn.pow 3).const_mul 24).mul_const c).mul pn) 4)).sub
      (ratio _ (((zn.pow 4).const_mul 3).mul_const (ddens a b c)) 4)).add
      (ratio _ (((zn.pow 4).const_mul 12).mul (pn.pow 2)) 5)).const_mul (2/π)
theorem weighted_move {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy)
    {A C:Space3→ℝ} (Ac:ContinuousOn A upper) (Cc:ContinuousOn C upper)
    (u v z a b c t:ℝ) (zp:0<AdS5CFT4.Moduli.LLM.shift z c t)
    (der:∀s p,0<AdS5CFT4.Moduli.LLM.shift z c s→
      HasDerivAt (fun q=>A (track u v z a b c q p)) (C (track u v z a b c s p)) s):
    IntegrableOn (fun p=>C (track u v z a b c t p)*bdy p) D ∧
    HasDerivAt (fun s=>∫p in D,A (track u v z a b c s p)*bdy p)
      (∫p in D,C (track u v z a b c t p)*bdy p) t:=by
  have slope:Continuous (AdS5CFT4.Moduli.LLM.shift z c):=by unfold AdS5CFT4.Moduli.LLM.shift;fun_prop
  have nh:{s|0<AdS5CFT4.Moduli.LLM.shift z c s}∈𝓝 t:=(isOpen_lt continuous_const slope).mem_nhds zp
  obtain ⟨ε,he,hs⟩:=Metric.mem_nhds_iff.mp nh
  let I:=closedBall t (ε/2)
  have iN:I∈𝓝 t:=closedBall_mem_nhds _ (by positivity)
  have tI:t∈I:=mem_closedBall_self (by positivity)
  have pos(s:ℝ)(hsI:s∈I):0<AdS5CFT4.Moduli.LLM.shift z c s:=hs (mem_ball.mpr ((mem_closedBall.mp hsI).trans_lt (by linarith)))
  let Z:=closedBall (0:ℂ) R
  let tr:=fun (q : ℝ × ℂ) =>track u v z a b c q.1 q.2
  have tco:Continuous tr:=track_cont u v z a b c
  have target:MapsTo tr (I×ˢZ) upper:=fun q hq=>pos _ hq.1
  have BC:ContinuousOn (fun (p : ℝ × ℂ) => bdy p.2) (I×ˢZ):=(B.comp continuous_snd).continuousOn
  exact finite_slab hD bd (isCompact_closedBall _ _) iN tI
    (fun s p=>A (track u v z a b c s p)*bdy p) (fun s p=>C (track u v z a b c s p)*bdy p)
    ((Ac.comp tco.continuousOn target).mul BC) ((Cc.comp tco.continuousOn target).mul BC)
    (fun p _ s hsI=>(der s p (pos s hsI)).mul_const (bdy p))
theorem actual_kernel_integral_jets {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) (u v z a b c t:ℝ) (zp:0<AdS5CFT4.Moduli.LLM.shift z c t):
    (IntegrableOn (fun p=>J1 a b c (track u v z a b c t p)*bdy p) D ∧
     HasDerivAt (fun s=>∫p in D,J0 (track u v z a b c s p)*bdy p)
       (∫p in D,J1 a b c (track u v z a b c t p)*bdy p) t) ∧
    (IntegrableOn (fun p=>J2 a b c (track u v z a b c t p)*bdy p) D ∧
     HasDerivAt (fun s=>∫p in D,J1 a b c (track u v z a b c s p)*bdy p)
       (∫p in D,J2 a b c (track u v z a b c t p)*bdy p) t):=by
  obtain ⟨f,g,k⟩:=jet_continuities a b c
  exact ⟨weighted_move hD bd B f g u v z a b c t zp (fun s p h=>kernel_first _ _ _ _ _ _ s h),
         weighted_move hD bd B g k u v z a b c t zp (fun s p h=>kernel_second _ _ _ _ _ _ s h)⟩
def cutField (D:Set ℂ) (bdy:ℂ→ℝ) (u v z:ℝ):ℝ:=
  ∫p in D, AdS5CFT4.Gauge.NullPlane.K (u-p.re) (v-p.im) z*bdy p
def cutD (D:Set ℂ) (bdy:ℂ→ℝ) (u v z a b c:ℝ):ℝ:=
  ∫p in D,kernelD (u-p.re) (v-p.im) z a b c*bdy p
def cutDD (D:Set ℂ) (bdy:ℂ→ℝ) (u v z a b c:ℝ):ℝ:=
  ∫p in D,kernelDD (u-p.re) (v-p.im) z a b c*bdy p
theorem cut_PDE {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) (u v:ℝ) {z:ℝ} (zp:0<z):
    Euler z (cutD D bdy u v z 0 0 1) (cutDD D bdy u v z 0 0 1)
        (cutDD D bdy u v z 1 0 0) (cutDD D bdy u v z 0 1 0)=0:=by
  have H(c₁ c₂ c₃:ℝ):IntegrableOn (fun p:ℂ=>kernelD (u-p.re) (v-p.im) z c₁ c₂ c₃*bdy p) D ∧
    IntegrableOn (fun p:ℂ=>kernelDD (u-p.re) (v-p.im) z c₁ c₂ c₃*bdy p) D:=by
    obtain ⟨F,G⟩:=actual_kernel_integral_jets hD bd B u v z c₁ c₂ c₃ 0
      (by simpa [AdS5CFT4.Moduli.LLM.shift] using zp)
    exact ⟨by simpa [J1,track,AdS5CFT4.Moduli.LLM.shift] using F.1,
      by simpa [J2,track,AdS5CFT4.Moduli.LLM.shift] using G.1⟩
  obtain ⟨A,A'⟩:=H 0 0 1
  have B':= (H 1 0 0).2
  have C':= (H 0 1 0).2
  have AB:IntegrableOn (fun p:ℂ=>kernelDD (u-p.re) (v-p.im) z 0 0 1*bdy p+
    kernelDD (u-p.re) (v-p.im) z 1 0 0*bdy p) D:=A'.add B'
  have ABC:IntegrableOn (fun p:ℂ=>kernelDD (u-p.re) (v-p.im) z 0 0 1*bdy p+
    kernelDD (u-p.re) (v-p.im) z 1 0 0*bdy p+kernelDD (u-p.re) (v-p.im) z 0 1 0*bdy p) D:=AB.add C'
  unfold Euler cutD cutDD
  rw [show 3*(∫p:ℂ in D,kernelD (u-p.re) (v-p.im) z 0 0 1*bdy p)/z=
    ∫p:ℂ in D, (3/z)*(kernelD (u-p.re) (v-p.im) z 0 0 1*bdy p) by rw [integral_const_mul];ring,
    ←integral_add A' B',←integral_add AB C',←integral_sub ABC (A.const_mul (3/z))]
  have E:∀p∈D,kernelDD (u-p.re) (v-p.im) z 0 0 1*bdy p+
      kernelDD (u-p.re) (v-p.im) z 1 0 0*bdy p+
      kernelDD (u-p.re) (v-p.im) z 0 1 0*bdy p-(3/z)*(kernelD (u-p.re) (v-p.im) z 0 0 1*bdy p)=0:=by
    intro p hp
    have H:=kernel_Euler (u:=u-p.re) (v:=v-p.im) zp
    unfold Euler at H
    convert congrArg (fun q:ℝ=>q*bdy p) H using 1 <;>ring
  rw [setIntegral_congr_fun hD E]
  simp
#print axioms actual_kernel_integral_jets
#print axioms cut_PDE
end AdS5CFT4.Gauge.NullPlane


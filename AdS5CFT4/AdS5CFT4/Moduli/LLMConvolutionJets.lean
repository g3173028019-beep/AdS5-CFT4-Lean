import AdS5CFT4.Moduli.LLMOneForm
import AdS5CFT4.Moduli.LLMDiskPolar
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation under the genuine nonsymmetric LLM droplet integral.
A bounded measurable droplet may have an arbitrarily irregular edge;
all local bounds come from compactness strictly above the plane, not
assumptions on the boundary derivatives or a circular expansion. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Set Metric MeasureTheory Filter
open scoped Topology
abbrev Space3:=ℝ×ℝ×ℝ
def upper:Set Space3:={p|0<p.2.2}
def lift (g:Space3→ℝ)(D:Set ℂ)(w:ℂ)(y:ℝ):ℝ:=∫p in D,g (w.re-p.re,w.im-p.im,y)
def track (u v y a b c t:ℝ)(p:ℂ):Space3:=(shift (u-p.re) a t,shift (v-p.im) b t,shift y c t)
theorem track_cont(u v y a b c:ℝ):Continuous (fun (z : ℝ × ℂ) ↦ track u v y a b c z.1 z.2):=by unfold track shift;fun_prop
theorem finite_slab {D:Set ℂ}{R:ℝ}(hm:MeasurableSet D)(bd:D⊆closedBall (0:ℂ) R)
    {I:Set ℝ}{t:ℝ}(hi:IsCompact I)(hn:I∈𝓝 t)(ht:t∈I)
    (F G:ℝ→ℂ→ℝ)
    (fc:ContinuousOn (Function.uncurry F) (I×ˢclosedBall (0:ℂ) R))
    (gc:ContinuousOn (Function.uncurry G) (I×ˢclosedBall (0:ℂ) R))
    (diff:∀p∈D,∀s∈I,HasDerivAt (fun z↦F z p) (G s p) s):
    IntegrableOn (G t) D ∧ HasDerivAt (fun s↦∫p in D,F s p) (∫p in D,G t p) t:=by
  let Z:=closedBall (0:ℂ) R
  have zz:IsCompact Z:=isCompact_closedBall _ _
  have slice(H:ℝ→ℂ→ℝ)(co:ContinuousOn (Function.uncurry H) (I×ˢZ))(s:ℝ)(hs:s∈I):
      ContinuousOn (H s) Z:=by
    have inc:Continuous (fun z:ℂ↦(s,z)):=continuous_const.prodMk continuous_id
    exact co.comp inc.continuousOn (fun p hp↦⟨hs,hp⟩)
  have nco:ContinuousOn (fun (p : ℝ × ℂ) => ‖G p.1 p.2‖) (I×ˢZ):=gc.norm
  obtain ⟨C,cb⟩:=(hi.prod zz).bddAbove_image nco
  have fm:∀ᶠ s in 𝓝 t,AEStronglyMeasurable (F s) (volume.restrict D):=by
    filter_upwards [hn] with s hs;exact ((slice F fc s hs).mono bd).aestronglyMeasurable hm
  have fi:IntegrableOn (F t) D:=((slice F fc t ht).integrableOn_compact zz).mono_set bd
  have gm:AEStronglyMeasurable (G t) (volume.restrict D):=((slice G gc t ht).mono bd).aestronglyMeasurable hm
  have ci:IntegrableOn (fun _:ℂ↦C) D:=integrableOn_const ((measure_mono bd).trans_lt zz.measure_lt_top).ne
  have bnd:∀ᵐ p ∂volume.restrict D,∀s∈I,‖G s p‖≤C:=by
    filter_upwards [ae_restrict_mem hm] with p hp;intro s hs
    exact cb (mem_image_of_mem _ (show (s,p)∈I×ˢZ from ⟨hs,bd hp⟩))
  have jd:∀ᵐ p ∂volume.restrict D,∀s∈I,HasDerivAt (fun z↦F z p) (G s p) s:=by
    filter_upwards [ae_restrict_mem hm] with p hp using diff p hp
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (bound:=fun _↦C) hn fm fi gm bnd ci jd
theorem compact_move {D:Set ℂ}{R:ℝ}(hD:MeasurableSet D)(bd:D⊆closedBall (0:ℂ) R)
    {F G:Space3→ℝ}(fc:ContinuousOn F upper)(gc:ContinuousOn G upper)
    (u v y a b c t:ℝ)(hy:0<shift y c t)
    (der:∀s p,0<shift y c s→HasDerivAt (fun z↦F (track u v y a b c z p)) (G (track u v y a b c s p)) s):
    IntegrableOn (fun p↦G (track u v y a b c t p)) D ∧
    HasDerivAt (fun s↦∫p in D,F (track u v y a b c s p)) (∫p in D,G (track u v y a b c t p)) t :=by
  have slope:Continuous (shift y c):=by unfold shift;fun_prop
  have nh:{s|0<shift y c s}∈𝓝 t:=(isOpen_lt continuous_const slope).mem_nhds hy
  obtain ⟨ε,he,he'⟩:=Metric.mem_nhds_iff.mp nh
  let I:=closedBall t (ε/2)
  have iN:I∈𝓝 t:=closedBall_mem_nhds _ (by positivity)
  have tI:t∈I:=mem_closedBall_self (by positivity)
  have pos(s:ℝ)(hs:s∈I):0<shift y c s:=he' (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hs) (by linarith)))
  let Z:=closedBall (0:ℂ) R
  let tr:=fun (z : ℝ × ℂ) ↦ track u v y a b c z.1 z.2
  have tco:Continuous tr:=track_cont u v y a b c
  have target:MapsTo tr (I×ˢZ) upper:=fun z hz↦pos _ hz.1
  exact finite_slab hD bd (isCompact_closedBall _ _) iN tI
    (fun s p↦F (track u v y a b c s p)) (fun s p↦G (track u v y a b c s p))
    (fc.comp tco.continuousOn target) (gc.comp tco.continuousOn target)
    (fun p _ s hs↦der s p (pos s hs))
def g0 (x:Space3):ℝ:=green x.1 x.2.1 x.2.2
def g1(a b c:ℝ)(x:Space3):ℝ:=dK x.1 x.2.1 x.2.2 a b c
def g2(a b c:ℝ)(x:Space3):ℝ:=ddK x.1 x.2.1 x.2.2 a b c
theorem den_nz(x:Space3)(hx:x∈upper):den x.1 x.2.1 x.2.2≠0:=(den_pos _ _ hx).ne'
theorem g_cont(a b c:ℝ):ContinuousOn g0 upper ∧ ContinuousOn (g1 a b c) upper ∧ ContinuousOn (g2 a b c) upper:=by
  let D:=fun p:Space3↦den p.1 p.2.1 p.2.2
  let Y:=fun p:Space3↦p.2.2
  let H:=fun p:Space3↦dden p.1 p.2.1 p.2.2 a b c
  have dn:ContinuousOn D upper:=by unfold D den;fun_prop
  have yn:ContinuousOn Y upper:=continuous_snd.snd.continuousOn
  have hn:ContinuousOn H upper:=by unfold H dden; fun_prop
  have nz(k:ℕ)(p:Space3)(h:p∈upper):D p^k≠0:=pow_ne_zero _ (den_nz p h)
  have ratio(f:Space3→ℝ)(co:ContinuousOn f upper)(k:ℕ):
      ContinuousOn (fun p↦f p/(D p)^k) upper:=co.div (dn.pow k) (nz k)
  refine ⟨?_,?_,?_⟩
  · exact (yn.pow 2).div (continuousOn_const.mul (dn.pow 2)) (fun p hp↦mul_ne_zero pi_ne_zero (nz 2 p hp))
  · exact ((ratio _ ((yn.const_mul 2).mul_const c) 2).sub (ratio _ (((yn.pow 2).const_mul 2).mul hn) 3)).const_mul (1/π)
  · have t1:=ratio (fun _↦2*c^2) continuousOn_const 2
    have t2:=ratio _ (((yn.const_mul 8).mul_const c).mul hn) 3
    have t3:=ratio _ (((yn.pow 2).const_mul 2).mul_const (ddens a b c)) 3
    have t4:=ratio _ (((yn.pow 2).const_mul 6).mul (hn.pow 2)) 4
    exact (((t1.sub t2).sub t3).add t4).const_mul (1/π)
theorem scalar_jets {D:Set ℂ}{R:ℝ}(hD:MeasurableSet D)(bd:D⊆closedBall (0:ℂ) R)
    (u v y a b c t:ℝ)(hy:0<shift y c t):
    HasDerivAt (fun s↦∫p in D,g0 (track u v y a b c s p)) (∫p in D,g1 a b c (track u v y a b c t p)) t ∧
    HasDerivAt (fun s↦∫p in D,g1 a b c (track u v y a b c s p)) (∫p in D,g2 a b c (track u v y a b c t p)) t:=by
  obtain ⟨f,g,k⟩:=g_cont a b c
  exact ⟨(compact_move hD bd f g u v y a b c t hy (fun s p h↦firstJet _ _ _ _ _ _ s h)).2,
         (compact_move hD bd g k u v y a b c t hy (fun s p h↦secondJet _ _ _ _ _ _ s h)).2⟩
#print axioms scalar_jets
end AdS5CFT4.Moduli.LLM

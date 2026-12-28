import AdS5CFT4.Gauge.BulkSoundBranch
import AdS5CFT4.Gauge.BulkSoundProfileSlope
import AdS5CFT4.Gauge.BulkSoundThermalMoment

/-! # Cubic dispersion of the two genuine D3 sound poles

For w=ω/(2πT), q=k/(2πT), w=b q−i q²/3+
b(3−2 log 2)q³/6+o(q³), b=±1/√3.
The result uses the full source-free radial mode, the vanishing first
profile variation, and the independent exact thermal moment. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Filter Set
open scoped Topology

def cubicPoly (c b q d : ℂ) := -12*d^2-8*I*d+24*I*c*b*d+12*I*c*q*d^2
private theorem exact_ratio {b q d A B C : ℂ} (hb : b^2=1/3) (nq : q≠0) (nA : A≠0)
    (E : lead (b+q*d) q*A+q*B+q^2*C=0) :
    ((b+q*d)-b+I*q/3)/q^2 =
      (cubicPoly (b+q*d) b q d*A+B/q+C)/(24*b*A) := by
  have bn : b≠0 := by intro h;rw [h] at hb;norm_num at hb
  have a : alpha (b+q*d)=6*b*q*d+3*q^2*d^2 := by unfold alpha;linear_combination 3*hb
  rw [lead,a] at E
  have m : (24*b*A)*(q*d+I*q/3)=q^2*cubicPoly (b+q*d) b q d*A+q*B+q^2*C := by
    unfold cubicPoly;linear_combination -E
  have h : q^2*(cubicPoly (b+q*d) b q d*A+B/q+C)=q^2*cubicPoly (b+q*d) b q d*A+q*B+q^2*C := by
    field_simp [nq]
  apply (div_eq_div_iff (pow_ne_zero _ nq) (mul_ne_zero (mul_ne_zero (by norm_num) bn) nA)).mpr
  rw [add_sub_cancel_left,show (cubicPoly (b+q*d) b q d*A+B/q+C)*q^2=q^2*(cubicPoly (b+q*d) b q d*A+B/q+C) by ring,h]
  linear_combination m

theorem sound_cubic {b : ℂ} (hb : b^2=1/3) {c : ℂ→ℂ} (cb : c 0=b) (cd : HasDerivAt c (-I/3) 0)
    (root : ∀ᶠ q in 𝓝 (0:ℂ),evans (c q) q=0) :
    Tendsto (fun q=>(c q-b+I*q/3)/q^2) (𝓝[≠] 0)
       (𝓝 (b*(3-2*(Real.log 2:ℂ))/6)) := by
  have bne:b≠0 := by intro h;rw [h] at hb;norm_num at hb
  have C : Tendsto c (𝓝[≠] 0) (𝓝 b):=cb ▸ cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have Q:Tendsto (id:ℂ→ℂ) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  let d:=fun q : ℂ=>(c q-b)/q
  have D:Tendsto d (𝓝[≠] 0) (𝓝 (-I/3)) := by
    apply cd.tendsto_slope.congr';filter_upwards with q;unfold d;rw [slope_def_field,cb,sub_zero]
  have J:Tendsto (fun q : ℂ=>(q,c q)) (𝓝[≠] 0) (𝓝 (0,b)):=Q.prodMk_nhds C
  obtain ⟨_,_,h1s,_,h3s⟩:=actual_regular (z:=(0,b)) (sound_good hb)
  have A:=h1s.continuousAt.tendsto.comp J
  have M:=h3s.continuousAt.tendsto.comp J
  have B:=(flat_profile hb cb cd).2
  have P:Tendsto (fun q=>cubicPoly (c q) b q (d q)) (𝓝[≠] 0) (𝓝 (cubicPoly b b 0 (-I/3))) := by
    unfold cubicPoly
    exact ((((D.pow 2).const_mul (-12:ℂ)).sub (D.const_mul (8*I))).add
      (((C.const_mul (24*I)).mul_const b).mul D)).add (((C.const_mul (12*I)).mul Q).mul (D.pow 2))
  have n : 24*b*h1 b 0≠0 := by rw [center_moment hb];exact mul_ne_zero (mul_ne_zero (by norm_num) bne) (by norm_num)
  have R:=(((P.mul A).add B).add M).div (A.const_mul (24*b)) n
  have v : (cubicPoly b b 0 (-I/3)*h1 b 0+0+h3 b 0)/(24*b*h1 b 0)=b*(3-2*(Real.log 2:ℂ))/6 := by
    rw [center_moment hb,next_sound_moment hb];unfold cubicPoly
    field_simp [bne];ring_nf;simp only [I_sq,hb];ring
  change Tendsto _ _ (𝓝 ((cubicPoly b b 0 (-I/3)*h1 b 0+0+h3 b 0)/(24*b*h1 b 0))) at R;rw [v] at R
  apply R.congr'
  filter_upwards [nhdsWithin_le_nhds root,A.eventually_ne (show h1 b 0≠0 by rw [center_moment hb];norm_num),self_mem_nhdsWithin] with q E N nz
  change q≠0 at nz
  have eq : b+q*d q=c q := by unfold d;field_simp [nz];ring
  have h:=evans_split (c q) q
  have r:lead (b+q*d q) q*h1 (c q) q+q*h2 (c q) q+q^2*h3 (c q) q=0 := by rw [eq,←h];exact E
  have e:=exact_ratio hb nz N r;rw [eq] at e;exact e.symm

#print axioms sound_cubic
end AdS5CFT4.Gauge.BulkSound

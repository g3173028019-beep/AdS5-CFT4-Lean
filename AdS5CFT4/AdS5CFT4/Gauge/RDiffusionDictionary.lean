import AdS5CFT4.Gauge.RDiffusionPole
import AdS5CFT4.Gauge.RDiffusionSourceMeasure
import AdS5CFT4.Gauge.RMaxwellMode
import AdS5CFT4.Gauge.RThermalNormalization

/-! # Boundary density pole in physical units, Einstein relation and DC residue
For a unit A_v and zero A_z source, i k L F_vz/g₅²=k²L/g₅². The response
is the finite part of the same regular bulk charge. Physical s=-iω.
The pole weight divided by k² is the conductivity from the independently
solved homogeneous DC problem, and the dispersion gives σ/χ, not merely
an assumed constitutive law. Analytic contact terms do not change the weight. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Set Filter
open scoped Topology

def freqScale (L H:ℝ):ℂ:=(L:ℂ)^2/(H:ℂ)
def inputJ (L g2:ℝ) (k:ℂ):=k^2*(L:ℂ)/(g2:ℂ)
def densityResponse (L H g2:ℝ) (k s:ℂ):=inputJ L g2 k*finite (freqScale L H*s) (pDim L H k)
def physicalRoot (L H:ℝ) (l:ℂ→ℂ) (k:ℂ):=l (pDim L H k)/freqScale L H
def physicalResidue (L H g2:ℝ) (l:ℂ→ℂ) (k:ℂ):=inputJ L g2 k/freqScale L H*residue (pDim L H k) (l (pDim L H k))

theorem unit_potential_source (L g2:ℝ) (k s:ℂ) : I*k*L*(s*0-I*k*1)/g2=inputJ L g2 k := by
  unfold inputJ;ring_nf;simp [I_sq]

private theorem scale_pole {f:ℂ→ℂ} {a r B:ℂ} (n:B≠0) (C:ℂ)
    (h:Tendsto (fun z=>(z-a)*f z) (𝓝[≠] a) (𝓝 r)):
    Tendsto (fun s=>(s-a/B)*(C*f (B*s))) (𝓝[≠] (a/B)) (𝓝 (C/B*r)):=by
  have e:B*(a/B)=a:=by field_simp
  have T:Tendsto (fun s:ℂ=>B*s) (𝓝[≠] (a/B)) (𝓝[≠] a):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · have t:Continuous (fun s:ℂ=>B*s):=continuous_const.mul continuous_id
      simpa only [e] using t.continuousAt (x:=a/B) |>.continuousWithinAt (s:={a/B}ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s≠a/B at hs;change B*s≠a;intro h;apply hs;apply (eq_div_iff n).mpr;linear_combination h
  apply ((h.comp T).const_mul (C/B)).congr';filter_upwards with s
  change C/B*((B*s-a)*f (B*s))=_;field_simp [n]

private theorem p_small {L H:ℝ} (hL:0<L) (hH:0<H):
    Tendsto (pDim L H) (𝓝 0) (𝓝 0) ∧ Tendsto (pDim L H) (𝓝[≠] 0) (𝓝[≠] 0):=by
  have c:Continuous (pDim L H):= ((continuous_id.pow 2).mul_const ((L:ℂ)^4)).div_const ((H:ℂ)^2)
  have zero:pDim L H 0=0:=by unfold pDim;rw [zero_pow (by decide:2≠0),zero_mul,zero_div]
  have t:=c.tendsto (0:ℂ); rw [zero] at t
  refine ⟨t,tendsto_nhdsWithin_iff.mpr ⟨t.mono_left nhdsWithin_le_nhds,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with k hk
  change k≠0 at hk;change pDim L H k≠0
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ (ofReal_ne_zero.mpr hL.ne'))) (pow_ne_zero _ (ofReal_ne_zero.mpr hH.ne'))

theorem measured_pole_dictionary {L H g2:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) :
    ∃ l:ℂ→ℂ,
      Tendsto (fun k=>physicalRoot L H l k/k^2) (𝓝[≠] 0) (𝓝 (-(RCurrent.diffusion L H:ℂ))) ∧
      Tendsto (fun k=>physicalResidue L H g2 l k/k^2) (𝓝[≠] 0) (𝓝 (RCurrent.sigmaDC L H g2:ℂ)) ∧
      ∀ᶠ k in 𝓝[≠] (0:ℂ), physicalResidue L H g2 l k≠0 ∧
        Tendsto (fun s=>(s-physicalRoot L H l k)*densityResponse L H g2 k s)
          (𝓝[≠] (physicalRoot L H l k)) (𝓝 (physicalResidue L H g2 l k)) ∧
        (∀u:ℝ,H<u→deriv (rho L H g2 k (l (pDim L H k))) u =
            -I*k*phys L H g2 k (l (pDim L H k)) u .v (.x 0)) := by
  obtain ⟨l,l0,d,rv,br⟩:=retarded_branch
  have nl:(L:ℂ)≠0:=ofReal_ne_zero.mpr hL.ne'
  have nh:(H:ℂ)≠0:=ofReal_ne_zero.mpr hH.ne'
  have ng:(g2:ℂ)≠0:=ofReal_ne_zero.mpr hg.ne'
  have ns:freqScale L H≠0:=div_ne_zero (pow_ne_zero _ nl) nh
  obtain ⟨pt,pp⟩:=p_small hL hH
  have a:Tendsto (fun p:ℂ=>l p/p) (𝓝[≠] 0) (𝓝 (-1/2)):=
    d.tendsto_slope.congr' (by filter_upwards with p;rw [slope_def_field,l0,sub_zero,sub_zero])
  refine ⟨l,?_,?_,?_⟩
  · have t:=(a.comp pp).const_mul (freqScale L H)
    have j:freqScale L H*(-1/2)= -(RCurrent.diffusion L H:ℂ):=by unfold freqScale RCurrent.diffusion;push_cast;ring
    rw [j] at t;apply t.congr';filter_upwards [self_mem_nhdsWithin] with k hk;change k≠0 at hk
    change freqScale L H*(l (pDim L H k)/pDim L H k)=_
    unfold physicalRoot freqScale;let v:=l (pDim L H k)
    change _*(v/pDim L H k)=v/_/k^2;unfold pDim;field_simp [hk,nl,nh]
  · have t:=(rv.comp (pt.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)))).const_mul ((RCurrent.sigmaDC L H g2:ℝ):ℂ)
    rw [mul_one] at t;apply t.congr';filter_upwards [self_mem_nhdsWithin] with k hk;change k≠0 at hk
    change (RCurrent.sigmaDC L H g2:ℂ)*residue (pDim L H k) (l (pDim L H k))=_
    unfold physicalResidue RCurrent.sigmaDC inputJ freqScale;push_cast;field_simp [nl,nh,ng,hk] <;> ring
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (pt.eventually br)] with k hk row
    change k≠0 at hk
    refine ⟨mul_ne_zero (div_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ hk) nl) ng) ns) row.2.1,
      scale_pole (f:=fun s=>finite s (pDim L H k)) (a:=l (pDim L H k)) (r:=residue (pDim L H k) (l (pDim L H k))) (B:=freqScale L H) ns (inputJ L g2 k) row.2.2.2,?_⟩
    intro u hu;exact (maxwell_on_shell hL hH hg hu hk row.1.1 row.1.2.1).1
#print axioms measured_pole_dictionary
end AdS5CFT4.Gauge.RDiff

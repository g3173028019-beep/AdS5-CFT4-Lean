import AdS5CFT4.Gauge.AnalyticFrequency
import AdS5CFT4.Gauge.VectorSourcePole
import AdS5CFT4.Gauge.VectorSourceAnalytic
import Mathlib.Analysis.Meromorphic.Basic

/-! # Complex-frequency simple pole of the actual sourced Einstein transfer

Continue the *actual* numerator and matching determinant by their convergent
Taylor coefficients. Their quotient is meromorphic. On the real Laplace
axis it recovers the physical radial solution; at the diffusion pole its
nonzero residue holds on *all complex approaches*. This is local, not a
claim of completeness of the full complex quasinormal spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorSource
open Real Complex Set Filter VectorShear
open scoped Topology

def numerator (l p : ℝ) := -hB l p*outA l p+hA l p*outB l p
private theorem fraction {l p : ℝ} (off : hA l p≠0) : response l p=numerator l p/hA l p := by
  unfold response incident numerator;field_simp [off]

private theorem complexify_pole {l p : ℝ} (g : inverseGood l p) (az : hA l p=0) (dne : detL l p≠0)
    (off : ∀ᶠ t : ℝ in 𝓝[≠] l,hA t p≠0) :
    ∃ G : ℂ→ℂ, MeromorphicAt G (l:ℂ) ∧ (fun t : ℝ=>G t) =ᶠ[𝓝[≠] l] (fun t=>(response t p:ℂ)) ∧
      Tendsto (fun z : ℂ=>(z-l)*G z) (𝓝[≠] (l:ℂ)) (𝓝 (residue l p:ℂ)) := by
  obtain ⟨ad,bd,oa,ob⟩:=analytic_coeffs g
  have num : AnalyticAt ℝ (fun t=>numerator t p) l := bd.neg.mul oa |>.add (ad.mul ob)
  obtain ⟨A,a,ae⟩:=Frequency.extend_germ ad
  obtain ⟨N,n,ne⟩:=Frequency.extend_germ num
  have abl : A (l:ℂ)=0 := by simpa only [az,ofReal_zero] using ae.eq_of_nhds
  have nd : N (l:ℂ)=(numerator l p:ℂ) := ne.eq_of_nhds
  have derivEq : HasDerivAt A (detL l p:ℂ) (l:ℂ) := by
    have a' := a.differentiableAt.hasDerivAt
    have d := ((det_deriv g).ofReal_comp.congr_of_eventuallyEq ae).unique a'.comp_ofReal
    rw [d];exact a'
  have s : Tendsto (fun z : ℂ=>A z/(z-l)) (𝓝[≠] (l:ℂ)) (𝓝 (detL l p:ℂ)) := by
    apply derivEq.tendsto_slope.congr';filter_upwards with z;rw [slope_def_field,abl,sub_zero]
  refine ⟨fun z=>N z/A z,n.meromorphicAt.div a.meromorphicAt,?_,?_⟩
  · filter_upwards [nhdsWithin_le_nhds ae,nhdsWithin_le_nhds ne,off] with t h i nz
    change N t/A t=(response t p:ℂ); rw [h,i,fraction nz,ofReal_div]
  · have f := n.continuousAt.continuousWithinAt (s:={((l:ℂ))}ᶜ) |>.tendsto.div s (ofReal_ne_zero.mpr dne)
    rw [nd] at f
    have v : (numerator l p:ℂ)/(detL l p:ℂ)=(residue l p:ℂ) := by
      unfold numerator residue;rw [az];push_cast;ring
    rw [v] at f;apply f.congr';filter_upwards with z
    change N z/(A z/(z-l))=(z-l)*(N z/A z);rw [div_div_eq_mul_div];ring

/-- Non-removable pole of the retarded shear response on a complex open germ;
not just a line-restricted divergence or a zero-input mode. -/
theorem complex_shear_pole : ∀ᶠ p : ℝ in 𝓝 0,
    0<residue (star p) p ∧ ∃ G : ℂ→ℂ, MeromorphicAt G (star p:ℂ) ∧
      (fun t : ℝ=>G t)=ᶠ[𝓝[≠] (star p)] (fun t=>(response t p:ℂ)) ∧
      Tendsto (fun z : ℂ=>(z-(star p:ℂ))*G z) (𝓝[≠] (star p:ℂ)) (𝓝 (residue (star p) p:ℂ)) := by
  have sp : Tendsto (fun p : ℝ=>(star p,p)) (𝓝 0) (𝓝 ((0,0):Pars)):=star_tends.prodMk_nhds tendsto_id
  have dg := sp.eventually (good_near (0,0) good_zero)
  have ds := (detL_cont (0,0) good_zero).tendsto.comp sp
  have dn := ds.eventually_ne (show detL 0 0≠0 by rw [detL_origin];norm_num)
  filter_upwards [dg,dn,actual_diffusion_pole] with p hp hd he
  exact ⟨he.1,complexify_pole hp he.2.1 hd (he.2.2.1.mono fun _ h=>h.2)⟩

#print axioms complex_shear_pole
end AdS5CFT4.Gauge.VectorSource

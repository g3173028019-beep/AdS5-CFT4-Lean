import AdS5CFT4.SUSY.Konishi84MeasuredNorm
import AdS5CFT4.SUSY.Konishi84Radial
import AdS5CFT4.Protected.KonishiN1LeadingRecombination
import AdS5CFT4.SUSY.Konishi84CornerFrame
/-! Independent two-step weak Konishi recombination check. The
measured original quartic scalar norm divided by the measured
primary norm exactly gives the leading coefficient of the
calibrated double-wall radial Ward norm. Only the previously
stated one-corner interacting asymptotic input is used; no
finite-coupling anomaly cancellation, full mixing, or actual
limiting representation/OPE coefficient is inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.Konishi84
open Filter
open scoped Topology
def doubleWardFactor(γ:ℝ):ℝ:=1024*γ^2*(1+γ/2)^2
theorem measured_84_leading(N:ℕ)[Nonempty (Fin N)](hn:1<N)(κ:ℝ)(hκ:0<κ):
 Tendsto (fun g:ℝ=>ratio84 N g κ/g^4) (𝓝[≠] (0:ℝ)) (𝓝 (9216*(N:ℝ)^2*κ^2)):=by
 apply tendsto_const_nhds.congr'
 filter_upwards [self_mem_nhdsWithin] with g hg
 have H:g≠0:=hg
 rw [true_ratio84 N hn g κ hκ]
 field_simp [H]
theorem radial_84_leading(N:ℕ)(κ:ℝ)(γ:ℝ→ℝ)
 (hγ:Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 0))
 (hLead:Tendsto (fun g=>γ g/g^2) (𝓝[≠] (0:ℝ)) (𝓝 (3*(N:ℝ)*κ))):
 Tendsto (fun g=>doubleWardFactor (γ g)/g^4) (𝓝[≠] (0:ℝ)) (𝓝 (9216*(N:ℝ)^2*κ^2)):=by
 have A:Tendsto (fun g=>1+γ g/2) (𝓝[≠] (0:ℝ)) (𝓝 (1:ℝ)):=by
  simpa using tendsto_const_nhds.add (hγ.div_const 2)
 have B:=((hLead.pow 2).mul (A.pow 2)).const_mul (1024:ℝ)
 have E:(fun g=>1024*((γ g/g^2)^2*(1+γ g/2)^2))=ᶠ[𝓝[≠] (0:ℝ)]
   (fun g=>doubleWardFactor (γ g)/g^4):=by
  filter_upwards [self_mem_nhdsWithin] with g hg
  have H:g≠0:=hg
  unfold doubleWardFactor
  field_simp [H]
 convert B.congr' E using 1
 ring
theorem independent_84_weak_match(N:ℕ)[Nonempty (Fin N)](hn:1<N)(κ:ℝ)(hκ:0<κ)(γ:ℝ→ℝ)
 (hγ:Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 0))
 (hSingle:Tendsto (fun g=>(32*γ g+16*(γ g)^2)/g^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (96*(N:ℝ)*κ))):
 Tendsto (fun g=>ratio84 N g κ/g^4) (𝓝[≠] (0:ℝ)) (𝓝 (9216*(N:ℝ)^2*κ^2))∧
 Tendsto (fun g=>doubleWardFactor (γ g)/g^4) (𝓝[≠] (0:ℝ)) (𝓝 (9216*(N:ℝ)^2*κ^2)):=by
 exact ⟨measured_84_leading N hn κ hκ,
  radial_84_leading N κ γ hγ (AdS5CFT4.Protected.KonishiN1.leading_gamma N κ γ hγ hSingle)⟩
theorem actual_D2_normalization(N:ℕ)(g:ℝ):
 (g^2/(8*Real.pi^2))*(6*(N:ℝ))=3*(N:ℝ)*g^2/(4*Real.pi^2):=by ring
#print axioms measured_84_leading
#print axioms radial_84_leading
#print axioms independent_84_weak_match
end AdS5CFT4.SUSY.Konishi84

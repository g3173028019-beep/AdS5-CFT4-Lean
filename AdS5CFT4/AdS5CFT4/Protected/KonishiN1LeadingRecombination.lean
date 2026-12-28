import AdS5CFT4.Protected.KonishiN1ClassicalEOM
import AdS5CFT4.Protected.KonishiN1PrimaryWick
import AdS5CFT4.Protected.KonishiN1Descendant
import Mathlib.Topology.Algebra.Order.Field

/-! The independent tree-norm Konishi recombination method.
The exact measured finite-color classical descendant and free
primary yield the leading separated-point ratio. The use of the
renormalized superconformal Ward form and its leading classical
EOM is explicitly a physical assumption. In particular no
all-loop vanishing of the Konishi anomaly or of operator mixing
is concluded. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiN1
open AdS5CFT4.Perturbative HolomorphicTraceless
open AdS5CFT4.Protected.Gaussian (inner)
open Filter
open scoped Topology
def measuredRatio(N:ℕ)[Nonempty (Fin N)](g κ:ℝ):ℝ:=
  ((inner (P (F:=Fin 3) (ι:=Fin N) (eomDesc N g)) (P (eomDesc N g))).re*κ^3)/
    ((primaryGram N).re*κ^2)
theorem actual_tree_ratio(N:ℕ)[Nonempty (Fin N)](hN:1<N)(g κ:ℝ)(hκ:0<κ):
    measuredRatio N g κ=96*(N:ℝ)*g^2*κ:=by
  unfold measuredRatio
  rw [original_classical_desc_norm,actual_primary_gram]
  rw [show (288*(g:ℂ)^2*(N:ℂ)*((N:ℂ)^2-1))=((288*g^2*(N:ℝ)*((N:ℝ)^2-1):ℝ):ℂ) by push_cast;rfl,
      show (3*((N:ℂ)^2-1))=((3*((N:ℝ)^2-1):ℝ):ℂ) by push_cast;rfl]
  simp only [Complex.ofReal_re]
  have R:((N:ℝ)^2-1)≠0:=by
    have H:1<(N:ℝ):=by exact_mod_cast hN
    nlinarith
  field_simp [hκ.ne',R]
  ring
/-- Weak branch: if the physical ratio of the renormalized
descendant and primary has the computed leading coefficient and
γ(g) tends to zero, the exact Ward identity yields the known
one-loop coefficient. The assumption is only asymptotic leading
tree-normalization, not an equality at every coupling. -/
theorem leading_gamma(N:ℕ)(κ:ℝ)(γ:ℝ→ℝ)
    (hγ:Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 0))
    (hRatio:Tendsto (fun g=>(32*γ g+16*(γ g)^2)/g^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (96*(N:ℝ)*κ))):
    Tendsto (fun g=>γ g/g^2) (𝓝[≠] (0:ℝ)) (𝓝 (3*(N:ℝ)*κ)):=by
  have H:Tendsto (fun g=>32+16*γ g) (𝓝[≠] (0:ℝ)) (𝓝 (32:ℝ)):=by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hγ)
  have J:=hRatio.div H (by norm_num: (32:ℝ)≠0)
  have E:(fun g=>γ g/g^2)=ᶠ[𝓝[≠] (0:ℝ)] (fun g=>((32*γ g+16*(γ g)^2)/g^2)/(32+16*γ g)):=by
    filter_upwards [H.eventually_ne (by norm_num:(32:ℝ)≠0)] with g hg
    calc _=((32+16*γ g)*(γ g/g^2))/(32+16*γ g):=by rw [mul_div_cancel_left₀ _ hg]
         _=_:=by ring
  convert J.congr' E.symm using 1
  ring
theorem canonical_one_loop(N:ℕ)(γ:ℝ→ℝ)
    (hγ:Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 0))
    (hRatio:Tendsto (fun g=>(32*γ g+16*(γ g)^2)/g^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (96*(N:ℝ)/(4*Real.pi^2)))):
    Tendsto (fun g=>γ g/g^2) (𝓝[≠] (0:ℝ)) (𝓝 (3*(N:ℝ)/(4*Real.pi^2))):=by
  have H:96*(N:ℝ)/(4*Real.pi^2)=96*(N:ℝ)*(1/(4*Real.pi^2)):=by ring
  rw [H] at hRatio
  convert leading_gamma N (1/(4*Real.pi^2)) γ hγ hRatio using 1
  ring
#print axioms actual_tree_ratio
#print axioms leading_gamma
#print axioms canonical_one_loop
end AdS5CFT4.Protected.KonishiN1

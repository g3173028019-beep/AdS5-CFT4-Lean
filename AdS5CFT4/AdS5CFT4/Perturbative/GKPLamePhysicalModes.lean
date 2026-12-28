import AdS5CFT4.Perturbative.GKPLameTransverse
import AdS5CFT4.Perturbative.GKPLameGround

/-! Physical normalization of the finite-modulus folded
transverse modes. The selected classical quadratic action
from the actual ambient variation gives the ordinary
worldsheet operator after exact x=ωσ reparametrization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter
open scoped Topology

def normalQuadratic(p:Modulus)(σ b bt bs:ℝ):ℝ:=
  (bt^2-bs^2-2*radialVelocity p σ^2*b^2)/2

theorem actual_quadratic_limit(p:Modulus)(t σ b bt bs:ℝ):
    Tendsto (fun ε:ℝ=>(kineticDensity p t σ (ε*b) (ε*bt) (ε*bs)-kineticDensity p t σ 0 0 0)/ε^2)
      (𝓝[>] (0:ℝ)) (𝓝 (normalQuadratic p σ b bt bs)):=by
  have C:Continuous (fun ε:ℝ=>-b^2*radialVelocity p σ^2+(bt^2-bs^2)/(2*(1+(ε*b)^2))):=
    continuous_const.add (continuous_const.div
      (show Continuous (fun ε:ℝ=>2*(1+(ε*b)^2)) by fun_prop)
      (fun ε=>by change (2*(1+(ε*b)^2):ℝ)≠0;positivity))
  have H:=(C.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)
  have E: -b^2*radialVelocity p σ^2+(bt^2-bs^2)/(2*(1+((0:ℝ)*b)^2))=normalQuadratic p σ b bt bs:=by
    unfold normalQuadratic
    ring
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with ε P
  exact (exact_quadratic_difference p t σ b bt bs ε (show 0<ε from P).ne').symm

theorem quadratic_euler_coefficients(p:Modulus)(σ b bt bs:ℝ):
    HasDerivAt (fun y=>normalQuadratic p σ y bt bs) (-2*radialVelocity p σ^2*b) b ∧
    HasDerivAt (fun y=>normalQuadratic p σ b y bs) bt bt ∧
    HasDerivAt (fun y=>normalQuadratic p σ b bt y) (-bs) bs:=by
  unfold normalQuadratic
  refine ⟨?_,?_,?_⟩
  · convert ((hasDerivAt_const b (bt^2-bs^2)).sub (((hasDerivAt_id' b).pow 2).const_mul (2*radialVelocity p σ^2))).div_const 2 using 1 <;> ring
  · convert (((hasDerivAt_id' bt).pow 2).sub_const (bs^2)).sub_const (2*radialVelocity p σ^2*b^2) |>.div_const 2 using 1 <;> ring
  · convert (((hasDerivAt_const bs (bt^2)).sub ((hasDerivAt_id' bs).pow 2)).sub_const (2*radialVelocity p σ^2*b^2)).div_const 2 using 1 <;> ring

def spatialWave(p:Modulus)(f:ℝ→ℝ)(σ:ℝ):ℝ:=f (omega p*σ)
def physicalOp(p:Modulus)(f:ℝ→ℝ)(σ:ℝ):ℝ:=
  -deriv (deriv f) σ+2*radialVelocity p σ^2*f σ

theorem derivative_scaled(p:Modulus){f:ℝ→ℝ}(F:∀x,DifferentiableAt ℝ f x):
    deriv (spatialWave p f)=fun σ=>omega p*deriv f (omega p*σ):=by
  funext σ
  have J:=(F (omega p*σ)).hasDerivAt.comp σ ((hasDerivAt_id' σ).const_mul (omega p))
  rw [show spatialWave p f=f ∘ fun σ=>omega p*σ by rfl,J.deriv]
  ring

theorem actual_mode_transport(p:Modulus){f:ℝ→ℝ}(F:∀x,DifferentiableAt ℝ f x)
    (D:∀x,DifferentiableAt ℝ (deriv f) x)(l:ℝ)(H:∀x,lameOp p f x=l*f x)(σ:ℝ):
    physicalOp p (spatialWave p f) σ=omega p^2*l*spatialWave p f σ:=by
  have J:HasDerivAt (deriv (spatialWave p f)) (omega p^2*deriv (deriv f) (omega p*σ)) σ:=by
    rw [derivative_scaled p F]
    convert ((D (omega p*σ)).hasDerivAt.comp σ ((hasDerivAt_id' σ).const_mul (omega p))).const_mul (omega p) using 1
    · rfl
    · ring
  unfold physicalOp
  rw [J.deriv,transverse_mass]
  unfold spatialWave
  have G:=H (omega p*σ)
  unfold lameOp at G
  linear_combination (omega p)^2*G

theorem exact_three_physical_modes(p:Modulus)(σ:ℝ):
    physicalOp p (spatialWave p (dn p)) σ=kappa p^2*spatialWave p (dn p) σ ∧
    physicalOp p (spatialWave p (cn p)) σ=omega p^2*spatialWave p (cn p) σ ∧
    physicalOp p (spatialWave p (sn p)) σ=omega p^2*(1+p.k^2)*spatialWave p (sn p) σ:=by
  have A:=actual_mode_transport p (fun x=>(dn_jet p x).differentiableAt) (fun x=>(dn_second p x).differentiableAt)
    (p.k^2) (lame_dn p) σ
  have B:=actual_mode_transport p (fun x=>(cn_jet p x).differentiableAt) (fun x=>(cn_second p x).differentiableAt)
    1 (fun x=>by simpa using lame_cn p x) σ
  have C:=actual_mode_transport p (fun x=>(sn_jet p x).differentiableAt) (fun x=>(sn_second p x).differentiableAt)
    (1+p.k^2) (lame_sn p) σ
  exact ⟨by rw [A];unfold kappa;ring,by simpa using B,C⟩

theorem physical_mode_periods(p:Modulus)(σ:ℝ):
    spatialWave p (dn p) (σ+2*π)=spatialWave p (dn p) σ ∧
    spatialWave p (cn p) (σ+2*π)=spatialWave p (cn p) σ ∧
    spatialWave p (sn p) (σ+2*π)=spatialWave p (sn p) σ:=by
  unfold spatialWave
  rw [x_step,dn_periodic_full,cn_periodic_full,sn_periodic_full]
  exact ⟨rfl,rfl,rfl⟩

#print axioms actual_quadratic_limit
#print axioms quadratic_euler_coefficients
#print axioms exact_three_physical_modes
end AdS5CFT4.Perturbative.GKP.Lame
